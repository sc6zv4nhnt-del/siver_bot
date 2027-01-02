import contextvars
import asyncio, calendar, csv, difflib, functools, hashlib, hmac, io, json, os, re, time, uuid
from telegram.error import NetworkError, TimedOut
from telegram.ext import ApplicationHandlerStop, TypeHandler
from datetime import datetime, timedelta, timezone
from telegram import WebAppInfo
from telegram import (Update, InlineKeyboardButton, InlineKeyboardMarkup,
                      ReplyKeyboardMarkup, KeyboardButton)
from telegram.ext import (Application, CommandHandler, CallbackQueryHandler,
                          MessageHandler, filters, ContextTypes)

COCKTAILS_FILE = "cocktails.json"
_ov_apply = lambda d, kind: d     # подменяется ниже: правки админов поверх файла
_ov_mtime = lambda: 0.0
COCKTAILS = {}
_cocktails_mtime = 0.0
_cocktails_error = None

def refresh_cocktails():
    """Перечитывает cocktails.json, если файл изменился.
    Возвращает текст ошибки (или None). При ошибке остаётся прошлая версия."""
    global COCKTAILS, _cocktails_mtime, _cocktails_error
    try:
        mtime = os.path.getmtime(COCKTAILS_FILE) + _ov_mtime()
    except OSError as e:
        return str(e)
    if mtime == _cocktails_mtime:
        return _cocktails_error
    _cocktails_mtime = mtime
    try:
        with open(COCKTAILS_FILE, encoding="utf-8") as f:
            data = json.load(f)
        if not isinstance(data, dict):
            raise ValueError("в корне файла должен быть объект { ... }")
        COCKTAILS = _ov_apply(data, "cock")
        _cocktails_error = None
    except Exception as e:
        _cocktails_error = str(e)
        print(f"[коктейли] ошибка в {COCKTAILS_FILE}: {e}")
    return _cocktails_error

refresh_cocktails()

# Папка для данных. На Bothost постоянная только /app/data — берём её автоматически.
DATA_DIR = os.environ.get("DATA_DIR", "").strip() or ("/app/data" if os.path.isdir("/app/data") else "")
if DATA_DIR:
    os.makedirs(DATA_DIR, exist_ok=True)

def _data(fn: str) -> str:
    """Путь к файлу данных. При первом запуске переносит туда старый файл из папки бота, если он там был."""
    if not DATA_DIR:
        return fn
    path = os.path.join(DATA_DIR, fn)
    if not os.path.exists(path) and os.path.exists(fn):
        try:
            import shutil
            shutil.copy2(fn, path)
            print(f"[данные] {fn} перенесён в {DATA_DIR}")
        except OSError as e:
            print(f"[данные] не удалось перенести {fn}: {e}")
    return path

REV_FILE = _data("revisions.json")
SIMILARITY = 0.8       # порог схожести названий для склейки опечаток

EMPTY_CARD = "Состав на порцию пока не заполнен."
EMPTY_PREMIX = "Состав премикса пока не заполнен."

def fmt(x: float) -> str:
    return f"{x:.2f}".rstrip("0").rstrip(".")

def ru(x: float) -> str:
    """Число с запятой вместо точки — как принято в русском."""
    return f"{x:.3f}".rstrip("0").rstrip(".").replace(".", ",")

def bottles_text(liters: float) -> str:
    """Сколько это бутылок по 0,7 и по 0,5 л."""
    n = lambda x: ru(round(x, 1))
    return f"≈ {n(liters / 0.7)} бут. по 0,7 л · {n(liters / 0.5)} по 0,5 л"

def bottles_note(name: str, vol: float) -> str:
    """« (≈ …)» — только если позиция однозначно является настойкой."""
    try:
        return f"" if vol > 0 and len(order_match(name)) == 1 else ""
    except Exception:
        return ""

def fmt_amount(amount: float, unit: str) -> str:
    u = unit.strip().lower()
    if u.startswith("г") and abs(amount) >= 1000:
        return f"{fmt(amount / 1000)} кг"
    if u in ("мл", "ml") and abs(amount) >= 1000:
        return f"{fmt(amount / 1000)} л"
    return f"{fmt(amount)} {unit}"

def parse_volume(text: str):
    t = text.lower().replace(",", ".").strip()
    m = re.search(r"\d+(?:\.\d+)?", t)
    if not m:
        return None
    v = float(m.group())
    if "мл" in t:
        return v
    if "л" in t:
        return v * 1000
    return v * 1000 if v < 20 else v

BIG_VOLUME_L = 100   # без единиц измерения число >= 100 читаем как мл

_TERM = r"(?:\d*\.\d+|\d+)\s*(?:мл|ml|л|l|литр\w*)?"
# название, потом (необязательный минус) и объём: одно число или сумма «0.5 + 4 + 3.4».
# Минус считается минусом только если он приклеен к числу и стоит после пробела: «джин -0,5», «джин минус 0,5».
# «Вишня - 2» (тире с пробелами) — по-прежнему просто разделитель.
ITEM_RE = re.compile(
    rf"^(?P<name>.*?)\s*(?P<neg>(?<=\s)[-−](?=\.?\d)|(?<=\s)минус\s*(?=\.?\d))?(?P<expr>{_TERM}(?:\s*\+\s*{_TERM})*)$",
    re.IGNORECASE)
_TERM_RE = re.compile(r"(\d*\.\d+|\d+)\s*(мл|ml|л|l|литр\w*)?", re.IGNORECASE)

def parse_item(text: str):
    """'лаб 50 11,3' -> ('лаб 50', 11.3, False). Объём в литрах. Последним должно стоять число.
    Сумма: 'джин 0,5+4+3,4' -> 7.9 л. Вычитание: 'джин -0,5' -> объём отрицательный (отнять)."""
    t = re.sub(r"(?<=\d);(?=\d)", ".", text)      # «0;4» -> «0.4»
    t = t.replace(",", ".").strip()
    m = ITEM_RE.match(t)
    if not m:
        return None
    name = m.group("name").strip(" -–—\t.")
    vol, assumed_ml = 0.0, False
    for num, unit in _TERM_RE.findall(m.group("expr")):
        try:
            v = float(num)
        except ValueError:
            return None
        unit = (unit or "").lower()
        if unit in ("мл", "ml"):
            v = v / 1000
        elif not unit and v >= BIG_VOLUME_L:
            # «водка лаб 400» — почти наверняка миллилитры, а не 400 литров
            v = v / 1000
            assumed_ml = True
        vol += v
    vol = round(vol, 6)
    if m.group("neg"):
        vol = -vol
    if not name or not re.search(r"[^\W\d_]", name):
        return None
    return name, vol, assumed_ml

# ---------- склейка похожих названий ----------

# слова, которые не меняют суть позиции — пишут кто как
NOISE_WORDS = {
    "водка", "водки", "водку", "настойка", "настойки", "настойку",
    "ликер", "ликера", "спирт", "спирта", "сортировка", "сортировки",
}
PREPOSITIONS = {"на", "в", "из", "с", "со", "для", "по", "и"}

# латиница, визуально совпадающая с кириллицей: «cарти», «лаb»
HOMOGLYPHS = str.maketrans({
    "a": "а", "e": "е", "k": "к", "m": "м", "o": "о", "p": "р",
    "c": "с", "t": "т", "x": "х", "y": "у", "b": "в", "h": "н",
})

# слово целиком латиницей читаем по звучанию: «lab» -> «лаб», «martini» -> «мартини»
LAT2CYR = str.maketrans({
    "a": "а", "b": "б", "c": "к", "d": "д", "e": "е", "f": "ф", "g": "г",
    "h": "х", "i": "и", "j": "й", "k": "к", "l": "л", "m": "м", "n": "н",
    "o": "о", "p": "п", "q": "к", "r": "р", "s": "с", "t": "т", "u": "у",
    "v": "в", "w": "в", "x": "кс", "y": "й", "z": "з",
})
SYNONYMS = {
    "лав": "лаб",
}

def _norm_token(t: str) -> str:
    if re.fullmatch(r"[0-9a-z]+", t) and re.search(r"[a-z]", t):
        t = t.translate(LAT2CYR)
    else:
        t = t.translate(HOMOGLYPHS)
    letters = re.sub(r"\d+", "", t)
    if letters in SYNONYMS:
        t = t.replace(letters, SYNONYMS[letters])
    return t

_ENDINGS = re.compile(r"(ами|ях|ов|ей|ой|ий|ый|ая|яя|ое|ее|ые|ие|ом|ем|ам|ям|ую|юю|[аяыиеуюоьй])$")

def _stem(w: str) -> str:
    return _ENDINGS.sub("", w) if len(w) > 3 else w

@functools.lru_cache(maxsize=None)
def canon(name: str):
    """Название -> (цифры, буквы, слова). Порядок слов и окончания не важны:
    'малина джин' = 'джин малина' = 'Джин на малине'; 'Лаб-40' = 'водка лаб40'."""
    s = name.lower().replace("ё", "е")
    s = re.sub(r"[^0-9a-zа-я]+", " ", s)
    tokens = [_norm_token(t) for t in s.split()]
    weight = [t for t in tokens if t not in NOISE_WORDS]
    if weight:
        tokens = weight
    core = [t for t in tokens if t not in PREPOSITIONS]
    if core:
        tokens = core
    digits = tuple(sorted(re.findall(r"\d+", "".join(tokens))))
    words = sorted(_stem(w) for w in (re.sub(r"\d+", "", t) for t in tokens) if w)
    return digits, "".join(words), words

def match_score(c1, c2):
    """None — разные позиции; иначе число 0..1 — насколько уверенно одна и та же."""
    if c1 == c2:
        return 1.0
    d, l, w = c1
    d2, l2, w2 = c2
    if d != d2:                      # лаб 40 ≠ лаб 50
        return None
    a, b = (w, w2) if len(w) <= len(w2) else (w2, w)
    if len(a) >= 2 and set(a) <= set(b):     # «малина джин» ⊂ «малина джин лайм»
        return 0.99
    # опечатки: слов столько же, и каждое слово совпало или почти совпало
    if w and len(w) == len(w2):
        worst = 1.0
        for x, y in zip(w, w2):
            if x == y:
                continue
            if len(x) < 4 or len(y) < 4:
                return None
            ratio = difflib.SequenceMatcher(None, x, y).ratio()
            if len(x) == len(y) and sum(1 for p, q in zip(x, y) if p != q) == 1:
                ratio = max(ratio, 0.9)          # одна опечатка/соседняя клавиша, в том числе в слове из 4 букв
            worst = min(worst, ratio)
        if worst >= SIMILARITY:
            return worst
    return None

def find_existing(items, name: str):
    """Ключ уже записанной позиции, если новая запись значит то же самое."""
    c = canon(name)
    best = None
    for key, it in items.items():
        sc = match_score(c, canon(it["name"]))
        if sc is not None and (best is None or sc > best[1]):
            best = (key, sc)
    return best[0] if best else None

# ---------- словарь позиций (products.json) ----------
# { "Джин на малине": ["дм", "малина джин", "малина лайм"], ... }

PRODUCTS_FILE = "products.json"
PRODUCTS = {}
PREFIXES = {}       # {"Сок в ассортименте": ["сок", "соки"]} — запись, начинающаяся или заканчивающаяся этим словом
FACTORS = {}        # {"Сахар": {"сахарный сироп": 0.5}} — как пересчитывать объём при вводе под этим написанием
ARTICLES = {}      # {"Каноническое название": "артикул"}
_products_mtime = 0.0

def refresh_products():
    global PRODUCTS, ARTICLES, FACTORS, PREFIXES, _products_mtime
    try:
        mtime = os.path.getmtime(PRODUCTS_FILE)
    except OSError:
        PRODUCTS, ARTICLES, FACTORS, PREFIXES = {}, {}, {}, {}
        return
    if mtime == _products_mtime:
        return
    _products_mtime = mtime
    try:
        with open(PRODUCTS_FILE, encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            PRODUCTS, ARTICLES, FACTORS, PREFIXES = {}, {}, {}, {}
            for k, v in data.items():
                if isinstance(v, dict):        # новый формат: {"article": "...", "aliases": [...], "factors": {...}}
                    PRODUCTS[k] = [str(a) for a in (v.get("aliases") or [])]
                    if v.get("factors"):
                        FACTORS[k] = {str(a): float(x) for a, x in v["factors"].items()}
                    if v.get("prefixes"):
                        PREFIXES[k] = [str(a) for a in v["prefixes"]]
                    if v.get("article") not in (None, ""):
                        ARTICLES[k] = str(v["article"]).strip()
                else:                          # старый формат: просто список написаний
                    PRODUCTS[k] = [str(a) for a in (v or [])]
    except Exception as e:
        print(f"[словарь] ошибка в {PRODUCTS_FILE}: {e}")

def save_products():
    global _products_mtime
    tmp = PRODUCTS_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        def _entry(k, v):
            if k not in ARTICLES and k not in FACTORS and k not in PREFIXES:
                return v
            e = {}
            if k in ARTICLES:
                e["article"] = ARTICLES[k]
            e["aliases"] = v
            if k in FACTORS:
                e["factors"] = FACTORS[k]
            if k in PREFIXES:
                e["prefixes"] = PREFIXES[k]
            return e
        out = {k: _entry(k, v) for k, v in PRODUCTS.items()}
        json.dump(out, f, ensure_ascii=False, indent=2)
    os.replace(tmp, PRODUCTS_FILE)
    _products_mtime = os.path.getmtime(PRODUCTS_FILE)

def article_of(name: str) -> str:
    """Артикул позиции по её названию (точное совпадение, потом по каноническому виду)."""
    refresh_products()
    if name in ARTICLES:
        return ARTICLES[name]
    c = canon(name)
    return next((a for k, a in ARTICLES.items() if canon(k) == c), "")

def _plain(text: str) -> str:
    return " ".join(re.sub(r"[^0-9a-zа-я]+", " ", text.lower().replace("ё", "е")).split())

def _plain_core(text: str) -> str:
    """То же, но без слов «настойка», «водка», «ликёр»: «клюква настойка» и «клюква» для бота одно и то же."""
    toks = _plain(text).split()
    return " ".join([t for t in toks if t not in NOISE_WORDS] or toks)

def _noise_roots(text: str) -> set:
    """Какие «шумовые» слова (настойка, водка, ликёр…) написал человек: по корню слова."""
    s = re.sub(r"[^0-9a-zа-я]+", " ", text.lower().replace("ё", "е"))
    return {t[:4] for t in s.split() if t in NOISE_WORDS}

def resolve_all(name: str):
    """(оценка, [позиции словаря]) — все позиции с одинаково лучшим совпадением.
    Если человек написал «настойка…», «водка…» — сначала смотрим позиции с этим словом в названии."""
    refresh_products()
    ck_ = (name, _products_mtime)
    if ck_ in _resolve_cache:
        return _resolve_cache[ck_]
    if len(_resolve_cache) > 2000:
        _resolve_cache.clear()
    res = _resolve_all_uncached(name)
    _resolve_cache[ck_] = res
    return res

_resolve_cache = {}

@functools.lru_cache(maxsize=None)
def _ordered(name: str) -> tuple:
    """Слова в том порядке, как написаны: 'Гавана 7лет' -> ('гавана', '7', 'лет'). Нужно, чтобы понять «ключевое слово, а дальше лишнее»."""
    s = re.sub(r"[^0-9a-zа-я]+", " ", name.lower().replace("ё", "е"))
    s = re.sub(r"(?<=\d)(?=[a-zа-я])|(?<=[a-zа-я])(?=\d)", " ", s)      # 7лет -> 7 лет, лаб40 -> лаб 40
    toks = [_norm_token(t) for t in s.split()]
    core = [t for t in toks if t not in NOISE_WORDS and t not in PREPOSITIONS]
    toks = core or toks
    return tuple(t if t.isdigit() else _stem(t) for t in toks)

def _resolve_all_uncached(name: str):
    c = canon(name)
    scores = {}
    for canonical, aliases in PRODUCTS.items():
        for variant in [canonical] + aliases:
            sc = match_score(c, canon(variant))
            if sc is not None and sc > scores.get(canonical, 0):
                scores[canonical] = sc
    if not scores or max(scores.values()) < 0.99:
        # Ничего уверенного не нашли: может, в начале стоит известное написание, а дальше лишние слова?
        # «апероль бутылка», «лаб 40 стекло», «гавана 7лет 0,7л» — ключевое слово спереди, остальное не важно.
        q = _ordered(name)
        for canonical, aliases in PRODUCTS.items():
            for variant in [canonical] + aliases:
                v = _ordered(variant)
                if not v or len(q) <= len(v) or q[:len(v)] != v:
                    continue
                if len(v) == 1 and not v[0].isdigit() and len(v[0]) < 4:
                    continue                      # короткое одиночное слово («ром») слишком расплывчато
                sc = 0.90 + 0.05 * len(v) / len(q)
                if sc > scores.get(canonical, 0):
                    scores[canonical] = sc
        if len(q) > 1:
            for canonical, words in PREFIXES.items():
                keys = {t for w in words for t in _ordered(w)}
                if (q[0] in keys or q[-1] in keys) and scores.get(canonical, 0) < 0.9:
                    scores[canonical] = 0.9
    if not scores:
        return 0.0, []
    best = max(scores.values())
    tied = [k for k, v in scores.items() if v == best]
    if len(tied) > 1:
        nz = _noise_roots(name)
        if nz:
            # человек написал «настойка…»: сначала позиции, где это слово есть в названии, потом — где оно есть среди написаний
            pref = [k for k in tied if _noise_roots(k) & nz]
            if not pref:
                pref = [k for k in tied if any(_noise_roots(v) & nz for v in PRODUCTS[k])]
            if pref:
                tied = pref
    if len(tied) > 1:
        # совпало только из-за общего корня («чил» и «чили»)? Тогда берём те позиции, где написание совпадает буква в букву.
        typed_plain = _plain_core(name)
        exact = [k for k in tied if typed_plain in {_plain_core(v) for v in [k] + PRODUCTS[k]}]
        if 0 < len(exact) < len(tied):
            tied = exact
    return best, tied

def ambiguous_options(name: str) -> list:
    """Если запись подходит сразу к нескольким позициям одинаково хорошо (вишня: настойка или с/м) —
    список этих позиций, иначе []. """
    best, tied = resolve_all(name)
    return tied if len(tied) > 1 else []

def resolve(name: str):
    """Каноническое название из словаря или None. Если вариантов несколько — None (позицию надо уточнить)."""
    best, tied = resolve_all(name)
    if not tied:
        return None
    if len(tied) > 1:
        return None
    return tied[0]

def new_key(name: str) -> str:
    d, l, _ = canon(name)
    return f"{'-'.join(d)}|{l}"

def merge_session(sess) -> int:
    """Пересобирает позиции сессии по словарю и склеивает дубли. Возвращает, сколько строк склеено."""
    old = sess.get("items", {})
    merged, remap = {}, {}
    for okey, it in old.items():
        canonical = resolve(it["name"])
        if canonical:
            if canonical != it["name"]:
                it.setdefault("aliases", [])
                if it["name"] not in it["aliases"]:
                    it["aliases"].append(it["name"])
            it["name"] = canonical
        key = find_existing(merged, it["name"])
        if key is None:
            key = new_key(it["name"])
            if key in merged:
                key += "~"
            merged[key] = it
        else:
            t = merged[key]
            t["volume_l"] += it["volume_l"]
            t["entries"] = t.get("entries", 1) + it.get("entries", 1)
            t["by"] = (t.get("by", []) + it.get("by", []))[:20]
            for a in it.get("aliases", []) + ([it["name"]] if it["name"] != t["name"] else []):
                if a != t["name"] and a not in t.setdefault("aliases", []):
                    t["aliases"].append(a)
        remap[okey] = key
    for e in sess.get("log", []):
        e["key"] = remap.get(e["key"], e["key"])
    sess["items"] = merged
    return len(old) - len(merged)

def suspicious(sess):
    """Позиции с короткими названиями вне словаря - вероятно аббревиатуры."""
    out = []
    for it in sess.get("items", {}).values():
        letters = re.sub(r"[^a-zа-яё]", "", it["name"].lower())
        if len(letters) <= 3 and resolve(it["name"]) is None:
            out.append(it["name"])
    return out

# ---------- составы ----------

def _guest_names(items: list) -> list:
    """Названия для гостей: скрытые убраны, переименованные заменены."""
    return [i.get("guest") or i["name"] for i in items if not i.get("hide")]

def guest_card_text(name: str) -> str:
    c = COCKTAILS[name]
    names = _guest_names(c.get("serving", []))
    text = f"{c.get('emoji', '🍸')} {name}\n\nИнгредиенты:\n" + ("\n".join(f"• {n}" for n in names) or "—")
    if c.get("guest_method"):
        text += "\n\n" + c["guest_method"]
    return text

def guest_recipe_text(name: str, ml: float) -> str:
    c = COCKTAILS[name]
    return (f"{c.get('emoji', '🍸')} Премикс «{name}» на {ru(ml / 1000)} л\n\nСостав:\n"
            + "\n".join(f"• {n}" for n in _guest_names(c["ingredients"])) + "\n\n🔒 Количества скрыты (гостевой доступ)")

def serving_text(name: str) -> str:
    c = COCKTAILS[name]
    lines = [f"{c.get('emoji', '🍸')} {name} - на один бокал", ""]
    serving = c.get("serving")
    if not serving:
        lines.append(EMPTY_CARD)
        return "\n".join(lines)
    for i in serving:
        amount = str(i["amount"]).strip()
        unit = " мл" if re.fullmatch(r"\d+([.,]\d+)?", amount) else ""
        lines.append(f"• {i['name']}: {amount}{unit}")
    if c.get("method"):
        lines += ["", c["method"]]
    return "\n".join(lines)

def recipe_text(name: str, ml: float) -> str:
    c = COCKTAILS[name]
    lines = [f"{c.get('emoji', '🍸')} {name} — {fmt_amount(ml, 'мл')} премикса", ""]
    ingredients = c.get("ingredients") or []
    if not ingredients:
        lines.append(EMPTY_PREMIX)
        return "\n".join(lines)
    base = c.get("base_ml") or sum(i["amount"] for i in ingredients)
    k = ml / base if base else 0
    total = 0.0
    for i in ingredients:
        amt = i["amount"] * k
        total += amt
        lines.append(f"• {i['name']}: {fmt_amount(amt, i['unit'])}")
    if base and abs(total - ml) > ml * 0.005:
        lines += ["", f"⚠️ Сумма ингредиентов {fmt_amount(total, 'мл')} "
                      f"не равна объёму {fmt_amount(ml, 'мл')} - забей хуй"]
    if c.get("note"):
        lines += ["", c["note"]]
    return "\n".join(lines)

# ---------- хранилище ревизий ----------

def load_revisions():
    if not os.path.exists(REV_FILE):
        return {"active": None, "sessions": {}}
    try:
        with open(REV_FILE, encoding="utf-8") as f:
            d = json.load(f)
    except Exception as e:
        broken = REV_FILE + ".broken"
        try:
            os.replace(REV_FILE, broken)
        except OSError:
            pass
        print(f"[ревизия] {REV_FILE} повреждён ({e}), отложен в {broken}")
        return {"active": None, "sessions": {}}
    if not isinstance(d, dict):
        return {"active": None, "sessions": {}}
    d.setdefault("active", None)
    d.setdefault("sessions", {})
    return d

def save_revisions(d):
    tmp = REV_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(d, f, ensure_ascii=False, indent=2)
    os.replace(tmp, REV_FILE)
    schedule_backup()

def session_items(sess):
    # позиции, из которых всё отняли (0 л), в списках и отчётах не показываем
    return sorted((i for i in sess.get("items", {}).values() if i["volume_l"] > 1e-9), key=lambda i: i["name"].lower())

def session_total(sess):
    return sum(i["volume_l"] for i in sess.get("items", {}).values())

def session_text(sess, title: str) -> str:
    items = session_items(sess)
    lines = [f"📋 {title}", f"Начата: {sess.get('started_at', '—')} · {sess.get('started_by', '—')}"]
    if not items:
        lines += ["", "Пока нет ни одной позиции."]
        return "\n".join(lines)
    lines.append("")
    for i in items:
        mark = f" ({i['entries']}×)" if i.get("entries", 1) > 1 else ""
        lines.append(f"• {i['name']}: {ru(i['volume_l'])} л{mark}")
    lines += ["", f"Всего: {ru(session_total(sess))} л · позиций: {len(items)}"]
    return "\n".join(lines)

def _csv_file(rows, name):
    buf = io.StringIO()
    csv.writer(buf, delimiter=";").writerows(rows)
    bio = io.BytesIO(buf.getvalue().encode("utf-8-sig"))   # BOM — чтобы Excel понял кириллицу
    bio.name = name
    return bio

def _xlsx_file(sess, sid: str, items, name: str):
    """Отчёт по ревизии одним Excel-файлом: «Ревизия», «Журнал вводов», «Инфо». None, если нет openpyxl."""
    try:
        from openpyxl import Workbook
        from openpyxl.styles import Alignment, Font, PatternFill
        from openpyxl.utils import get_column_letter
    except ImportError:
        return None
    wb = Workbook()
    head_font, head_fill = Font(bold=True, color="FFFFFF"), PatternFill("solid", fgColor="305496")

    def fill_sheet(ws, header, rows, widths, num_cols=(), text_cols=()):
        ws.append(header)
        for c in ws[1]:
            c.font, c.fill = head_font, head_fill
            c.alignment = Alignment(vertical="center", wrap_text=True)
        for r in rows:
            ws.append(r)
        for idx, w in enumerate(widths, 1):
            ws.column_dimensions[get_column_letter(idx)].width = w
        for row in ws.iter_rows(min_row=2):
            for c in row:
                if c.column in num_cols:
                    c.number_format = "0.000"
                if c.column in text_cols:
                    c.number_format = "@"
                c.alignment = Alignment(vertical="top", wrap_text=(c.column in text_cols or c.column >= 5))
        ws.freeze_panes = "A2"
        ws.auto_filter.ref = ws.dimensions

    ws = wb.active
    ws.title = "Ревизия"
    rows = [[i["name"], article_of(i["name"]), round(i["volume_l"], 3), i.get("entries", 1),
             ", ".join(dict.fromkeys(i.get("by", []))), ", ".join(i.get("aliases", []))] for i in items]
    fill_sheet(ws, ["Позиция", "Артикул", "Литры", "Вводов", "Кто вводил", "Варианты написания"], rows,
               [52, 11, 10, 9, 24, 50], num_cols=(3,), text_cols=(1, 2))
    last = len(rows) + 1
    ws.auto_filter.ref = f"A1:F{last}"
    total_row = last + 1
    ws.cell(total_row, 1, "ИТОГО")
    ws.cell(total_row, 3, f"=SUM(C2:C{last})" if rows else 0)
    for c in (ws.cell(total_row, 1), ws.cell(total_row, 3)):
        c.font = Font(bold=True)
    ws.cell(total_row, 3).number_format = "0.000"

    wl = wb.create_sheet("Журнал вводов")
    log = [[e["t"], e["who"], e["raw"], round(e["vol"], 4)] for e in sess.get("log", [])]
    fill_sheet(wl, ["Время", "Кто", "Как ввёл", "Литры"], log, [20, 22, 60, 10], num_cols=(4,))
    for row in wl.iter_rows(min_row=2):
        row[2].alignment = Alignment(vertical="top", wrap_text=True)

    wi = wb.create_sheet("Инфо")
    for r in [["Ревизия", sid], ["Начата", sess.get("started_at", "—")], ["Начал", sess.get("started_by", "—")],
              ["Закрыта", sess.get("closed_at", "—")], ["Закрыл", sess.get("closed_by", "—")],
              ["Позиций", len(items)], ["Всего, л", round(session_total(sess), 3)]]:
        wi.append(r)
    wi.column_dimensions["A"].width, wi.column_dimensions["B"].width = 14, 30
    for row in wi.iter_rows():
        row[0].font = Font(bold=True)
        row[1].alignment = Alignment(horizontal="left")
    bio = io.BytesIO()
    wb.save(bio)
    bio.seek(0)
    bio.name = name
    return bio

async def send_report(ctx, sess, sid: str):
    """После закрытия ревизии шлёт админам сводку и CSV."""
    if not ADMIN_IDS:
        return
    items = session_items(sess)
    summary = [["Позиция", "Артикул", "Литры", "Вводов", "Кто вводил", "Варианты написания"]]
    for i in items:
        summary.append([i["name"], article_of(i["name"]), ru(i["volume_l"]), i.get("entries", 1),
                        ", ".join(dict.fromkeys(i.get("by", []))),
                        ", ".join(i.get("aliases", []))])
    summary.append(["ИТОГО", "", ru(session_total(sess)), "", "", ""])
    raw = [["Время", "Кто", "Как ввёл", "Литры"]]
    raw += [[e["t"], e["who"], e["raw"], ru(e["vol"])] for e in sess.get("log", [])]

    text = session_text(sess, "Ревизия завершена")
    sus = suspicious(sess)
    if sus:
        text += ("\n\n❓ Похоже на аббревиатуры, их нет в словаре: " + ", ".join(sus) +
                 "\nЧтобы совместить позиции: /alias ДМ = Джин на малине")
    text += f"\nЗакрыта: {sess.get('closed_at', '—')} · {sess.get('closed_by', '—')}"
    if len(text) > 3800:
        text = text[:3800] + "\n…(полный список в файле)"
    for admin in ADMIN_IDS:
        try:
            await ctx.bot.send_message(admin, text)
            xlsx = _xlsx_file(sess, sid, items, f"revision_{sid}.xlsx")
            if xlsx is not None:                       # основной вариант: один Excel-файл (сводка + журнал + инфо)
                await ctx.bot.send_document(admin, xlsx, caption="📊 Отчёт по ревизии (Excel)")
            else:                                      # запасной: если на хостинге не поставился openpyxl
                await ctx.bot.send_document(admin, _csv_file(summary, f"revision_{sid}.csv"))
                if len(raw) > 1:
                    await ctx.bot.send_document(admin, _csv_file(raw, f"revision_{sid}_log.csv"),
                                                caption="Сырые вводы: кто и что написал")
        except Exception as e:
            print(f"[ревизия] не удалось отправить отчёт админу {admin}: {e}")

# ---------- клавиатуры ----------

BTN_COCKTAILS = "🍹 Коктейли"
BTN_CALC = "🧮 Премиксы"
BTN_REV = "💀 Ревизия"
BTN_HOURS = "⏱ Учёт часов"
BTN_PREPS = "🥫 Заготовки"
BTN_ALC = "🍷 Алкоголь"
BTN_ORD = "🛒 Нужно заказать"
BTN_INFLIST = "🧪 Настойки"
BTN_BAR = "🍸 Барная карта"
BTN_MORE = "⋯ Ещё"
BTN_MAIN = "← Главное меню"
BTN_FORMS = "📝 Бланки заявок"
BTN_WO = "🗑 Списания"
BTN_ADM_INF = "🧪 Настойки · рецепты"
BTN_ADM_CALC = "🧾 Калькулятор заказов"
BTN_ADM_IO = "📋 Заявки настойки"
BTN_PROD = "🧪 Производство"
BTN_CONTACT = "📨 Связь с администратором"
DENY_TEXT = "Недостаточно доступа, обратитесь к администратору."
BTN_NASTOYKI = "⚙️ Системное"

MINIAPP_URL = os.environ.get("MINIAPP_URL", "")      # адрес мини-приложения (GitHub Pages)


MENU_FILE = _data("menu_prefs.json")     # {uid: {кнопка: "top" | "hide"}} — настройка из «Системного»
KB_FILE = _data("kb_state.json")          # какое меню уже показано каждому, чтобы обновлять без /start

def menu_prefs(uid: int) -> dict:
    return _load_dict(MENU_FILE).get(str(uid), {}) if uid in ADMIN_IDS else {}

def _load_dict(path: str) -> dict:
    try:
        with open(path, encoding="utf-8") as f:
            d = json.load(f)
        return d if isinstance(d, dict) else {}
    except Exception:
        return {}

def _save_dict(path: str, d: dict):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(d, f, ensure_ascii=False)
    os.replace(tmp, path)

def base_rows(uid: int) -> list:
    if is_guest(uid):
        return [[BTN_BAR], [BTN_HOURS], [BTN_FORMS, BTN_WO], [BTN_REV], [BTN_CONTACT]]
    rows = [[BTN_COCKTAILS, BTN_INFLIST], [BTN_CALC, BTN_ALC], [BTN_PREPS, BTN_ORD], [BTN_HOURS], [BTN_FORMS, BTN_WO]]
    if uid in ADMIN_IDS:
        rows.append([BTN_PROD])
    rows.append([BTN_REV] + ([BTN_NASTOYKI] if uid in ADMIN_IDS else []))
    return rows + [[BTN_CONTACT]]

def menu_items(uid: int) -> list:
    """Кнопки, которые можно поднять наверх или спрятать («Системное» — всегда на месте)."""
    return [b for row in base_rows(uid) for b in row if b != BTN_NASTOYKI]

def menu_rows(uid: int) -> list:
    prefs = menu_prefs(uid)
    if not prefs:
        return base_rows(uid)
    items = menu_items(uid)
    pairs = lambda x: [x[i:i + 2] for i in range(0, len(x), 2)]
    top = [b for b in items if prefs.get(b) == "top"]
    normal = [b for b in items if b not in prefs]
    hidden = any(prefs.get(b) == "hide" for b in items)
    return pairs(top) + pairs(normal) + [([BTN_MORE] if hidden else []) + [BTN_NASTOYKI]]

def main_reply_kb():
    uid = _cur_uid.get()
    rows = [[KeyboardButton(b) for b in row] for row in menu_rows(uid)]
    if MINIAPP_URL and not is_guest(uid):
        rows.append([KeyboardButton("📱 Приложение", web_app=WebAppInfo(MINIAPP_URL))])
    return ReplyKeyboardMarkup(rows, resize_keyboard=True, is_persistent=False)

def menu_for(uid: int):
    """Клавиатура конкретного пользователя (когда пишем не тому, кто сейчас нажал)."""
    token = _cur_uid.set(uid)
    try:
        return main_reply_kb()
    finally:
        _cur_uid.reset(token)

def menu_sig(uid: int) -> str:
    return json.dumps(menu_rows(uid), ensure_ascii=False) + ("+app" if MINIAPP_URL and not is_guest(uid) else "")

def mark_menu(uid: int):
    d = _load_dict(KB_FILE)
    d[str(uid)] = menu_sig(uid)
    _save_dict(KB_FILE, d)

async def sync_menu(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """После любого действия: если меню этого человека изменилось, тихо присылаем новое — /start не нужен."""
    user, chat, q = update.effective_user, update.effective_chat, update.callback_query
    if not user or not chat or chat.type != "private":
        return
    if q and (q.data or "").startswith(("mset|t", "mset|r")):      # пока настраивают — не мешаем
        return
    _cur_uid.set(user.id)
    if _load_dict(KB_FILE).get(str(user.id)) == menu_sig(user.id):
        return
    try:
        await ctx.bot.send_message(chat.id, "⌨️ Меню обновлено", reply_markup=main_reply_kb(), disable_notification=True)
        mark_menu(user.id)
    except Exception as e:
        print(f"[меню] не обновил у {user.id}: {e}")

def list_kb(mode: str):
    prefix = "card" if mode == "card" else "calc"
    rows, row = [], []
    for name, c in COCKTAILS.items():
        label = f"{c.get('emoji', '🍸')} {name}"
        btn = InlineKeyboardButton(label, callback_data=f"{prefix}|{name}")
        if len(label) > 14:                  # длинное название — на всю ширину, чтобы не обрезалось
            if row:
                rows.append(row)
                row = []
            rows.append([btn])
            continue
        row.append(btn)
        if len(row) == 2:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    if not rows:
        rows = [[InlineKeyboardButton("Список пуст", callback_data="noop")]]
    if mode == "card" and is_guest(_cur_uid.get()):
        rows.append([InlineKeyboardButton("← Барная карта", callback_data="bar|home")])
    return InlineKeyboardMarkup(rows)

def back_kb(mode: str):
    return InlineKeyboardMarkup(
        [[InlineKeyboardButton("← К списку", callback_data=f"list|{mode}")]])

def rev_menu_kb():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("▶️ Начать ревизию", callback_data="rev|start")],
        [InlineKeyboardButton("📚 Список ревизий", callback_data="rev|list")],
    ])

def rev_work_kb():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("📊 Итоги", callback_data="rev|show"),
         InlineKeyboardButton("↩️ Отменить последнюю позицию", callback_data="rev|undo")],
        [InlineKeyboardButton("🏁 Завершить ревизию", callback_data="rev|done")],
    ])

def rev_list_kb(data, is_admin=False, delete_mode=False):
    sessions = data.get("sessions", {})
    rows = []
    for sid in reversed(list(sessions.keys())):
        s = sessions[sid]
        n = len(s.get("items", {}))
        mark = "🟢 " if sid == data.get("active") else ""
        label = f"{mark}{s.get('started_at', sid)} · {n} поз. · {ru(session_total(s))} л"
        if delete_mode:
            rows.append([InlineKeyboardButton(("🗑 " + label)[:60], callback_data=f"rev|delask|{sid}")])
        else:
            rows.append([InlineKeyboardButton(label[:60], callback_data=f"rev|view|{sid}")])
    if is_admin and sessions and not delete_mode:
        rows.append([InlineKeyboardButton("🗑 Удалить ревизию", callback_data="rev|delmenu")])
    rows.append([InlineKeyboardButton("← Назад", callback_data="rev|list" if delete_mode else "rev|menu")])
    return InlineKeyboardMarkup(rows)

# ---------- обработчики ----------

RU_WD = ["понедельник", "вторник", "среда", "четверг", "пятница", "суббота", "воскресенье"]
RU_MG = ["января", "февраля", "марта", "апреля", "мая", "июня", "июля", "августа", "сентября", "октября", "ноября", "декабря"]

def start_dashboard(user) -> str:
    """Короткая сводка вместо списка коктейлей: дата, напоминание на сегодня, что ждёт заказа."""
    now = now_local()
    if is_guest(user.id):
        return (f"👋 Привет, {user.first_name or 'друг'}!\n┈┈┈┈┈┈┈┈┈┈┈┈\n👤 Гостевой доступ: цифры и часть разделов закрыты.\n"
                "Нужно больше? Нажми «📨 Связь с администратором».\n\nВыбери раздел внизу 👇")
    hello = "Доброе утро" if 5 <= now.hour < 12 else "Добрый день" if now.hour < 17 else "Добрый вечер" if now.hour < 23 else "Доброй ночи"
    lines = [f"👋 {hello}, {user.first_name or 'друг'}!",
             f"🗓 {RU_WD[now.weekday()].capitalize()}, {now.day} {RU_MG[now.month - 1]} · {now:%H:%M}",
             "┈┈┈┈┈┈┈┈┈┈┈┈"]
    if now.weekday() in REMINDERS:
        lines.append("⏰ " + REMINDERS[now.weekday()][0].split("\n")[0])
    need = [x for x in ord_items() if not x["done"]]
    if need:
        lines.append(f"🛒 Ждут заказа: {len(need)}")
    k = maker_key(user.id)
    if k:
        ym = now.strftime("%Y-%m")
        liters = sum(e["liters"] for e in prep_entries() if e["who"] == k and e["ts"][6:10] + "-" + e["ts"][3:5] == ym)
        lines.append(f"🥫 Моя выработка за месяц: {ru(round(liters, 2))} л")
    return "\n".join(lines + ["", "Выбери раздел внизу 👇"])

GUEST_CLOSED = {BTN_CALC, BTN_WO, BTN_FORMS, BTN_REV, BTN_PREPS, BTN_ORD, BTN_NASTOYKI, "📱 Приложение"}      # закрытые для гостей разделы
GUEST_OK_CB = ("bar|", "card|", "list|card", "alc|", "noop", "wh|", "msg|")
WRITE_ADMIN_KB = InlineKeyboardMarkup([[InlineKeyboardButton("✉️ Написать админу", callback_data="msg|admin")]])

def inf_list_text() -> str:
    refresh_infusions()
    shown = sorted(((n, c) for n, c in INFUSIONS.items() if c.get("list") is not False), key=lambda x: x[0].casefold())
    return "\n".join([f"🧪 Настойки · {len(shown)}", ""] + [f"{c.get('emoji', '🧪')} {n}" for n, c in shown])

async def open_inf_list(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data.pop("mode", None)
    await update.message.reply_text(inf_list_text())

def bar_kb():
    refresh_alc()
    rows = [[InlineKeyboardButton("🧪 Настойки", callback_data="bar|inf")]]
    for i, (n, node) in enumerate(ALC.items()):
        rows.append([InlineKeyboardButton(f"{node.get('emoji', '🍷')} {n}", callback_data=f"alc|o|{i}")])
    rows.append([InlineKeyboardButton("🍹 Коктейли", callback_data="list|card")])
    return InlineKeyboardMarkup(rows)

async def on_bar_button(q, ctx, d: str):
    ctx.user_data.pop("mode", None)
    if d == "bar|inf":
        return await q.edit_message_text(inf_list_text(), reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("← Барная карта", callback_data="bar|home")]]))
    await q.edit_message_text("🍸 Барная карта", reply_markup=bar_kb())

async def start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data.clear()
    err = refresh_cocktails()
    if err:
        await update.message.reply_text(
            f"Ошибка в cocktails.json:\n{err}\n\nИспользую прошлую версию рецептов.")
    try:
        text = start_dashboard(update.effective_user)
    except Exception as e:
        print(f"[start] панель не собралась: {e}")
        text = "Выбери раздел внизу 👇"
    await update.message.reply_text(text, reply_markup=main_reply_kb())
    mark_menu(update.effective_user.id)
    if is_guest(update.effective_user.id):
        await update.message.reply_text("Нужен полный доступ?", reply_markup=WRITE_ADMIN_KB)

async def menu(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    refresh_cocktails()
    ctx.user_data.clear()
    await update.message.reply_text("Коктейли:", reply_markup=list_kb("card"))

async def rev_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if is_guest(update.effective_user.id):
        return await update.message.reply_text("🔒 " + DENY_TEXT)
    ctx.user_data.pop("mode", None)
    await update.message.reply_text("Ревизия бара. Выбери действие:",
                                    reply_markup=rev_menu_kb())

async def on_button(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    refresh_cocktails()
    q = update.callback_query
    d = q.data
    if ctx.user_data.get("mode") == "msg_admin" and not d.startswith("msg|"):
        ctx.user_data.pop("mode", None)
    if is_guest(q.from_user.id) and not d.startswith(GUEST_OK_CB):
        return await q.answer("🔒 " + DENY_TEXT, show_alert=True)
    if (d.startswith("inf|") or d.startswith("oq|")) and not section_open(q.from_user.id):
        return await q.answer("🔒 Нет доступа", show_alert=True)
    await q.answer()

    if d == "noop":
        return

    if d.startswith("rem|"):
        return await on_rem_button(q, ctx, d)

    if d.startswith("ord|"):
        return await on_ord_button(q, ctx, d)

    if d.startswith("bar|"):
        return await on_bar_button(q, ctx, d)

    if d.startswith("remto|"):
        return await on_remto_button(q, ctx, d)

    if d.startswith("mset|"):
        return await on_mset_button(q, ctx, d)

    if d.startswith("alc|"):
        return await on_alc_button(q, ctx, d)

    if d.startswith("oq|"):
        return await on_oq_button(q, ctx, d)

    if d.startswith("frm|"):
        return await on_form_button(q, ctx, d)

    if d.startswith("wo|"):
        return await on_wo_button(q, ctx, d)

    if d.startswith("prod|"):
        return await on_prod_button(q, ctx, d)

    if d.startswith("usr|"):
        return await on_usr_button(q, ctx, d)

    if d.startswith("io|"):
        return await on_io_button(q, ctx, d)

    if d.startswith("ed|"):
        return await on_edit_button(q, ctx, d)

    if d.startswith("prep|"):
        return await on_prep_button(q, ctx, d)

    if d.startswith("inf|"):
        return await on_infusion_button(q, ctx, d)

    if d.startswith("wh|"):
        return await on_hours_button(q, ctx, d)

    if d.startswith("amb|"):
        return await on_amb_button(q, ctx, d)

    if d.startswith("list|"):
        mode = d.split("|", 1)[1]
        ctx.user_data.pop("mode", None)
        title = "Коктейли:" if mode == "card" else "Выбери коктейль для расчёта:"
        await q.edit_message_text(title, reply_markup=list_kb(mode))

    elif d.startswith("card|"):
        name = d.split("|", 1)[1]
        ctx.user_data.pop("mode", None)
        if name not in COCKTAILS:
            await q.edit_message_text("Этого коктейля больше нет в списке.",
                                      reply_markup=back_kb("card"))
            return
        if COCKTAILS[name].get("photo"):
            try:
                await q.message.reply_photo(COCKTAILS[name]["photo"])
                await q.message.reply_text((guest_card_text(name) if is_guest(q.from_user.id) else serving_text(name)), reply_markup=back_kb("card"))
                try:
                    await q.message.delete()
                except Exception:
                    pass
                return
            except Exception as e:
                print(f"[фото] не отправилось у «{name}»: {e}")
        await q.edit_message_text((guest_card_text(name) if is_guest(q.from_user.id) else serving_text(name)), reply_markup=back_kb("card"))

    elif d.startswith("calc|"):
        name = d.split("|", 1)[1]
        if name not in COCKTAILS:
            await q.edit_message_text("Этого коктейля больше нет в списке.",
                                      reply_markup=back_kb("calc"))
            return
        ctx.user_data["mode"] = "calc"
        ctx.user_data["pending"] = name
        await q.edit_message_text(
            f"Введи нужный объём премикса для «{name}».\nНапример: 0.5 или 500",
            reply_markup=back_kb("calc"))

    # ---------- ревизия ----------

    elif d == "rev|menu":
        ctx.user_data.pop("mode", None)
        await q.edit_message_text("Ревизия бара. Выбери действие:",
                                  reply_markup=rev_menu_kb())

    elif d == "rev|start":
        data = load_revisions()
        sid = data.get("active")
        if sid and sid in data["sessions"]:
            sess = data["sessions"][sid]
            ctx.user_data["mode"] = "rev"
            await show_long(q, session_text(sess, "Ревизия уже идёт — продолжаем её"), rev_work_kb())
            await q.message.reply_text("Начинай вводить позиции.\nНапример: лаб 50 11,3")
            return
        sid = datetime.now().strftime("%Y%m%d-%H%M%S")
        data["sessions"][sid] = {
            "started_at": datetime.now().strftime("%d.%m.%Y %H:%M"),
            "started_by": q.from_user.first_name or "—",
            "status": "open",
            "items": {},
        }
        data["active"] = sid
        save_revisions(data)
        ctx.user_data["mode"] = "rev"
        await q.edit_message_text(
            f"🟢 Ревизия начата: {data['sessions'][sid]['started_at']}",
            reply_markup=rev_work_kb())
        await q.message.reply_text(
            "Начинай вводить позиции.\n\n"
            "Формат: название и объём в литрах через пробел.\n"
            "Например: лаб 50 11,3\n\n"
            "Последнее число — всегда литры, всё перед ним — название позиции. "
            "Можно писать «мл»: вермут 500 мл.\n"
            "Повторный одной и  той же позиции суммируется.\n\n"
            "Можно вводить сразу списком - каждая позиция с новой строки:\n"
            "лаб40 14,88\nджин малина 2,28")

    elif d == "rev|list":
        data = load_revisions()
        if not data["sessions"]:
            await q.edit_message_text(
                "Сохранённых ревизий пока нет.",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("← Назад", callback_data="rev|menu")]]))
            return
        await q.edit_message_text("Выбери ревизию:",
                                  reply_markup=rev_list_kb(data, q.from_user.id in ADMIN_IDS))

    elif d.startswith("rev|view|"):
        sid = d.split("|", 2)[2]
        data = load_revisions()
        sess = data["sessions"].get(sid)
        if not sess:
            await q.edit_message_text("Ревизия не найдена.",
                                      reply_markup=rev_menu_kb())
            return

        active = data.get("active")
        if active and active != sid and active in data["sessions"]:
            # уже идёт другая ревизия — не даём открыть вторую параллельно
            other = data["sessions"][active]
            await q.edit_message_text(
                f"Сейчас идёт ревизия от {other.get('started_at', '—')}.\n"
                "Сначала заверши её, потом открой эту.",
                reply_markup=rev_work_kb())
            return

        # открываем на дописывание: делаем активной и переключаем в режим ввода
        if sess.get("status") != "open" or active != sid:
            sess["status"] = "open"
            sess.pop("closed_at", None)
            sess.pop("closed_by", None)
            data["active"] = sid
            save_revisions(data)

        ctx.user_data["mode"] = "rev"
        await show_long(q, session_text(sess, "Ревизия открыта для дописывания"), rev_work_kb())
        await q.message.reply_text(
            "Можно дописывать позиции.\nНапример: лаб 50 11,3")

    elif d == "rev|show":
        data = load_revisions()
        sid = data.get("active")
        if not sid or sid not in data["sessions"]:
            await q.edit_message_text("Активной ревизии нет.",
                                      reply_markup=rev_menu_kb())
            return
        await show_long(q, session_text(data["sessions"][sid], "Текущая ревизия"), rev_work_kb(), edit=False)

    elif d == "rev|undo":
        data = load_revisions()
        sid = data.get("active")
        sess = data["sessions"].get(sid) if sid else None
        if not sess:
            return await q.message.reply_text("Активной ревизии нет.")
        log = sess.get("log", [])
        idx = next((i for i in range(len(log) - 1, -1, -1)
                    if log[i].get("uid") == q.from_user.id), None)
        if idx is None:
            return await q.message.reply_text("У тебя нет записей для отмены.")
        e = log.pop(idx)
        _revert_entry(sess, e)
        save_revisions(data)
        await q.message.reply_text(f"↩️ Отменено: «{e['raw']}»", reply_markup=rev_work_kb())

    elif d.startswith("rev|undob|"):
        batch = d.split("|", 2)[2]
        data = load_revisions()
        sid = data.get("active")
        sess = data["sessions"].get(sid) if sid else None
        if not sess:
            return await q.message.reply_text("Активной ревизии нет.")
        log = sess.get("log", [])
        mine = [e for e in log if e.get("batch") == batch and e.get("uid") == q.from_user.id]
        if not mine:
            return await q.message.reply_text("Эта пачка уже отменена (или она не твоя).")
        for e in reversed(mine):
            _revert_entry(sess, e)
        sess["log"] = [e for e in log if not any(e is m for m in mine)]
        save_revisions(data)
        await q.message.reply_text(f"↩️ Пачка отменена: {len(mine)} строк.",
                                   reply_markup=rev_work_kb())

    elif d.startswith("rev|del"):
        if q.from_user.id not in ADMIN_IDS:
            return await q.message.reply_text("Удалять ревизии может только админ.")
        data = load_revisions()
        parts = d.split("|")
        action, sid = parts[1], (parts[2] if len(parts) > 2 else "")
        if action == "delmenu":
            return await q.edit_message_text("🗑 Какую ревизию удалить? (потом попрошу подтвердить)",
                                             reply_markup=rev_list_kb(data, True, True))
        sess = data["sessions"].get(sid)
        if not sess:
            return await q.edit_message_text("Такой ревизии уже нет.", reply_markup=rev_list_kb(data, True))
        if action == "delask":
            return await q.edit_message_text(
                f"🗑 Удалить ревизию от {sess.get('started_at', '—')}?\n"
                f"Позиций: {len(session_items(sess))} · всего {ru(session_total(sess))} л" +
                ("\n\n⚠️ Это текущая открытая ревизия." if sid == data.get("active") else ""),
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("✅ Да, удалить", callback_data=f"rev|delyes|{sid}")],
                    [InlineKeyboardButton("← Не удалять", callback_data="rev|delmenu")]]))
        if action == "delyes":
            trash_path = _data("revisions_deleted.json")          # удалённое не пропадает насовсем
            try:
                with open(trash_path, encoding="utf-8") as f:
                    trash = json.load(f)
            except Exception:
                trash = {}
            sess["deleted_at"] = datetime.now().strftime("%d.%m.%Y %H:%M")
            sess["deleted_by"] = q.from_user.first_name or "—"
            trash[sid] = sess
            with open(trash_path, "w", encoding="utf-8") as f:
                json.dump(trash, f, ensure_ascii=False, indent=1)
            del data["sessions"][sid]
            if data.get("active") == sid:
                data["active"] = None
                ctx.user_data.pop("mode", None)
            save_revisions(data)
            return await q.edit_message_text(
                "🗑 Ревизия удалена. Копия сохранена в revisions_deleted.json.",
                reply_markup=rev_list_kb(data, True) if data["sessions"] else rev_menu_kb())

    elif d == "rev|done":
        data = load_revisions()
        sid = data.get("active")
        if not sid or sid not in data["sessions"]:
            await q.edit_message_text("Активной ревизии нет.",
                                      reply_markup=rev_menu_kb())
            return
        sess = data["sessions"][sid]
        sess["status"] = "closed"
        sess["closed_at"] = datetime.now().strftime("%d.%m.%Y %H:%M")
        sess["closed_by"] = q.from_user.first_name or "—"
        data["active"] = None
        save_revisions(data)
        ctx.user_data.pop("mode", None)
        await show_long(q, session_text(sess, "Ревизия завершена"), None)
        await send_report(ctx, sess, sid)

# ---------- уточнение похожих позиций («вишня» — настойка или с/м?) ----------

async def ask_ambiguous(message, ctx, line: str, r: dict, batch=None):
    qid = uuid.uuid4().hex[:6]
    store = ctx.user_data.setdefault("amb", {})
    if len(store) > 50:                         # не копим бесконечно
        store.pop(next(iter(store)))
    store[qid] = {"line": line, "options": r["options"], "batch": batch}
    opts = r["options"]
    if len(opts) == 2:
        text = f"❓ Уточни, «{r['name']}» ({'−' if r['vol'] < 0 else ''}{ru(abs(r['vol']))} л) — это «{opts[0]}» или «{opts[1]}»?"
    else:
        text = f"❓ Уточни, что за «{r['name']}» ({'−' if r['vol'] < 0 else ''}{ru(abs(r['vol']))} л):"
    rows = [[InlineKeyboardButton(o[:60], callback_data=f"amb|{i}|{qid}")] for i, o in enumerate(opts)]
    rows.append([InlineKeyboardButton("⏭ Пропустить", callback_data=f"amb|skip|{qid}")])
    await message.reply_text(text, reply_markup=InlineKeyboardMarkup(rows))

async def on_amb_button(q, ctx, d: str):
    parts = d.split("|")
    qid = parts[2] if len(parts) > 2 else ""
    cur = ctx.user_data.get("amb", {}).pop(qid, None)
    if not cur:
        return await q.edit_message_text("Этот вопрос уже неактуален. Введи позицию заново.")
    if parts[1] == "skip":
        return await q.edit_message_text(f"⏭ Пропущено: {cur['line']}")
    try:
        chosen = cur["options"][int(parts[1])]
    except (ValueError, IndexError):
        return await q.edit_message_text("Не понял выбор. Введи позицию заново.")
    data = load_revisions()
    sid = data.get("active")
    sess = data["sessions"].get(sid) if sid else None
    if not sess:
        return await q.edit_message_text("Ревизия не активна. Нажми «📋 Ревизия» → «Начать ревизию».")
    r = apply_item(sess, cur["line"], q.from_user.id, q.from_user.first_name or "—", cur.get("batch"), force=chosen)
    if not r["ok"]:
        return await q.edit_message_text(r["msg"])
    save_revisions(data)
    it = r["it"]
    tail = f"Итого по позиции: {ru(it['volume_l'])} л"
    if it.get("entries", 1) > 1:
        tail += f" ({it['entries']} ввода)"
    await q.edit_message_text(f"{r['msg']}\n{tail}", reply_markup=rev_work_kb())

# ---------- запись позиций ревизии (одиночная и пачкой) ----------

LIST_MARK_RE = re.compile(r"^\s*(?:(?:[-•*–—▪●]+|\d{1,2}[.)])\s+)+")   # «- », «• », «1. », «2) »

def volume_factor(canonical: str, typed: str) -> float:
    """«Сахарный сироп 4» → Сахар 2: если написание помечено коэффициентом в products.json.
    Побеждает то написание, которое ближе к введённому; при равенстве — обычное (коэффициент не применяется)."""
    fs = FACTORS.get(canonical)
    if not fs:
        return 1.0
    c = canon(typed)
    best_f, factor = 0.0, 1.0
    for key, f in fs.items():
        sc = match_score(c, canon(key)) or 0.0
        if sc > best_f:
            best_f, factor = sc, f
    best_o = max((match_score(c, canon(v)) or 0.0 for v in [canonical] + PRODUCTS.get(canonical, []) if v not in fs), default=0.0)
    return factor if best_f > best_o else 1.0

def match_cocktail(name: str):
    """Название коктейля из cocktails.json, если введённое слово — это он («Ямал», «р. Лена», «ямал премикс»).
    Если то же слово точнее подходит к продукту — продукт важнее."""
    refresh_cocktails()
    if not COCKTAILS:
        return None
    cleaned = re.sub(r"(?<![а-яё])(премикс[а-яё]*|коктейл[а-яё]*)(?![а-яё])", " ", name.lower())
    if not cleaned.strip():
        return None
    q, qo = canon(cleaned), _ordered(cleaned)
    best_sc, best = 0.0, None
    for cname, c in COCKTAILS.items():
        stripped = re.sub(r"^р\.?\s*", "", cname.lower())
        variants = {cname, stripped, "река " + stripped, *(c.get("aliases") or [])}
        for v in variants:
            sc = match_score(q, canon(v)) or 0.0
            if sc < 0.9:                                      # ключевое слово спереди, дальше лишнее
                vo = _ordered(v)
                if vo and len(qo) > len(vo) and qo[:len(vo)] == vo:
                    sc = 0.9
            if sc > best_sc:
                best_sc, best = sc, cname
    if best_sc < 0.9:
        return None
    return best if best_sc >= resolve_all(name)[0] else None

def apply_premix(sess, cname: str, vol_l: float, uid: int, who: str, batch, raw: str, assumed_ml: bool) -> dict:
    """«Ямал 0,8» → каждый ингредиент премикса записывается в ревизию отдельным продуктом."""
    c = COCKTAILS[cname]
    ings = c.get("ingredients") or []
    if not ings:
        return {"ok": False, "err": "empty", "msg": f"❌ {raw} — у «{cname}» в cocktails.json нет состава премикса"}
    base = c.get("base_ml") or sum(i["amount"] for i in ings if (i.get("unit") or "мл") == "мл")
    sign = -1 if vol_l < 0 else 1
    k = (abs(vol_l) * 1000) / base if base else 0
    batch = batch or uuid.uuid4().hex[:8]
    via = f"{cname} {'−' if sign < 0 else ''}{ru(abs(vol_l))} л"
    import copy
    backup = (copy.deepcopy(sess.get("items", {})), copy.deepcopy(sess.get("log", []))) if sign < 0 else None
    failed = []
    lines, total = [f"{c.get('emoji', '🍹')} {cname} — "
                    + (f"отнято {ru(abs(vol_l))} л премикса, снято по ингредиентам:" if sign < 0
                       else f"{ru(vol_l)} л премикса, записано по ингредиентам:")], 0.0
    for i in ings:
        unit = (i.get("unit") or "мл").lower()
        amt = i["amount"] * k
        if unit == "мл":
            liters = amt / 1000
        elif unit == "л":
            liters = amt
        else:
            lines.append(f"⚠️ {i['name']}: {fmt_amount(amt, unit)} — единица «{unit}», в ревизию не записано")
            continue
        if liters < 0.00005:
            continue
        line = f"{i['name']} {'-' if sign < 0 else ''}{liters:.4f} л"
        # к продукту привязываем только при точном совпадении названия: «Кордиал Манго-Дыня» не должен
        # превращаться в «Кордиал ежевика-манго»
        best, tied = resolve_all(i["name"])
        if best >= 1.0 and len(tied) == 1:
            force, note = tied[0], ""
        elif best >= 1.0 and len(tied) > 1:
            force, note = i["name"], " ⚠️ подходит к нескольким позициям, записал как есть"
        else:
            force, note = i["name"], " ⚠️ нет в словаре продуктов"
        r = apply_item(sess, line, uid, who, batch, force=force, via=via, nested=True)
        if r["ok"]:
            total += r["vol"]
            lines.append("• " + r["msg"].split(" ", 1)[1] + note)
        else:
            lines.append("• " + r["msg"])
            failed.append(r["msg"])
    if failed and backup is not None:               # вычитание — «всё или ничего», чтобы не снять половину состава
        sess["items"], sess["log"] = backup
        return {"ok": False, "err": "toomuch",
                "msg": f"❌ {cname}: не отнял ничего — для некоторых ингредиентов не хватает записанного:\n"
                       + "\n".join(failed)}
    return {"ok": True, "msg": "\n".join(lines), "vol": total, "it": None, "assumed_ml": assumed_ml,
            "premix": True, "batch": batch}

def apply_item(sess, line: str, uid: int, who: str, batch=None, force=None, via=None, nested=False) -> dict:
    """Записывает одну строку в ревизию (в памяти, без сохранения на диск)."""
    raw = line
    clean = LIST_MARK_RE.sub("", line).strip()
    parsed = parse_item(clean)
    if not parsed:
        return {"ok": False, "err": "parse", "msg": f"❌ {raw} — не понял (нужны название и объём)"}
    name, vol, assumed_ml = parsed
    if vol == 0:
        return {"ok": False, "err": "zero", "msg": f"❌ {raw} — объём не может быть нулевым"}
    sub = vol < 0                                # «джин -0,5»: отнять уже посчитанное (отдали в зал)
    plus = re.search(r"(?:^|\s)(\d[\d.,]*\s*(?:мл|ml|л|l)?(?:\s*\+\s*\d[\d.,]*\s*(?:мл|ml|л|l)?)+)\s*$", clean, re.I)
    items = sess.setdefault("items", {})
    typed = name
    if not force and not nested:                # «Ямал 0,8» — это премикс: раскладываем на продукты
        cname = match_cocktail(name)
        if cname:
            return apply_premix(sess, cname, vol, uid, who, batch, raw, assumed_ml)
    if force:                                   # человек уже выбрал вариант кнопкой
        canonical = force
    else:
        opts = ambiguous_options(name)
        if opts:                                # «вишня» — настойка или с/м? спросим
            return {"ok": False, "err": "ambiguous", "options": opts, "name": name, "vol": vol,
                    "msg": f"❓ {raw} — нужно уточнить (вопрос ниже)"}
        canonical = resolve(name)
    conv = f" ({plus.group(1).strip()})" if plus else ""
    if canonical:
        name = canonical
        fac = volume_factor(canonical, typed)
        if fac != 1.0:
            conv += (f" (из {ru(abs(vol))} л, ×{fac:g})" if fac > 1 or abs(1 / fac - round(1 / fac)) > 1e-9
                     else f" (из {ru(abs(vol))} л, ÷{1 / fac:g})")
            vol = round(vol * fac, 6)
    if canonical:
        # Позиция словаря: сливаем только с записью ТОГО ЖЕ названия (иначе «Хопперс» склеится с «Хопперс мандарин»)
        cn = canon(name)
        key = next((k for k, it_ in items.items() if canon(it_["name"]) == cn), None)
    else:
        key = find_existing(items, name)
    if sub:
        if key is None:
            return {"ok": False, "err": "nothing",
                    "msg": f"❌ «{typed}»: в ревизии такой позиции ещё нет, отнимать не из чего"}
        have = items[key]["volume_l"]
        if abs(vol) > have + 1e-9:
            return {"ok": False, "err": "toomuch",
                    "msg": f"❌ {items[key]['name']}: в ревизии всего {ru(have)} л, отнять {ru(abs(vol))} л нельзя"}
    if key is not None:
        it = items[key]
        it["volume_l"] = round(it["volume_l"] + vol, 6)
        it["entries"] = it.get("entries", 1) + 1
        it.setdefault("aliases", [])
        if typed != it["name"] and typed not in it["aliases"]:
            it["aliases"].append(typed)
        if sub:
            msg = (f"➖ {it['name']}: −{ru(abs(vol))} л{conv} → осталось {ru(it['volume_l'])} л" if typed == it["name"]
                   else f"➖ «{typed}» → {it['name']}: −{ru(abs(vol))} л{conv} → осталось {ru(it['volume_l'])} л")
        else:
            msg = (f"➕ {it['name']}: +{ru(vol)} л{conv}" if typed == it["name"]
                   else f"➕ «{typed}» → записано в «{it['name']}»: +{ru(vol)} л{conv}")
    else:
        key = new_key(name)
        if key in items:
            key += "~"
        it = {"name": name, "volume_l": vol, "entries": 1, "aliases": []}
        if typed != name:
            it["aliases"].append(typed)
        items[key] = it
        msg = (f"✅ {name}: {ru(vol)} л{conv}" if typed == name
               else f"✅ «{typed}» → {name}: {ru(vol)} л{conv}")
    it.setdefault("by", [])
    if len(it["by"]) < 20:
        it["by"].append(who)
    entry = {
        "t": datetime.now().strftime("%d.%m.%Y %H:%M:%S"),
        "uid": uid, "who": who, "raw": (f"{via} → {typed}" if via else raw), "key": key, "vol": vol,
    }
    if batch:
        entry["batch"] = batch
    sess.setdefault("log", []).append(entry)
    return {"ok": True, "msg": msg, "vol": vol, "it": it, "assumed_ml": assumed_ml, "sub": sub}

def _revert_entry(sess, e):
    """Откатывает одну запись лога."""
    it = sess.get("items", {}).get(e["key"])
    if it:
        it["volume_l"] = round(it["volume_l"] - e["vol"], 6)
        it["entries"] = it.get("entries", 1) - 1
        if e["who"] in it.get("by", []):
            it["by"].remove(e["who"])
        if it["entries"] <= 0 or it["volume_l"] <= 1e-9:
            del sess["items"][e["key"]]

def chunk_lines(lines, limit=3500):
    """Режет длинный ответ на сообщения до лимита Telegram, не разрывая строки."""
    chunks, cur, n = [], [], 0
    for ln in lines:
        if cur and n + len(ln) + 1 > limit:
            chunks.append("\n".join(cur))
            cur, n = [], 0
        cur.append(ln)
        n += len(ln) + 1
    if cur:
        chunks.append("\n".join(cur))
    return chunks

async def show_long(q, text: str, kb=None, edit: bool = True):
    """Показывает длинный текст (ревизия на 175 позиций не влезает в одно сообщение Telegram, лимит 4096 знаков):
    режет на части, кнопки — под последней."""
    parts = chunk_lines(text.split("\n"), 3500) if len(text) > 3900 else [text]
    for i, part in enumerate(parts):
        markup = kb if i == len(parts) - 1 else None
        if i == 0 and edit:
            try:
                await q.edit_message_text(part, reply_markup=markup)
                continue
            except Exception:
                pass
        await q.message.reply_text(part, reply_markup=markup)

# ---------- пароль на раздел «Системное» ----------

SECTION_PASS = os.environ.get("BOT_PASS", "")      # пароль задаётся только в переменных окружения
SECTION_FILE = _data("section_access.json")               # кто уже ввёл пароль (Telegram ID)
PW_MAX_TRIES = 5
PW_LOCK_SEC = 600

def _load_section_ids() -> set:
    try:
        with open(SECTION_FILE, encoding="utf-8") as f:
            return set(json.load(f))
    except Exception:
        return set()

def _save_section_ids(ids: set):
    tmp = SECTION_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(sorted(ids), f)
    os.replace(tmp, SECTION_FILE)
    schedule_backup()

def section_open(uid: int) -> bool:
    return uid in ADMIN_IDS                  # «Системное» только для админов (пароль больше не открывает)

def _lock_left(ctx, uid: int) -> int:
    """Сколько секунд ещё действует блокировка ввода пароля."""
    st = ctx.bot_data.setdefault("pw_fail", {}).get(uid)
    return max(0, int(st["until"] - time.time())) if st else 0

# (show_section определён ниже, в блоке настоек)

# ---------- раздел «Системное»: настойки (infusions.json) ----------
# { "Настойка Облепиха": { "emoji": "🍊", "base_l": 1,
#     "ingredients": [ {"name": "Водка Тундра", "amount": 0.8, "unit": "л"},
#                      {"name": "Облепиха", "amount": 500, "unit": "г"} ],
#     "method": "Залить, настоять 7 дней…" } }
# amount — сколько нужно на base_l литров готовой настойки (по умолчанию на 1 л).

INFUSIONS_FILE = "infusions.json"
INFUSIONS = {}
_inf_mtime = 0.0
_inf_error = None
INF_PAGE = 16

def refresh_infusions():
    global INFUSIONS, _inf_mtime, _inf_error
    try:
        mtime = os.path.getmtime(INFUSIONS_FILE) + _ov_mtime()
    except OSError as e:
        return str(e)
    if mtime == _inf_mtime:
        return _inf_error
    _inf_mtime = mtime
    try:
        with open(INFUSIONS_FILE, encoding="utf-8") as f:
            data = json.load(f)
        if not isinstance(data, dict):
            raise ValueError("в корне файла должен быть объект { ... }")
        INFUSIONS = _ov_apply(data, "inf")
        INFUSIONS = dict(sorted(INFUSIONS.items(), key=lambda kv: kv[0].casefold()))
        _inf_error = None
    except Exception as e:
        _inf_error = str(e)
        print(f"[настойки] ошибка в {INFUSIONS_FILE}: {e}")
    return _inf_error

refresh_infusions()

# ---------- редактор рецептур (админы): настойки и коктейли ----------
# Правки хранятся в DATA_DIR/recipe_edits.json поверх infusions.json / cocktails.json:
# файлы из репозитория остаются как есть, правки переживают пересборку и входят в резервную копию.

from html import escape as _hesc
EDITS_FILE = _data("recipe_edits.json")
ED_SEP = re.compile(r"\s+[—–-]\s+")
ED_HEAD = {"заметка (видят только сотрудники)": "note", "подача гостям": "gmethod", "приготовление гостям": "gmethod", "название": "name", "эмодзи": "emoji", "объём, л": "vol", "объем, л": "vol", "база, мл": "vol",
           "состав": "ing", "премикс": "ing", "порция": "serv", "заметка": "note",
           "приготовление": "method", "подача": "method"}

def _ov_load() -> dict:
    try:
        with open(EDITS_FILE, encoding="utf-8") as f:
            d = json.load(f)
        return d if isinstance(d, dict) else {}
    except Exception:
        return {}

def _ov_apply(data: dict, kind: str) -> dict:
    ov = _ov_load().get(kind, {})
    out = {k: v for k, v in data.items() if k not in set(ov.get("del", []))}
    out.update(ov.get("set", {}))
    return out

def _ov_mtime() -> float:
    try:
        return os.path.getmtime(EDITS_FILE)
    except OSError:
        return 0.0

def ed_base(kind: str) -> dict:
    try:
        with open(INFUSIONS_FILE if kind == "inf" else COCKTAILS_FILE, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}

def ed_cur(kind: str) -> dict:
    refresh_infusions() if kind == "inf" else refresh_cocktails()
    return INFUSIONS if kind == "inf" else COCKTAILS

def ed_save(kind: str, orig, name: str, recipe):
    """recipe=None — удалить. orig — прежнее название (при переименовании)."""
    global _inf_mtime, _cocktails_mtime
    allov = _ov_load()
    ov = allov.setdefault(kind, {})
    st, dl, base = ov.setdefault("set", {}), set(ov.get("del", [])), ed_base(kind)
    for old in {orig, name} - {None}:
        if recipe is None or old != name:
            st.pop(old, None)
            if old in base:
                dl.add(old)
    if recipe is not None:
        st[name] = recipe
        dl.discard(name)
    ov["del"] = sorted(dl)
    tmp = EDITS_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(allov, f, ensure_ascii=False, indent=1)
    os.replace(tmp, EDITS_FILE)
    _inf_mtime = _cocktails_mtime = 0.0
    schedule_backup()

def _num(x) -> str:
    return ("%g" % float(x)).replace(".", ",")

def _gsuf(i: dict) -> str:
    """Хвост строки для гостей: « | скрыть» или « | гостям: Лайм»."""
    return " | скрыть" if i.get("hide") else (f" | гостям: {i['guest']}" if i.get("guest") else "")

def _guest_split(line: str):
    parts = [x.strip() for x in line.split("|")]
    extra = {}
    for e in parts[1:]:
        if e.lower().startswith("скрыть"):
            extra["hide"] = True
        elif e.lower().startswith("гостям") and ":" in e and e.split(":", 1)[1].strip():
            extra["guest"] = e.split(":", 1)[1].strip()
    return parts[0], extra

def ed_to_text(kind: str, name: str, c: dict) -> str:
    inf = kind == "inf"
    L = [f"Название: {name}", f"Эмодзи: {c.get('emoji', '')}",
         f"Объём, л: {_num(c.get('base_l', 1))}" if inf else f"База, мл: {_num(c.get('base_ml', 1000))}",
         "Состав:" if inf else "Премикс:"]
    L += [f"{i['name']} — {_num(i['amount'])} {i.get('unit', '')}".rstrip() + _gsuf(i) for i in c.get("ingredients", [])]
    if not inf:
        L += ["Порция:"] + [f"{i['name']} — {i['amount']}{_gsuf(i)}" for i in c.get("serving", [])]
    L += ["Заметка (видят только сотрудники):"] + ([c["note"]] if c.get("note") else [])
    L += ["Приготовление:" if inf else "Подача:"] + ([c["method"]] if c.get("method") else [])
    L += ["Приготовление гостям:" if inf else "Подача гостям:"] + ([c["guest_method"]] if c.get("guest_method") else [])
    return "\n".join(L)

def ed_parse(kind: str, text: str, old: dict):
    inf, sec, parts, errs = kind == "inf", None, {}, []
    for line in text.splitlines():
        m = re.match(r"^\s*([^:\n]{1,40}):\s*(.*)$", line)
        if m and m.group(1).strip().lower() in ED_HEAD:
            sec = ED_HEAD[m.group(1).strip().lower()]
            parts.setdefault(sec, [])
            line = m.group(2)
        if sec and line.strip():
            parts[sec].append(line.strip())
    name = " ".join(parts.get("name", [])).strip()
    if not name:
        errs.append("нет строки «Название: …»")
    try:
        vol = float(" ".join(parts.get("vol", [])).replace(",", ".").split()[0])
        assert vol > 0
    except Exception:
        errs.append("не понял «Объём, л» (число больше нуля)" if inf else "не понял «База, мл» (число больше нуля)")
        vol = 1
    ings = []
    for ln in parts.get("ing", []):
        base, extra = _guest_split(ln)
        m = re.match(r"^(.+?)\s+[—–-]\s+(\d+(?:[.,]\d+)?)\s*(\S+)?$", base)
        if m:
            ings.append({"name": m.group(1).strip(), "amount": float(m.group(2).replace(",", ".")), "unit": m.group(3) or "мл", **extra})
        else:
            errs.append(f"состав: «{ln}» — нужен вид «Название — 100 мл»")
    if not ings:
        errs.append("пустой состав")
    r = dict(old)
    r["emoji"] = " ".join(parts.get("emoji", [])) or old.get("emoji", "🧪" if inf else "🍹")
    r["base_l" if inf else "base_ml"] = int(vol) if vol == int(vol) else vol
    r["ingredients"] = [{**i, "amount": int(i["amount"]) if i["amount"] == int(i["amount"]) else i["amount"]} for i in ings]
    if not inf:
        serv = []
        for ln in parts.get("serv", []):
            base, extra = _guest_split(ln)
            p = ED_SEP.split(base, maxsplit=1)
            if len(p) == 2:
                serv.append({"name": p[0].strip(), "amount": p[1].strip(), **extra})
            else:
                errs.append(f"порция: «{ln}» — нужен вид «Название — 25»")
        r["serving"] = serv
    for key, sec_name in (("note", "note"), ("method", "method"), ("guest_method", "gmethod")):
        v = "\n".join(parts.get(sec_name, [])).strip()
        r.pop(key, None) if not v else r.__setitem__(key, v)
    return name, r, errs

def ed_admin(uid: int) -> bool:
    return uid in ADMIN_IDS

ED_NAMES = {"inf": "🧪 Настойки", "cock": "🍸 Коктейли"}

def ed_home_kb():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton(ED_NAMES["inf"], callback_data="ed|k|inf"), InlineKeyboardButton(ED_NAMES["cock"], callback_data="ed|k|cock")],
        [InlineKeyboardButton("📤 Выгрузить файлы рецептур", callback_data="ed|x")],
        [InlineKeyboardButton("← Назад", callback_data="inf|menu")]])

async def on_edit_button(q, ctx, d: str):
    if not ed_admin(q.from_user.id):
        return await q.answer("Редактировать могут только админы", show_alert=True)
    ctx.user_data.pop("mode", None)
    p = d.split("|")
    act, kind = p[1], (p[2] if len(p) > 2 else "")
    if act == "home":
        return await q.edit_message_text("✏️ Редактор рецептур. Что правим?", reply_markup=ed_home_kb())
    if act == "x":
        for kd, fn in (("inf", "infusions.json"), ("cock", "cocktails.json")):
            data = io.BytesIO(json.dumps(ed_cur(kd), ensure_ascii=False, indent=2).encode("utf-8"))
            await q.message.reply_document(data, filename=fn)
        return await q.message.reply_text("Это актуальные файлы с учётом правок. Для мини-приложения cocktails.json можно загрузить на GitHub.")
    cur = ed_cur(kind)
    names = list(cur)
    if act == "k":
        rows = [[InlineKeyboardButton(f"{cur[n].get('emoji', '')} {n}".strip(), callback_data=f"ed|i|{kind}|{i}")] for i, n in enumerate(names)]
        rows += [[InlineKeyboardButton("➕ Новая", callback_data=f"ed|n|{kind}")], [InlineKeyboardButton("← Назад", callback_data="ed|home")]]
        return await q.edit_message_text(f"{ED_NAMES[kind]}: выбери рецепт", reply_markup=InlineKeyboardMarkup(rows))
    if act == "n":
        tpl = ("Название: \nЭмодзи: 🧪\nОбъём, л: 1\nСостав:\nВодка Lab40 — 700 мл\nЗаметка:\nПриготовление:" if kind == "inf" else
               "Название: \nЭмодзи: 🍹\nБаза, мл: 1000\nПремикс:\nДжин — 400 мл\nПорция:\nДжин — 40\nЗаметка:\nПодача:")
        ctx.user_data.update(mode="ed_text", ed={"kind": kind, "orig": None})
        await q.message.reply_text(f"Скопируй шаблон, заполни и пришли одним сообщением:\n\n<pre>{_hesc(tpl)}</pre>", parse_mode="HTML")
        return
    try:
        name = names[int(p[3])]
    except (IndexError, ValueError):
        return await q.edit_message_text("Такого рецепта уже нет.", reply_markup=ed_home_kb())
    if act == "i":
        rows = [[InlineKeyboardButton("✏️ Изменить", callback_data=f"ed|e|{kind}|{p[3]}"),
                 InlineKeyboardButton("🗑 Удалить", callback_data=f"ed|d|{kind}|{p[3]}")]]
        has = bool(cur[name].get("photo"))
        if kind == "cock":
            rows.append([InlineKeyboardButton("📷 " + ("Заменить фото" if has else "Добавить фото"), callback_data=f"ed|ph|{kind}|{p[3]}")]
                        + ([InlineKeyboardButton("🗑 Убрать фото", callback_data=f"ed|phd|{kind}|{p[3]}")] if has else []))
        rows.append([InlineKeyboardButton("🙈 Гостевой вариант", callback_data=f"ed|g|{kind}|{p[3]}")])
        rows.append([InlineKeyboardButton("← К списку", callback_data=f"ed|k|{kind}")])
        tail = (f"\n📷 Фото: {'есть' if has else 'нет'}\n💡 Для гостей добавь к строке « | гостям: Лайм» (другое название) или « | скрыть»." if kind == "cock" else "")
        return await q.edit_message_text(f"<pre>{_hesc(ed_to_text(kind, name, cur[name]))}</pre>{tail}", parse_mode="HTML",
                                         reply_markup=InlineKeyboardMarkup(rows))
    if act == "ph":
        ctx.user_data.update(mode="ed_photo", ed={"kind": kind, "orig": name})
        return await q.message.reply_text(f"📷 Пришли фото для «{name}» (как фото, не как файл).")
    if act == "phd":
        rec = dict(cur[name])
        rec.pop("photo", None)
        ed_save(kind, name, name, rec)
        return await q.edit_message_text(f"Фото у «{name}» убрано.", reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("← К списку", callback_data=f"ed|k|{kind}")]]))
    if act == "g":
        ctx.user_data.update(mode="ed_text", ed={"kind": kind, "orig": name, "view": "guest"})
        return await q.message.reply_text(
            "🙈 Гостевой вариант «" + name + "». Меняй только хвосты «| гостям: …» и «| скрыть», а также текст в «Подача гостям:». "
            "Остальное не сохранится.\n\n<pre>" + _hesc(ed_to_text(kind, name, cur[name])) + "</pre>", parse_mode="HTML")
    if act == "e":
        ctx.user_data.update(mode="ed_text", ed={"kind": kind, "orig": name})
        return await q.message.reply_text("Скопируй рецепт выше, исправь и пришли одним сообщением. Название можно менять.")
    if act == "d":
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("Да, удалить", callback_data=f"ed|dy|{kind}|{p[3]}"),
                                    InlineKeyboardButton("Отмена", callback_data=f"ed|i|{kind}|{p[3]}")]])
        return await q.edit_message_text(f"Удалить «{name}»?", reply_markup=kb)
    if act == "dy":
        ed_save(kind, name, name, None)
        return await q.edit_message_text(f"🗑 «{name}» удалён.", reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("← К списку", callback_data=f"ed|k|{kind}")]]))

async def on_photo(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    msg = update.effective_message
    st = ctx.user_data.get("ed") or {}
    if ctx.user_data.get("mode") != "ed_photo" or not ed_admin(update.effective_user.id):
        return
    if not msg.photo:
        return await msg.reply_text("Пришли именно фото (со сжатием), а не файл.")
    name, cur = st.get("orig"), ed_cur("cock")
    if name not in cur:
        ctx.user_data.pop("mode", None)
        return await msg.reply_text("Такого коктейля уже нет.")
    ed_save("cock", name, name, {**cur[name], "photo": msg.photo[-1].file_id})
    ctx.user_data.pop("mode", None)
    await msg.reply_text(f"✅ Фото для «{name}» сохранено. Теперь оно показывается в карточке коктейля.")

async def _save_guest_variant(update, ctx, kind: str, orig: str, text: str):
    base = ed_cur(kind).get(orig)
    if base is None:
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text("Такого рецепта уже нет.")
    _, rec, errs = ed_parse(kind, text, base)
    if errs:
        return await update.message.reply_text("❌ Не сохранил:\n" + "\n".join(f"• {e}" for e in errs) + "\n\nИсправь и пришли ещё раз.")

    def merge(bl, nl):                      # берём только гостевые поля, название и состав не трогаем
        m = {i["name"]: i for i in (nl or [])}
        out = []
        for i in bl or []:
            j = {k: v for k, v in i.items() if k not in ("hide", "guest")}
            src = m.get(i["name"], {})
            for key in ("hide", "guest"):
                if key in src:
                    j[key] = src[key]
            out.append(j)
        return out

    new = dict(base)
    new["ingredients"] = merge(base.get("ingredients"), rec.get("ingredients"))
    if "serving" in base:
        new["serving"] = merge(base.get("serving"), rec.get("serving"))
    if rec.get("guest_method"):
        new["guest_method"] = rec["guest_method"]
    else:
        new.pop("guest_method", None)
    ed_save(kind, orig, orig, new)
    ctx.user_data.pop("mode", None)
    await update.message.reply_text(f"✅ Гостевой вариант сохранён.\n\n<pre>{_hesc(ed_to_text(kind, orig, ed_cur(kind)[orig]))}</pre>",
                                    parse_mode="HTML", reply_markup=InlineKeyboardMarkup(
                                        [[InlineKeyboardButton("← К списку", callback_data=f"ed|k|{kind}")]]))

async def on_edit_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE, text: str):
    if not ed_admin(update.effective_user.id):
        ctx.user_data.pop("mode", None)
        return
    st = ctx.user_data.get("ed") or {}
    kind, orig = st.get("kind", "inf"), st.get("orig")
    cur = ed_cur(kind)
    if st.get("view") == "guest" and orig:
        return await _save_guest_variant(update, ctx, kind, orig, text)
    name, rec, errs = ed_parse(kind, text, cur.get(orig, {}) if orig else {})
    if name and name != orig and name in cur:
        errs.append(f"«{name}» уже есть")
    if errs:
        return await update.message.reply_text("❌ Не сохранил:\n" + "\n".join(f"• {e}" for e in errs) + "\n\nИсправь и пришли ещё раз.")
    ed_save(kind, orig, name, rec)
    ctx.user_data.pop("mode", None)
    await update.message.reply_text(f"✅ Сохранено.\n\n<pre>{_hesc(ed_to_text(kind, name, ed_cur(kind)[name]))}</pre>",
                                    parse_mode="HTML", reply_markup=InlineKeyboardMarkup(
                                        [[InlineKeyboardButton("← К списку", callback_data=f"ed|k|{kind}")]]))

_cocktails_mtime = _inf_mtime = 0.0      # перечитать уже с учётом правок
refresh_cocktails()
refresh_infusions()

def inf_id(name: str) -> str:
    return hashlib.md5(name.encode("utf-8")).hexdigest()[:8]

def inf_by_id(iid: str):
    return next((n for n in INFUSIONS if inf_id(n) == iid), None)

def _round_small(x: float) -> float:
    """Округление для г и мл: от 100 — до 5, от 10 — до целых, меньше — до десятых."""
    if x >= 100:
        return round(x / 5) * 5
    if x >= 10:
        return round(x)
    return round(x, 1)

def fmt_inf_amount(amount: float, unit: str) -> str:
    """Количество в удобных единицах и с разумным округлением: 2,499 л -> 2,5 л; 249 г -> 250 г."""
    u = unit.strip().lower()
    if u in ("л", "l", "мл", "ml"):
        small, big, small_u, big_u = amount * (1000 if u in ("л", "l") else 1), None, "мл", "л"
    elif u in ("кг", "г", "гр"):
        small, big, small_u, big_u = amount * (1000 if u == "кг" else 1), None, "г", "кг"
    else:
        return f"{ru(round(amount, 1))} {unit}".strip()
    r = _round_small(small)
    if r >= 1000:
        return f"{ru(round(small / 1000, 2))} {big_u}"
    return f"{ru(r)} {small_u}"

def inf_recipe_text(name: str, liters: float) -> str:
    c = INFUSIONS[name]
    lines = [f"{c.get('emoji', '🧪')} Для {ru(liters)} л настойки «{name}»:", ""]
    ingredients = c.get("ingredients") or []
    if not ingredients:
        return "\n".join(lines + ["Состав пока не заполнен."])
    base = float(c.get("base_l") or 1)
    k = liters / base
    for i in ingredients:
        lines.append(f"• {i['name']} — {fmt_inf_amount(float(i['amount']) * k, i.get('unit', ''))}")
    if c.get("note"):
        lines += ["", c["note"]]
    if c.get("method"):
        lines += ["", "📋 Приготовление:", c["method"]]
    return "\n".join(lines)

def inf_search(query: str):
    """Настойки, в названии которых есть всё набранное («черн», «мал»). Если таких нет — ищем с опечатками."""
    norm = lambda t: t.lower().replace("ё", "е")
    parts = re.findall(r"[a-zа-я0-9]+", norm(query))
    if not parts:
        return []
    found = [n for n in INFUSIONS if all(p in norm(n) for p in parts)]
    if found:
        return found
    for name in INFUSIONS:
        words = re.findall(r"[a-zа-я0-9]+", norm(name))
        if all(any(len(p) >= 4 and difflib.SequenceMatcher(None, p, w[:len(p)]).ratio() >= SIMILARITY for w in words) for p in parts):
            found.append(name)
    return found

def inf_kb(names, page=0, paged=True):
    rows, row = [], []
    chunk = names[page * INF_PAGE:(page + 1) * INF_PAGE] if paged else names[:INF_PAGE * 2]
    for n in chunk:
        label = f"{INFUSIONS[n].get('emoji', '🧪')} {n}"
        btn = InlineKeyboardButton(label, callback_data=f"inf|pick|{inf_id(n)}")
        if len(label) > 15:                      # длинное — на всю ширину
            rows += ([row] if row else []) + [[btn]]
            row = []
            continue
        row.append(btn)
        if len(row) == 2:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    if paged and len(names) > INF_PAGE:
        nav = []
        if page > 0:
            nav.append(InlineKeyboardButton("◀️", callback_data=f"inf|page|{page - 1}"))
        nav.append(InlineKeyboardButton(f"{page + 1}/{(len(names) - 1) // INF_PAGE + 1}", callback_data="noop"))
        if (page + 1) * INF_PAGE < len(names):
            nav.append(InlineKeyboardButton("▶️", callback_data=f"inf|page|{page + 1}"))
        rows.append(nav)
    if paged:
        rows.append([InlineKeyboardButton("← Назад", callback_data="prod|home")])
    if not paged:
        rows.append([InlineKeyboardButton("📋 Весь список", callback_data="inf|page|0")])
    return InlineKeyboardMarkup(rows)

# ---------- калькулятор заказов (подраздел «Системного») ----------

BTN_ORDER_TEXT = "🧾 Калькулятор заказов"
ORDER_HINT = ("🧾 Калькулятор заказов\n\n"
              "Пришли заявку: каждая настойка с новой строки, в конце количество в литрах.\n\n"
              "Малина на джине 6\nлимончелло 5\nвишня 3")
# один и тот же продукт, по-разному названный в рецептах
ORDER_SAME = {"сахар песок": "Сахар", "сахарный песок": "Сахар",
              "корица палки": "Корица палка", "манго сушёный": "Сушёный манго"}

ORDER_ALIASES = {"чеснок перец мёд": "Перец-Чили-Мёд", "чеснок перец мед": "Перец-Чили-Мёд",
                 "черника": ""}          # "" — такой позиции в каталоге нет, не путать с чёрной смородиной

def _order_words(name: str) -> set:
    """«Вишневая» и «вишня», «Клюквенная» и «клюква» — одно и то же."""
    return {re.sub(r"(енн|ов|ев)$", "", w) if len(w) >= 6 else w for w in canon(name)[2]}

def order_match(name: str) -> list:
    key = name.strip().lower()
    if key in ORDER_ALIASES:
        return [ORDER_ALIASES[key]] if ORDER_ALIASES[key] else []
    """Настойки, подходящие под строку заявки. Одна — нашли, несколько — надо уточнить."""
    q = _order_words(name)
    if not q:
        return []
    cat = {n: _order_words(n) for n in INFUSIONS}
    exact = [n for n, w in cat.items() if w == q]
    if exact:
        return exact
    def same(a, b):
        return a == b or (min(len(a), len(b)) >= 4 and difflib.SequenceMatcher(None, a, b).ratio() >= SIMILARITY)
    fuzzy = [n for n, w in cat.items() if len(w) == len(q) and all(any(same(a, b) for b in w) for a in q)]
    if fuzzy:
        return fuzzy
    return [n for n, w in cat.items() if all(any(same(a, b) for b in w) for a in q)]

def order_text(text: str) -> str:
    accepted, problems = {}, []
    for line in text.splitlines():
        clean = LIST_MARK_RE.sub("", line).strip().rstrip(" .,;")
        if not clean:
            continue
        parsed = parse_item(clean)
        if not parsed or parsed[1] <= 0:
            problems.append(f"• {line.strip()} — не понял (нужны название и литры)")
            continue
        found = order_match(parsed[0])
        if len(found) != 1:
            why = "уточни: " + " или ".join(found) if found else "нет такой настойки в каталоге"
            problems.append(f"• {line.strip()} — {why}")
        elif not INFUSIONS[found[0]].get("ingredients"):
            problems.append(f"• {line.strip()} — у «{found[0]}» не заполнен состав")
        else:
            accepted[found[0]] = accepted.get(found[0], 0) + parsed[1]
    return order_calc(accepted, problems)

ORDER_CATS = [
    ("🥃 Алкоголь", ("водка", "джин", "ром ", "виски", "коньяк", "вино", "ликёр", "ликер", "вермут", "настойка",
                     "текила", "херес", "мараскино", "ангостура", "бренди", "игристое", "шампан", "бурбон")),
    ("🍓 Ягоды", ("малина", "клюква", "смородин", "вишн", "облепих", "клубник", "брусник", "черник", "черноплод",
                  "ягод", "шиповник", "гранат")),
    ("🍋 Фрукты и овощи", ("лимон", "лайм", "апельсин", "грейпфрут", "яблок", "груш", "манго", "ананас", "мандарин",
                           "огурец", "морков", "свёкл", "чеснок", "имбир", "хрен", "томат", "чили", "мята", "базилик",
                           "розмарин", "укроп", "лемонграсс", "сумах")),
]
ORDER_OTHER = "🧂 Прочее"

def ing_group(name: str) -> int:
    low = name.lower()
    if "лист" in low:                    # «Лист чёрной смородины» — не ягода
        return len(ORDER_CATS)
    for idx, (_, keys) in enumerate(ORDER_CATS):
        if any(k in low for k in keys):
            return idx
    return len(ORDER_CATS)

def order_calc(accepted: dict, problems=()) -> str:
    problems, notes, totals = list(problems), [], {}
    for name, liters in accepted.items():
        c = INFUSIONS[name]
        if not c.get("ingredients"):
            problems.append(f"• «{name}» — состав не заполнен, не посчитано")
            continue
        k = liters / float(c.get("base_l") or 1)
        for i in c["ingredients"]:
            raw = re.sub(r"\s*\([^)]*\)", "", i["name"]).strip()        # «Греча (персонал)» → «Греча»
            low = raw.lower()
            if low == "соль" or "экстракт ванили" in low:                # не пишем в список
                continue
            ing = ORDER_SAME.get(low, raw)
            amount = float(i["amount"]) * k
            if low == "сахарный сироп":                                  # сироп 1:1 → сахар, половина объёма
                ing, amount = "Сахар", amount * 0.5
            unit = i.get("unit", "").strip().lower()
            if unit in ("мл", "г"):
                unit, amount = {"мл": "л", "г": "кг"}[unit], amount / 1000
            totals[(ing, unit)] = totals.get((ing, unit), 0) + amount
        if c.get("note"):
            notes.append(f"{name}: {c['note']}")

    out = []
    if problems:
        out += ["⚠️ НЕ ПОСЧИТАНО:"] + problems + [""]
    if not accepted:
        return "\n".join(out + ["Считать нечего."])
    out += ["🧾 Заявка:"] + [f"• {n} — {ru(v)} л" for n, v in accepted.items()]
    out += [f"Всего: {ru(sum(accepted.values()))} л", "", "🛒 Ингредиенты:"]
    groups = {}
    for (ing, unit), a in totals.items():
        groups.setdefault(ing_group(ing), []).append((ing, unit, a))
    titles = [t for t, _ in ORDER_CATS] + [ORDER_OTHER]
    for gi, title in enumerate(titles):
        rows = sorted(groups.get(gi, []), key=lambda x: x[0].casefold())
        if not rows:
            continue
        out += ["", f"{title}:"]
        for ing, unit, a in rows:
            if ing.lower().startswith("меллер"):                         # одна штука ≈ 0,038 кг
                txt = f"{round(a / 0.038)} шт." if unit == "шт" else f"{fmt_inf_amount(a, unit)} (≈ {round(a / 0.038)} шт.)"
            else:
                txt = fmt_inf_amount(a, unit)
            out.append(f"• {ing} — {txt}")
    if notes:
        out += [""] + notes
    return "\n".join(out)

def order_parse(text: str):
    """Заявка → (понятые позиции, спорные строки). Спорные потом уточняются кнопками, переписывать всё не нужно."""
    accepted, pending = {}, []
    for line in text.splitlines():
        clean = LIST_MARK_RE.sub("", line).strip().rstrip(" .,;")
        if not clean:
            continue
        parsed = parse_item(clean)
        if not parsed or parsed[1] <= 0:
            pending.append({"line": line.strip(), "liters": None, "opts": []})
            continue
        found = order_match(parsed[0])
        if len(found) == 1:
            accepted[found[0]] = accepted.get(found[0], 0) + parsed[1]
        else:
            pending.append({"line": line.strip(), "liters": parsed[1], "opts": found[:6]})
    return accepted, pending

def oq_kb(qid: str, p: dict):
    rows = [[InlineKeyboardButton(o, callback_data=f"oq|{qid}|{i}")] for i, o in enumerate(p["opts"])]
    rows.append([InlineKeyboardButton("✍️ Ввести заново", callback_data=f"oq|{qid}|r"), InlineKeyboardButton("⏭ Пропустить", callback_data=f"oq|{qid}|s")])
    return InlineKeyboardMarkup(rows)

def oq_text(p: dict) -> str:
    if p["liters"] is None:
        return f"❓ «{p['line']}» — не понял, сколько литров."
    if p["opts"]:
        return f"❓ «{p['line']}» ({ru(p['liters'])} л) — какая это настойка?"
    return f"❓ «{p['line']}» — такой настойки нет в каталоге."

async def order_flow(message, ctx, text: str, kind: str, extra: dict = None):
    """kind: calc — посчитать ингредиенты, io — сохранить заявку ресторана."""
    accepted, pending = order_parse(text)
    ctx.user_data.pop("oq", None)
    if not pending:
        return await order_finish(message, ctx, kind, accepted, extra)
    qs = {os.urandom(2).hex(): p for p in pending}
    ctx.user_data["oq"] = {"kind": kind, "acc": accepted, "pending": qs, "extra": extra}
    if accepted:
        await message.reply_text("Понял:\n" + "\n".join(f"✅ {n} — {ru(v)} л" for n, v in accepted.items()) + "\n\nПо остальным уточню 👇")
    for qid, p in qs.items():
        await message.reply_text(oq_text(p), reply_markup=oq_kb(qid, p))

async def order_finish(message, ctx, kind: str, accepted: dict, extra: dict = None):
    ctx.user_data.pop("oq", None)
    ctx.user_data.pop("mode", None)
    if kind == "calc":
        back = InlineKeyboardMarkup([[InlineKeyboardButton("← Назад", callback_data="prod|home")]])
        chunks = chunk_lines(order_calc(accepted).split("\n"))
        for i, ch in enumerate(chunks):
            await message.reply_text(ch, reply_markup=back if i == len(chunks) - 1 else None)
            ctx.user_data["mode"] = "inf_order"          # можно сразу присылать следующую заявку
        return
    if not accepted:
        return await message.reply_text("Заявка пустая, не сохранил.")
    rid = os.urandom(3).hex()
    io_log({"op": "new", "id": rid, "rest": (extra or {}).get("rest", "?"), "items": [[n, l] for n, l in accepted.items()],
            "by": (extra or {}).get("by", "")})
    o = next(x for x in io_orders() if x["id"] == rid)
    await message.reply_text("✅ Заявка сохранена.\n\n" + io_text(o), reply_markup=io_kb(o))

async def _oq_resolved(message, ctx):
    st = ctx.user_data.get("oq")
    if st is not None and not st["pending"]:
        await order_finish(message, ctx, st["kind"], st["acc"], st["extra"])

async def on_oq_button(q, ctx, d: str):
    st = ctx.user_data.get("oq")
    _, qid, act = d.split("|")
    if not st or qid not in st["pending"]:
        return await q.edit_message_text("Этот вопрос уже неактуален.")
    p = st["pending"][qid]
    if act == "s":
        st["pending"].pop(qid)
        await q.edit_message_text(f"⏭ Пропущено: {p['line']}")
    elif act == "r":
        ctx.user_data.update(mode="oq_retype", oq_qid=qid)
        return await q.message.reply_text("Напиши эту позицию заново, например: вишня 3" + (" (или только название)" if p["liters"] else ""))
    else:
        if p["liters"] is None:
            return await q.answer("Сначала укажи литры: «Ввести заново»", show_alert=True)
        name = p["opts"][int(act)]
        st["acc"][name] = st["acc"].get(name, 0) + p["liters"]
        st["pending"].pop(qid)
        await q.edit_message_text(f"✅ «{p['line']}» → {name} — {ru(p['liters'])} л")
    await _oq_resolved(q.message, ctx)

async def on_oq_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE, text: str):
    st, qid = ctx.user_data.get("oq"), ctx.user_data.get("oq_qid")
    if not st or qid not in st["pending"]:
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text("Этот вопрос уже неактуален.")
    p = st["pending"][qid]
    clean = LIST_MARK_RE.sub("", text).strip().rstrip(" .,;")
    parsed = parse_item(clean)
    name, liters = (parsed[0], parsed[1]) if parsed and parsed[1] > 0 else (clean, p["liters"])
    if not liters:
        return await update.message.reply_text("Не понял литры. Пример: вишня 3")
    found = order_match(name)
    ctx.user_data["mode"] = None
    if len(found) == 1:
        st["acc"][found[0]] = st["acc"].get(found[0], 0) + liters
        st["pending"].pop(qid)
        await update.message.reply_text(f"✅ «{clean}» → {found[0]} — {ru(liters)} л")
        return await _oq_resolved(update.message, ctx)
    p.update(line=clean, liters=liters, opts=found[:6])
    await update.message.reply_text(oq_text(p), reply_markup=oq_kb(qid, p))

INF_HINT = "Выбери настойку или напиши часть названия, например «черн» 👇"

def section_kb(uid: int = 0):
    rows = []
    if uid in ADMIN_IDS:
        rows.append([InlineKeyboardButton("👥 Участники", callback_data="usr|home")])
        rows.append([InlineKeyboardButton("🔔 Напоминания о заявках", callback_data="remto|home")])
        rows.append([InlineKeyboardButton("🎛 Кнопки меню", callback_data="mset|home")])
        rows.append([InlineKeyboardButton("✏️ Редактор рецептур", callback_data="ed|home")])
    return InlineKeyboardMarkup(rows)

async def show_section(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data.pop("mode", None)
    await update.message.reply_text("⚙️ Системное. Выбери действие:", reply_markup=section_kb(update.effective_user.id))

async def on_infusion_button(q, ctx, d: str):
    refresh_infusions()
    parts = d.split("|")
    action = parts[1] if len(parts) > 1 else ""
    if action == "menu":
        ctx.user_data.pop("mode", None)
        return await q.edit_message_text("⚙️ Системное. Выбери действие:", reply_markup=section_kb(q.from_user.id))
    if action == "order":
        ctx.user_data["mode"] = "inf_order"
        return await q.edit_message_text(ORDER_HINT, reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("← Назад", callback_data="inf|menu")]]))
    if action == "page":
        ctx.user_data["mode"] = "inf_search"
        page = int(parts[2]) if len(parts) > 2 and parts[2].isdigit() else 0
        return await q.edit_message_text(f"🧪 Настойки\n{INF_HINT}" if INFUSIONS else "Каталог настоек пока пуст.",
                                         reply_markup=inf_kb(list(INFUSIONS), page))
    if action == "pick":
        name = inf_by_id(parts[2]) if len(parts) > 2 else None
        if not name:
            return await q.edit_message_text(
                "Этой настойки больше нет в каталоге.",
                reply_markup=inf_kb(list(INFUSIONS), 0))
        ctx.user_data["mode"] = "inf_vol"
        ctx.user_data["inf_pending"] = name
        return await q.edit_message_text(
            f"{INFUSIONS[name].get('emoji', '🧪')} «{name}»\n"
            "Какой объём настойки нужен? Напиши число, например: 3 (литры) или 500 мл",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("← К списку", callback_data="inf|page|0")]]))

async def on_infusion_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE, text: str):
    """Текст в режимах inf_search / inf_vol. Вызывается только после проверки доступа."""
    refresh_infusions()
    mode = ctx.user_data.get("mode")
    if mode == "inf_order":
        return await order_flow(update.message, ctx, text, "calc")
    if mode == "inf_vol" and re.search(r"\d", text):       # без цифр — это новый поиск, а не объём
        name = ctx.user_data.get("inf_pending")
        if not name or name not in INFUSIONS:
            ctx.user_data["mode"] = "inf_search"
            return await update.message.reply_text(
                "Выбери настойку из списка 👇", reply_markup=inf_kb(list(INFUSIONS), 0))
        ml = parse_volume(text)
        if not ml or ml <= 0:
            return await update.message.reply_text("Не понял объём. Например: 3 или 500 мл")
        return await update.message.reply_text(
            inf_recipe_text(name, ml / 1000) + "\n\nМожно ввести другой объём.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("← К списку", callback_data="inf|page|0")]]))
    # поиск
    ctx.user_data["mode"] = "inf_search"
    found = inf_search(text)
    if not found:
        return await update.message.reply_text(
            "Ничего не нашёл. Попробуй другое слово или открой весь список.",
            reply_markup=inf_kb(list(INFUSIONS), 0))
    await update.message.reply_text(
        f"Найдено: {len(found)}. Выбери 👇" if len(found) > 1 else "Нашёл 👇",
        reply_markup=inf_kb(found, paged=False))

# ---------- заготовки (сироп, основы для морса) ----------
# Данные: preps.json. Узел с "items" — подраздел, узел с "ingredients" — рецепт.
# amount — на base_l литров готовой заготовки; пока amount = null, бот показывает только состав.

PREPS_FILE = "preps.json"
PREPS = {}
_preps_mtime = 0.0

def refresh_preps():
    global PREPS, _preps_mtime
    try:
        mtime = os.path.getmtime(PREPS_FILE)
        if mtime == _preps_mtime:
            return
        _preps_mtime = mtime
        with open(PREPS_FILE, encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            PREPS = data
    except Exception as e:
        print(f"[заготовки] ошибка в {PREPS_FILE}: {e}")

refresh_preps()

def prep_get(path: str):
    """Узел по пути из номеров («1.2»); «-» — корень. Возвращает (название, узел) или (None, None)."""
    name, node = "Заготовки", {"items": PREPS}
    try:
        for i in ([] if path == "-" else path.split(".")):
            name = list(node["items"])[int(i)]
            node = node["items"][name]
    except (KeyError, IndexError, ValueError):
        return None, None
    return name, node

def prep_parent(path: str) -> str:
    return path.rsplit(".", 1)[0] if "." in path else "-"

def prep_back_kb(path: str):
    return InlineKeyboardMarkup([[InlineKeyboardButton("← Назад", callback_data=f"prep|o|{prep_parent(path)}")]])

def prep_kb(path: str, node: dict, uid: int = 0):
    rows = []
    for i, (n, c) in enumerate((node.get("items") or {}).items()):
        p = i if path == "-" else f"{path}.{i}"
        rows.append([InlineKeyboardButton(f"{c.get('emoji', '🥫')} {n}", callback_data=f"prep|o|{p}")])
    if path == "-" and prep_can_stat(uid):
        rows.insert(1, [InlineKeyboardButton("📊 Выработка за месяц", callback_data="prep|stat|-")])
    if path != "-":
        rows.append([InlineKeyboardButton("← Назад", callback_data=f"prep|o|{prep_parent(path)}")])
    return InlineKeyboardMarkup(rows)

def prep_ready(node: dict) -> bool:
    ing = node.get("ingredients") or []
    return bool(ing) and all(i.get("amount") is not None for i in ing)

def prep_text(name: str, node: dict, liters: float) -> str:
    k = liters / float(node.get("base_l") or 1)
    lines = [f"{node.get('emoji', '🥫')} Для {ru(liters)} л «{name}»:", ""]
    lines += [f"• {i['name']} — {fmt_inf_amount(float(i['amount']) * k, i.get('unit', ''))}" for i in node["ingredients"]]
    if node.get("note"):
        lines += ["", node["note"]]
    if node.get("method"):
        lines += ["", "📋 Приготовление:", node["method"]]
    return "\n".join(lines)

PREP_LOG = _data("prep_log.jsonl")     # журнал: кто и сколько литров сделал (только дописывается)

def maker_key(uid: int):
    """Тот, кто делает заготовки (Михаил, Тимофей): им записывается выработка."""
    return next((k for k, w in BASE_WORKERS.items() if w["id"] == uid), None)

def prep_can_stat(uid: int) -> bool:
    return uid in ADMIN_IDS or maker_key(uid) is not None

def prep_label(path: str) -> str:
    names, node, parts = [], {"items": PREPS}, ([] if path == "-" else path.split("."))
    try:
        for i in parts:
            n = list(node["items"])[int(i)]
            names.append(n)
            node = node["items"][n]
    except (KeyError, IndexError, ValueError):
        return "?"
    return ": ".join(names[-2:])

def prep_log_add(entry: dict):
    with open(PREP_LOG, "a", encoding="utf-8") as f:
        f.write(json.dumps(entry, ensure_ascii=False) + "\n")
        f.flush()
        os.fsync(f.fileno())
    schedule_backup()

def prep_entries() -> list:
    """Действующие записи (добавленные минус отменённые), по времени."""
    adds, dels = {}, set()
    for ln in _read_text(PREP_LOG).splitlines():
        e = _json(ln, {})
        if e.get("op") == "add" and e.get("id"):
            adds[e["id"]] = e
        elif e.get("op") == "del":
            dels.add(e.get("id"))
    return sorted((e for i, e in adds.items() if i not in dels), key=_hours_key)

def prep_month_shift(ym: str, d: int) -> str:
    y, m = int(ym[:4]), int(ym[5:])
    m += d
    return f"{y + (m - 1) // 12}-{(m - 1) % 12 + 1:02d}"

def _bar(v: float, top: float, n: int = 8) -> str:
    k = max(1 if v > 0 else 0, round(n * v / top)) if top else 0
    return "▰" * k + "▱" * (n - k)

def prep_stat_text(ym: str, uid: int, note: str = "") -> str:
    import calendar
    y, m = int(ym[:4]), int(ym[5:])
    keys = list(BASE_WORKERS) if uid in ADMIN_IDS else [k for k in [maker_key(uid)] if k]
    ents = [e for e in prep_entries() if e["ts"][6:10] + "-" + e["ts"][3:5] == ym]
    last = calendar.monthrange(y, m)[1]
    lines = [note] if note else []
    lines += [f"📊 Выработка заготовок — {MONTHS_NOM[m - 1]} {y}", f"Период: 01.{m:02d} – {last}.{m:02d}", ""]
    grand = 0.0
    top = max([e["liters"] for e in ents] + [1e-9])
    for k in keys:
        mine = [e for e in ents if e["who"] == k]
        by = {}
        for e in mine:
            by[e["prep"]] = by.get(e["prep"], 0) + e["liters"]
        total = sum(by.values())
        grand += total
        lines.append(f"👤 {WORKERS[k]['name']} — {ru(round(total, 2))} л")
        lines += [f"   {_bar(v, top)} {p.split(': ')[-1]} — {ru(round(v, 2))} л" for p, v in sorted(by.items(), key=lambda x: -x[1])] or ["   пока ничего"]
        lines.append("")
    if len(keys) > 1:
        lines.append(f"Всего: {ru(round(grand, 2))} л")
    return "\n".join(lines).strip()

def prep_stat_kb(ym: str, uid: int):
    cur = now_local().strftime("%Y-%m")
    nav = [InlineKeyboardButton("◀️", callback_data=f"prep|stat|{prep_month_shift(ym, -1)}")]
    if ym < cur:
        nav.append(InlineKeyboardButton("▶️", callback_data=f"prep|stat|{prep_month_shift(ym, 1)}"))
    rows = [nav]
    if uid in ADMIN_IDS:
        rows.append([InlineKeyboardButton("📜 Все записи", callback_data=f"prep|log|{ym}"),
                     InlineKeyboardButton("📥 Excel", callback_data=f"prep|xls|{ym}")])
    if maker_key(uid):
        rows.append([InlineKeyboardButton("↩️ Отменить мою последнюю запись", callback_data=f"prep|undo|{ym}")])
    rows.append([InlineKeyboardButton("← Назад", callback_data="prep|o|-")])
    return InlineKeyboardMarkup(rows)

def prep_comp_text(name: str, node: dict) -> str:
    lines = [f"{node.get('emoji', '🥫')} {name}", ""]
    ing = node.get("ingredients") or []
    if ing:
        lines += ["Состав:"] + [f"• {i['name']}" for i in ing] + [""]
    lines.append("Раскладка пока не заполнена.")
    if node.get("method"):
        lines += ["", "📋 Приготовление:", node["method"]]
    return "\n".join(lines)

async def open_preps(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    refresh_preps()
    ctx.user_data.pop("mode", None)
    await update.message.reply_text("🥫 Заготовки. Выбери 👇" if PREPS else "Заготовок пока нет.",
                                    reply_markup=prep_kb("-", {"items": PREPS}, update.effective_user.id))

async def on_prep_button(q, ctx, d: str):
    refresh_preps()
    ctx.user_data.pop("mode", None)
    parts = d.split("|")
    action, arg = (parts[1] if len(parts) > 1 else "o"), (parts[2] if len(parts) > 2 else "-")
    uid = q.from_user.id
    root = lambda: prep_kb("-", {"items": PREPS}, uid)

    if action == "xls":
        if uid not in ADMIN_IDS:
            return await q.answer("Нет доступа", show_alert=True)
        await q.answer("Готовлю отчёт…")
        return await send_month_report(ctx.application, arg, [uid])

    if action == "stat" or action == "log":
        if not prep_can_stat(uid):
            return await q.answer("Нет доступа", show_alert=True)
        ym = now_local().strftime("%Y-%m") if arg == "-" else arg
        if action == "stat":
            return await q.edit_message_text(prep_stat_text(ym, uid), reply_markup=prep_stat_kb(ym, uid))
        if uid not in ADMIN_IDS:
            return await q.answer("Нет доступа", show_alert=True)
        ents = [e for e in prep_entries() if e["ts"][6:10] + "-" + e["ts"][3:5] == ym]
        lines = [f"📜 Все записи за {ym[5:]}.{ym[:4]}", ""] + [
            f"{e['ts'][:5]} {e['ts'][11:16]} · {WORKERS.get(e['who'], {}).get('name', e['who'])} · {e['prep']} — {ru(e['liters'])} л"
            for e in ents] or ["Записей нет."]
        for i, ch in enumerate(chunk_lines(lines)):
            await q.message.reply_text(ch, reply_markup=None)
        return

    if action in ("rec", "undo"):
        who = maker_key(uid)
        if not who:
            return await q.answer("Записывать могут только Михаил и Тимофей", show_alert=True)
        ts = now_local().strftime("%d.%m.%Y %H:%M:%S")
        if action == "rec":
            path, ml = arg, int(round(float(parts[3])))
            name, node = prep_get(path)
            if node is None or ml <= 0 or not node.get("track"):
                return await q.answer("Эту заготовку не записываем", show_alert=True)
            rid = f"{uid}-{q.message.message_id}"
            first = all(e["id"] != rid for e in prep_entries())
            label, liters = prep_label(path), ml / 1000
            if first and rid not in _read_text(PREP_LOG):
                prep_log_add({"ts": ts, "op": "add", "id": rid, "who": who, "prep": label, "liters": liters})
            try:
                await q.edit_message_reply_markup(reply_markup=None)
            except Exception:
                pass
            return await q.message.reply_text(
                f"✅ Записано: {label} — {ru(liters)} л ({WORKERS[who]['name']})",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("↩️ Отменить эту запись", callback_data=f"prep|undo1|{rid}")],
                    [InlineKeyboardButton("📊 Выработка за месяц", callback_data="prep|stat|-")]]))
        # undo: последняя своя запись за месяц arg
        mine = [e for e in prep_entries() if e["who"] == who and e["ts"][6:10] + "-" + e["ts"][3:5] == arg]
        if not mine:
            return await q.answer("За этот месяц у тебя нет записей", show_alert=True)
        e = mine[-1]
        prep_log_add({"ts": ts, "op": "del", "id": e["id"], "by": who})
        note = f"↩️ Отменено: {e['prep']} — {ru(e['liters'])} л ({e['ts'][:5]})"
        return await q.edit_message_text(prep_stat_text(arg, uid, note), reply_markup=prep_stat_kb(arg, uid))
    if action == "undo1":
        who = maker_key(uid)
        e = next((x for x in prep_entries() if x["id"] == arg and x["who"] == who), None)
        if not e:
            return await q.answer("Запись уже отменена", show_alert=True)
        prep_log_add({"ts": now_local().strftime("%d.%m.%Y %H:%M:%S"), "op": "del", "id": arg, "by": who})
        return await q.edit_message_text(f"↩️ Запись отменена: {e['prep']} — {ru(e['liters'])} л")

    path = arg
    name, node = prep_get(path)
    if node is None:
        return await q.edit_message_text("Такого пункта больше нет.", reply_markup=root())
    if node.get("items"):
        return await q.edit_message_text(f"{node.get('emoji', '🥫')} {name}. Выбери 👇" if path != "-" else "🥫 Заготовки. Выбери 👇",
                                         reply_markup=prep_kb(path, node, uid))
    if not prep_ready(node) and not (maker_key(uid) and node.get("track")):
        return await q.edit_message_text(prep_comp_text(name, node), reply_markup=prep_back_kb(path))
    ctx.user_data["mode"] = "prep_vol"
    ctx.user_data["prep_path"] = path
    await q.edit_message_text(f"{node.get('emoji', '🥫')} «{name}»\nСколько литров делаешь? Например: 3 или 500 мл"
                              + ("\nПокажу раскладку, потом можно записать выработку." if maker_key(uid) and node.get("track") else ""),
                              reply_markup=prep_back_kb(path))

async def on_prep_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE, text: str):
    refresh_preps()
    path = ctx.user_data.get("prep_path", "-")
    name, node = prep_get(path)
    uid = update.effective_user.id
    if not node or (not prep_ready(node) and not (maker_key(uid) and node.get("track"))):
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text("Выбери заготовку из списка 👇",
                                               reply_markup=prep_kb("-", {"items": PREPS}, uid))
    ml = parse_volume(text)
    if not ml or ml <= 0:
        return await update.message.reply_text("Не понял объём. Например: 3 или 500 мл")
    rows = []
    if maker_key(uid) and node.get("track"):
        rows.append([InlineKeyboardButton(f"✅ Записать: сделал {ru(ml / 1000)} л", callback_data=f"prep|rec|{path}|{int(round(ml))}")])
    rows.append([InlineKeyboardButton("← Назад", callback_data=f"prep|o|{prep_parent(path)}")])
    body = prep_text(name, node, ml / 1000) if prep_ready(node) else prep_comp_text(name, node)
    await update.message.reply_text(body, reply_markup=InlineKeyboardMarkup(rows))

# ---------- напоминания о заказах ----------
# {день недели (0 = пн): (текст, крайний час)}. Шлём каждые 3 часа с 9:00, пока не наступил крайний час.

TASKS = {"beer": ("🍺 Пиво", 13), "stock": ("📦 Склад", 22), "shop": ("🏭 Цех", 17)}      # что заказываем и до какого часа
REMINDERS = {            # день недели (0 = пн): (текст, что в этот день заказываем)
    0: ("Не проеби заявки! Сегодня склад и пиво", ["beer", "stock"]),
    2: ("СКЛАД ЗАКАЖИ и заявка в Цех!", ["stock", "shop"]),
    4: ("Закажи пиво!!!!!!", ["beer"]),
    6: ("Заявка в Цех!", ["shop"]),
}
REM_START, REM_STEP = 9, 3       # первое напоминание в 9:00, дальше каждые 3 часа — пока не прошёл срок
REM_FILE = _data("reminders_state.json")
_rem_task = None

def rem_state() -> dict:
    return _json(_read_text(REM_FILE), {})

def rem_save(st: dict):
    _write(REM_FILE, json.dumps(st, ensure_ascii=False))

def rem_remaining(now: datetime, st: dict) -> list:
    """Что в этот день ещё не заказано и срок не вышел."""
    r = REMINDERS.get(now.weekday())
    done = st.get("done", {}).get(now.date().isoformat(), {})
    return [t for t in (r[1] if r else []) if t not in done and TASKS[t][1] > now.hour]

def rem_text(wd: int, remaining: list) -> str:
    header, full = REMINDERS[wd]
    head = header if remaining == full else "Не проеби заявки! Осталось:"
    return head + "\n" + "\n".join(f"{TASKS[t][0]} — до {TASKS[t][1]}:00" for t in remaining)

def rem_kb(remaining: list):
    return InlineKeyboardMarkup([[InlineKeyboardButton(f"📝 Бланк: {TASKS[t][0]}", callback_data=f"frm|fill|{t}"),
                                  InlineKeyboardButton("✅ Уже заказал", callback_data=f"rem|done|{t}")] for t in remaining])

REM_TO_FILE = _data("reminder_to.json")      # кому слать напоминания о заявках (выбирается в «Системном»)

def rem_to() -> set:
    try:
        with open(REM_TO_FILE, encoding="utf-8") as f:
            return set(json.load(f))
    except Exception:
        return {w["id"] for w in BASE_WORKERS.values()}      # по умолчанию Тимофей и Михаил

def rem_recipients() -> list:
    return sorted(uid for uid in rem_to() - load_banned() if not is_guest(uid))

def full_users() -> set:
    return (ADMIN_IDS | STATIC_ALLOWED | load_allowed()) - load_banned()

async def rem_send(app, text: str, ids, prefix: str = "⏰ ", markup=None) -> int:
    n = 0
    for uid in ids:
        try:
            await app.bot.send_message(uid, f"{prefix}{text}", reply_markup=markup)
            n += 1
        except Exception as e:
            print(f"[напоминание] не доставлено {uid}: {e}")
        await asyncio.sleep(0.05)
    return n

async def on_rem_button(q, ctx, d: str):
    task = d.split("|")[-1]
    if task not in TASKS:
        return
    now, st = now_local(), rem_state()
    today = now.date().isoformat()
    day = st.setdefault("done", {}).setdefault(today, {})
    if task in day:
        return await q.answer(f"Уже отмечено: {day[task]}", show_alert=True)
    who = ord_actor(q.from_user)
    day[task] = f"{who} {now:%H:%M}"
    st["done"] = {today: day}                      # старые дни не храним
    rem_save(st)
    schedule_backup()
    left = rem_remaining(now, st)
    text = f"✅ {TASKS[task][0]} заказано — {who}"
    if left and now.weekday() in REMINDERS:
        text += "\n\n" + rem_text(now.weekday(), left)
    await q.edit_message_text(text, reply_markup=rem_kb(left) if left else None)
    await rem_send(ctx.application, f"{TASKS[task][0]} уже заказано — {who}",
                   [u for u in rem_recipients() if u != q.from_user.id], prefix="✅ ")

# ---------- Excel-отчёт за месяц ----------

def build_month_report(ym: str) -> bytes:
    from openpyxl import Workbook
    from openpyxl.styles import Alignment, Font, PatternFill
    y, m = int(ym[:4]), int(ym[5:])
    wb = Workbook()
    head_fill, bold = PatternFill("solid", fgColor="DDEBF7"), Font(bold=True)

    def sheet(title, header, rows, widths, first=False):
        ws = wb.active if first else wb.create_sheet()
        ws.title = title
        ws.append(header)
        for c in ws[1]:
            c.font, c.fill = bold, head_fill
        for r in rows:
            ws.append(r)
            if r and str(r[0]).startswith(("Итого", "ВСЕГО")):
                for c in ws[ws.max_row]:
                    c.font = bold
        for i, w in enumerate(widths):
            ws.column_dimensions[chr(65 + i)].width = w
        ws.freeze_panes = "A2"
        return ws

    in_month = lambda ts: ts[6:10] + "-" + ts[3:5] == ym
    ents = [e for e in prep_entries() if in_month(e["ts"])]
    rows, grand = [], 0.0
    for k, w in BASE_WORKERS.items():
        by = {}
        for e in ents:
            if e["who"] == k:
                by[e["prep"]] = by.get(e["prep"], 0) + e["liters"]
        rows += [[w["name"], p, round(v, 3)] for p, v in sorted(by.items())]
        rows.append([f"Итого {w['name']}", "", round(sum(by.values()), 3)])
        grand += sum(by.values())
    rows.append(["ВСЕГО", "", round(grand, 3)])
    sheet("Выработка", ["Сотрудник", "Заготовка", "Литры"], rows, [22, 40, 10], first=True)
    sheet("Выработка · записи", ["Дата", "Время", "Сотрудник", "Заготовка", "Литры"],
          [[e["ts"][:10], e["ts"][11:16], WORKERS.get(e["who"], {}).get("name", e["who"]), e["prep"], e["liters"]] for e in ents],
          [12, 8, 20, 40, 10])

    hours, rows = load_hours(), []
    for k, w in WORKERS.items():
        ent = month_entries(hours, k, ym)
        rows += [[w["name"], datetime.fromisoformat(dt).strftime("%d.%m.%Y"), h] for dt, h in sorted(ent.items())]
        rows.append([f"Итого {w['name']}", f"× {rate_of(k, ym)} ₽ = {_money(sum(ent.values()) * rate_of(k, ym))}", sum(ent.values())])
    sheet("Часы", ["Сотрудник", "Дата", "Часы"], rows, [22, 28, 10])

    rows = []
    for x in ord_items():
        d = x["done"]
        if in_month(x["ts"]) or (d and in_month(d["ts"])):
            rows.append([x["name"], x["by"], x["ts"][:16], x["src"], d["by"] if d else "", d["ts"][:16] if d else ""])
    sheet("Заказы", ["Позиция", "Добавил", "Когда", "Откуда", "Заказал", "Когда заказано"], rows, [30, 18, 18, 18, 18, 18])
    sheet("Списания", ["Дата", "Позиция", "Количество", "Причина", "Кто", "Списано"],
          [[wo_date(x), x["name"], x["qty"], x.get("reason", ""), x.get("by", ""), "да" if x["done"] else "нет"]
           for x in wo_items() if in_month(wo_date(x))], [12, 30, 12, 30, 18, 10])
    for ws in wb.worksheets:
        for row in ws.iter_rows(min_row=2):
            for c in row:
                c.alignment = Alignment(vertical="top")
    buf = io.BytesIO()
    wb.save(buf)
    return buf.getvalue()

async def send_month_report(app, ym: str, ids, auto: bool = False) -> int:
    data = build_month_report(ym)
    cap = f"📊 {'Отчёт за ' if auto else 'Отчёт: '}{MONTHS_NOM[int(ym[5:]) - 1].lower()} {ym[:4]}: выработка, часы, заказы"
    n = 0
    for uid in ids:
        try:
            await app.bot.send_document(uid, io.BytesIO(data), filename=f"report_{ym}.xlsx", caption=cap)
            n += 1
        except Exception as e:
            print(f"[отчёт] не отправлен {uid}: {e}")
    return n

async def report_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/report — Excel за текущий месяц; /report 2026-11 — за указанный."""
    if update.effective_user.id not in ADMIN_IDS:
        return
    ym = (ctx.args[0] if ctx.args else now_local().strftime("%Y-%m"))
    if not re.fullmatch(r"\d{4}-(0[1-9]|1[0-2])", ym):
        return await update.message.reply_text("Формат: /report или /report 2026-11")
    await send_month_report(ctx.application, ym, [update.effective_user.id])

SEED_PREP_LOG = [   # разово добавленная выработка; повторно не добавляется (проверка по id)
    ("seed-1", "mikhail", "Основа для морса: Клюква", 2),
    ("seed-2", "mikhail", "Основа для морса: Чёрная смородина", 2),
    ("seed-3", "mikhail", "Основа для морса: Малина", 2),
    ("seed-4", "tim", "Основа для морса: Клюква", 2),
]

def seed_prep_log():
    have = _read_text(PREP_LOG)
    for rid, who, prep, liters in SEED_PREP_LOG:
        if f'"{rid}"' not in have:
            prep_log_add({"ts": "22.12.2026 12:00:00", "op": "add", "id": rid, "who": who, "prep": prep, "liters": liters})

VERSION_FILE = _data("notified_version.json")
UPDATE_NOTE = "Обновил меню."

NOTIFY_UPDATE = False      # True — при следующей новой версии бот напишет админам

async def notify_update(app):
    """Один раз на каждую новую версию пишет всем участникам бота, что нужно нажать /start."""
    if _json(_read_text(VERSION_FILE), {}).get("version") == BOT_VERSION:
        return
    _write(VERSION_FILE, json.dumps({"version": BOT_VERSION}))       # метку — до отправки, чтобы не слать дважды
    schedule_backup()
    if not NOTIFY_UPDATE:                                        # тихое обновление: никому не пишем
        return
    n = await rem_send(app, f"Бот обновился.\n{UPDATE_NOTE}\n\nНажми /start, чтобы обновить меню.",
                       sorted(ADMIN_IDS), prefix="🔄 ")      # пока только админам; остальным — после проверки
    print(f"[обновление] сообщение отправлено: {n}")

async def on_webapp_data(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Команды из мини-приложения (см. miniapp/index.html). Все проверки — здесь, на стороне бота."""
    uid, msg = update.effective_user.id, update.effective_message
    if is_guest(uid):
        return
    d = _json(msg.web_app_data.data, {})
    a, reply = d.get("a"), msg.reply_text
    try:
        if a == "order":
            if not section_open(uid):
                return await reply("🔒 Калькулятор заявок закрыт. Открой «⚙️ Системное» и введи пароль.")
            for ch in chunk_lines(order_text(str(d.get("t", ""))).split("\n")):
                await reply(ch)
        elif a == "stat":
            if not prep_can_stat(uid):
                return await reply("Выработка доступна только Михаилу, Тимофею и админам.")
            ym = now_local().strftime("%Y-%m")
            await reply(prep_stat_text(ym, uid), reply_markup=prep_stat_kb(ym, uid))
        elif a == "rec":
            who, liters = maker_key(uid), float(d.get("l") or 0)
            name, node = prep_get(str(d.get("p", "")))
            if not who or node is None or not node.get("track") or not 0 < liters <= 1000:
                return await reply("Не записал: проверь заготовку и объём (записывают только Михаил и Тимофей, только основы для морса).")
            rid = f"{uid}-app-{int(time.time())}"
            label = prep_label(str(d["p"]))
            prep_log_add({"ts": now_local().strftime("%d.%m.%Y %H:%M:%S"), "op": "add", "id": rid,
                          "who": who, "prep": label, "liters": round(liters, 3)})
            await reply(f"✅ Записано: {label} — {ru(liters)} л ({WORKERS[who]['name']})", reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("↩️ Отменить эту запись", callback_data=f"prep|undo1|{rid}")]]))
        elif a == "hours":
            key, h = worker_key(uid), float(d.get("h") or 0)
            if not key:
                return await reply("Часы записывают только Михаил и Тимофей.")
            if not 0 < h <= 24:
                return await reply("Не понял часы: нужно число от 0 до 24.")
            now = now_local()
            date_iso = effective_date(now).isoformat()
            cur = load_hours().get(key, {}).get(date_iso, {}).get("hours")
            if cur:
                return await reply(f"На {_fmt_date(date_iso)} уже записано {ru(cur)} ч. Изменить можно в «⏱ Учёт часов».")
            set_hours(key, uid, date_iso, h, "set", f"app:{h}")
            await reply(_saved_text(key, date_iso, h, now))
    except Exception as e:
        print(f"[приложение] ошибка {a}: {e}")
        await reply("Что-то пошло не так, попробуй ещё раз.")

def _prev_month(now: datetime) -> str:
    return (now.replace(day=1) - timedelta(days=1)).strftime("%Y-%m")

async def reminder_loop(app):
    while True:
        try:
            now, st = now_local(), rem_state()
            r = REMINDERS.get(now.weekday())
            if r and now.hour in range(REM_START, max(TASKS[t][1] for t in r[1]), REM_STEP):
                key = f"{now.date().isoformat()}-{now.hour}"
                if st.get("last") != key:
                    st["last"] = key                                   # сначала метка — чтобы не продублировать после перезапуска
                    rem_save(st)
                    left = rem_remaining(now, st)
                    if left:
                        await rem_send(app, rem_text(now.weekday(), left), rem_recipients(), markup=rem_kb(left))
            if now.day <= 3 and now.hour >= 9 and st.get("report") != _prev_month(now):
                st = rem_state()
                st["report"] = _prev_month(now)                        # 1-го числа — Excel за прошедший месяц админам
                rem_save(st)
                await send_month_report(app, st["report"], sorted(ADMIN_IDS), auto=True)
        except Exception as e:
            print(f"[напоминание] ошибка: {e}")
        await asyncio.sleep(30)

async def remind_test_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id not in ADMIN_IDS:
        return
    for wd, (_, full) in REMINDERS.items():
        await rem_send(ctx.application, rem_text(wd, full), [update.effective_user.id], markup=rem_kb(full))
    await update.message.reply_text(f"Выше пример напоминаний (кнопки в тесте не отмечают заказ). Получатели: {len(rem_recipients())} чел. "
                                    f"Время — {WORK_TZ}, сейчас {now_local().strftime('%a %H:%M')}.")

# ---------- алкоголь: вино и крепкое (alcohol.json) ----------
# Узел с "items" — подраздел, узел с "entries" — список позиций (у вина: name, sugar, country, region, grapes, supplier).

ALC_FILE = "alcohol.json"
ALC = {}
_alc_mtime = 0.0

def refresh_alc():
    global ALC, _alc_mtime
    try:
        mtime = os.path.getmtime(ALC_FILE)
        if mtime == _alc_mtime:
            return
        _alc_mtime = mtime
        with open(ALC_FILE, encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            ALC = data
    except Exception as e:
        print(f"[алкоголь] ошибка в {ALC_FILE}: {e}")

refresh_alc()

def alc_get(path: str):
    name, node = "Алкоголь", {"items": ALC}
    try:
        for i in ([] if path == "-" else path.split(".")):
            name = list(node["items"])[int(i)]
            node = node["items"][name]
    except (KeyError, IndexError, ValueError):
        return None, None
    return name, node

def alc_count(node: dict) -> int:
    return len(node.get("entries", [])) + sum(alc_count(c) for c in (node.get("items") or {}).values())

def alc_kb(path: str, node: dict):
    rows = [[InlineKeyboardButton(f"{c.get('emoji', '🍷')} {n} · {alc_count(c)}", callback_data=f"alc|o|{i if path == '-' else f'{path}.{i}'}")]
            for i, (n, c) in enumerate((node.get("items") or {}).items())]
    if path != "-":
        back = f"alc|o|{path.rsplit('.', 1)[0]}" if "." in path else ("bar|home" if is_guest(_cur_uid.get()) else "alc|o|-")
        rows.append([InlineKeyboardButton("← Назад", callback_data=back)])
    return InlineKeyboardMarkup(rows)

def alc_rev_line(e: dict, rv: dict) -> str:
    """«📋 12.12 в ревизию сдали 0,65 л» — по последней ревизии, где эта позиция есть."""
    for sid in sorted(rv.get("sessions", {}), reverse=True):
        sess = rv["sessions"][sid]
        for cand in (e["name"], e.get("rev"), resolve(e["name"])):
            k = find_existing(sess.get("items", {}), cand) if cand else None
            if k:
                return f"   📋 {str(sess.get('started_at', ''))[:5]} в ревизию сдали {ru(sess['items'][k]['volume_l'])} л"
    return ""

def alc_entry_text(e: dict, rv: dict = None, supplier: bool = True) -> str:
    where = ", ".join(x for x in (e.get("country"), e.get("region")) if x)
    meta = " · ".join(x for x in (e.get("sugar"), where, e.get("grapes")) if x)
    lines = [f"• <b>{_hesc(e['name'])}</b>"]
    if meta:
        lines.append("   " + _hesc(meta))
    if e.get("price") is not None:
        lines.append("   💰 " + f"{e['price']} ₽" + (f" за {e['per']}" if e.get("per") else ""))
    if supplier and e.get("supplier"):
        lines.append("   Поставщик: " + _hesc(e["supplier"]))
    if rv is not None and alc_rev_line(e, rv):
        lines.append(alc_rev_line(e, rv))
    return "\n".join(lines)

def alc_text(name: str, node: dict, stock: bool = True) -> str:
    rv = load_revisions() if stock else None
    return f"{node.get('emoji', '🍷')} <b>{_hesc(name)}</b>\n\n" + "\n\n".join(alc_entry_text(e, rv, supplier=stock) for e in node.get("entries", []))

async def open_alc(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    refresh_alc()
    ctx.user_data.pop("mode", None)
    await update.message.reply_text("🍷 Алкоголь. Выбери раздел 👇", reply_markup=alc_kb("-", {"items": ALC}))

async def on_alc_button(q, ctx, d: str):
    refresh_alc()
    ctx.user_data.pop("mode", None)
    path = d.split("|")[-1]
    name, node = alc_get(path)
    if node is None:
        return await q.edit_message_text("Такого раздела больше нет.", reply_markup=alc_kb("-", {"items": ALC}))
    if node.get("items"):
        title = "🍷 Алкоголь. Выбери раздел 👇" if path == "-" else f"{node.get('emoji', '🍷')} {name}. Выбери 👇"
        return await q.edit_message_text(title, reply_markup=alc_kb(path, node))
    await q.edit_message_text(alc_text(name, node, stock=not is_guest(q.from_user.id)), parse_mode="HTML", reply_markup=alc_kb(path, {}))

# ---------- «Нужно заказать» ----------
ORDER_LOG = _data("to_order.jsonl")     # журнал: добавили / заказали / убрали (только дописывается)

def ord_actor(user) -> str:
    k = worker_key(user.id)
    return WORKERS[k]["name"] if k else (re.sub(r"[ㅤ\s]+", " ", user.full_name or "").strip() or str(user.id))

def ord_log(entry: dict):
    entry["ts"] = now_local().strftime("%d.%m.%Y %H:%M:%S")
    with open(ORDER_LOG, "a", encoding="utf-8") as f:
        f.write(json.dumps(entry, ensure_ascii=False) + "\n")
        f.flush()
        os.fsync(f.fileno())
    schedule_backup()

def ord_items() -> list:
    items = {}
    for ln in _read_text(ORDER_LOG).splitlines():
        e = _json(ln, {})
        op, i = e.get("op"), e.get("id")
        if op == "add" and i and e.get("name"):
            items[i] = {"id": i, "name": e["name"], "by": e.get("by", ""), "ts": e["ts"], "src": e.get("src", ""), "done": None}
        elif op == "ord" and i in items:
            items[i]["done"] = {"by": e.get("by", ""), "ts": e["ts"]}
        elif op == "unord" and i in items:
            items[i]["done"] = None
        elif op == "del":
            items.pop(i, None)
    return sorted(items.values(), key=lambda x: (x["done"] is not None, _hours_key(x)))

def ord_add(names, user, src: str = "") -> list:
    """Добавляет позиции, которых ещё нет в списке (не заказанных). Возвращает, что добавлено."""
    have = {x["name"].lower() for x in ord_items() if not x["done"]}
    added = []
    for n in names:
        n = n.strip()
        if n and n.lower() not in have:
            ord_log({"op": "add", "id": os.urandom(3).hex(), "name": n, "by": ord_actor(user), "src": src})
            have.add(n.lower())
            added.append(n)
    return added

def ord_view():
    items = ord_items()
    left = sum(1 for x in items if not x["done"])
    lines = [f"🛒 Нужно заказать · осталось {left}" if items else "🛒 Нужно заказать", ""]
    for x in items:
        d = x["done"]
        who = f"заказал {d['by']} {d['ts'][:5]}" if d else f"добавил {x['by']} {x['ts'][:5]}" + (f" ({x['src']})" if x["src"] else "")
        lines.append(f"{'✅' if d else '⬜'} {x['name']} · {who}")
    if not items:
        lines.append("Список пуст.")
    lines += ["", "Нажми на позицию, чтобы отметить «заказали» (ещё раз — вернуть)."] if items else []
    rows = [[InlineKeyboardButton(("✅ " if x["done"] else "⬜ ") + x["name"][:40], callback_data=f"ord|t|{x['id']}"),
             InlineKeyboardButton("🗑", callback_data=f"ord|x|{x['id']}")] for x in items]
    rows.append([InlineKeyboardButton("➕ Добавить", callback_data="ord|new")])
    if any(x["done"] for x in items):
        rows.append([InlineKeyboardButton("🧹 Убрать заказанные", callback_data="ord|clr")])
    return "\n".join(lines), InlineKeyboardMarkup(rows)

async def open_orders(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data.pop("mode", None)
    text, kb = ord_view()
    await update.message.reply_text(text, reply_markup=kb)

def ord_pick_names(cname: str) -> list:
    c = COCKTAILS[cname]
    names = [i["name"] for i in c["ingredients"]]
    return names + [i["name"] for i in c.get("serving", []) if i["name"] not in names and str(i.get("amount")) != "гарниш"]

def ord_pick_kb(ci: int):
    cname = list(COCKTAILS)[ci]
    pending = {x["name"].lower() for x in ord_items() if not x["done"]}
    rows = [[InlineKeyboardButton(("✅ " if n.lower() in pending else "➕ ") + n[:45], callback_data=f"ord|ad|{ci}|{j}")]
            for j, n in enumerate(ord_pick_names(cname))]
    rows.append([InlineKeyboardButton("Готово", callback_data=f"ord|dn|{ci}")])
    return InlineKeyboardMarkup(rows)

async def on_ord_button(q, ctx, d: str):
    ctx.user_data.pop("mode", None)
    p = d.split("|")
    act, user = p[1], q.from_user
    if act in ("pk", "ad", "dn"):
        try:
            ci = int(p[2])
            cname = list(COCKTAILS)[ci]
        except (ValueError, IndexError):
            return await q.edit_message_text("Этого коктейля уже нет.")
        if act == "pk":
            return await q.edit_message_text(f"Что заканчивается из «{cname}»? Нажми — позиция уйдёт в «🛒 Нужно заказать».",
                                             reply_markup=ord_pick_kb(ci))
        if act == "dn":
            kb = InlineKeyboardMarkup([[InlineKeyboardButton("⚠️ Что-то заканчивается?", callback_data=f"ord|pk|{ci}")]]
                                      + list(list_kb("calc").inline_keyboard))
            return await q.edit_message_text(f"Можно ввести другой объём для «{cname}» или выбрать другой коктейль.", reply_markup=kb)
        name = ord_pick_names(cname)[int(p[3])]
        if not ord_add([name], user, cname):
            return await q.answer("Уже в списке", show_alert=False)
        await q.edit_message_reply_markup(reply_markup=ord_pick_kb(ci))
        return await notify_order(ctx, [name], user)
    if act == "new":
        ctx.user_data["mode"] = "ord_add"
        return await q.message.reply_text("Напиши, что нужно заказать. Каждая позиция с новой строки.")
    if act == "t":
        x = next((i for i in ord_items() if i["id"] == p[2]), None)
        if x:
            ord_log({"op": "unord" if x["done"] else "ord", "id": x["id"], "by": ord_actor(user)})
    elif act == "x":
        ord_log({"op": "del", "id": p[2], "by": ord_actor(user)})
    elif act == "clr":
        for x in ord_items():
            if x["done"]:
                ord_log({"op": "del", "id": x["id"], "by": ord_actor(user)})
    text, kb = ord_view()
    await q.edit_message_text(text, reply_markup=kb)

async def on_ord_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE, text: str):
    names = [LIST_MARK_RE.sub("", ln).strip() for ln in text.splitlines()]
    added = ord_add([n for n in names if n], update.effective_user)
    ctx.user_data.pop("mode", None)
    view, kb = ord_view()
    if added:
        await notify_order(ctx, added, update.effective_user)
    await update.message.reply_text((f"➕ Добавлено: {', '.join(added)}\n\n" if added else "Эти позиции уже в списке.\n\n") + view, reply_markup=kb)

# ---------- Системное → «Заявки настойки» (только админы) ----------
# Заявки ресторанов на настойки: открытые и закрытые, отметки «Поставлена» и «Упакована».

INF_ORD_LOG = _data("inf_orders.jsonl")          # журнал заявок (только дописывается)
IO_RESTAURANTS = ["БМСК", "ПСК", "Воскрес"]

def io_log(e: dict):
    e["ts"] = now_local().strftime("%d.%m.%Y %H:%M:%S")
    with open(INF_ORD_LOG, "a", encoding="utf-8") as f:
        f.write(json.dumps(e, ensure_ascii=False) + "\n")
        f.flush()
        os.fsync(f.fileno())
    schedule_backup()

def io_orders(closed: bool = None) -> list:
    od = {}
    for ln in _read_text(INF_ORD_LOG).splitlines():
        e = _json(ln, {})
        op, i = e.get("op"), e.get("id")
        if op == "new" and i:
            od[i] = {"id": i, "rest": e["rest"], "ts": e["ts"], "by": e.get("by", ""), "items": e["items"],
                     "flags": {}, "closed": False}
        elif op == "iflag" and i in od:
            od[i]["flags"].setdefault(int(e["i"]), {})[e["f"]] = bool(e["v"])
        elif op == "flag" and i in od:                       # старый формат: отметка на всю заявку
            for k in range(len(od[i]["items"])):
                od[i]["flags"].setdefault(k, {})[e["f"]] = bool(e["v"])
        elif op == "close" and i in od:
            od[i]["closed"] = bool(e["v"])
        elif op == "del":
            od.pop(i, None)
    out = sorted(od.values(), key=_hours_key)
    return out if closed is None else [o for o in out if o["closed"] == closed]

def io_progress(o: dict):
    n = len(o["items"])
    return (sum(1 for k in range(n) if o["flags"].get(k, {}).get("set")),
            sum(1 for k in range(n) if o["flags"].get(k, {}).get("pack")), n)

def io_total(o: dict) -> float:
    return round(sum(l for _, l in o["items"]), 3)

def io_label(f: dict) -> str:
    return "📦 упакована" if f.get("pack") else ("📌 поставлена" if f.get("set") else "⬜ не начата")

def io_text(o: dict) -> str:
    st, pk, n = io_progress(o)
    return "\n".join([f"📋 {o['rest']} · заявка от {o['ts'][:5]}"] + ([f"добавил: {o['by']}"] if o["by"] else []) + [
        "", f"Всего: {ru(io_total(o))} л · позиций: {n}", f"Поставлено {st}/{n} · упаковано {pk}/{n}", "",
        "⬜ не начата · 📌 поставлена · 📦 упакована"])

def io_kb(o: dict):
    i, back = o["id"], "closed" if o["closed"] else "open"
    st, pk, n = io_progress(o)
    rows = [[InlineKeyboardButton(f"{io_label(o['flags'].get(k, {}))[0]} {name} · {ru(l)} л", callback_data=f"io|pos|{i}|{k}")]
            for k, (name, l) in enumerate(o["items"])]
    rows += [[InlineKeyboardButton("📌 Все поставлены", callback_data=f"io|all|{i}|set"),
              InlineKeyboardButton("📦 Все упакованы", callback_data=f"io|all|{i}|pack")],
             [InlineKeyboardButton("🧮 Ингредиенты", callback_data=f"io|ing|{i}")],
             [InlineKeyboardButton("↩️ Открыть снова" if o["closed"] else ("🔒 Закрыть заявку ✅" if pk == n else "🔒 Закрыть заявку"), callback_data=f"io|c|{i}"),
              InlineKeyboardButton("🗑 Удалить", callback_data=f"io|del|{i}")],
             [InlineKeyboardButton("← К списку", callback_data=f"io|l|{back}")]]
    return InlineKeyboardMarkup(rows)

def io_home():
    n_open, n_closed = len(io_orders(False)), len(io_orders(True))
    return "📋 Заявки настойки", InlineKeyboardMarkup([
        [InlineKeyboardButton(f"📂 Открытые · {n_open}", callback_data="io|l|open"),
         InlineKeyboardButton(f"🗄 Закрытые · {n_closed}", callback_data="io|l|closed")],
        [InlineKeyboardButton("➕ Новая заявка", callback_data="io|new")],
        [InlineKeyboardButton("← Назад", callback_data="prod|home")]])

def io_parse(text: str):
    accepted, problems = {}, []
    for line in text.splitlines():
        clean = LIST_MARK_RE.sub("", line).strip().rstrip(" .,;")
        if not clean:
            continue
        parsed = parse_item(clean)
        if not parsed or parsed[1] <= 0:
            problems.append(f"• {line.strip()} — не понял (нужны название и литры)")
            continue
        found = order_match(parsed[0])
        if len(found) != 1:
            problems.append(f"• {line.strip()} — " + ("уточни: " + " или ".join(found) if found else "нет такой настойки в каталоге"))
        else:
            accepted[found[0]] = accepted.get(found[0], 0) + parsed[1]
    return accepted, problems

async def on_io_button(q, ctx, d: str):
    if q.from_user.id not in ADMIN_IDS:
        return await q.answer("🔒 " + DENY_TEXT, show_alert=True)
    ctx.user_data.pop("mode", None)
    p = d.split("|")
    act, arg = p[1], (p[2] if len(p) > 2 else "")
    if act == "home":
        t, kb = io_home()
        return await q.edit_message_text(t, reply_markup=kb)
    if act == "l":
        closed = arg == "closed"
        orders = io_orders(closed)
        ready = lambda o: io_progress(o)[1] == io_progress(o)[2]
        orders = orders[::-1] if closed else sorted(orders, key=lambda o: not ready(o))     # готовые к отправке — первыми
        rows = [[InlineKeyboardButton(f"{'✅ ' if not closed and ready(o) else ''}{o['rest']} · {o['ts'][:5]} · {ru(io_total(o))} л · 📌{io_progress(o)[0]}/{io_progress(o)[2]} 📦{io_progress(o)[1]}/{io_progress(o)[2]}",
                                      callback_data=f"io|o|{o['id']}")] for o in orders]
        rows.append([InlineKeyboardButton("← Назад", callback_data="io|home")])
        head = ("🗄 Закрытые заявки" if closed else "📂 Открытые заявки") + "\n📌 поставлена · 📦 упакована"
        return await q.edit_message_text(head if orders else head + "\n\nПока пусто.", reply_markup=InlineKeyboardMarkup(rows))
    if act == "new":
        rows = [[InlineKeyboardButton(r, callback_data=f"io|r|{i}") for i, r in enumerate(IO_RESTAURANTS)],
                [InlineKeyboardButton("✍️ Другой ресторан", callback_data="io|r|x")],
                [InlineKeyboardButton("← Назад", callback_data="io|home")]]
        return await q.edit_message_text("Для какого ресторана заявка?", reply_markup=InlineKeyboardMarkup(rows))
    if act == "r":
        if arg == "x":
            ctx.user_data["mode"] = "io_rest"
            return await q.message.reply_text("Напиши название ресторана:")
        ctx.user_data.update(mode="io_items", io_rest=IO_RESTAURANTS[int(arg)])
        return await q.message.reply_text(f"Заявка «{IO_RESTAURANTS[int(arg)]}». Пришли настойки: каждая с новой строки и литры.\n\nМалина на джине 6\nлимончелло 5")
    o = next((x for x in io_orders() if x["id"] == arg), None)
    if o is None:
        t, kb = io_home()
        return await q.edit_message_text("Такой заявки уже нет.\n\n" + t, reply_markup=kb)
    if act == "pos":
        k = int(p[3])
        if k >= len(o["items"]):
            return
        name, liters = o["items"][k]
        refresh_infusions()
        body = (inf_recipe_text(name, liters) if INFUSIONS.get(name, {}).get("ingredients")
                else f"«{name}» — {ru(liters)} л\nСостав не заполнен.")
        return await q.edit_message_text(
            f"{body}\n\n{o['rest']} · сейчас: {io_label(o['flags'].get(k, {}))}", reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("📌 Поставлена", callback_data=f"io|st|{arg}|{k}|set"),
                  InlineKeyboardButton("📦 Упакована", callback_data=f"io|st|{arg}|{k}|pack")],
                 [InlineKeyboardButton("⬜ Не начата", callback_data=f"io|st|{arg}|{k}|none")],
                 [InlineKeyboardButton("← К заявке", callback_data=f"io|o|{arg}")]]))
    if act == "st":
        k = int(p[3])
        for flag, value in (("set", p[4] in ("set", "pack")), ("pack", p[4] == "pack")):
            io_log({"op": "iflag", "id": arg, "i": k, "f": flag, "v": value, "by": ord_actor(q.from_user)})
    elif act == "if" and len(p) > 4 and p[4] == "cyc":
        k = int(p[3])
        f = o["flags"].get(k, {})
        s0, p0 = bool(f.get("set")), bool(f.get("pack"))
        ns, np_ = (True, False) if not s0 and not p0 else ((True, True) if s0 and not p0 else (False, False))
        io_log({"op": "iflag", "id": arg, "i": k, "f": "set", "v": ns, "by": ord_actor(q.from_user)})
        io_log({"op": "iflag", "id": arg, "i": k, "f": "pack", "v": np_, "by": ord_actor(q.from_user)})
    elif act == "if" and len(p) > 4 and p[4] in ("set", "pack"):
        k = int(p[3])
        io_log({"op": "iflag", "id": arg, "i": k, "f": p[4], "v": not o["flags"].get(k, {}).get(p[4], False), "by": ord_actor(q.from_user)})
    elif act == "all" and p[3] in ("set", "pack"):
        every = all(o["flags"].get(k, {}).get(p[3]) for k in range(len(o["items"])))
        for k in range(len(o["items"])):
            io_log({"op": "iflag", "id": arg, "i": k, "f": p[3], "v": not every, "by": ord_actor(q.from_user)})
    elif act == "c":
        io_log({"op": "close", "id": arg, "v": not o["closed"], "by": ord_actor(q.from_user)})
    elif act == "del":
        return await q.edit_message_text(f"Удалить заявку {o['rest']} от {o['ts'][:5]}?", reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("Да, удалить", callback_data=f"io|delyes|{arg}"), InlineKeyboardButton("Отмена", callback_data=f"io|o|{arg}")]]))
    elif act == "delyes":
        io_log({"op": "del", "id": arg, "by": ord_actor(q.from_user)})
        t, kb = io_home()
        return await q.edit_message_text("🗑 Заявка удалена.\n\n" + t, reply_markup=kb)
    elif act == "ing":
        text = order_text("\n".join(f"{n} {ru(l)}" for n, l in o["items"]))
        for ch in chunk_lines(text.split("\n")):
            await q.message.reply_text(ch)
        return
    o = next((x for x in io_orders() if x["id"] == arg), o)
    await q.edit_message_text(io_text(o), reply_markup=io_kb(o))

async def on_io_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE, text: str):
    if update.effective_user.id not in ADMIN_IDS:
        ctx.user_data.pop("mode", None)
        return
    if ctx.user_data.get("mode") == "io_rest":
        if not 2 <= len(text) <= 30:
            return await update.message.reply_text("Название от 2 до 30 символов. Напиши ещё раз.")
        ctx.user_data.update(mode="io_items", io_rest=text)
        return await update.message.reply_text(f"Заявка «{text}». Пришли настойки: каждая с новой строки и литры.")
    ctx.user_data.pop("mode", None)
    await order_flow(update.message, ctx, text, "io", {"rest": ctx.user_data.get("io_rest", "?"), "by": ord_actor(update.effective_user)})

# ---------- Системное → «👥 Участники» (только админы) ----------
BAN_FILE = _data("banned.json")

def load_banned() -> set:
    try:
        with open(BAN_FILE, encoding="utf-8") as f:
            return set(json.load(f))
    except Exception:
        return set()

def save_banned(ids: set):
    tmp = BAN_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(sorted(ids), f)
    os.replace(tmp, BAN_FILE)
    schedule_backup()

def _last_seen() -> dict:
    seen = {}
    for ln in _read_text(ACTIVITY_FILE).splitlines():
        e = _json(ln, {})
        if e.get("uid"):
            seen[int(e["uid"])] = e
    return seen

def role_of(uid: int) -> str:
    if uid in ADMIN_IDS:
        return "👑 админ"
    if uid in load_banned():
        return "🚫 заблокирован"
    if uid in STATIC_ALLOWED or uid in load_allowed():
        return "✅ полный доступ"
    if uid in load_guests():
        return "👤 гость"
    return "⏳ без доступа"

def _participants() -> list:
    refresh_workers()
    seen = _last_seen()
    ids = set(ADMIN_IDS) | set(STATIC_ALLOWED) | load_allowed() | load_guests() | load_banned()
    ids |= {w["id"] for w in WORKERS.values() if w.get("id")}
    order = {"👑": 0, "✅": 1, "👤": 2, "⏳": 3, "🚫": 4}
    out = []
    for uid in ids:
        wk = next((w for w in WORKERS.values() if w.get("id") == uid), None)
        name = (wk or {}).get("name") or seen.get(uid, {}).get("name") or str(uid)
        out.append((uid, name, role_of(uid)))
    return sorted(out, key=lambda x: (order.get(x[2][:2].strip(), 9), x[1].casefold()))

def usr_home():
    rows = [[InlineKeyboardButton(f"{r} {n}", callback_data=f"usr|p|{u}")] for u, n, r in _participants()]
    rows.append([InlineKeyboardButton("← Назад", callback_data="inf|menu")])
    return f"👥 Участники · {len(rows) - 1}", InlineKeyboardMarkup(rows)

def usr_card(uid: int):
    refresh_workers()
    seen = _last_seen().get(uid, {})
    wk = next((w for w in WORKERS.values() if w.get("id") == uid), None)
    name = (wk or {}).get("name") or seen.get("name") or str(uid)
    lines = [f"👤 {name}", f"ID: {uid}", f"Роль: {role_of(uid)}"]
    if wk:
        lines.append(f"Должность: {wk.get('position') or '—'} · ставка {rate_of(next(k for k, w in WORKERS.items() if w is wk))} ₽/ч")
    if seen:
        lines.append(f"Последнее действие: {str(seen.get('ts', ''))[5:16]} · {str(seen.get('text', ''))[:50]}")
    rows = [[InlineKeyboardButton("📜 Действия", callback_data=f"usr|log|{uid}"),
             InlineKeyboardButton("✉️ Написать от имени бота", callback_data=f"usr|say|{uid}")],
            [InlineKeyboardButton("👤 Профиль Telegram", url=f"tg://user?id={uid}")]]
    if uid not in ADMIN_IDS:
        rows.append([InlineKeyboardButton("✅ Полный доступ", callback_data=f"usr|role|{uid}|full"),
                     InlineKeyboardButton("👤 Гость", callback_data=f"usr|role|{uid}|guest")])
        rows.append([InlineKeyboardButton("✅ Разбанить" if uid in load_banned() else "🚫 Забанить",
                                          callback_data=f"usr|ban|{uid}")])
    rows.append([InlineKeyboardButton("← Участники", callback_data="usr|home")])
    return "\n".join(lines), InlineKeyboardMarkup(rows)

async def on_usr_button(q, ctx, d: str):
    if q.from_user.id not in ADMIN_IDS:
        return await q.answer("🔒 " + DENY_TEXT, show_alert=True)
    ctx.user_data.pop("mode", None)
    p = d.split("|")
    act, arg = p[1], (p[2] if len(p) > 2 else "")
    if act == "home":
        t, kb = usr_home()
        return await q.edit_message_text(t, reply_markup=kb)
    if not arg.lstrip("-").isdigit():
        return
    uid = int(arg)
    if act == "role" and uid not in ADMIN_IDS and uid not in STATIC_ALLOWED:
        set_level(uid, "full" if p[3] == "full" else "guest")
    elif act == "ban" and uid not in ADMIN_IDS:
        bans = load_banned()
        bans.symmetric_difference_update({uid})
        save_banned(bans)
    elif act == "log":
        rows = [e for e in (_json(ln, {}) for ln in _read_text(ACTIVITY_FILE).splitlines()) if e.get("uid") == uid][-20:]
        body = "\n".join(f"{str(e.get('ts', ''))[5:16]} · {e.get('kind', '')} · {str(e.get('text', ''))[:60]}" for e in rows) or "Действий нет."
        return await q.edit_message_text(f"📜 Действия · {uid}\n\n{body}", reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("← Назад", callback_data=f"usr|p|{uid}")]]))
    elif act == "say":
        ctx.user_data.update(mode="adm_say", say_uid=uid)
        return await q.message.reply_text(f"✉️ Напиши текст. Он уйдёт пользователю {uid} от имени бота.")
    t, kb = usr_card(uid)
    await q.edit_message_text(t, reply_markup=kb)

# ---------- бланки заявок: склад, цех, пиво ----------
FORMS_FILE = _data("order_forms.json")       # {"stock": {"items": [...], "last": {...}}, ...}
FORM_NAMES = {"stock": "📦 Склад", "shop": "🏭 Цех", "beer": "🍺 Пиво"}
FORM_SEED = {"stock": ["Молоко 3,2 %", "Кола стекло", "Тоник", "Сок яблоко"]}
FORM_QUICK = ["1", "2", "3", "4", "6", "12", "24"]

def forms_load() -> dict:
    d = _json(_read_text(FORMS_FILE), {})
    for k in FORM_NAMES:
        d.setdefault(k, {"items": list(FORM_SEED.get(k, [])), "last": {}})
    return d

def forms_save(d: dict):
    _write(FORMS_FILE, json.dumps(d, ensure_ascii=False, indent=1))
    schedule_backup()

def forms_home():
    return "📝 Бланки заявок. Куда заказываем?", InlineKeyboardMarkup(
        [[InlineKeyboardButton(n, callback_data=f"frm|open|{k}") for k, n in FORM_NAMES.items()]])

def form_card(k: str, uid: int):
    items = forms_load()[k]["items"]
    lines = [f"{FORM_NAMES[k]} · бланк, позиций: {len(items)}", ""] + ([f"• {i}" for i in items] or ["Бланк пока пустой."])
    rows = [[InlineKeyboardButton("✍️ Заполнить заявку", callback_data=f"frm|fill|{k}")]] if items else []
    if uid in ADMIN_IDS:
        rows.append([InlineKeyboardButton("✏️ Редактировать бланк", callback_data=f"frm|edit|{k}")])
    rows.append([InlineKeyboardButton("← Назад", callback_data="frm|home")])
    return "\n".join(lines), InlineKeyboardMarkup(rows)

def form_question(st: dict):
    i, name = st["i"], st["items"][st["i"]]
    last = st["last"].get(name)
    text = f"{FORM_NAMES[st['k']]} · {i + 1} из {len(st['items'])}\n\n{name}\n\nСколько? Нажми число или напиши своё."
    if name in st["vals"]:
        text += f"\nСейчас: {st['vals'][name]}"
    rows = [[InlineKeyboardButton(v, callback_data=f"frm|q|{i}|{v}") for v in FORM_QUICK]]
    if last:
        rows.append([InlineKeyboardButton(f"🔁 Как в прошлый раз: {last[:20]}", callback_data=f"frm|last|{i}")])
    rows.append(([InlineKeyboardButton("⬅️ Назад", callback_data=f"frm|back|{i}")] if i else [])
                + [InlineKeyboardButton("⏭ Не нужно", callback_data=f"frm|skip|{i}")])
    rows.append([InlineKeyboardButton("✅ Закончить", callback_data="frm|end")])
    return text, InlineKeyboardMarkup(rows)

async def form_finish(message, ctx):
    st = ctx.user_data.pop("frm", None)
    ctx.user_data.pop("mode", None)
    if not st:
        return
    k = st["k"]
    lines = [f"{n} - {st['vals'][n]}" for n in st["items"] if n in st["vals"]] + st["extra"]
    if not lines:
        return await message.reply_text("Ничего не выбрано, заявка пустая.")
    d = forms_load()
    d[k]["last"].update(st["vals"])
    forms_save(d)
    await message.reply_text("Готовая заявка. Нажми на текст, чтобы скопировать 👇")
    await message.reply_text(f"<pre>{_hesc(chr(10).join(lines))}</pre>", parse_mode="HTML", reply_markup=InlineKeyboardMarkup(
        [[InlineKeyboardButton(f"✅ Уже заказал: {FORM_NAMES[k]}", callback_data=f"rem|done|{k}")],
         [InlineKeyboardButton("✍️ Заполнить заново", callback_data=f"frm|fill|{k}")]]))

async def form_step(message, ctx, edit=None):
    """Следующий вопрос или итог."""
    st = ctx.user_data["frm"]
    if st["i"] >= len(st["items"]):
        ctx.user_data["mode"] = "frm_fill"          # можно дописать то, чего нет в бланке
        text = "Бланк пройден. Если нужно что-то ещё, напиши (например: Лёд - 5). Или заверши."
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("✅ Показать заявку", callback_data="frm|end")],
                                   [InlineKeyboardButton("⬅️ Назад", callback_data=f"frm|back|{st['i']}")]])
    else:
        ctx.user_data["mode"] = "frm_fill"
        text, kb = form_question(st)
    if edit:
        await edit.edit_message_text(text, reply_markup=kb)
    else:
        await message.reply_text(text, reply_markup=kb)

async def on_form_button(q, ctx, d: str):
    p = d.split("|")
    act = p[1]
    if act == "home":
        ctx.user_data.pop("mode", None)
        t, kb = forms_home()
        return await q.edit_message_text(t, reply_markup=kb)
    if act in ("open", "fill", "edit"):
        k = p[2]
        if k not in FORM_NAMES:
            return
        ctx.user_data.pop("mode", None)
        if act == "open":
            t, kb = form_card(k, q.from_user.id)
            return await q.edit_message_text(t, reply_markup=kb)
        data = forms_load()[k]
        if act == "edit":
            if q.from_user.id not in ADMIN_IDS:
                return await q.answer("🔒 " + DENY_TEXT, show_alert=True)
            ctx.user_data.update(mode="frm_edit", frm_key=k)
            body = "\n".join(data["items"]) or "Молоко 3,2 %\nТоник"
            return await q.message.reply_text(
                f"✏️ {FORM_NAMES[k]}: пришли весь список позиций, каждая с новой строки. Текущий можно скопировать:\n\n<pre>{_hesc(body)}</pre>",
                parse_mode="HTML")
        if not data["items"]:
            return await q.message.reply_text("Бланк пока пустой, его заполняет админ.")
        ctx.user_data["frm"] = {"k": k, "i": 0, "items": data["items"], "last": data["last"], "vals": {}, "extra": []}
        return await form_step(q.message, ctx)
    st = ctx.user_data.get("frm")
    if not st:
        return await q.edit_message_text("Эта заявка уже закрыта. Открой «📝 Бланки заявок».")
    if act == "end":
        return await form_finish(q.message, ctx)
    i = int(p[2])
    if act == "back":
        st["i"] = max(0, i - 1)
    else:
        if i != st["i"] or i >= len(st["items"]):
            return                                   # повторное нажатие на старый вопрос
        name = st["items"][i]
        if act == "q":
            st["vals"][name] = p[3]
        elif act == "last":
            st["vals"][name] = st["last"].get(name, "")
        elif act == "skip":
            st["vals"].pop(name, None)
        st["i"] = i + 1
    await form_step(q.message, ctx, edit=q)

async def on_form_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE, text: str):
    if ctx.user_data.get("mode") == "frm_edit":
        k = ctx.user_data.get("frm_key")
        if update.effective_user.id not in ADMIN_IDS or k not in FORM_NAMES:
            ctx.user_data.pop("mode", None)
            return
        items = [re.sub(r"\s+[-—–]\s*\d+([.,]\d+)?$", "", LIST_MARK_RE.sub("", ln).strip()) for ln in text.splitlines()]
        items = list(dict.fromkeys(i for i in items if i))
        if not items:
            return await update.message.reply_text("Список пустой, бланк не изменил.")
        d = forms_load()
        d[k]["items"] = items
        forms_save(d)
        ctx.user_data.pop("mode", None)
        t, kb = form_card(k, update.effective_user.id)
        return await update.message.reply_text("✅ Бланк сохранён.\n\n" + t, reply_markup=kb)
    st = ctx.user_data.get("frm")
    if not st:
        ctx.user_data.pop("mode", None)
        return
    if st["i"] >= len(st["items"]):
        st["extra"] += [ln.strip() for ln in text.splitlines() if ln.strip()]
        return await update.message.reply_text("➕ Добавил.", reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("✅ Показать заявку", callback_data="frm|end")]]))
    name = st["items"][st["i"]]
    if text in ("0", "-"):
        st["vals"].pop(name, None)
    else:
        st["vals"][name] = text[:30]
    st["i"] += 1
    await form_step(update.message, ctx)

def prod_kb():
    return InlineKeyboardMarkup([[InlineKeyboardButton(BTN_ADM_INF, callback_data="prod|inf")],
                                 [InlineKeyboardButton(BTN_ADM_CALC, callback_data="prod|calc")],
                                 [InlineKeyboardButton(BTN_ADM_IO, callback_data="prod|io")]])

async def on_prod_button(q, ctx, d: str):
    if q.from_user.id not in ADMIN_IDS:
        return await q.answer("🔒 " + DENY_TEXT, show_alert=True)
    ctx.user_data.pop("mode", None)
    act = d.split("|")[1]
    back = InlineKeyboardMarkup([[InlineKeyboardButton("← Назад", callback_data="prod|home")]])
    if act == "inf":
        refresh_infusions()
        ctx.user_data["mode"] = "inf_search"
        return await q.edit_message_text(f"🧪 Настойки · {len(INFUSIONS)}\n{INF_HINT}", reply_markup=inf_kb(list(INFUSIONS), 0))
    if act == "calc":
        ctx.user_data["mode"] = "inf_order"
        return await q.edit_message_text(ORDER_HINT, reply_markup=back)
    if act == "io":
        t, kb = io_home()
        return await q.edit_message_text(t, reply_markup=kb)
    await q.edit_message_text("🧪 Производство", reply_markup=prod_kb())

# ---------- списания: добавляют сотрудники, «Списано» отмечает админ ----------
WO_LOG = _data("writeoffs.jsonl")
WO_HINT = ("Напиши, что списать: каждая позиция с новой строки — название, количество, причина.\n\n"
           "Лагер 0,7 пена\nМолоко 0,3 скисло\nНастойка малина 0,1 проработка")
_WO_QTY = re.compile(r"(?<!\S)(\d+(?:[.,]\d+)?)(\s?(?:мл|л|кг|г|шт)\.?)?(?!\S)", re.I)

def wo_parse(line: str):
    """«Молоко 3,2 % 0,3 скисло» → (название, количество, причина). Количество — последнее число в строке."""
    found = list(_WO_QTY.finditer(line))
    if not found:
        return None
    m = found[-1]
    name = line[:m.start()].strip(" -—:")
    return (name, m.group(0).strip(), line[m.end():].strip(" -—,")) if name else None

_WO_DATE = re.compile(r"^(\d{1,2})[./](\d{2})(?:[./](\d{4}|\d{2}))?(?:\s*[-—:]\s*|\s+|$)")

def wo_split_date(line: str, today=None):
    """«26.12 Лагер 0,7» → ("26.12.2026", "Лагер 0,7"). Без даты → (None, line)."""
    m = _WO_DATE.match(line)
    if not m:
        return None, line
    today = today or now_local().date()
    d, mon, y = int(m.group(1)), int(m.group(2)), m.group(3)
    try:
        date = today.replace(year=(int(y) if len(y) == 4 else 2000 + int(y)) if y else today.year, month=mon, day=d)
        if not y and (date - today).days > 1:          # «28.12», введённое в январе, — это прошлый год
            date = date.replace(year=date.year - 1)
    except ValueError:
        return None, line
    return date.strftime("%d.%m.%Y"), line[m.end():]

def wo_date(x: dict) -> str:
    return x.get("date") or x["ts"][:10]

def wo_log(e: dict):
    e["ts"] = now_local().strftime("%d.%m.%Y %H:%M:%S")
    with open(WO_LOG, "a", encoding="utf-8") as f:
        f.write(json.dumps(e, ensure_ascii=False) + "\n")
        f.flush()
        os.fsync(f.fileno())
    schedule_backup()

def wo_items() -> list:
    items = {}
    for ln in _read_text(WO_LOG).splitlines():
        e = _json(ln, {})
        op, i = e.get("op"), e.get("id")
        if op == "add" and i:
            items[i] = {**e, "done": False}
            if not e.get("date"):                       # старые записи, где дата осталась в названии
                made = datetime.strptime(e["ts"][:10], "%d.%m.%Y").date()
                date, rest = wo_split_date(e.get("name", ""), made)
                if date and rest.strip():
                    items[i].update(date=date, name=rest.strip())
        elif op == "done" and i in items:
            items[i]["done"] = bool(e.get("v"))
        elif op == "del":
            items.pop(i, None)
    return sorted(items.values(), key=lambda x: (wo_date(x)[6:], wo_date(x)[3:5], wo_date(x)[:2], _hours_key(x)))

def wo_line(x: dict) -> str:
    return f"{x['name']} — {x['qty']}" + (f" · {x['reason']}" if x.get("reason") else "")

def wo_home():
    n = sum(1 for x in wo_items() if not x["done"])
    return "🗑 Списания\n\n" + WO_HINT, InlineKeyboardMarkup([
        [InlineKeyboardButton(f"📋 Не списано · {n}", callback_data="wo|l|open")],
        [InlineKeyboardButton("✅ Списанные", callback_data="wo|l|done")]])

def wo_view(done: bool, uid: int):
    items = [x for x in wo_items() if x["done"] == done]
    items = items[-30:] if done else items[:30]
    lines, day = ["✅ Списанные (последние 30)" if done else "📋 Не списано"], None
    for x in items:
        if wo_date(x) != day:
            day = wo_date(x)
            lines += ["", f"📅 {day}"]
        lines.append(f"• {wo_line(x)} ({x.get('by', '')})")
    if not items:
        lines += ["", "Пусто."]
    rows = []
    if uid in ADMIN_IDS:
        rows = [[InlineKeyboardButton(f"{'↩️' if done else '✅'} {x['name'][:28]} {x['qty']}", callback_data=f"wo|t|{x['id']}")] for x in items]
        if items and not done:
            rows.append([InlineKeyboardButton("✅ Всё на экране списано", callback_data=f"wo|all|{items[-1]['id']}")])
    rows.append([InlineKeyboardButton("← Назад", callback_data="wo|home")])
    return "\n".join(lines), InlineKeyboardMarkup(rows)

async def open_wo(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data["mode"] = "wo_add"
    t, kb = wo_home()
    await update.message.reply_text(t, reply_markup=kb)

async def on_wo_button(q, ctx, d: str):
    p = d.split("|")
    act, arg, uid = p[1], (p[2] if len(p) > 2 else ""), q.from_user.id
    ctx.user_data.pop("mode", None)
    if act == "home":
        ctx.user_data["mode"] = "wo_add"
        t, kb = wo_home()
        return await q.edit_message_text(t, reply_markup=kb)
    if act == "undo":                               # отменить только что добавленное может автор
        for x in wo_items():
            if x.get("batch") == arg and x.get("uid") == uid and not x["done"]:
                wo_log({"op": "del", "id": x["id"]})
        return await q.edit_message_text("↩️ Запись отменена.")
    done = arg == "done"
    if act in ("t", "all"):
        if uid not in ADMIN_IDS:
            return await q.answer("🔒 " + DENY_TEXT, show_alert=True)
        items = wo_items()
        cur = next((x for x in items if x["id"] == arg), None)
        if cur is None:
            done = False
        elif act == "t":
            done = cur["done"]
            wo_log({"op": "done", "id": arg, "v": not done, "uid": uid})
        else:                                       # всё показанное: до последней позиции на экране
            done = False
            opened = [x for x in items if not x["done"]]
            for x in opened[:opened.index(cur) + 1] if cur in opened else []:
                wo_log({"op": "done", "id": x["id"], "v": True, "uid": uid})
    t, kb = wo_view(done, uid)
    await q.edit_message_text(t, reply_markup=kb)

async def on_wo_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE, text: str):
    user, batch, added, bad, head = update.effective_user, os.urandom(3).hex(), [], [], None
    for ln in text.splitlines():
        ln = LIST_MARK_RE.sub("", ln).strip()
        if not ln:
            continue
        date, ln = wo_split_date(ln)
        if date and not ln.strip():                   # строка с одной датой — для всех позиций ниже
            head = date
            continue
        date = date or head
        r = wo_parse(ln)
        if not r:
            bad.append(ln)
            continue
        e = {"op": "add", "id": os.urandom(3).hex(), "batch": batch, "name": r[0], "qty": r[1], "reason": r[2],
             "by": ord_actor(user), "uid": user.id}
        if date:
            e["date"] = date
        wo_log(e)
        added.append((f"{date[:5]} · " if date else "") + wo_line(e))
    out = (["✅ Записал на списание:"] + [f"• {a}" for a in added]) if added else []
    if bad:
        out += ["", "⚠️ Не записал (нужны название и количество):"] + [f"• {b}" for b in bad]
    rows = [[InlineKeyboardButton("↩️ Отменить эту запись", callback_data=f"wo|undo|{batch}")]] if added else []
    rows.append([InlineKeyboardButton("📋 Не списано", callback_data="wo|l|open")])
    await update.message.reply_text("\n".join(out).strip(), reply_markup=InlineKeyboardMarkup(rows))

def remto_view():
    chosen, full = rem_to(), full_users() | {w["id"] for w in BASE_WORKERS.values()}
    rows = [[InlineKeyboardButton(f"{'✅' if u in chosen else '⬜'} {n}", callback_data=f"remto|t|{u}")]
            for u, n, _ in _participants() if u in full]
    rows.append([InlineKeyboardButton("← Назад", callback_data="inf|menu")])
    return f"🔔 Напоминания о заявках\n\nКому присылать (отмечено: {len(rem_recipients())}):", InlineKeyboardMarkup(rows)

async def on_remto_button(q, ctx, d: str):
    if q.from_user.id not in ADMIN_IDS:
        return
    p = d.split("|")
    if p[1] == "t":
        chosen = rem_to()
        chosen.symmetric_difference_update({int(p[2])})
        _write(REM_TO_FILE, json.dumps(sorted(chosen)))
        schedule_backup()
    t, kb = remto_view()
    await q.edit_message_text(t, reply_markup=kb)

def mset_view(uid: int):
    prefs = menu_prefs(uid)
    mark = {"top": "⭐", "hide": "🙈"}
    rows = [[InlineKeyboardButton(f"{mark.get(prefs.get(b), '▫️')} {b}", callback_data=f"mset|t|{i}")] for i, b in enumerate(menu_items(uid))]
    rows.append([InlineKeyboardButton("↺ Как было", callback_data="mset|r"), InlineKeyboardButton("✅ Готово", callback_data="mset|done")])
    return ("🎛 Кнопки твоего меню\n\nНажимай на кнопку, чтобы переключить:\n▫️ обычная · ⭐ наверху · 🙈 спрятана в «⋯ Ещё»",
            InlineKeyboardMarkup(rows))

async def on_mset_button(q, ctx, d: str):
    uid = q.from_user.id
    if uid not in ADMIN_IDS:
        return
    p = d.split("|")
    if p[1] == "done":
        return await q.edit_message_text("⚙️ Системное. Выбери действие:", reply_markup=section_kb(uid))
    if p[1] in ("t", "r"):
        data = _load_dict(MENU_FILE)
        prefs = data.get(str(uid), {})
        if p[1] == "r":
            prefs = {}
        else:
            items = menu_items(uid)
            if int(p[2]) < len(items):
                b = items[int(p[2])]
                new = {None: "top", "top": "hide", "hide": None}[prefs.get(b)]
                prefs.pop(b, None)
                if new:
                    prefs[b] = new
        data[str(uid)] = prefs
        _save_dict(MENU_FILE, data)
        schedule_backup()
    t, kb = mset_view(uid)
    try:
        await q.edit_message_text(t, reply_markup=kb)
    except Exception:
        pass

async def notify_order(ctx, added: list, user):
    """Что-то добавили в «Нужно заказать» — сообщаем всем с полным доступом, кроме автора."""
    text = f"🛒 {ord_actor(user)} добавил в «Нужно заказать»:\n" + "\n".join(f"• {n}" for n in added)
    kb = InlineKeyboardMarkup([[InlineKeyboardButton("Открыть список", callback_data="ord|list")]])
    await rem_send(ctx.application, text, sorted(full_users() - {user.id}), prefix="", markup=kb)

async def open_section(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    uid = update.effective_user.id
    if section_open(uid):
        return await show_section(update, ctx)
    if not SECTION_PASS:
        return await update.message.reply_text("🔒 Раздел пока закрыт.")
    left = _lock_left(ctx, uid)
    if left:
        return await update.message.reply_text(
            f"⏳ Слишком много неверных попыток. Попробуй через {left // 60 + 1} мин.")
    ctx.user_data["mode"] = "pw_section"
    await update.message.reply_text("🔒 Раздел закрыт. Введи пароль:")

async def check_section_password(update: Update, ctx: ContextTypes.DEFAULT_TYPE, text: str):
    uid = update.effective_user.id
    try:                                           # пароль не должен оставаться в чате
        await update.message.delete()
    except Exception:
        pass
    left = _lock_left(ctx, uid)
    if left:
        ctx.user_data.pop("mode", None)
        return await ctx.bot.send_message(
            uid, f"⏳ Слишком много неверных попыток. Попробуй через {left // 60 + 1} мин.")
    if SECTION_PASS and hmac.compare_digest(text.encode(), SECTION_PASS.encode()):
        ids = _load_section_ids()
        ids.add(uid)
        _save_section_ids(ids)
        ctx.user_data.pop("mode", None)
        ctx.bot_data.setdefault("pw_fail", {}).pop(uid, None)
        await ctx.bot.send_message(uid, "🔓 Доступ открыт.")
        return await show_section(update, ctx)
    st = ctx.bot_data.setdefault("pw_fail", {}).setdefault(uid, {"n": 0, "until": 0})
    st["n"] += 1
    if st["n"] >= PW_MAX_TRIES:
        st.update(n=0, until=time.time() + PW_LOCK_SEC)
        ctx.user_data.pop("mode", None)
        return await ctx.bot.send_message(
            uid, f"⛔ Неверный пароль. Ввод заблокирован на {PW_LOCK_SEC // 60} мин.")
    await ctx.bot.send_message(
        uid, f"❌ Неверный пароль. Осталось попыток: {PW_MAX_TRIES - st['n']}.")

# ---------- учёт рабочих часов ----------
# Данные: work_hours.json (текущие значения по датам) + work_hours_log.jsonl (журнал всех записей и правок).
# Ничего не удаляется: правка меняет значение даты, но старое остаётся в журнале.
# Если work_hours.json вдруг повредится, он восстанавливается из журнала.

try:
    from zoneinfo import ZoneInfo
    WORK_TZ = ZoneInfo(os.environ.get("WORK_TZ", "Europe/Moscow"))
except Exception:
    WORK_TZ = timezone(timedelta(hours=3))

WORKERS = {
    "mikhail": {"name": "Михаил", "id": 673200483},
    "tim": {"name": "Тимофей", "id": 333805129},      # админ
}
ACTIVITY_FILE = _data("activity_log.jsonl")
HOURS_FILE = _data("work_hours.json")
HOURS_LOG = _data("work_hours_log.jsonl")
HOURLY_RATE = 200       # ₽ в час (по умолчанию)

BASE_WORKERS = {k: dict(v) for k, v in WORKERS.items()}      # делают заготовки (учёт выработки)
WORKERS_FILE = _data("workers.json")                           # профили, созданные в боте, и правки ставок
_workers_mtime = 0.0

def refresh_workers():
    """WORKERS = Михаил и Тимофей + все, кто создал аккаунт в учёте часов (меняем словарь на месте)."""
    global _workers_mtime
    try:
        mt = os.path.getmtime(WORKERS_FILE)
    except OSError:
        mt = -1.0
    if mt == _workers_mtime:
        return
    _workers_mtime = mt
    dyn = {}
    if mt >= 0:                      # свой разбор: функция вызывается при импорте, когда общие помощники ниже ещё не определены
        try:
            with open(WORKERS_FILE, encoding="utf-8") as f:
                dyn = json.load(f)
            dyn = dyn if isinstance(dyn, dict) else {}
        except Exception:
            dyn = {}
    WORKERS.clear()
    WORKERS.update({k: dict(v) for k, v in BASE_WORKERS.items()})
    for k, v in dyn.items():
        if isinstance(v, dict):
            WORKERS.setdefault(k, {}).update(v)
    for k in [k for k, w in WORKERS.items() if w.get("deleted") or "name" not in w]:
        WORKERS.pop(k)

def save_worker(key: str, **fields):
    global _workers_mtime
    dyn = _json(_read_text(WORKERS_FILE), {})
    cur = dyn.setdefault(key, {})
    for f, v in fields.items():
        if f == "rates":
            cur.setdefault("rates", {}).update(v)
        else:
            cur[f] = v
    _write(WORKERS_FILE, json.dumps(dyn, ensure_ascii=False, indent=1))
    _workers_mtime = 0.0
    refresh_workers()
    schedule_backup()

def worker_key(uid: int):
    """Ключ профиля в учёте часов (любой, у кого есть аккаунт)."""
    refresh_workers()
    return next((k for k, w in WORKERS.items() if w.get("id") == uid), None)

def rate_of(key: str, ym: str = None) -> float:
    """Ставка в час на указанный месяц: новая ставка действует с месяца, в котором её задали."""
    ym = ym or now_local().strftime("%Y-%m")
    rates = {m: r for m, r in (WORKERS.get(key, {}).get("rates") or {}).items() if m <= ym}
    return rates[max(rates)] if rates else HOURLY_RATE

refresh_workers()
CUTOFF_HOUR = 6         # записи до 06:00 относятся к предыдущему дню (смена закончилась после полуночи)
NO_ACCESS = "Доступ закрыт. Выбери свой профиль"

MONTHS_NOM = ["Январь", "Февраль", "Март", "Апрель", "Май", "Июнь", "Июль",
              "Август", "Сентябрь", "Октябрь", "Ноябрь", "Декабрь"]
MONTHS_PREP = ["январе", "феврале", "марте", "апреле", "мае", "июне", "июле",
               "августе", "сентябре", "октябре", "ноябре", "декабре"]
WEEKDAYS = ["пн", "вт", "ср", "чт", "пт", "сб", "вс"]

def now_local() -> datetime:
    return datetime.now(WORK_TZ)

def effective_date(now: datetime):
    """Дата, на которую пишутся часы: после полуночи (до 06:00) — вчерашняя."""
    d = now.date()
    return d - timedelta(days=1) if now.hour < CUTOFF_HOUR else d

def _fmt_date(iso: str) -> str:
    d = datetime.strptime(iso, "%Y-%m-%d").date()
    return f"{d.strftime('%d.%m')} ({WEEKDAYS[d.weekday()]})"

def _money(x: float) -> str:
    return f"{x:,.0f}".replace(",", " ") + " ₽"

def _replay_log() -> dict:
    data = {}
    try:
        with open(HOURS_LOG, encoding="utf-8") as f:
            for line in f:
                try:
                    e = json.loads(line)
                    if e["new"] is None:                       # день удалён
                        data.get(e["profile"], {}).pop(e["date"], None)
                    else:
                        data.setdefault(e["profile"], {})[e["date"]] = {"hours": e["new"], "updated": e["ts"]}
                except Exception:
                    continue
    except OSError:
        pass
    return data

def load_hours() -> dict:
    try:
        with open(HOURS_FILE, encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            return data
        raise ValueError("не объект")
    except FileNotFoundError:
        return _replay_log()
    except Exception as e:
        print(f"[часы] {HOURS_FILE} повреждён ({e}), восстанавливаю из журнала")
        try:
            os.replace(HOURS_FILE, f"{HOURS_FILE}.corrupt-{int(time.time())}")
        except OSError:
            pass
        data = _replay_log()
        save_hours(data)
        return data

def save_hours(data: dict):
    tmp = HOURS_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=1, sort_keys=True)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, HOURS_FILE)
    schedule_backup()

def set_hours(key: str, uid: int, date_iso: str, new: float, action: str, raw: str):
    """Записывает часы на дату. Сначала журнал (он не перезаписывается), потом основной файл."""
    data = load_hours()
    old = data.get(key, {}).get(date_iso, {}).get("hours")
    ts = now_local().strftime("%d.%m.%Y %H:%M:%S")
    with open(HOURS_LOG, "a", encoding="utf-8") as f:
        f.write(json.dumps({"ts": ts, "profile": key, "uid": uid, "date": date_iso,
                            "action": action, "old": old, "new": new, "raw": raw},
                           ensure_ascii=False) + "\n")
        f.flush()
        os.fsync(f.fileno())
    if new is None:                                            # удаление дня (в журнале остаётся старое значение)
        data.get(key, {}).pop(date_iso, None)
    else:
        data.setdefault(key, {})[date_iso] = {"hours": new, "updated": ts}
    save_hours(data)
    return old

_APP = None
_backup_task = None
_last_pin = {}
_backup_dirty = False
_restore_ok = False

STATE_FILES = {            # что входит в резервную копию: имя в копии -> путь на диске
    "revisions.json": lambda: REV_FILE,
    "work_hours_log.jsonl": lambda: HOURS_LOG,
    "work_hours.json": lambda: HOURS_FILE,
    "access.json": lambda: ACCESS_FILE,
    "section_access.json": lambda: SECTION_FILE,
    "revisions_deleted.json": lambda: _data("revisions_deleted.json"),
    "activity_log.jsonl": lambda: ACTIVITY_FILE,
    "prep_log.jsonl": lambda: PREP_LOG,
    "notified_version.json": lambda: VERSION_FILE,
    "recipe_edits.json": lambda: EDITS_FILE,
    "to_order.jsonl": lambda: ORDER_LOG,
    "reminders_state.json": lambda: REM_FILE,
    "guest_access.json": lambda: GUEST_FILE,
    "banned.json": lambda: BAN_FILE,
    "order_forms.json": lambda: FORMS_FILE,
    "reminder_to.json": lambda: REM_TO_FILE,
    "menu_prefs.json": lambda: MENU_FILE,
    "writeoffs.jsonl": lambda: WO_LOG,
    "workers.json": lambda: WORKERS_FILE,
    "inf_orders.jsonl": lambda: INF_ORD_LOG,
}

def _read_text(path: str) -> str:
    try:
        with open(path, encoding="utf-8") as f:
            return f.read()
    except OSError:
        return ""

def _count_lines(text: str) -> int:
    return sum(1 for ln in text.splitlines() if ln.strip())

def build_bundle() -> dict:
    files = {name: _read_text(path()) for name, path in STATE_FILES.items()}
    files = {k: v for k, v in files.items() if v}
    try:
        sessions = len(json.loads(files.get("revisions.json", "{}")).get("sessions", {}))
    except Exception:
        sessions = 0
    return {"version": 1, "saved": datetime.now().strftime("%d.%m.%Y %H:%M:%S"),
            "hours_lines": _count_lines(files.get("work_hours_log.jsonl", "")),
            "sessions": sessions, "files": files}

def _json(text: str, default):
    try:
        v = json.loads(text)
        return v if isinstance(v, type(default)) else default
    except Exception:
        return default

def _write(path: str, text: str):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(text)
    os.replace(tmp, path)

def _merge_lines(a: str, b: str, key) -> str:
    """Объединяет два журнала без повторов, по порядку времени."""
    lines = dict.fromkeys(ln for ln in (a + "\n" + b).splitlines() if _json(ln, {}))
    return "".join(ln + "\n" for ln in sorted(lines, key=lambda ln: key(_json(ln, {}))))

def _hours_key(e: dict):
    t = str(e.get("ts", ""))                      # дд.мм.гггг чч:мм:сс
    return t[6:10], t[3:5], t[:2], t[11:]

def apply_bundle(bundle: dict) -> str:
    """ОБЪЕДИНЯЕТ копию с тем, что есть на диске. Старая или неполная копия ничего не стирает."""
    files = bundle.get("files") or {}
    local = {n: _read_text(p()) for n, p in STATE_FILES.items()}

    # часы: складываем журналы и заново собираем по ним таблицу
    log = _merge_lines(local["work_hours_log.jsonl"], files.get("work_hours_log.jsonl", ""), _hours_key)
    hours = {}
    for src in (files.get("work_hours.json", ""), local["work_hours.json"]):
        for who, days in _json(src, {}).items():
            hours.setdefault(who, {}).update(days)
    for ln in log.splitlines():
        e = _json(ln, {})
        try:
            if e["new"] is None:
                hours.get(e["profile"], {}).pop(e["date"], None)
            else:
                hours.setdefault(e["profile"], {})[e["date"]] = {"hours": e["new"], "updated": e["ts"]}
        except KeyError:
            continue
    if log:
        _write(HOURS_LOG, log)
    if hours:
        _write(HOURS_FILE, json.dumps(hours, ensure_ascii=False, indent=1, sort_keys=True))

    # ревизии: берём все; из двух версий одной — ту, где больше записей; удалённые не возвращаем
    trash_name = "revisions_deleted.json"
    trash = {**_json(files.get(trash_name, ""), {}), **_json(local[trash_name], {})}
    if trash:
        _write(STATE_FILES[trash_name](), json.dumps(trash, ensure_ascii=False))
    old = _json(files.get("revisions.json", ""), {})
    cur = _json(local["revisions.json"], {})
    sessions = dict(cur.get("sessions", {}))
    for sid, sess in old.get("sessions", {}).items():
        if sid not in sessions or len(sess.get("log", [])) > len(sessions[sid].get("log", [])):
            sessions[sid] = sess
    sessions = {k: v for k, v in sorted(sessions.items()) if k not in trash}
    if sessions:
        active = cur.get("active") if cur.get("sessions") else old.get("active")
        _write(REV_FILE, json.dumps({"active": active if active in sessions else None, "sessions": sessions},
                                    ensure_ascii=False, indent=2))

    # доступы: из копии только если на диске их нет (чтобы не вернуть удалённых)
    for name in ("access.json", "section_access.json", "notified_version.json", "recipe_edits.json", "reminders_state.json", "guest_access.json", "banned.json", "order_forms.json", "reminder_to.json", "menu_prefs.json"):
        if not local[name] and files.get(name):
            _write(STATE_FILES[name](), files[name])
    plog = _merge_lines(local["prep_log.jsonl"], files.get("prep_log.jsonl", ""), _hours_key)
    if plog:
        _write(PREP_LOG, plog)
    wl, wb = _json(local["workers.json"], {}), _json(files.get("workers.json", ""), {})
    wm = {**wb, **wl}
    for k in wb:
        if k in wl:
            wm[k] = {**wb[k], **wl[k], "rates": {**(wb[k].get("rates") or {}), **(wl[k].get("rates") or {})}}
    if wm:
        _write(WORKERS_FILE, json.dumps(wm, ensure_ascii=False, indent=1))
    io_l = _merge_lines(local["inf_orders.jsonl"], files.get("inf_orders.jsonl", ""), _hours_key)
    if io_l:
        _write(INF_ORD_LOG, io_l)
    wol = _merge_lines(local["writeoffs.jsonl"], files.get("writeoffs.jsonl", ""), _hours_key)
    if wol:
        _write(WO_LOG, wol)
    ol = _merge_lines(local["to_order.jsonl"], files.get("to_order.jsonl", ""), _hours_key)
    if ol:
        _write(ORDER_LOG, ol)
    act = _merge_lines(local["activity_log.jsonl"], files.get("activity_log.jsonl", ""), lambda e: str(e.get("ts", "")))
    if act:
        _write(ACTIVITY_FILE, act)
    return f"записей часов в журнале: {_count_lines(log)}, ревизий: {len(sessions)}"

def schedule_backup():
    """Через пару секунд после любой записи данных присылает админу копию и закрепляет её в чате."""
    global _backup_task
    if _APP is None or not ADMIN_IDS:
        return
    try:
        loop = asyncio.get_running_loop()
    except RuntimeError:
        return
    global _backup_dirty
    _backup_dirty = True
    if _backup_task and not _backup_task.done():
        return                                  # идущая копия увидит флаг и отправит ещё раз
    _backup_task = loop.create_task(_do_backup())

async def _do_backup():
    global _backup_dirty
    await asyncio.sleep(3)
    if not _restore_ok:                       # при запуске копию прочитать не вышло — сначала дочитываем
        await restore_from_telegram(_APP)
    while True:
        _backup_dirty = False
        raw = json.dumps(build_bundle(), ensure_ascii=False).encode("utf-8")
        for admin in ADMIN_IDS:
            try:
                msg = await _APP.bot.send_document(
                    admin, io.BytesIO(raw), filename="bot_state.json",
                    caption=f"💾 Копия данных бота · {now_local().strftime('%d.%m %H:%M')}", disable_notification=True)
                if not _restore_ok:           # не закрепляем поверх копии, которую ещё не прочитали
                    continue
                await _APP.bot.pin_chat_message(admin, msg.message_id, disable_notification=True)
                prev = _last_pin.get(admin)
                _last_pin[admin] = msg.message_id
                if prev:                       # новая уже закреплена — старую убираем из чата
                    await _APP.bot.unpin_chat_message(admin, message_id=prev)
                    try:
                        await _APP.bot.delete_message(admin, prev)
                    except Exception as e:     # старше 48 часов Telegram удалить не даёт
                        print(f"[копия] старую копию удалить не вышло: {e}")
            except Exception as e:
                print(f"[копия] не удалось отправить/закрепить у админа {admin}: {e}")
        if not _backup_dirty:                 # пока отправляли, ничего нового не записали
            return

async def restore_from_telegram(app) -> str:
    """Читает закреплённые копии у всех админов и объединяет их с тем, что есть на диске."""
    global _restore_ok
    ok, found, info = True, [], ""
    for admin in ADMIN_IDS:
        try:
            pm = (await app.bot.get_chat(admin)).pinned_message
            doc = getattr(pm, "document", None)
            if not (doc and (doc.file_name or "").startswith("bot_state")):
                continue
            _last_pin[admin] = pm.message_id
            tmp = _data("bot_state.incoming")
            await (await doc.get_file()).download_to_drive(tmp)
            bundle = json.loads(_read_text(tmp))
            os.remove(tmp)
            info = apply_bundle(bundle)
            found.append(bundle.get("saved", "?"))
        except Exception as e:
            ok = False
            print(f"[копия] не удалось прочитать закреплённую копию у админа {admin}: {e}")
    _restore_ok = ok
    if found:
        return f"♻️ Сверил данные с копией от {', '.join(found)}: {info}."
    return "⚠️ Закреплённую копию прочитать не удалось." if not ok else "⚠️ Закреплённой копии в чате нет."

async def restore_doc(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Админ присылает боту work_hours_log.jsonl (из копии в чате) — часы восстанавливаются из него."""
    if update.effective_user.id not in ADMIN_IDS or not update.message or not update.message.document:
        return
    doc = update.message.document
    fname = doc.file_name or ""
    if fname.startswith("bot_state") and fname.endswith(".json"):                      # полная копия (часы + ревизии + доступы)
        tmpb = _data("bot_state.incoming")
        await (await doc.get_file()).download_to_drive(tmpb)
        try:
            bundle = json.loads(_read_text(tmpb))
            info = apply_bundle(bundle)
        except Exception as e:
            return await update.message.reply_text(f"Файл не похож на копию данных: {e}")
        finally:
            if os.path.exists(tmpb):
                os.remove(tmpb)
        schedule_backup()
        return await update.message.reply_text(f"✅ Данные объединены ({info}).")
    if not (fname.startswith("work_hours_log") and fname.endswith(".jsonl")):
        return await update.message.reply_text("Не узнал файл. Нужен bot_state.json или work_hours_log.jsonl.")
    tmp = HOURS_LOG + ".incoming"
    await (await doc.get_file()).download_to_drive(tmp)
    text = _read_text(tmp)
    os.remove(tmp)
    if not any(_json(ln, {}) for ln in text.splitlines()):
        return await update.message.reply_text("Файл не похож на журнал часов.")
    info = apply_bundle({"files": {"work_hours_log.jsonl": text}})
    schedule_backup()
    await update.message.reply_text(f"✅ Часы объединены ({info}).")

BOT_VERSION = "2027-01-02-a"
_last_err = {"t": 0.0}

async def on_error(update, ctx: ContextTypes.DEFAULT_TYPE):
    """Любая ошибка в боте: пишем в лог и присылаем админам, чтобы не гадать по молчаливому «не работает»."""
    import traceback
    err = ctx.error
    if isinstance(err, (NetworkError, TimedOut)):
        # Обрыв связи с Telegram (бывает у хостингов): библиотека сама переподключается, админов не дёргаем.
        print(f"[сеть] временная ошибка связи с Telegram: {err.__class__.__name__}: {err}")
        return
    tb = "".join(traceback.format_exception(None, err, err.__traceback__))
    print(tb)
    if time.time() - _last_err["t"] < 15:          # не заваливаем чат одинаковыми ошибками
        return
    _last_err["t"] = time.time()
    where = ""
    if isinstance(update, Update):
        cb = update.callback_query.data if update.callback_query else None
        txt = update.effective_message.text if update.effective_message and update.effective_message.text else None
        where = f"\nДействие: {cb or txt or '—'}"
    for admin in ADMIN_IDS:
        try:
            await ctx.bot.send_message(admin, f"⚠️ Ошибка бота (версия {BOT_VERSION}):{where}\n\n{tb[-1500:]}")
        except Exception:
            pass
    if isinstance(update, Update) and update.effective_message:
        try:
            await update.effective_message.reply_text("⚠️ Не получилось. Ошибку передал администратору.")
        except Exception:
            pass

async def on_start_notice(app):
    """При каждом запуске говорит админам, что бот поднялся и сколько данных он видит."""
    global _APP
    _APP = app
    restored = await restore_from_telegram(app)
    global _rem_task
    seed_prep_log()
    seed_hours()
    asyncio.create_task(notify_update(app))
    _rem_task = asyncio.create_task(reminder_loop(app))
    try:
        days = sum(len(v) for v in load_hours().values())
    except Exception:
        days = -1
    revs = len(load_revisions().get("sessions", {}))
    where = DATA_DIR or "папка бота (диск может сбрасываться!)"
    print(f"[запуск] версия {BOT_VERSION}, дней с часами {days}, ревизий {revs}, данные: {where}. {restored or ''}")
    if restored and restored.startswith("⚠️ Закреплённую копию прочитать"):      # молчим, только копия не прочиталась
        for admin in ADMIN_IDS:
            try:
                await app.bot.send_message(admin, restored)
            except Exception as e:
                print(f"[запуск] не написал админу {admin}: {e}")

def seed_hours():
    """Разовая запись по просьбе админа: Тимофей, 31.12.2026 — 6 ч (повторно не добавляется)."""
    key, date_iso, mark = "tim", "2026-12-31", "seed:2026-12-31"
    if mark in _read_text(HOURS_LOG) or date_iso in load_hours().get(key, {}):
        return
    set_hours(key, BASE_WORKERS[key]["id"], date_iso, 6, "set", mark)

def parse_hours(text: str):
    m = re.fullmatch(r"\s*(\d+(?:[.,]\d+)?)\s*(?:ч|час\w*|h)?\s*", text.lower())
    if not m:
        return None
    h = float(m.group(1).replace(",", "."))
    return h if 0 <= h <= 24 else None

EDIT_RE = re.compile(r"\s*(\d{1,2})[./](\d{1,2})(?:[./](\d{2,4}))?\s+(\d+(?:[.,]\d+)?)\s*(?:ч|час\w*|h)?\s*", re.I)

def parse_edit(text: str, today):
    """'03.12 8' -> (date, 8.0). Возвращает (date, hours) или строку с ошибкой."""
    m = EDIT_RE.fullmatch(text.lower())
    if not m:
        return "Формат: дата и часы, например: 03.12 8"
    dd, mm, yy, hh = m.groups()
    year = today.year if not yy else (int(yy) + 2000 if len(yy) == 2 else int(yy))
    try:
        d = datetime(year, int(mm), int(dd)).date()
    except ValueError:
        return "Такой даты нет."
    if d > today and not yy:                       # «31.12», введённое в январе, — это прошлый год
        try:
            prev = d.replace(year=d.year - 1)
        except ValueError:
            prev = None
        if prev and (today - prev).days <= 92:
            d = prev
    if d > today:
        return "Эта дата ещё не наступила."
    h = float(hh.replace(",", "."))
    if not 0 <= h <= 24:
        return "Часов должно быть от 0 до 24."
    return d, h

def month_entries(data: dict, key: str, ym: str) -> dict:
    return {d: v["hours"] for d, v in data.get(key, {}).items() if d.startswith(ym)}

def stats_text(key: str, ym: str, now: datetime) -> str:
    data = load_hours()
    ent = month_entries(data, key, ym)
    total = sum(ent.values())
    days = sum(1 for h in ent.values() if h > 0)
    y, mo = int(ym[:4]), int(ym[5:])
    today = now.date()
    lines = [f"📊 {WORKERS[key]['name']}{' · ' + WORKERS[key]['position'] if WORKERS[key].get('position') else ''} — статистика",
             f"Сегодня: {today.strftime('%d.%m.%Y')} ({WEEKDAYS[today.weekday()]})", ""]
    n10, n100 = days % 10, days % 100
    word = "смена" if n10 == 1 and n100 != 11 else "смены" if 2 <= n10 <= 4 and not 12 <= n100 <= 14 else "смен"
    lines.append(f"Отработано в {MONTHS_PREP[mo - 1]} {y}: {ru(total)} ч ({days} {word})")
    lines.append(f"К выплате: {ru(total)} × {rate_of(key, ym)} = {_money(total * rate_of(key, ym))}")
    if (today.year, today.month) == (y, mo):
        left = calendar.monthrange(y, mo)[1] - today.day
        lines.append(f"До конца месяца осталось дней: {left}")
    return "\n".join(lines)

def _shift_month(ym: str, delta: int) -> str:
    y, m = int(ym[:4]), int(ym[5:])
    m += delta
    while m < 1:
        m += 12; y -= 1
    while m > 12:
        m -= 12; y += 1
    return f"{y}-{m:02d}"

def profile_kb(uid: int = 0):
    refresh_workers()
    btns = [InlineKeyboardButton(w["name"] + (f" · {w['position']}" if w.get("position") else ""), callback_data=f"wh|pick|{k}")
            for k, w in WORKERS.items()]
    rows = [btns[i:i + 2] for i in range(0, len(btns), 2)]
    if uid in ADMIN_IDS and worker_key(uid) is None:
        rows.append([InlineKeyboardButton("📝 Создать свой аккаунт", callback_data="wh|reg|-")])
    return InlineKeyboardMarkup(rows)

def reg_kb():
    return InlineKeyboardMarkup([[InlineKeyboardButton("📝 Создать аккаунт", callback_data="wh|reg|-")]])

def worker_kb(key: str, view: bool = False):
    """view=True — админ смотрит чужой профиль: только статистика, без ввода и правок."""
    if view:
        return InlineKeyboardMarkup(([] if key in BASE_WORKERS else [[InlineKeyboardButton("🗑 Удалить профиль", callback_data=f"wh|delp|{key}")]]) + [
            [InlineKeyboardButton("📊 Статистика", callback_data=f"wh|stat|{key}")],
            [InlineKeyboardButton("← Профили", callback_data="wh|profiles|-")],
        ])
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("✍️ Ввести часы", callback_data=f"wh|in|{key}"),
         InlineKeyboardButton("📊 Статистика", callback_data=f"wh|stat|{key}")],
        [InlineKeyboardButton("⚙️ Профиль", callback_data=f"wh|prof|{key}")],
        [InlineKeyboardButton("← Профили", callback_data="wh|profiles|-")],
    ])

def stat_kb(key: str, ym: str, now: datetime, view: bool = False):
    cur = now.strftime("%Y-%m")
    prev_ym = _shift_month(ym, -1)
    row = [InlineKeyboardButton(f"◀️ {MONTHS_NOM[int(prev_ym[5:]) - 1]}", callback_data=f"wh|stat|{key}|{prev_ym}")]
    if ym < cur:
        nxt = _shift_month(ym, 1)
        row.append(InlineKeyboardButton(f"{MONTHS_NOM[int(nxt[5:]) - 1]} ▶️", callback_data=f"wh|stat|{key}|{nxt}"))
    if view:
        return InlineKeyboardMarkup([row, [InlineKeyboardButton("← Меню", callback_data=f"wh|menu|{key}")]])
    return InlineKeyboardMarkup([
        row,
        [InlineKeyboardButton("✏️ Изменить дату", callback_data=f"wh|edit|{key}|{ym}")],
        [InlineKeyboardButton("✍️ Ввести часы", callback_data=f"wh|in|{key}"),
         InlineKeyboardButton("← Меню", callback_data=f"wh|menu|{key}")],
    ])

async def _safe_edit(q, text, kb=None):
    try:
        await q.edit_message_text(text, reply_markup=kb)
    except Exception:
        pass       # «сообщение не изменилось» и т.п.

def _owner_ok(key: str, uid: int) -> bool:
    refresh_workers()
    return key in WORKERS and WORKERS[key]["id"] == uid

async def hours_open(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    for k in ("wh_profile", "wh_pending", "reg", "mode"):
        ctx.user_data.pop(k, None)
    uid = update.effective_user.id
    key = worker_key(uid)
    if uid in ADMIN_IDS:
        return await update.message.reply_text("⏱ Учёт часов. Выбери профиль:", reply_markup=profile_kb(uid))
    if key:
        ctx.user_data["wh_profile"] = key
        return await update.message.reply_text(f"⏱ {WORKERS[key]['name']}. Выбери действие:", reply_markup=worker_kb(key))
    await update.message.reply_text("⏱ Учёт часов\n\nУ тебя пока нет аккаунта. Создадим его: нужны имя, ставка в час и должность. "
                                    "По ним считаются часы и зарплата. Чужие часы никто, кроме админов, не видит.", reply_markup=reg_kb())

def _parse_rate(text: str):
    t = re.sub(r"[^\d,.]", "", text).replace(",", ".")
    try:
        v = float(t)
    except ValueError:
        return None
    return int(v) if v == int(v) and 0 < v <= 100000 else (v if 0 < v <= 100000 else None)

async def on_reg_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE, text: str):
    """Регистрация (имя → ставка → должность) и правка своего профиля."""
    mode, uid, t = ctx.user_data.get("mode"), update.effective_user.id, text.strip()
    reg = ctx.user_data.setdefault("reg", {})
    ym = now_local().strftime("%Y-%m")
    if mode == "reg_name":
        if not 2 <= len(t) <= 30:
            return await update.message.reply_text("Имя от 2 до 30 символов. Напиши ещё раз.")
        reg["name"] = t
        ctx.user_data["mode"] = "reg_rate"
        return await update.message.reply_text("💰 Ставка в час, ₽ (например, 250):")
    if mode == "reg_rate":
        r = _parse_rate(t)
        if r is None:
            return await update.message.reply_text("Не понял ставку. Напиши число, например 250.")
        reg["rate"] = r
        ctx.user_data["mode"] = "reg_pos"
        return await update.message.reply_text("💼 Должность (например, бармен):")
    if mode == "reg_pos":
        if not 2 <= len(t) <= 40:
            return await update.message.reply_text("Должность от 2 до 40 символов. Напиши ещё раз.")
        key = f"u{uid}"
        save_worker(key, name=reg["name"], id=uid, position=t, rates={ym: reg["rate"]}, deleted=False)
        ctx.user_data.pop("mode", None)
        ctx.user_data.pop("reg", None)
        ctx.user_data["wh_profile"] = key
        for admin in ADMIN_IDS:
            try:
                await ctx.bot.send_message(admin, f"🆕 Новый профиль в учёте часов: {reg['name']} · {t} · {reg['rate']} ₽/ч (ID {uid})")
            except Exception:
                pass
        return await update.message.reply_text(f"✅ Аккаунт создан: {reg['name']} · {t} · {reg['rate']} ₽/ч\nТеперь можно вводить часы 👇",
                                               reply_markup=worker_kb(key))
    if mode == "wh_set":
        key, field = worker_key(uid), ctx.user_data.get("wh_field")
        if not key:
            ctx.user_data.pop("mode", None)
            return
        if field == "rate":
            r = _parse_rate(t)
            if r is None:
                return await update.message.reply_text("Не понял ставку. Напиши число, например 250.")
            save_worker(key, rates={ym: r})
            done = f"💰 Ставка {r} ₽/ч действует с текущего месяца, прошлые месяцы не меняются."
        elif 2 <= len(t) <= 40:
            save_worker(key, **{field: t})
            done = "✅ Сохранено."
        else:
            return await update.message.reply_text("От 2 до 40 символов. Напиши ещё раз.")
        ctx.user_data.pop("mode", None)
        await update.message.reply_text(done, reply_markup=worker_kb(key))

async def on_hours_button(q, ctx, d: str):
    parts = d.split("|")
    action = parts[1] if len(parts) > 1 else ""
    key = parts[2] if len(parts) > 2 else "-"
    arg = parts[3] if len(parts) > 3 else None
    uid = q.from_user.id
    refresh_workers()
    if action == "reg":
        if worker_key(uid):
            k = worker_key(uid)
            return await _safe_edit(q, f"⏱ {WORKERS[k]['name']}. Выбери действие:", worker_kb(k))
        ctx.user_data.update(mode="reg_name", reg={})
        return await q.message.reply_text("📝 Как тебя записать? Напиши имя (например, Анна).")
    if action == "profiles":
        ctx.user_data.pop("mode", None)
        if uid in ADMIN_IDS:
            return await _safe_edit(q, "⏱ Учёт часов. Выбери профиль:", profile_kb(uid))
        k = worker_key(uid)
        return await _safe_edit(q, f"⏱ {WORKERS[k]['name']}. Выбери действие:" if k else "⏱ Учёт часов", worker_kb(k) if k else reg_kb())
    if action in ("delp", "delyes"):
        if uid not in ADMIN_IDS or key in BASE_WORKERS or key not in WORKERS:
            return await _safe_edit(q, "⏱ Учёт часов. Выбери профиль:", profile_kb(uid))
        if action == "delp":
            return await _safe_edit(q, f"Удалить профиль «{WORKERS[key]['name']}»? Он пропадёт из списка и отчётов.", InlineKeyboardMarkup(
                [[InlineKeyboardButton("Да, удалить", callback_data=f"wh|delyes|{key}"),
                  InlineKeyboardButton("Отмена", callback_data=f"wh|pick|{key}")]]))
        save_worker(key, deleted=True)
        return await _safe_edit(q, "🗑 Профиль удалён.", profile_kb(uid))
    owner = _owner_ok(key, uid)
    if not owner and not (key in WORKERS and uid in ADMIN_IDS):       # чужой профиль: смотреть могут только админы
        ctx.user_data.pop("mode", None)
        return await q.message.reply_text(NO_ACCESS, reply_markup=profile_kb(uid) if uid in ADMIN_IDS else (worker_kb(worker_key(uid)) if worker_key(uid) else reg_kb()))
    now = now_local()
    name = WORKERS[key]["name"]
    view = not owner
    if view and action not in ("pick", "menu", "stat"):               # админ смотрит, но не пишет чужие часы
        ctx.user_data.pop("mode", None)
        return await q.message.reply_text("👁 Чужие часы можно только смотреть.", reply_markup=worker_kb(key, True))

    if action == "prof":
        w = WORKERS[key]
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("✏️ Имя", callback_data=f"wh|setf|{key}|name"),
                                    InlineKeyboardButton("✏️ Должность", callback_data=f"wh|setf|{key}|position"),
                                    InlineKeyboardButton("✏️ Ставка", callback_data=f"wh|setf|{key}|rate")],
                                   [InlineKeyboardButton("← Меню", callback_data=f"wh|menu|{key}")]])
        return await _safe_edit(q, f"⚙️ Профиль\n\n👤 Имя: {w['name']}\n💼 Должность: {w.get('position') or '—'}\n💰 Ставка: {rate_of(key)} ₽/ч (действует с текущего месяца)", kb)
    if action == "setf" and arg in ("name", "position", "rate"):
        ctx.user_data.update(mode="wh_set", wh_field=arg, wh_profile=key)
        return await q.message.reply_text({"name": "Новое имя:", "position": "Новая должность:", "rate": "Новая ставка в час, ₽:"}[arg])

    if action in ("pick", "menu"):
        ctx.user_data.pop("mode", None)
        ctx.user_data["wh_profile"] = key
        meta = f" · {w.get('position') or '—'} · {rate_of(key)} ₽/ч" if (w := WORKERS[key]) and view else ""
        title = f"👁 Просмотр: {name}{meta}. Выбери действие:" if view else f"⏱ {name}. Выбери действие:"
        return await _safe_edit(q, title, worker_kb(key, view))

    if action == "in":
        ctx.user_data["wh_profile"] = key
        ctx.user_data["mode"] = "wh_in"
        eff = effective_date(now)
        extra = (f"\nСейчас после полуночи, часы запишутся на {_fmt_date(eff.isoformat())}."
                 if now.hour < CUTOFF_HOUR else "")
        return await _safe_edit(
            q, f"✍️ {name}, сколько часов отработано?\nНапиши число, например: 12 или 8,5\n"
               f"Запишу на {_fmt_date(eff.isoformat())}.{extra}",
            InlineKeyboardMarkup([[InlineKeyboardButton("← Меню", callback_data=f"wh|menu|{key}")]]))

    if action == "stat":
        ctx.user_data.pop("mode", None)
        ym = arg or now.strftime("%Y-%m")
        return await _safe_edit(q, ("👁 Просмотр профиля\n" if view else "") + stats_text(key, ym, now),
                                stat_kb(key, ym, now, view))

    if action == "edit":
        ym = arg or now.strftime("%Y-%m")
        ctx.user_data["wh_profile"] = key
        ctx.user_data["mode"] = "wh_edit"
        ent = month_entries(load_hours(), key, ym)
        days = [InlineKeyboardButton(f"{_fmt_date(dt)} · {ru(h)} ч", callback_data=f"wh|ed|{key}|{dt}")
                for dt, h in sorted(ent.items())]
        rows = [days[j:j + 2] for j in range(0, len(days), 2)]
        rows.append([InlineKeyboardButton("← Статистика", callback_data=f"wh|stat|{key}|{ym}")])
        return await _safe_edit(
            q, "✏️ Выбери дату кнопкой или напиши дату и часы, например: 03.12 8\n"
               "(так можно исправить любой день, в том числе пустой). Чтобы удалить день, выбери его и нажми «🗑 Удалить день» "
               "или напиши 0 часов. Старые значения сохраняются в журнале.",
            InlineKeyboardMarkup(rows))

    if action == "ed" and arg:
        ctx.user_data["wh_profile"] = key
        ctx.user_data["mode"] = "wh_edit_val"
        ctx.user_data["wh_edit_date"] = arg
        cur = load_hours().get(key, {}).get(arg, {}).get("hours")
        return await _safe_edit(
            q, f"{_fmt_date(arg)}: сейчас {ru(cur) + ' ч' if cur is not None else 'пусто'}.\n"
               f"Напиши новое количество часов (0 — удалить день):",
            InlineKeyboardMarkup(
                ([[InlineKeyboardButton("🗑 Удалить день", callback_data=f"wh|del|{key}|{arg}")]] if cur is not None else [])
                + [[InlineKeyboardButton("← Отмена", callback_data=f"wh|stat|{key}")]]))

    if action == "del" and arg:
        cur = load_hours().get(key, {}).get(arg, {}).get("hours")
        if cur is None:
            return await _safe_edit(q, f"На {_fmt_date(arg)} часов и так нет.", worker_kb(key))
        return await _safe_edit(
            q, f"Удалить {_fmt_date(arg)} ({ru(cur)} ч)?",
            InlineKeyboardMarkup([[InlineKeyboardButton("✅ Да, удалить", callback_data=f"wh|delyes|{key}|{arg}")],
                                  [InlineKeyboardButton("← Отмена", callback_data=f"wh|stat|{key}")]]))

    if action == "delyes" and arg:
        ctx.user_data.pop("mode", None)
        return await _safe_edit(q, _zero_hours(key, uid, arg, "кнопка «Удалить день»"), worker_kb(key))

    if action in ("rep", "add", "cancel"):
        pend = ctx.user_data.pop("wh_pending", None)
        ctx.user_data.pop("mode", None)
        if action == "cancel" or not pend:
            return await _safe_edit(q, "Отменено.", worker_kb(key))
        cur = load_hours().get(key, {}).get(pend["date"], {}).get("hours", 0)
        new = pend["hours"] if action == "rep" else cur + pend["hours"]
        if new > 24:
            return await _safe_edit(q, f"Получилось бы {ru(new)} ч, это больше суток. Ничего не записано.", worker_kb(key))
        set_hours(key, uid, pend["date"], new, "replace" if action == "rep" else "add", pend["raw"])
        return await _safe_edit(q, _saved_text(key, pend["date"], new, now), worker_kb(key))

def _deleted_text(key: str, date_iso: str, old) -> str:
    ym = date_iso[:7]
    total = sum(month_entries(load_hours(), key, ym).values())
    return (f"🗑 Удалено: {_fmt_date(date_iso)} (было {ru(old)} ч)\n"
            f"За {MONTHS_NOM[int(ym[5:]) - 1].lower()}: {ru(total)} ч = {_money(total * rate_of(key, ym))}")

def _zero_hours(key: str, uid: int, date_iso: str, raw: str) -> str:
    """Ввели 0 часов: день удаляется целиком."""
    old = load_hours().get(key, {}).get(date_iso, {}).get("hours")
    if old is None:
        return f"На {_fmt_date(date_iso)} часов и так нет, удалять нечего."
    set_hours(key, uid, date_iso, None, "delete", raw)
    return _deleted_text(key, date_iso, old)

def _saved_text(key: str, date_iso: str, hours: float, now: datetime) -> str:
    ym = date_iso[:7]
    total = sum(month_entries(load_hours(), key, ym).values())
    return (f"✅ Записано: {_fmt_date(date_iso)} — {ru(hours)} ч\n"
            f"За {MONTHS_NOM[int(ym[5:]) - 1].lower()}: {ru(total)} ч = {_money(total * rate_of(key, ym))}")

async def hours_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE, text: str):
    uid = update.effective_user.id
    key = ctx.user_data.get("wh_profile")
    mode = ctx.user_data.get("mode")
    if not _owner_ok(key, uid):
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text(NO_ACCESS, reply_markup=profile_kb())
    now = now_local()

    if mode == "wh_in":
        h = parse_hours(text)
        if h is None:
            return await update.message.reply_text("Не понял. Напиши число часов от 0 до 24, например: 12 или 8,5")
        date_iso = effective_date(now).isoformat()
        if h == 0:
            ctx.user_data.pop("mode", None)
            return await update.message.reply_text(_zero_hours(key, uid, date_iso, text), reply_markup=worker_kb(key))
        cur = load_hours().get(key, {}).get(date_iso, {}).get("hours")
        if cur:
            ctx.user_data["wh_pending"] = {"date": date_iso, "hours": h, "raw": text}
            kb = InlineKeyboardMarkup([
                [InlineKeyboardButton(f"Заменить на {ru(h)} ч", callback_data=f"wh|rep|{key}")],
                [InlineKeyboardButton(f"Прибавить (будет {ru(cur + h)} ч)", callback_data=f"wh|add|{key}")],
                [InlineKeyboardButton("Отмена", callback_data=f"wh|cancel|{key}")]])
            return await update.message.reply_text(
                f"На {_fmt_date(date_iso)} уже записано {ru(cur)} ч. Введено {ru(h)} ч. Что сделать?", reply_markup=kb)
        set_hours(key, uid, date_iso, h, "set", text)
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text(_saved_text(key, date_iso, h, now), reply_markup=worker_kb(key))

    if mode == "wh_edit":
        r = parse_edit(text, now.date())
        if isinstance(r, str):
            return await update.message.reply_text(r)
        d, h = r
        if h == 0:
            ctx.user_data.pop("mode", None)
            return await update.message.reply_text(_zero_hours(key, uid, d.isoformat(), text), reply_markup=worker_kb(key))
        set_hours(key, uid, d.isoformat(), h, "edit", text)
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text(_saved_text(key, d.isoformat(), h, now), reply_markup=worker_kb(key))

    if mode == "wh_edit_val":
        h = parse_hours(text)
        d = ctx.user_data.get("wh_edit_date")
        if h is None:
            return await update.message.reply_text("Не понял. Напиши число часов от 0 до 24.")
        if h == 0:
            ctx.user_data.pop("mode", None)
            return await update.message.reply_text(_zero_hours(key, uid, d, text), reply_markup=worker_kb(key))
        set_hours(key, uid, d, h, "edit", text)
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text(_saved_text(key, d, h, now), reply_markup=worker_kb(key))

async def hours_backup_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/hours_backup — админу присылает файлы с часами (резервная копия)."""
    if update.effective_user.id not in ADMIN_IDS:
        return
    sent = False
    for fn in (HOURS_FILE, HOURS_LOG):
        if os.path.exists(fn):
            with open(fn, "rb") as f:
                await update.message.reply_document(f, filename=os.path.basename(fn))
            sent = True
    if not sent:
        await update.message.reply_text("Часов пока нет.")

async def on_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    refresh_cocktails()
    text = (update.message.text or "").strip()

    if is_guest(update.effective_user.id):
        if text in GUEST_CLOSED:
            ctx.user_data.pop("mode", None)
            return await update.message.reply_text("🔒 " + DENY_TEXT, reply_markup=main_reply_kb())
        gm = ctx.user_data.get("mode")
        if gm not in (None, "msg_admin") and not str(gm).startswith(("wh_", "reg_")):
            ctx.user_data.pop("mode", None)

    if text == BTN_COCKTAILS:
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text("Коктейли:", reply_markup=list_kb("card"))

    if text == BTN_CALC:
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text(
            "Выбери коктейль для расчёта:", reply_markup=list_kb("calc"))

    if text == BTN_REV:
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text("Ревизия склада. Выбери действие:",
                                               reply_markup=rev_menu_kb())
    if text == BTN_HOURS:
        ctx.user_data.pop("mode", None)
        return await hours_open(update, ctx)

    if text == BTN_PROD and update.effective_user.id in ADMIN_IDS:
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text("🧪 Производство", reply_markup=prod_kb())

    if text in (BTN_ADM_INF, BTN_ADM_CALC, BTN_ADM_IO) and update.effective_user.id in ADMIN_IDS:
        ctx.user_data.pop("mode", None)
        if text == BTN_ADM_INF:
            refresh_infusions()
            ctx.user_data["mode"] = "inf_search"
            return await update.message.reply_text(f"🧪 Настойки · {len(INFUSIONS)}\n{INF_HINT}", reply_markup=inf_kb(list(INFUSIONS), 0))
        if text == BTN_ADM_CALC:
            ctx.user_data["mode"] = "inf_order"
            return await update.message.reply_text(ORDER_HINT)
        t, kb = io_home()
        return await update.message.reply_text(t, reply_markup=kb)

    if text == BTN_WO:
        return await open_wo(update, ctx)

    if text == BTN_FORMS:
        ctx.user_data.pop("mode", None)
        t, kb = forms_home()
        return await update.message.reply_text(t, reply_markup=kb)

    if text in (BTN_INFLIST, "🧪 Список настоек"):
        return await open_inf_list(update, ctx)

    if text == BTN_BAR:
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text("🍸 Барная карта", reply_markup=bar_kb())

    if text == BTN_MORE:
        ctx.user_data.pop("mode", None)
        prefs = menu_prefs(update.effective_user.id)
        hidden = [b for b in menu_items(update.effective_user.id) if prefs.get(b) == "hide"]
        rows = [[KeyboardButton(b) for b in hidden[i:i + 2]] for i in range(0, len(hidden), 2)] + [[KeyboardButton(BTN_MAIN)]]
        return await update.message.reply_text("Скрытые разделы 👇", reply_markup=ReplyKeyboardMarkup(rows, resize_keyboard=True))

    if text == BTN_MAIN:
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text("Главное меню 👇", reply_markup=main_reply_kb())

    if text == BTN_CONTACT:
        ctx.user_data["mode"] = "msg_admin"
        return await update.message.reply_text("✉️ Пиши сообщение: оно уйдёт админу. Можно несколько подряд. "
                                               "Чтобы закончить, выбери любой раздел.", reply_markup=main_reply_kb())

    if text == BTN_ORD:
        return await open_orders(update, ctx)

    if text == BTN_ALC:
        return await open_alc(update, ctx)

    if text == BTN_PREPS:
        return await open_preps(update, ctx)

    if text == BTN_NASTOYKI:
        ctx.user_data.pop("mode", None)
        if update.effective_user.id not in ADMIN_IDS:      # старая кнопка на клавиатуре
            return await update.message.reply_text("🔒 " + DENY_TEXT, reply_markup=main_reply_kb())
        return await open_section(update, ctx)

    if ctx.user_data.get("mode") == "pw_section":
        return await check_section_password(update, ctx, text)

    mode = ctx.user_data.get("mode")

    # ---------- учёт рабочих часов ----------
    if mode in ("wh_in", "wh_edit", "wh_edit_val"):
        return await hours_text(update, ctx, text)

    if mode in ("frm_fill", "frm_edit"):
        return await on_form_text(update, ctx, text)

    if mode == "wo_add":
        return await on_wo_text(update, ctx, text)

    if mode == "oq_retype":
        return await on_oq_text(update, ctx, text)

    if mode in ("io_rest", "io_items"):
        return await on_io_text(update, ctx, text)

    if mode in ("reg_name", "reg_rate", "reg_pos", "wh_set"):
        return await on_reg_text(update, ctx, text)

    if mode == "msg_admin":
        return await send_admin_message(update, ctx, text)

    if mode == "adm_say" and update.effective_user.id in ADMIN_IDS:
        to = ctx.user_data.pop("say_uid", None)
        ctx.user_data.pop("mode", None)
        try:
            await ctx.bot.send_message(to, text)
            return await update.message.reply_text("✅ Отправлено.")
        except Exception:
            return await update.message.reply_text("Не получилось отправить: пользователь недоступен.")

    if mode == "adm_reply" and update.effective_user.id in ADMIN_IDS:
        to = ctx.user_data.pop("reply_uid", None)
        ctx.user_data.pop("mode", None)
        try:
            await ctx.bot.send_message(to, f"✉️ Ответ админа:\n\n{text}")
            return await update.message.reply_text("✅ Отправлено.")
        except Exception:
            return await update.message.reply_text("Не получилось отправить: пользователь недоступен.")

    if mode == "ord_add":
        return await on_ord_text(update, ctx, text)

    if mode == "ed_photo":
        return await update.message.reply_text("Жду фото 📷 (или нажми любую кнопку меню, чтобы отменить).")

    if mode == "ed_text":
        return await on_edit_text(update, ctx, text)

    if mode == "prep_vol":
        return await on_prep_text(update, ctx, text)

    # ---------- раздел «Системное» ----------
    if mode in ("inf_search", "inf_vol", "inf_order"):
        if not section_open(update.effective_user.id):
            ctx.user_data.pop("mode", None)
            return await update.message.reply_text("🔒 Раздел закрыт. Нажми «⚙️ Системное».")
        return await on_infusion_text(update, ctx, text)

    # ---------- ввод позиции ревизии ----------
    if mode == "rev":
        data = load_revisions()
        sid = data.get("active")
        if not sid or sid not in data["sessions"]:
            ctx.user_data.pop("mode", None)
            return await update.message.reply_text(
                "Ревизия не активна.\nНажми «📋 Ревизия» → «Начать ревизию».",
                reply_markup=rev_menu_kb())
        lines = [l.strip() for l in text.splitlines() if l.strip()]
        sess = data["sessions"][sid]
        who = update.effective_user.first_name or "—"
        uid = update.effective_user.id

        # --- одна позиция ---
        if len(lines) <= 1:
            r = apply_item(sess, text, uid, who)
            if not r["ok"]:
                if r["err"] == "ambiguous":
                    return await ask_ambiguous(update.message, ctx, text, r)
                if r["err"] in ("nothing", "toomuch", "empty", "zero"):
                    return await update.message.reply_text(r["msg"])
                return await update.message.reply_text(
                    "Не понял позицию.\nФормат: название и объём в литрах.\n"
                    "Например: лаб 50 11,3\n"
                    "Можно сразу списком: каждая позиция с новой строки.")
            save_revisions(data)
            if r.get("premix"):
                text_out = r["msg"] + f"\n\nВсего в ревизии: {ru(session_total(sess))} л"
                if r["assumed_ml"]:
                    text_out += "\n⚠️ Число без единиц и ≥ 100 — принял как мл. Если это были литры, нажми «Отменить» и напиши «… 0,8 л»."
                kbp = InlineKeyboardMarkup(list(rev_work_kb().inline_keyboard)
                                           + [[InlineKeyboardButton("↩️ Отменить этот премикс", callback_data=f"rev|undob|{r['batch']}")]])
                chunks = chunk_lines(text_out.split("\n"))
                for i, ch in enumerate(chunks):
                    await update.message.reply_text(ch, reply_markup=kbp if i == len(chunks) - 1 else None)
                return
            added, it = r["msg"], r["it"]
            if r["assumed_ml"]:
                added += ("\n⚠️ Число без единиц и ≥ 100 — принял как мл. "
                          "Если это были литры, нажми «Отменить» и напиши «… 400 л».")
            tail = f"Итого по позиции: {ru(it['volume_l'])} л"
            if it.get("entries", 1) > 1:
                tail += f" ({it['entries']} ввода)"
            if r.get("sub"):
                tail = ""
            return await update.message.reply_text(
                f"{added}\n{tail}".rstrip(), reply_markup=rev_work_kb())

        # --- пачка: каждая строка — отдельная позиция ---
        batch = uuid.uuid4().hex[:8]
        out, ok_n, total, asks = [], 0, 0.0, []
        for line in lines:
            r = apply_item(sess, line, uid, who, batch)
            out.append(r["msg"] + (" ⚠️ принял как мл" if r.get("assumed_ml") else ""))
            if r["ok"]:
                ok_n += 1
                total += r["vol"]
            elif r.get("err") == "ambiguous":
                asks.append((line, r))
        if ok_n:
            save_revisions(data)
        head = f"📥 Принято {ok_n} из {len(lines)} · {'+' if total >= 0 else '−'}{ru(abs(total))} л"
        if asks:
            head += f" · ждут уточнения: {len(asks)}"
        foot = f"Всего в ревизии: {ru(session_total(sess))} л"
        if ok_n + len(asks) < len(lines):
            foot += "\nПовтори только строки с ❌."
        kb = rev_work_kb()
        if ok_n:
            kb = InlineKeyboardMarkup(
                list(kb.inline_keyboard)
                + [[InlineKeyboardButton("↩️ Отменить последнее добавленное сообщение",
                                         callback_data=f"rev|undob|{batch}")]])
        chunks = chunk_lines([head, ""] + out + ["", foot])
        for i, c in enumerate(chunks):
            await update.message.reply_text(c, reply_markup=kb if i == len(chunks) - 1 else None)
        for line, r in asks:
            await ask_ambiguous(update.message, ctx, line, r, batch)
        return

    # ---------- расчёт премикса ----------
    if mode == "calc":
        name = ctx.user_data.get("pending")
        if not name or name not in COCKTAILS:
            ctx.user_data.pop("mode", None)
            return await update.message.reply_text(
                "Выбери коктейль кнопкой внизу 👇", reply_markup=main_reply_kb())
        ml = parse_volume(text)
        if not ml or ml <= 0:
            return await update.message.reply_text("Не понял объём. Например: 0.5 или 500")
        if is_guest(update.effective_user.id):
            await update.message.reply_text(guest_recipe_text(name, ml))
            kb = list_kb("calc")
        else:
            await update.message.reply_text(recipe_text(name, ml))
            kb = InlineKeyboardMarkup([[InlineKeyboardButton("⚠️ Что-то заканчивается?", callback_data=f"ord|pk|{list(COCKTAILS).index(name)}")]]
                                      + list(list_kb("calc").inline_keyboard))
        return await update.message.reply_text(
            f"Можно ввести другой объём для «{name}» или выбрать другой коктейль.",
            reply_markup=kb)

    return await update.message.reply_text(
        "Выбери кнопку внизу 👇", reply_markup=main_reply_kb())

# ---------- доступ только для одобренных ----------

def _parse_ids(raw: str) -> set:
    return {int(x) for x in raw.replace(" ", "").split(",") if x.strip().lstrip("-").isdigit()}

ADMIN_IDS = _parse_ids(os.environ.get("ADMIN_IDS", ""))       # администраторы (всегда допущены)
STATIC_ALLOWED = _parse_ids(os.environ.get("ALLOWED_IDS", ""))  # постоянный список из переменных
ACCESS_FILE = _data("access.json")                                    # одобренные через кнопку

def load_allowed() -> set:
    try:
        with open(ACCESS_FILE, encoding="utf-8") as f:
            return set(json.load(f))
    except Exception:
        return set()

def save_allowed(ids: set):
    tmp = ACCESS_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(sorted(ids), f)
    os.replace(tmp, ACCESS_FILE)
    schedule_backup()

GUEST_FILE = _data("guest_access.json")        # гостевой доступ: без цифр, методов и закрытых разделов
_cur_uid = contextvars.ContextVar("cur_uid", default=0)     # кто сейчас пишет боту (ставит gatekeeper)

def load_guests() -> set:
    try:
        with open(GUEST_FILE, encoding="utf-8") as f:
            return set(json.load(f))
    except Exception:
        return set()

def save_guests(ids: set):
    tmp = GUEST_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(sorted(ids), f)
    os.replace(tmp, GUEST_FILE)
    schedule_backup()

def is_full(uid: int) -> bool:
    return uid in ADMIN_IDS or uid in STATIC_ALLOWED or uid in load_allowed()

def is_guest(uid: int) -> bool:
    return not is_full(uid) and uid in load_guests()

def is_allowed(uid: int) -> bool:
    return is_full(uid) or uid in load_guests()

def set_level(uid: int, level: str):
    full, guests = load_allowed(), load_guests()
    if level == "full":
        full.add(uid); guests.discard(uid)
    else:
        guests.add(uid); full.discard(uid)
    save_allowed(full)
    save_guests(guests)

GUEST_TEXT = "Дали доступ гостевой. Цифры и заготовки не видны"

# ---------- журнал действий пользователей (для админов: /activity) ----------

BTN_NAMES = {
    "rev|start": "▶️ Начал/продолжил ревизию", "rev|done": "🏁 Завершил ревизию", "rev|undo": "↩️ Отменил последнюю позицию",
    "rev|show": "📊 Смотрит итоги ревизии", "rev|list": "📚 Список ревизий", "rev|menu": "📋 Меню ревизии",
    "rev|delmenu": "🗑 Меню удаления ревизий",
}
BTN_PREFIXES = [
    ("rev|view|", "📂 Открыл ревизию"), ("rev|delask|", "🗑 Хочет удалить ревизию"), ("rev|delyes|", "🗑 УДАЛИЛ ревизию"),
    ("amb|", "❓ Уточнил позицию"), ("wh|in", "⏱ Нажал «Ввести часы»"), ("wh|stat", "⏱ Смотрит статистику часов"),
    ("wh|edit", "⏱ Открыл правку дат"), ("wh|delyes", "🗑 Удалил день часов"), ("wh|", "⏱ Часы (кнопка)"),
    ("io|", "📋 Заявки настойки (кнопка)"), ("ord|", "🛒 Нужно заказать (кнопка)"), ("alc|", "🍷 Алкоголь (кнопка)"), ("prep|", "🥫 Заготовки (кнопка)"), ("card|", "🍸 Открыл коктейль"), ("list|", "🍸 Список коктейлей"), ("acc|", "🔔 Решение по доступу"),
]
MODE_NAMES = {"rev": "✍️ Ввод в ревизию", "wh_in": "⏱ Ввод часов", "wh_edit": "⏱ Правка часов", "wh_edit_val": "⏱ Правка часов",
              "calc": "🧮 Расчёт", "inf_search": "🔎 Поиск настойки", "inf_vol": "🧪 Объём настойки",
              "inf_order": "🧾 Заявка на настойки", "prep_vol": "🥫 Объём заготовки", "ed_text": "✏️ Редактор рецептур", "ed_photo": "📷 Фото коктейля", "ord_add": "🛒 Добавление в заказ", "msg_admin": "📨 Сообщение админу", "adm_say": "✉️ Сообщение от бота", "wo_add": "🗑 Списания", "frm_fill": "📝 Заполнение заявки", "frm_edit": "✏️ Бланк заявки", "io_rest": "📋 Заявка настойки", "oq_retype": "✍️ Уточнение позиции", "io_items": "📋 Заявка настойки", "reg_name": "📝 Регистрация в учёте часов", "reg_rate": "📝 Регистрация в учёте часов", "reg_pos": "📝 Регистрация в учёте часов", "wh_set": "⚙️ Профиль часов"}
_act_writes = {"n": 0}

def log_activity(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Записывает действие сотрудника. Пароль раздела не сохраняется. Ошибка записи никогда не мешает боту."""
    try:
        u = update.effective_user
        mode = ctx.user_data.get("mode")
        if update.callback_query:
            kind, raw = "btn", update.callback_query.data or ""
        elif update.message and update.message.text:
            kind, raw = "msg", update.message.text
        elif update.message and update.message.document:
            kind, raw = "file", update.message.document.file_name or ""
        else:
            return
        if kind == "msg" and mode == "pw_section":
            raw = "(пароль скрыт)"
        entry = {"ts": now_local().strftime("%Y-%m-%d %H:%M:%S"), "uid": u.id, "name": u.full_name,
                 "kind": kind, "mode": mode, "text": raw[:300]}
        with open(ACTIVITY_FILE, "a", encoding="utf-8") as f:
            f.write(json.dumps(entry, ensure_ascii=False) + "\n")
        _act_writes["n"] += 1
        if _act_writes["n"] % 200 == 0:                   # журнал не растёт бесконечно: храним последние ~4000
            lines = _read_text(ACTIVITY_FILE).splitlines()
            if len(lines) > 5000:
                with open(ACTIVITY_FILE, "w", encoding="utf-8") as f:
                    f.write("\n".join(lines[-4000:]) + "\n")
    except Exception as e:
        print(f"[журнал действий] не записал: {e}")

def describe_activity(e: dict) -> str:
    raw = e.get("text", "")
    if e.get("kind") == "btn":
        if raw in BTN_NAMES:
            what = BTN_NAMES[raw]
        else:
            what = next((n for p, n in BTN_PREFIXES if raw.startswith(p)), f"🔘 Кнопка {raw}")
    elif e.get("kind") == "file":
        what = f"📎 Файл: {raw}"
    elif raw.startswith("/"):
        what = f"⌨️ {raw}"
    else:
        what = f"{MODE_NAMES.get(e.get('mode'), '💬 Сообщение')}: {raw}"
    d, t = e["ts"][:10], e["ts"][11:16]
    return f"{d[8:]}.{d[5:7]} {t} · {e.get('name', '?')} · {what}"

async def activity_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/activity — последние действия сотрудников. /activity 100, /activity сегодня, /activity Михаил, можно вместе."""
    if update.effective_user.id not in ADMIN_IDS:
        return
    n, today, who = 40, False, None
    for a in ctx.args or []:
        if a.isdigit():
            n = max(1, min(int(a), 300))
        elif a.lower() in ("сегодня", "today"):
            today = True
        else:
            who = a.lower()
    rows = []
    for ln in _read_text(ACTIVITY_FILE).splitlines():
        try:
            rows.append(json.loads(ln))
        except ValueError:
            continue
    if today:
        day = now_local().strftime("%Y-%m-%d")
        rows = [r for r in rows if r["ts"].startswith(day)]
    if who:
        rows = [r for r in rows if who in r.get("name", "").lower() or who == str(r.get("uid"))]
    if not rows:
        return await update.message.reply_text("Действий по такому запросу нет.")
    counts = {}
    for r in rows:
        counts[r.get("name", "?")] = counts.get(r.get("name", "?"), 0) + 1
    head = f"📜 Действия: показаны последние {min(n, len(rows))} из {len(rows)}"
    head += (" за сегодня" if today else "") + (f" · «{who}»" if who else "")
    head += "\nКто сколько: " + ", ".join(f"{k} — {v}" for k, v in sorted(counts.items(), key=lambda x: -x[1]))
    lines = [head, ""] + [describe_activity(r) for r in rows[-n:]]
    for chunk in chunk_lines(lines):
        await update.message.reply_text(chunk)

def access_kb(uid: int, reply: bool = False):
    rows = [[InlineKeyboardButton("✅ Полный доступ", callback_data=f"acc|full|{uid}"),
             InlineKeyboardButton("👤 Гостевой", callback_data=f"acc|guest|{uid}")],
            [InlineKeyboardButton("❌ Отклонить", callback_data=f"acc|no|{uid}")]]
    if reply:
        rows.insert(1, [InlineKeyboardButton("💬 Ответить", callback_data=f"acc|re|{uid}")])
    return InlineKeyboardMarkup(rows)

def _who(user) -> str:
    return f"{user.full_name} ({'@' + user.username if user.username else 'без username'}), ID {user.id}"

async def send_admin_message(update: Update, ctx: ContextTypes.DEFAULT_TYPE, text: str):
    user = update.effective_user
    if is_full(user.id):
        tag, kb = " [полный доступ]", InlineKeyboardMarkup([[InlineKeyboardButton("💬 Ответить", callback_data=f"acc|re|{user.id}")]])
    elif is_guest(user.id):
        tag, kb = " [гость]", InlineKeyboardMarkup([[InlineKeyboardButton("💬 Ответить", callback_data=f"acc|re|{user.id}"),
                                                     InlineKeyboardButton("✅ Полный доступ", callback_data=f"acc|full|{user.id}")]])
    else:
        tag, kb = "", access_kb(user.id, reply=True)
    for admin in ADMIN_IDS:
        try:
            await ctx.bot.send_message(admin, f"✉️ Сообщение от {_who(user)}{tag}:\n\n{text[:1500]}", reply_markup=kb)
        except Exception as e:
            print(f"[доступ] не удалось написать админу {admin}: {e}")
    await update.message.reply_text("✅ Отправлено админу. Ответ придёт сюда. Можно написать ещё.")

async def gatekeeper(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Пропускает только одобренных (полный или гостевой доступ). Остальным отвечает и останавливает обработку."""
    user = update.effective_user
    if user is None:
        raise ApplicationHandlerStop
    _cur_uid.set(user.id)
    if user.id in load_banned() and user.id not in ADMIN_IDS:
        if q := update.callback_query:
            await q.answer("Доступ закрыт", show_alert=True)
        elif update.message:
            await update.message.reply_text("⛔ Доступ к боту закрыт.")
        raise ApplicationHandlerStop
    q = update.callback_query
    if q and q.data == "msg|admin":                         # «Написать админу» доступно всем, в том числе без доступа
        await q.answer()
        ctx.user_data["mode"] = "msg_admin"
        await q.message.reply_text("✉️ Напиши сообщение админу одним сообщением (кто ты и зачем нужен доступ).")
        raise ApplicationHandlerStop
    if is_allowed(user.id):
        log_activity(update, ctx)
        return
    if q:
        await q.answer("Нет доступа", show_alert=True)
    elif update.message:
        if ctx.user_data.get("mode") == "msg_admin" and update.message.text and not update.message.text.startswith("/"):
            await send_admin_message(update, ctx, update.message.text.strip())
            raise ApplicationHandlerStop
        await update.message.reply_text(
            "⛔ Бот только для сотрудников.\n"
            f"Твой ID: {user.id}\n"
            "Запрос на доступ отправлен администратору. Можешь написать ему сообщение 👇",
            reply_markup=WRITE_ADMIN_KB)
        requested = ctx.bot_data.setdefault("requested", set())
        if user.id not in requested:
            requested.add(user.id)
            for admin in ADMIN_IDS:
                try:
                    await ctx.bot.send_message(admin, f"🔔 Запрос доступа\n{_who(user)}", reply_markup=access_kb(user.id))
                except Exception as e:
                    print(f"[доступ] не удалось написать админу {admin}: {e}")
    raise ApplicationHandlerStop

async def on_access(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if q.from_user.id not in ADMIN_IDS:
        return await q.answer("Только для администратора", show_alert=True)
    await q.answer()
    try:
        _, action, uid = q.data.split("|")
        uid = int(uid)
    except ValueError:
        return
    base = q.message.text or ""
    if action == "re":
        ctx.user_data.update(mode="adm_reply", reply_uid=uid)
        return await q.message.reply_text(f"💬 Напиши ответ для {uid} одним сообщением.")
    if uid in ADMIN_IDS or uid in STATIC_ALLOWED:
        return await q.edit_message_text(base + "\n\n(Этот пользователь задан в переменных, у него полный доступ.)")
    if action in ("ok", "full"):
        set_level(uid, "full")
        await q.edit_message_text(base + "\n\n✅ Выдан полный доступ")
        note = "✅ Доступ открыт."
    elif action == "guest":
        set_level(uid, "guest")
        await q.edit_message_text(base + "\n\n👤 Выдан гостевой доступ")
        note = GUEST_TEXT
    else:
        await q.edit_message_text(base + "\n\n❌ Отклонено")
        return
    try:
        await ctx.bot.send_message(uid, note, reply_markup=menu_for(uid))
        mark_menu(uid)
    except Exception:
        pass

async def users_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id not in ADMIN_IDS:
        return
    full = sorted(load_allowed() | STATIC_ALLOWED)
    guests = sorted(load_guests() - set(full))
    await update.message.reply_text(
        "Полный доступ:\n" + ("\n".join(f"• {i}" for i in full) or "— пока никого")
        + "\n\nГостевой доступ:\n" + ("\n".join(f"• {i}" for i in guests) or "— никого")
        + "\n\nУбрать доступ: /remove ID\nСделать гостем: /guest ID · дать полный: /full ID")

async def level_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/guest ID — перевести в гости, /full ID — дать полный доступ."""
    if update.effective_user.id not in ADMIN_IDS:
        return
    cmd = update.message.text.split()[0].lstrip("/").split("@")[0].lower()
    if not ctx.args or not ctx.args[0].lstrip("-").isdigit():
        return await update.message.reply_text("Формат: /guest 123456789 или /full 123456789")
    uid = int(ctx.args[0])
    if uid in ADMIN_IDS or uid in STATIC_ALLOWED:
        return await update.message.reply_text("Этот пользователь задан в переменных (ADMIN_IDS / ALLOWED_IDS), у него всегда полный доступ.")
    set_level(uid, "full" if cmd == "full" else "guest")
    await update.message.reply_text(f"{'✅ Полный' if cmd == 'full' else '👤 Гостевой'} доступ: {uid}")
    try:
        await ctx.bot.send_message(uid, ("✅ Доступ открыт." if cmd == "full" else GUEST_TEXT), reply_markup=menu_for(uid))
        mark_menu(uid)
    except Exception:
        pass

async def remove_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id not in ADMIN_IDS:
        return
    if not ctx.args or not ctx.args[0].lstrip("-").isdigit():
        return await update.message.reply_text("Формат: /remove 123456789")
    uid = int(ctx.args[0])
    if uid in ADMIN_IDS or uid in STATIC_ALLOWED:
        return await update.message.reply_text(
            "Этот пользователь задан в переменных окружения (ADMIN_IDS / ALLOWED_IDS), "
            "убрать его можно только там.")
    ids, guests = load_allowed(), load_guests()
    if uid not in ids and uid not in guests:
        return await update.message.reply_text("Такого ID нет в списке.")
    ids.discard(uid)
    guests.discard(uid)
    save_allowed(ids)
    save_guests(guests)
    ctx.bot_data.get("requested", set()).discard(uid)
    await update.message.reply_text(f"Доступ убран: {uid}")

def _is_admin(update):
    return update.effective_user.id in ADMIN_IDS

async def alias_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/alias ДМ = Джин на малине — запомнить написание и склеить в текущей ревизии."""
    if not _is_admin(update):
        return
    raw = " ".join(ctx.args) if ctx.args else ""
    if "=" not in raw:
        return await update.message.reply_text(
            "Формат: /alias как_пишут = Каноническое название\n"
            "Например: /alias ДМ = Джин на малине\n"
            "Несколько написаний сразу: /alias ДМ; малина лайм = Джин на малине")
    left, right = (x.strip() for x in raw.split("=", 1))
    variants = [v.strip() for v in left.split(";") if v.strip()]
    if not variants or not right:
        return await update.message.reply_text("Пусто слева или справа от «=».")
    refresh_products()
    canonical = next((k for k in PRODUCTS if canon(k) == canon(right)), right)
    lst = PRODUCTS.setdefault(canonical, [])
    for v in variants:
        if v not in lst and v != canonical:
            lst.append(v)
    save_products()
    msg = f"✅ «{canonical}» ← {', '.join(variants)}"
    data = load_revisions()
    sid = data.get("active")
    if sid and sid in data["sessions"]:
        n = merge_session(data["sessions"][sid])
        save_revisions(data)
        msg += f"\nВ текущей ревизии склеено строк: {n}"
    await update.message.reply_text(msg)

async def merge_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/merge — пересобрать активную ревизию по словарю (после ручной правки products.json)."""
    if not _is_admin(update):
        return
    refresh_products()
    data = load_revisions()
    sid = data.get("active")
    if not sid or sid not in data["sessions"]:
        return await update.message.reply_text("Активной ревизии нет. Открой её через «Список ревизий».")
    n = merge_session(data["sessions"][sid])
    save_revisions(data)
    await update.message.reply_text(f"Готово. Склеено строк: {n}")

async def products_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not _is_admin(update):
        return
    refresh_products()
    if not PRODUCTS:
        return await update.message.reply_text("Словарь пуст. Добавляй: /alias ДМ = Джин на малине")
    lines = [f"• {k}" + (f" [арт. {ARTICLES[k]}]" if k in ARTICLES else "")
             + f" ← {', '.join(v) or '—'}" for k, v in PRODUCTS.items()]
    for chunk in chunk_lines(lines):
        await update.message.reply_text(chunk)

async def lockall_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/lockall — сбросить доступ к закрытому разделу у всех (например, после смены пароля)."""
    if not _is_admin(update):
        return
    _save_section_ids(set())
    await update.message.reply_text("🔒 Доступ к разделу сброшен у всех. Админы по-прежнему заходят без пароля.")

def main():
    app = Application.builder().token(os.environ["BOT_TOKEN"]).post_init(on_start_notice).build()
    if not ADMIN_IDS:
        print("[доступ] ВНИМАНИЕ: ADMIN_IDS не задан, бот закрыт для всех")
    if not SECTION_PASS:
        print("[раздел] BOT_PASS не задан: «Системное» закрыт для всех, кроме админов")
    app.add_handler(TypeHandler(Update, gatekeeper), group=-1)
    app.add_handler(CallbackQueryHandler(on_access, pattern=r"^acc\|"))
    app.add_handler(CommandHandler("users", users_cmd))
    app.add_handler(CommandHandler("remove", remove_cmd))
    app.add_handler(CommandHandler(["guest", "full"], level_cmd))
    app.add_handler(CommandHandler("alias", alias_cmd))
    app.add_handler(CommandHandler("merge", merge_cmd))
    app.add_handler(CommandHandler("products", products_cmd))
    app.add_handler(CommandHandler("activity", activity_cmd))
    app.add_handler(CommandHandler("remind_test", remind_test_cmd))
    app.add_handler(CommandHandler("report", report_cmd))
    app.add_handler(MessageHandler(filters.StatusUpdate.WEB_APP_DATA, on_webapp_data))
    app.add_handler(MessageHandler(filters.PHOTO | filters.Document.IMAGE, on_photo))
    app.add_handler(CommandHandler("lockall", lockall_cmd))
    app.add_handler(CommandHandler("hours_backup", hours_backup_cmd))
    app.add_handler(MessageHandler(filters.Document.ALL, restore_doc))
    app.add_handler(TypeHandler(Update, sync_menu), group=1)
    app.add_error_handler(on_error)
    app.add_handler(CommandHandler("start", start))
    app.add_handler(CommandHandler("menu", menu))
    app.add_handler(CommandHandler("rev", rev_cmd))
    app.add_handler(CallbackQueryHandler(on_button))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, on_text))
    app.run_polling()

if __name__ == "__main__":
    main()
