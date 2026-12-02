import difflib, json, os, re
from telegram.ext import ApplicationHandlerStop, TypeHandler
from datetime import datetime
from telegram import (Update, InlineKeyboardButton, InlineKeyboardMarkup,
                      ReplyKeyboardMarkup, KeyboardButton)
from telegram.ext import (Application, CommandHandler, CallbackQueryHandler,
                          MessageHandler, filters, ContextTypes)

COCKTAILS_FILE = "cocktails.json"
COCKTAILS = {}
_cocktails_mtime = 0.0
_cocktails_error = None

def refresh_cocktails():
    """Перечитывает cocktails.json, если файл изменился.
    Возвращает текст ошибки (или None). При ошибке остаётся прошлая версия."""
    global COCKTAILS, _cocktails_mtime, _cocktails_error
    try:
        mtime = os.path.getmtime(COCKTAILS_FILE)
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
        COCKTAILS = data
        _cocktails_error = None
    except Exception as e:
        _cocktails_error = str(e)
        print(f"[коктейли] ошибка в {COCKTAILS_FILE}: {e}")
    return _cocktails_error

refresh_cocktails()

REV_FILE = "revisions.json"
SIMILARITY = 0.85      # порог схожести названий для склейки опечаток

EMPTY_CARD = "Состав на порцию пока не заполнен."
EMPTY_PREMIX = "Состав премикса пока не заполнен."

def fmt(x: float) -> str:
    return f"{x:.2f}".rstrip("0").rstrip(".")

def ru(x: float) -> str:
    """Число с запятой вместо точки — как принято в русском."""
    return f"{x:.3f}".rstrip("0").rstrip(".").replace(".", ",")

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

ITEM_RE = re.compile(r"^(.*?)\s*(\d+(?:[.,]\d+)?)\s*(мл|ml|л|l|литр\w*)?$", re.IGNORECASE)

def parse_item(text: str):
    """'лаб 50 11,3' -> ('лаб 50', 11.3). Объём в литрах, последнее число."""
    t = text.replace(",", ".").strip()
    m = ITEM_RE.match(t)
    if not m:
        return None
    name = m.group(1).strip(" -–—\t.")
    try:
        vol = float(m.group(2))
    except ValueError:
        return None
    unit = (m.group(3) or "").lower()
    if unit in ("мл", "ml"):
        vol = vol / 1000
    if not name:
        return None
    return name, vol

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

def canon(name: str):
    """Название -> (цифры, буквы, слова). 'Лаб-40' и 'водка лаб40' дают одно и то же."""
    s = name.lower().replace("ё", "е").translate(HOMOGLYPHS)
    s = re.sub(r"[^0-9a-zа-я]+", " ", s)
    tokens = s.split()
    weight = [t for t in tokens if t not in NOISE_WORDS]
    if weight:
        tokens = weight
    core = [t for t in tokens if t not in PREPOSITIONS]
    if core:
        tokens = core
    joined = "".join(tokens)
    digits = tuple(sorted(re.findall(r"\d+", joined)))
    letters = re.sub(r"\d+", "", joined)
    # слова без цифр внутри: «лаб40» и «лаб 40» дают одинаковый ['лаб']
    words = [w for w in (re.sub(r"\d+", "", t) for t in tokens) if w]
    return digits, letters, words

def find_existing(items, name: str):
    """Ключ уже записанной позиции, если новая запись значит то же самое."""
    d, l, w = canon(name)

    for key, it in items.items():
        if canon(it["name"]) == (d, l, w):
            return key

    best = None
    for key, it in items.items():
        d2, l2, w2 = canon(it["name"])
        # разные цифры в названии — разные позиции: лаб 40 ≠ лаб 50
        if d != d2:
            continue

        # одна запись уточняет другую: «чача асканели» ⊂ «чача асканели платина»
        short_words = w if len(w) <= len(w2) else w2
        short_l, long_l = (l, l2) if len(l) <= len(l2) else (l2, l)
        if len(short_words) >= 2 and len(short_l) >= 6 and long_l.startswith(short_l):
            return key

        # опечатка: «лфб 40» ≈ «лаб 40»
        if len(l) >= 4 and len(l2) >= 4:
            r = difflib.SequenceMatcher(None, l, l2).ratio()
            if r >= SIMILARITY and (best is None or r > best[1]):
                best = (key, r)
    return best[0] if best else None

# ---------- составы ----------

def serving_text(name: str) -> str:
    c = COCKTAILS[name]
    lines = [f"{c.get('emoji', '🍸')} {name} — на порцию", ""]
    serving = c.get("serving")
    if not serving:
        lines.append(EMPTY_CARD)
        return "\n".join(lines)
    for i in serving:
        lines.append(f"• {i['name']}: {i['amount']}")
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
                      f"не равна объёму {fmt_amount(ml, 'мл')} — проверьте рецепт"]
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

def session_items(sess):
    return sorted(sess.get("items", {}).values(), key=lambda i: i["name"].lower())

def session_total(sess):
    return sum(i["volume_l"] for i in sess.get("items", {}).values())

def session_text(sess, title: str) -> str:
    items = session_items(sess)
    lines = [f"📋 {title}", f"Начата: {sess.get('started_at', '—')} · {sess.get('started_by', '—')}"]
    if not items:
        lines += ["", "Пока ни одной позиции."]
        return "\n".join(lines)
    lines.append("")
    for i in items:
        mark = f" ({i['entries']}×)" if i.get("entries", 1) > 1 else ""
        lines.append(f"• {i['name']}: {ru(i['volume_l'])} л{mark}")
    lines += ["", f"Всего: {ru(session_total(sess))} л · позиций: {len(items)}"]
    return "\n".join(lines)

# ---------- клавиатуры ----------

BTN_COCKTAILS = "🍹 Коктейли"
BTN_CALC = "🧮 Калькулятор премиксов"
BTN_REV = "📋 Ревизия"

def main_reply_kb():
    return ReplyKeyboardMarkup(
        [
            [KeyboardButton(BTN_COCKTAILS)],
            [KeyboardButton(BTN_CALC)],
            [KeyboardButton(BTN_REV)],
        ],
        resize_keyboard=True,
        is_persistent=True,
    )

def list_kb(mode: str):
    prefix = "card" if mode == "card" else "calc"
    rows, row = [], []
    for name, c in COCKTAILS.items():
        row.append(InlineKeyboardButton(f"{c.get('emoji', '🍸')} {name}",
                                        callback_data=f"{prefix}|{name}"))
        if len(row) == 2:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    if not rows:
        rows = [[InlineKeyboardButton("Список пуст", callback_data="noop")]]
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
        [InlineKeyboardButton("📊 Итоги", callback_data="rev|show")],
        [InlineKeyboardButton("🏁 Завершить ревизию", callback_data="rev|done")],
    ])

def rev_list_kb(data):
    sessions = data.get("sessions", {})
    rows = []
    for sid in reversed(list(sessions.keys())):
        s = sessions[sid]
        n = len(s.get("items", {}))
        mark = "🟢 " if sid == data.get("active") else ""
        label = f"{mark}{s.get('started_at', sid)} · {n} поз. · {ru(session_total(s))} л"
        rows.append([InlineKeyboardButton(label[:60], callback_data=f"rev|view|{sid}")])
    rows.append([InlineKeyboardButton("← Назад", callback_data="rev|menu")])
    return InlineKeyboardMarkup(rows)

# ---------- обработчики ----------

async def start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data.clear()
    err = refresh_cocktails()
    if err:
        await update.message.reply_text(
            f"Ошибка в cocktails.json:\n{err}\n\nИспользую прошлую версию рецептов.")
    await update.message.reply_text(
        f"Коктейлей в базе: {len(COCKTAILS)} 👇",
        reply_markup=main_reply_kb())
    await update.message.reply_text("Коктейли:", reply_markup=list_kb("card"))

async def menu(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    refresh_cocktails()
    ctx.user_data.clear()
    await update.message.reply_text("Коктейли:", reply_markup=list_kb("card"))

async def rev_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data.pop("mode", None)
    await update.message.reply_text("Ревизия склада. Выберите действие:",
                                    reply_markup=rev_menu_kb())

async def on_button(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    refresh_cocktails()
    q = update.callback_query
    await q.answer()
    d = q.data

    if d == "noop":
        return

    if d.startswith("list|"):
        mode = d.split("|", 1)[1]
        ctx.user_data.pop("mode", None)
        title = "Коктейли:" if mode == "card" else "Выберите коктейль для расчёта:"
        await q.edit_message_text(title, reply_markup=list_kb(mode))

    elif d.startswith("card|"):
        name = d.split("|", 1)[1]
        ctx.user_data.pop("mode", None)
        if name not in COCKTAILS:
            await q.edit_message_text("Этого коктейля больше нет в списке.",
                                      reply_markup=back_kb("card"))
            return
        await q.edit_message_text(serving_text(name), reply_markup=back_kb("card"))

    elif d.startswith("calc|"):
        name = d.split("|", 1)[1]
        if name not in COCKTAILS:
            await q.edit_message_text("Этого коктейля больше нет в списке.",
                                      reply_markup=back_kb("calc"))
            return
        ctx.user_data["mode"] = "calc"
        ctx.user_data["pending"] = name
        await q.edit_message_text(
            f"Введите объём премикса для «{name}».\nНапример: 0.5 или 500",
            reply_markup=back_kb("calc"))

    # ---------- ревизия ----------

    elif d == "rev|menu":
        ctx.user_data.pop("mode", None)
        await q.edit_message_text("Ревизия склада. Выберите действие:",
                                  reply_markup=rev_menu_kb())

    elif d == "rev|start":
        data = load_revisions()
        sid = data.get("active")
        if sid and sid in data["sessions"]:
            sess = data["sessions"][sid]
            ctx.user_data["mode"] = "rev"
            await q.edit_message_text(
                session_text(sess, "Ревизия уже идёт — продолжаем её"),
                reply_markup=rev_work_kb())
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
            "Повторный ввод той же позиции суммируется.")

    elif d == "rev|list":
        data = load_revisions()
        if not data["sessions"]:
            await q.edit_message_text(
                "Сохранённых ревизий пока нет.",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("← Назад", callback_data="rev|menu")]]))
            return
        await q.edit_message_text("Выберите ревизию:",
                                  reply_markup=rev_list_kb(data))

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
                "Сначала завершите её, потом откройте эту.",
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
        await q.edit_message_text(
            session_text(sess, "Ревизия открыта для дописывания"),
            reply_markup=rev_work_kb())
        await q.message.reply_text(
            "Можно дописывать позиции.\nНапример: лаб 50 11,3")

    elif d == "rev|show":
        data = load_revisions()
        sid = data.get("active")
        if not sid or sid not in data["sessions"]:
            await q.edit_message_text("Активной ревизии нет.",
                                      reply_markup=rev_menu_kb())
            return
        await q.message.reply_text(
            session_text(data["sessions"][sid], "Текущая ревизия"),
            reply_markup=rev_work_kb())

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
        await q.edit_message_text(
            session_text(sess, "Ревизия завершена"), reply_markup=None)

async def on_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    refresh_cocktails()
    text = (update.message.text or "").strip()

    if text == BTN_COCKTAILS:
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text("Коктейли:", reply_markup=list_kb("card"))

    if text == BTN_CALC:
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text(
            "Выберите коктейль для расчёта:", reply_markup=list_kb("calc"))

    if text == BTN_REV:
        ctx.user_data.pop("mode", None)
        return await update.message.reply_text("Ревизия склада. Выберите действие:",
                                               reply_markup=rev_menu_kb())

    mode = ctx.user_data.get("mode")

    # ---------- ввод позиции ревизии ----------
    if mode == "rev":
        data = load_revisions()
        sid = data.get("active")
        if not sid or sid not in data["sessions"]:
            ctx.user_data.pop("mode", None)
            return await update.message.reply_text(
                "Ревизия не активна.\nНажмите «📋 Ревизия» → «Начать ревизию».",
                reply_markup=rev_menu_kb())
        parsed = parse_item(text)
        if not parsed:
            return await update.message.reply_text(
                "Не понял позицию.\nФормат: название и объём в литрах.\n"
                "Например: лаб 50 11,3")
        name, vol = parsed
        if vol <= 0:
            return await update.message.reply_text("Объём должен быть больше нуля.")
        sess = data["sessions"][sid]
        items = sess.setdefault("items", {})
        key = find_existing(items, name)
        if key is not None:
            it = items[key]
            it["volume_l"] = it["volume_l"] + vol
            it["entries"] = it.get("entries", 1) + 1
            it.setdefault("aliases", [])
            if name != it["name"] and name not in it["aliases"]:
                it["aliases"].append(name)
            same = canon(name) == canon(it["name"])
            added = (f"➕ {it['name']}: +{ru(vol)} л" if same
                     else f"➕ «{name}» → записано в «{it['name']}»: +{ru(vol)} л")
        else:
            d, l, _ = canon(name)
            key = f"{'-'.join(d)}|{l}"
            it = {"name": name, "volume_l": vol, "entries": 1, "aliases": []}
            items[key] = it
            added = f"✅ {name}: {ru(vol)} л"
        it.setdefault("by", [])
        if len(it["by"]) < 20:
            it["by"].append(update.effective_user.first_name or "—")
        save_revisions(data)
        tail = f"Итого по позиции: {ru(it['volume_l'])} л"
        if it.get("entries", 1) > 1:
            tail += f" ({it['entries']} ввода)"
        return await update.message.reply_text(
            f"{added}\n{tail}",
            reply_markup=rev_work_kb())

    # ---------- расчёт премикса ----------
    if mode == "calc":
        name = ctx.user_data.get("pending")
        if not name or name not in COCKTAILS:
            ctx.user_data.pop("mode", None)
            return await update.message.reply_text(
                "Выберите коктейль кнопкой внизу 👇", reply_markup=main_reply_kb())
        ml = parse_volume(text)
        if not ml or ml <= 0:
            return await update.message.reply_text("Не понял объём. Например: 0.5 или 500")
        await update.message.reply_text(recipe_text(name, ml))
        return await update.message.reply_text(
            f"Можно ввести другой объём для «{name}» или выбрать другой коктейль.",
            reply_markup=list_kb("calc"))

    return await update.message.reply_text(
        "Выберите кнопку внизу 👇", reply_markup=main_reply_kb())

# ---------- доступ только для одобренных ----------

def _parse_ids(raw: str) -> set:
    return {int(x) for x in raw.replace(" ", "").split(",") if x.strip().lstrip("-").isdigit()}

ADMIN_IDS = _parse_ids(os.environ.get("ADMIN_IDS", ""))       # администраторы (всегда допущены)
STATIC_ALLOWED = _parse_ids(os.environ.get("ALLOWED_IDS", ""))  # постоянный список из переменных
ACCESS_FILE = "access.json"                                    # одобренные через кнопку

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

def is_allowed(uid: int) -> bool:
    return uid in ADMIN_IDS or uid in STATIC_ALLOWED or uid in load_allowed()

async def gatekeeper(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Пропускает только одобренных. Остальным отвечает и останавливает обработку."""
    user = update.effective_user
    if user is None:
        raise ApplicationHandlerStop
    if is_allowed(user.id):
        return
    if update.callback_query:
        await update.callback_query.answer("Нет доступа", show_alert=True)
    elif update.message:
        await update.message.reply_text(
            "⛔ Бот только для сотрудников.\n"
            f"Ваш ID: {user.id}\n"
            "Запрос на доступ отправлен администратору.")
        requested = ctx.bot_data.setdefault("requested", set())
        if user.id not in requested:
            requested.add(user.id)
            uname = f"@{user.username}" if user.username else "без username"
            kb = InlineKeyboardMarkup([[
                InlineKeyboardButton("✅ Одобрить", callback_data=f"acc|ok|{user.id}"),
                InlineKeyboardButton("❌ Отклонить", callback_data=f"acc|no|{user.id}"),
            ]])
            for admin in ADMIN_IDS:
                try:
                    await ctx.bot.send_message(
                        admin,
                        f"🔔 Запрос доступа\n{user.full_name} ({uname})\nID: {user.id}",
                        reply_markup=kb)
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
    if action == "ok":
        ids = load_allowed()
        ids.add(uid)
        save_allowed(ids)
        await q.edit_message_text(f"✅ Доступ одобрен: {uid}")
        try:
            await ctx.bot.send_message(uid, "✅ Доступ открыт. Нажмите /start")
        except Exception:
            pass
    else:
        await q.edit_message_text(f"❌ Отклонено: {uid}")

async def users_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id not in ADMIN_IDS:
        return
    ids = sorted(load_allowed() | STATIC_ALLOWED)
    body = "\n".join(f"• {i}" for i in ids) or "— пока никого"
    await update.message.reply_text(
        f"Одобренные пользователи:\n{body}\n\nУбрать доступ: /remove ID")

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
    ids = load_allowed()
    if uid not in ids:
        return await update.message.reply_text("Такого ID нет в списке.")
    ids.discard(uid)
    save_allowed(ids)
    ctx.bot_data.get("requested", set()).discard(uid)
    await update.message.reply_text(f"Доступ убран: {uid}")

def main():
    app = Application.builder().token(os.environ["BOT_TOKEN"]).build()
    if not ADMIN_IDS:
        print("[доступ] ВНИМАНИЕ: ADMIN_IDS не задан, бот закрыт для всех")
    app.add_handler(TypeHandler(Update, gatekeeper), group=-1)
    app.add_handler(CallbackQueryHandler(on_access, pattern=r"^acc\|"))
    app.add_handler(CommandHandler("users", users_cmd))
    app.add_handler(CommandHandler("remove", remove_cmd))
    app.add_handler(CommandHandler("start", start))
    app.add_handler(CommandHandler("menu", menu))
    app.add_handler(CommandHandler("rev", rev_cmd))
    app.add_handler(CallbackQueryHandler(on_button))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, on_text))
    app.run_polling()

if __name__ == "__main__":
    main()
