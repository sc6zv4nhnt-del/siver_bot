"""Добавляет в бота поддержку артикулов из products.json.
Запуск (в папке с bot.py):  python add_articles.py
Если что-то не находится — файл НЕ меняется, будет написано, какой блок не найден."""
import shutil, sys

PATH = "bot.py"
src = open(PATH, encoding="utf-8").read()

if "ARTICLES" in src:
    print("Похоже, артикулы уже добавлены (в bot.py есть ARTICLES). Ничего не делаю.")
    sys.exit(0)

EDITS = [
 ("объявление словаря",
  '\nPRODUCTS = {}\n_products_mtime = 0.0\n',
  '\nPRODUCTS = {}\nARTICLES = {}      # {"Каноническое название": "артикул"}\n_products_mtime = 0.0\n'),

 ("чтение словаря: global",
  "    global PRODUCTS, _products_mtime\n    try:\n        mtime = os.path.getmtime(PRODUCTS_FILE)\n    except OSError:\n        PRODUCTS = {}\n        return\n",
  "    global PRODUCTS, ARTICLES, _products_mtime\n    try:\n        mtime = os.path.getmtime(PRODUCTS_FILE)\n    except OSError:\n        PRODUCTS, ARTICLES = {}, {}\n        return\n"),

 ("чтение словаря: разбор",
  "            PRODUCTS = {k: [str(a) for a in (v or [])] for k, v in data.items()}\n",
  '''            PRODUCTS, ARTICLES = {}, {}
            for k, v in data.items():
                if isinstance(v, dict):        # новый формат: {"article": "...", "aliases": [...]}
                    PRODUCTS[k] = [str(a) for a in (v.get("aliases") or [])]
                    if v.get("article") not in (None, ""):
                        ARTICLES[k] = str(v["article"]).strip()
                else:                          # старый формат: просто список написаний
                    PRODUCTS[k] = [str(a) for a in (v or [])]
'''),

 ("сохранение словаря",
  "        json.dump(PRODUCTS, f, ensure_ascii=False, indent=2)\n    os.replace(tmp, PRODUCTS_FILE)\n    _products_mtime = os.path.getmtime(PRODUCTS_FILE)\n",
  '''        out = {k: ({"article": ARTICLES[k], "aliases": v} if k in ARTICLES else v)
               for k, v in PRODUCTS.items()}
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
'''),

 ("отчёт: шапка",
  '    summary = [["Позиция", "Литры", "Вводов", "Кто вводил", "Варианты написания"]]\n',
  '    summary = [["Позиция", "Артикул", "Литры", "Вводов", "Кто вводил", "Варианты написания"]]\n'),

 ("отчёт: строки",
  '        summary.append([i["name"], ru(i["volume_l"]), i.get("entries", 1),\n',
  '        summary.append([i["name"], article_of(i["name"]), ru(i["volume_l"]), i.get("entries", 1),\n'),

 ("отчёт: итог",
  '    summary.append(["ИТОГО", ru(session_total(sess)), "", "", ""])\n',
  '    summary.append(["ИТОГО", "", ru(session_total(sess)), "", "", ""])\n'),

 ("команда /products",
  "    lines = [f\"• {k} ← {', '.join(v) or '—'}\" for k, v in PRODUCTS.items()]\n",
  "    lines = [f\"• {k}\" + (f\" [арт. {ARTICLES[k]}]\" if k in ARTICLES else \"\")\n             + f\" ← {', '.join(v) or '—'}\" for k, v in PRODUCTS.items()]\n"),
]

new = src
for title, old, rep in EDITS:
    if new.count(old) != 1:
        print(f"❌ Не нашёл блок «{title}» (встретился {new.count(old)} раз). bot.py НЕ изменён.")
        print("   Пришлите bot.py в чат — подгоню заплатку.")
        sys.exit(1)
    new = new.replace(old, rep)

shutil.copy(PATH, PATH + ".bak")
open(PATH, "w", encoding="utf-8").write(new)
print("✅ Готово: артикулы добавлены. Резервная копия: bot.py.bak")