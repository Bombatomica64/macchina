#!/usr/bin/env bash
# Build one self-contained, offline HTML page from a MacchinaView contract (see web/README.md).
#
#   web/build-page.sh [--theme theme.css] [--lang en] contract.json > machine.html
#
# The page inlines macchina-view.js/.css, page.css, the theme and the contract: no network, no dependencies. The theme
# is a separate <style id="theme"> block of custom properties only; keep theme.css and contract.json next to the page
# so anyone can edit them and rebuild, or edit the block in the page directly.
set -euo pipefail

theme="" lang=en
while [[ $# -gt 1 ]]; do
  case $1 in
    --theme) theme=$2; shift 2 ;;
    --lang) lang=$2; shift 2 ;;
    *) break ;;
  esac
done
[[ $# -eq 1 && -f $1 ]] || { echo "usage: $0 [--theme theme.css] [--lang en] <contract.json>" >&2; exit 2; }
[[ -z $theme || -f $theme ]] || { echo "$theme: no such file" >&2; exit 1; }
web=$(cd "$(dirname "$0")" && pwd)
command -v python3 >/dev/null || { echo "python3 is needed to inline the files" >&2; exit 1; }

python3 -I - "$web" "$1" "$theme" "$lang" <<'PY'
import json, pathlib, re, sys
web, data, theme, lang = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]), sys.argv[3], sys.argv[4]
contract = json.loads(data.read_text())
# "</" would end the script element early inside the inlined JSON
blob = json.dumps(contract, ensure_ascii=False).replace("</", "<\\/")
themecss = pathlib.Path(theme).read_text() if theme else "/* no theme: the view's defaults (a dark one) */"
vals = {"@LANG@": lang, "@TITLE@": contract.get("title") or "The machine", "@CSS@": (web / "macchina-view.css").read_text(),
        "@PAGE@": (web / "page.css").read_text(), "@THEME@": themecss, "@DATA@": blob, "@JS@": (web / "macchina-view.js").read_text()}
sys.stdout.write(re.sub("@(?:LANG|TITLE|CSS|PAGE|THEME|DATA|JS)@", lambda m: vals[m.group(0)], (web / "page.html").read_text()))
PY
