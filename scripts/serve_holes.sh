#!/usr/bin/env bash
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
# Serve the Goubault-Larrecq Problem 2.1 holes board.
#
#   scripts/serve_holes.sh          # rebuild board, serve on PORT (default 8772)
#   PORT=8773 scripts/serve_holes.sh
#
# Port 8770 = Ananova–Cont, 8771 = AEC, so this formalization uses 8772.
# Then open http://127.0.0.1:${PORT}/holes.html
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
PORT="${PORT:-8772}"
BIND="${BIND:-127.0.0.1}"

python3 scripts/build_holes.py
echo "Serving $ROOT on http://${BIND}:${PORT}/holes.html"
exec python3 -m http.server "$PORT" --bind "$BIND"
