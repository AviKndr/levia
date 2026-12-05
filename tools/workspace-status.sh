#!/usr/bin/env bash
set -euo pipefail

BASE="7.2.3"
SHA="$(git rev-parse --short=12 HEAD 2>/dev/null || echo unknown)"
DIRTY=""
if [ -n "$(git status --porcelain 2>/dev/null || true)" ]; then
  DIRTY="-dirty"
fi
echo "STABLE_UTS_RELEASE ${BASE}-g${SHA}${DIRTY}"
