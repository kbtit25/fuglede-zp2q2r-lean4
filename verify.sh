#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
# Build only the submitted proof target; Challenge deliberately states the
# problem with an unproved body and is validated by Comparator separately.
lake build Solution
lake comparator --config comparator.json
