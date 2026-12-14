#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
items=$(cd "$1" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
cd "$temp"
python3 "$here/generate.py"
"${CXX:-c++}" -O3 -std=c++17 -pthread -I "$temp" "$here/join.cpp" -o "$temp/join"
./join 3 "$items"/hits?.bin > records
LC_ALL=C sort records > joined
cmp joined "$here/fixed.txt"
python3 "$here/check.py" joined
