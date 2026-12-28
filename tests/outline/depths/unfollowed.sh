#!/bin/sh
# The optimizer of $TARN, but where it gives copies laid out in different ways
# one body, the sites say one word too many above each return address. The
# checker follows no such code, so TxExport.lean has to build without.
"$TARN" "$@" || exit $?
[ "$1" = lean ] && [ -f "$3/$4.unified" ] || exit 0
awk '{ print $1, $2 + 1 }' "$3/$4.sites" > "$3/$4.wrong" && mv "$3/$4.wrong" "$3/$4.sites"
