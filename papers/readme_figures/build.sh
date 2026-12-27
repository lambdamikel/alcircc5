#!/bin/sh
# Rebuilds the nine pictures of the encoding from encoding_pictures.tex (needs pdflatex and pdftoppm).
set -e
cd "$(dirname "$0")"
T=$(mktemp -d)
pdflatex -interaction=nonstopmode -output-directory "$T" encoding_pictures.tex > /dev/null
pdftoppm -r 200 -png "$T/encoding_pictures.pdf" "$T/p"
i=1
for n in number_place one_step ruler two_counters no_stretching meeting wall same_instruction three_apart; do mv "$T/p-$i.png" "$n.png"; i=$((i+1)); done
rm -r "$T"
