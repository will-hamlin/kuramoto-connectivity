#!/usr/bin/env bash
set -euo pipefail
repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root"
mkdir -p output/pdf tmp/pdfs
for pass in 1 2; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=output/pdf \
    paper/explicit-kuramoto-bound.tex > "tmp/pdfs/build-${pass}.stdout"
done
pdfinfo output/pdf/explicit-kuramoto-bound.pdf
