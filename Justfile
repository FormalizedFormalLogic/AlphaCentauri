default:
    @just --list

cache:
    lake exe cache get --lake-cache || lake exe cache get --lake-cache=false
    LAKE_CONFIG=lake-cache.toml lake cache get --service ffl --max-revs=100 \
      --repo FormalizedFormalLogic/Foundation --package Foundation \
      || echo "cache miss: Foundation"
    LAKE_CONFIG=lake-cache.toml lake cache get --service ffl --max-revs=100 \
      --repo FormalizedFormalLogic/AlphaCentauri \
      || echo "cache miss: AlphaCentauri"

build: cache
    lake build

axiom-audit:
    lake exe forgive AlphaCentauri

zoo:
    lake exe zoo_arithmetic AlphaCentauriZoo/arithmetic.json
    typst eval 'query(<zoo-sizes>).first().value' --in AlphaCentauriZoo/arithmetic.typ --input zoo=measure > AlphaCentauriZoo/arithmetic.sizes.json
    python3 -I AlphaCentauriZoo/layout.py AlphaCentauriZoo/arithmetic.json AlphaCentauriZoo/arithmetic.sizes.json AlphaCentauriZoo/arithmetic.layout.json
    mkdir -p pages/zoo
    typst compile AlphaCentauriZoo/arithmetic.typ pages/zoo/arithmetic.png
    typst compile AlphaCentauriZoo/arithmetic.typ pages/zoo/arithmetic.pdf

open-problems:
    lake exe open_problems AlphaCentauri --repository FormalizedFormalLogic/AlphaCentauri \
      --output pages/open-problems/open-problems.json

import-graph:
    lake exe graph --to AlphaCentauri import_graph.png import_graph.pdf import_graph.html

mk-all:
    lake exe mk_all --lib AlphaCentauri --module
