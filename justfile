set shell := ["bash", "-euo", "pipefail", "-c"]

default:
    @just --list

build paper:
    python3 -I tools/leanmap.py papers/{{paper}} > papers/{{paper}}/leanmap.tex
    cd papers/{{paper}} && TEXINPUTS="../../tex:" latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex

clean paper:
    cd papers/{{paper}} && TEXINPUTS="../../tex:" latexmk -c paper.tex

all:
    for p in papers/P*; do just build "$(basename "$p")"; done

lean paper:
    python3 -I tools/leanfetch.py papers/{{paper}}/lean
    cd papers/{{paper}}/lean && lake exe cache get && lake build
