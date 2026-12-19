set shell := ["bash", "-euo", "pipefail", "-c"]

default:
    @just --list

build paper:
    cd papers/{{paper}} && TEXINPUTS="../../tex:" latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex

clean paper:
    cd papers/{{paper}} && TEXINPUTS="../../tex:" latexmk -c paper.tex

all:
    for p in papers/P*; do just build "$(basename "$p")"; done
