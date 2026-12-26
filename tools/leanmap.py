import re
import sys
from pathlib import Path

ENVS = "theorem|lemma|proposition|corollary|definition|claim"
STOP = {
    "proved", "as", "via", "using", "special", "case", "identical", "copy",
    "statement", "and", "with", "in", "of", "the", "see", "for", "is", "its",
}


def expand_from(path, root, seen):
    text = path.read_text(encoding="utf-8")
    out = []
    for line in text.split("\n"):
        m = re.match(r"\s*\\input\{([^}]+)\}", line)
        if m:
            child = root / (m.group(1) + ("" if m.group(1).endswith(".tex") else ".tex"))
            if child.name != "leanmap.tex" and child.exists() and child not in seen:
                seen.add(child)
                out.extend(expand_from(child, root, seen))
                continue
        out.append(line)
    return out


def parse(comment):
    files = []
    for f in re.findall(r"[A-Za-z0-9_/]+\.lean", comment):
        f = re.sub(r"^batches/(B\d{4})/(?=\1/)", "", f)
        if f not in files:
            files.append(f)
    bare = re.sub(r"\([^()]*\)", " ", comment)
    names = []
    for tok in re.findall(r"[A-Za-z_\u0391-\u03a9\u03b1-\u03c9\u2113\u2102\u2115\u211a\u211d\u2124][A-Za-z0-9_.'\u2080-\u2089\u0391-\u03a9\u03b1-\u03c9\u2113\u2102\u2115\u211a\u211d\u2124]*", bare):
        tok = tok.rstrip(".")
        if tok in STOP or not tok:
            continue
        if tok not in names:
            names.append(tok)
    return names, files


GREEK = {"α": "alpha", "β": "beta", "γ": "gamma", "δ": "delta", "ε": "varepsilon", "ι": "iota",
         "κ": "kappa", "λ": "lambda", "μ": "mu", "π": "pi", "ρ": "rho", "σ": "sigma", "τ": "tau",
         "φ": "varphi", "ψ": "psi", "ω": "omega", "ζ": "zeta", "η": "eta", "θ": "theta", "ν": "nu",
         "ξ": "xi", "υ": "upsilon", "χ": "chi", "ℓ": "ell", "Γ": "Gamma", "Δ": "Delta", "Θ": "Theta",
         "Λ": "Lambda", "Π": "Pi", "Σ": "Sigma", "Φ": "Phi", "Ψ": "Psi", "Ω": "Omega"}


BLACKBOARD = {"\u2102": "C", "\u2115": "N", "\u211a": "Q", "\u211d": "R", "\u2124": "Z"}


def fmt(name):
    if not re.search("[\u2080-\u2089\u0391-\u03a9\u03b1-\u03c9\u2113\u2102\u2115\u211a\u211d\u2124]", name):
        return r"\path{%s}" % name
    out = name.replace("_", r"\_")
    out = re.sub("[\u2080-\u2089]", lambda m: r"\textsubscript{%d}" % (ord(m.group(0)) - 0x2080), out)
    out = re.sub("[\u0391-\u03a9\u03b1-\u03c9\u2113]", lambda m: r"$\%s$" % GREEK.get(m.group(0), "ast"), out)
    out = re.sub("[\u2102\u2115\u211a\u211d\u2124]", lambda m: r"$\mathbb{%s}$" % BLACKBOARD[m.group(0)], out)
    return r"\texttt{%s}" % out


def main():
    root = Path(sys.argv[1])
    lines = expand_from(root / "paper.tex", root, set())
    rows = []
    label = None
    prev = ""
    for line in lines:
        s = line.strip()
        m = re.search(r"\\begin\{(%s)\}.*?\\label\{([^}]+)\}" % ENVS, s)
        if m:
            label = m.group(2)
        if s.startswith("% Lean:"):
            if re.match(r"\\end\{(%s)\}" % ENVS, prev) and label:
                names, files = parse(s[len("% Lean:"):])
                rows.append((label, names, files))
        if s:
            prev = s
    print(r"\begin{small}\raggedright")
    print(r"\begin{itemize}[leftmargin=8.5em,labelwidth=8em,labelsep=0.5em,align=left,itemsep=0.1em]")
    for label, names, files in rows:
        decl = ", ".join(fmt(n) for n in names)
        where = ", ".join(r"\path{%s}" % f for f in files)
        print(r"\item[\cref{%s}] %s, in %s" % (label, decl, where))
    print(r"\end{itemize}")
    print(r"\end{small}")


main()
