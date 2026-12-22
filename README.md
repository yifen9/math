# math

Each paper is a directory under `papers/`. `just build <paper>` builds its PDF. `just lean <paper>` builds its Lean project (`just lean P0001 lean-solvers` for a second project of a paper): it first clones the required batches of clareLab/math at their pinned commit, since Lake does not fetch that SHA-256 repository by revision, and then runs `lake exe cache get` and `lake build`.

License: MIT for code, CC BY 4.0 for the papers; `tex/arxiv.sty` is from kourgeorge/arxiv-style (MIT).

- [P0011](papers/P0011) Operator solutions of linear systems over odd moduli detect nontrivial words in finitely presented groups
  - Formalisation: [papers/P0011/lean](papers/P0011/lean), which imports batch B0040 of [clareLab/math](https://github.com/clareLab/math)
- [P0010](papers/P0010) Almost commuting pairs of matrices are close in rank to commuting pairs
  - Formalisation: [papers/P0010/lean](papers/P0010/lean), which imports batches B0038 and B0044 of [clareLab/math](https://github.com/clareLab/math)
- [P0009](papers/P0009) A characterisation of simultaneous min-entropy smoothing
  - Formalisation: [papers/P0009/lean](papers/P0009/lean), which imports batch B0031 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0009/lean-crossing](papers/P0009/lean-crossing), which imports batch B0036
- [P0008](papers/P0008) 3-SAT under small-bias promises on the distribution of satisfying assignments
  - Formalisation: [papers/P0008/lean](papers/P0008/lean), which imports batch B0004 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0008/lean-grouped](papers/P0008/lean-grouped), which imports batch B0024
- [P0007](papers/P0007) Hamming approximation of unique 3-SAT solutions at half the length with inverse square root advantage
  - Formalisation: [papers/P0007/lean](papers/P0007/lean), which imports batch B0016 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0007/lean-decoder](papers/P0007/lean-decoder), which imports batch B0003
- [P0006](papers/P0006) Entropy functions of at most seven subgroups of (Z/4)^3 x (Z/2)^r are sums of rank functions over GF(2) and GF(7)
  - Formalisation: [papers/P0006/lean](papers/P0006/lean), which imports batches B0017 and B0045 of [clareLab/math](https://github.com/clareLab/math)
- [P0005](papers/P0005) Conversion rates between four-party tensors that agree under every grouping
  - Formalisation: [papers/P0005/lean](papers/P0005/lean), which imports batch B0021 of [clareLab/math](https://github.com/clareLab/math)
- [P0004](papers/P0004) A degree threshold for refuting random CNFs with products of low-degree polynomials
  - Formalisation: [papers/P0004/lean](papers/P0004/lean), which imports batch B0014 of [clareLab/math](https://github.com/clareLab/math)
- [P0003](papers/P0003) A round hierarchy for cohomological k-consistency
  - Formalisation: [papers/P0003/lean](papers/P0003/lean), which imports batches B0010 and B0046 of [clareLab/math](https://github.com/clareLab/math)
- [P0002](papers/P0002) Time-space trade-offs for resolution and k-DNF resolution
  - Formalisation: [papers/P0002/lean](papers/P0002/lean), which imports batches B0005, B0006 and B0009 of [clareLab/math](https://github.com/clareLab/math)
- [P0001](papers/P0001) QBF with few existential variables at bounded alternation
  - Formalisation: [papers/P0001/lean](papers/P0001/lean), which imports batches B0007, B0012 and B0013 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0001/lean-solvers](papers/P0001/lean-solvers), which imports batch B0022
