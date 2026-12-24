# math

Each paper is a directory under `papers/`. `just build <paper>` builds its PDF. `just lean <paper>` builds its Lean project (`just lean P0001 lean-solvers` for a second project of a paper): it first clones the required batches of clareLab/math at their pinned commit, since Lake does not fetch that SHA-256 repository by revision, and then runs `lake exe cache get` and `lake build`.

License: MIT for code, CC BY 4.0 for the papers; `tex/arxiv.sty` is from kourgeorge/arxiv-style (MIT).

- [P0019](papers/P0019) Average cut entropy and sparse product approximations of quantum states and unitaries
  - Preprint: [doi:10.5281/zenodo.25616204](https://doi.org/10.5281/zenodo.25616204)
  - Formalisation: [papers/P0019/lean](papers/P0019/lean), which imports batch B0077 of [clareLab/math](https://github.com/clareLab/math)
- [P0018](papers/P0018) The strong inverse conjecture for the Gowers U^{k+1} norm fails over F_p for k ≥ p + 3, and finite p-homogeneous nilspaces of step at most p + 2 are sub-abelian
  - Preprint: [doi:10.5281/zenodo.25616197](https://doi.org/10.5281/zenodo.25616197)
  - Formalisation: [papers/P0018/lean](papers/P0018/lean), which imports batch B0057 of [clareLab/math](https://github.com/clareLab/math), [papers/P0018/lean-homogeneous](papers/P0018/lean-homogeneous), which imports batch B0058, and [papers/P0018/lean-structure](papers/P0018/lean-structure), which imports batch B0063
- [P0017](papers/P0017) Girth bounds and characteristic-dependent linear coding capacity in undirected multiple-unicast networks
  - Preprint: [doi:10.5281/zenodo.25616191](https://doi.org/10.5281/zenodo.25616191)
  - Formalisation: [papers/P0017/lean](papers/P0017/lean), which imports batch B0073 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0017/lean-primes](papers/P0017/lean-primes), which imports batch B0079
- [P0015](papers/P0015) A sharp lower bound for the Gaussian first moment of a convex cone
  - Preprint: [doi:10.5281/zenodo.25561171](https://doi.org/10.5281/zenodo.25561171)
  - Formalisation: [papers/P0015/lean](papers/P0015/lean), which imports batch B0049 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0015/lean-equality](papers/P0015/lean-equality), which imports batch B0068
- [P0014](papers/P0014) In the graph model, holographic entropy inequalities satisfied by every bulk grouping can fail on the boundary
  - Preprint: [doi:10.5281/zenodo.25553826](https://doi.org/10.5281/zenodo.25553826)
  - Formalisation: [papers/P0014/lean](papers/P0014/lean), which imports batch B0047 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0014/lean-code](papers/P0014/lean-code), which imports batch B0067
- [P0013](papers/P0013) Symmetric multilinear forms of bounded partition rank and non-classical polynomials: polynomial bounds in every characteristic
  - Preprint: [doi:10.5281/zenodo.25554741](https://doi.org/10.5281/zenodo.25554741)
  - Formalisation: [papers/P0013/lean](papers/P0013/lean), which imports batch B0055 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0013/lean-linear](papers/P0013/lean-linear), which imports batch B0066
- [P0012](papers/P0012) Almost commuting permutations are close to commuting permutations with the optimal exponent
  - Preprint: [doi:10.5281/zenodo.25535575](https://doi.org/10.5281/zenodo.25535575)
  - Formalisation: [papers/P0012/lean](papers/P0012/lean), which imports batch B0041 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0012/lean-abelian](papers/P0012/lean-abelian), which imports batch B0065
- [P0011](papers/P0011) Operator solutions of linear systems over every modulus detect nontrivial words in finitely presented groups
  - Preprint: [doi:10.5281/zenodo.25534010](https://doi.org/10.5281/zenodo.25534010)
  - Formalisation: [papers/P0011/lean](papers/P0011/lean), which imports batch B0040 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0011/lean-moduli](papers/P0011/lean-moduli), which imports batch B0064
- [P0010](papers/P0010) Almost commuting pairs of matrices are close in rank to commuting pairs
  - Preprint: [doi:10.5281/zenodo.25529035](https://doi.org/10.5281/zenodo.25529035)
  - Formalisation: [papers/P0010/lean](papers/P0010/lean), which imports batches B0038, B0044 and B0050 of [clareLab/math](https://github.com/clareLab/math)
- [P0009](papers/P0009) A characterisation of simultaneous min-entropy smoothing
  - Formalisation: [papers/P0009/lean](papers/P0009/lean), which imports batch B0031 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0009/lean-crossing](papers/P0009/lean-crossing), which imports batch B0036
- [P0008](papers/P0008) 3-SAT under small-bias promises on the distribution of satisfying assignments
  - Preprint: [doi:10.5281/zenodo.25415818](https://doi.org/10.5281/zenodo.25415818)
  - Formalisation: [papers/P0008/lean](papers/P0008/lean), which imports batch B0004 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0008/lean-grouped](papers/P0008/lean-grouped), which imports batch B0024
- [P0007](papers/P0007) Hamming approximation of unique 3-SAT solutions at half the length with inverse square root advantage
  - Preprint: [doi:10.5281/zenodo.25405995](https://doi.org/10.5281/zenodo.25405995)
  - Formalisation: [papers/P0007/lean](papers/P0007/lean), which imports batch B0016 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0007/lean-decoder](papers/P0007/lean-decoder), which imports batch B0003
- [P0006](papers/P0006) Entropy functions of at most seven subgroups of (Z/4)^3 x (Z/2)^r are sums of rank functions over GF(2) and GF(7)
  - Preprint: [doi:10.5281/zenodo.25405739](https://doi.org/10.5281/zenodo.25405739)
  - Formalisation: [papers/P0006/lean](papers/P0006/lean), which imports batches B0017, B0045 and B0052 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0006/lean-fields](papers/P0006/lean-fields), which imports batch B0051
- [P0005](papers/P0005) Conversion rates between four-party tensors that agree under every grouping
  - Preprint: [doi:10.5281/zenodo.25404884](https://doi.org/10.5281/zenodo.25404884)
  - Formalisation: [papers/P0005/lean](papers/P0005/lean), which imports batch B0021 of [clareLab/math](https://github.com/clareLab/math)
- [P0004](papers/P0004) A degree threshold for refuting random CNFs with products of low-degree polynomials
  - Preprint: [doi:10.5281/zenodo.25404084](https://doi.org/10.5281/zenodo.25404084)
  - Formalisation: [papers/P0004/lean](papers/P0004/lean), which imports batch B0014 of [clareLab/math](https://github.com/clareLab/math)
- [P0003](papers/P0003) A round hierarchy for cohomological k-consistency
  - Preprint: [doi:10.5281/zenodo.25402489](https://doi.org/10.5281/zenodo.25402489)
  - Formalisation: [papers/P0003/lean](papers/P0003/lean), which imports batches B0010, B0046 and B0053 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0003/lean-tests](papers/P0003/lean-tests), which imports batches B0010 and B0054
- [P0002](papers/P0002) Time-space trade-offs for resolution and k-DNF resolution
  - Preprint: [doi:10.5281/zenodo.25402495](https://doi.org/10.5281/zenodo.25402495)
  - Formalisation: [papers/P0002/lean](papers/P0002/lean), which imports batches B0005, B0006 and B0009 of [clareLab/math](https://github.com/clareLab/math)
- [P0001](papers/P0001) QBF with few existential variables at bounded alternation
  - Preprint: [doi:10.5281/zenodo.25402908](https://doi.org/10.5281/zenodo.25402908)
  - Formalisation: [papers/P0001/lean](papers/P0001/lean), which imports batches B0007, B0012 and B0013 of [clareLab/math](https://github.com/clareLab/math), and [papers/P0001/lean-solvers](papers/P0001/lean-solvers), which imports batch B0022
