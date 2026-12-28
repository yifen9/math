module

public import P0051.Theorems

@[expose] public section

namespace P0051

open B0162 B0162.Statements Finset Filter Topology

noncomputable section

variable {m n : ℕ}

theorem isIndepSet_solutions (A : PartialMatrix (ZMod 2) (Fin m) (Fin n))
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} {f : Fin m → (Fin n → ZMod 2) → ZMod 2}
    (hM : IsCompletion A M) (hf : Consistent A f) :
    (SimpleGraph.addCayley (generatingSet A)).IsIndepSet
      (solutions M f : Set (Fin n → ZMod 2)) := by
  intro x hx y hy _ hadj
  exact solutions_independent hM hf x hx y hy ((adj_iff A x y).1 hadj)

theorem cor_max_solutions (A : PartialMatrix (ZMod 2) (Fin m) (Fin n)) :
    (∀ M f, IsCompletion A M → Consistent A f →
      (solutions M f).card ≤ (SimpleGraph.addCayley (generatingSet A)).indepNum) ∧
    ∃ M f, IsCompletion A M ∧ Consistent A f ∧
      (solutions M f).card = (SimpleGraph.addCayley (generatingSet A)).indepNum := by
  have hle : ∀ M f, IsCompletion A M → Consistent A f →
      (solutions M f).card ≤ (SimpleGraph.addCayley (generatingSet A)).indepNum :=
    fun M f hM hf => (isIndepSet_solutions A hM hf).card_le_indepNum
  refine ⟨hle, ?_⟩
  obtain ⟨s, hs⟩ := (SimpleGraph.addCayley (generatingSet A)).exists_isNIndepSet_indepNum
  have hL : ∀ x ∈ (s : Set (Fin n → ZMod 2)), ∀ y ∈ (s : Set (Fin n → ZMod 2)),
      x + y ∉ generatingSet A := by
    intro x hx y hy hxy
    by_cases h : x = y
    · subst h
      rw [vec_add_self] at hxy
      exact zero_notMem_generatingSet A hxy
    · exact hs.isIndepSet hx hy h ((adj_iff A x y).2 hxy)
  obtain ⟨f, hf, hsub⟩ := exists_solutions_superset A (s : Set (Fin n → ZMod 2)) hL
  refine ⟨canonicalCompletion A, f, isCompletion_canonicalCompletion A, hf,
    le_antisymm (hle _ _ (isCompletion_canonicalCompletion A) hf) ?_⟩
  rw [← hs.card_eq]
  exact card_le_card fun x hx => hsub x hx

theorem cor_independent_subspace (A : PartialMatrix (ZMod 2) (Fin m) (Fin n)) :
    (∀ L : Submodule (ZMod 2) (Fin n → ZMod 2),
      (SimpleGraph.addCayley (generatingSet A)).IsIndepSet (L : Set (Fin n → ZMod 2)) →
        Module.finrank (ZMod 2) L ≤ n - minRank A) ∧
    (∃ L : Submodule (ZMod 2) (Fin n → ZMod 2),
      (SimpleGraph.addCayley (generatingSet A)).IsIndepSet (L : Set (Fin n → ZMod 2)) ∧
        Module.finrank (ZMod 2) L = n - minRank A) ∧
    (∀ (k : ℕ) (w : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)), IsBroadcast A w →
      minRank A ≤ k) ∧
    ∃ w : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (minRank A) → ZMod 2), IsBroadcast A w := by
  obtain ⟨h1, ⟨L, hL, hLeq⟩, h3, h4⟩ := linear_solutions m n A
  refine ⟨fun L' hL' => ?_, ⟨L, fun x hx y hy _ => hL x hx y hy, by omega⟩, h3, h4⟩
  have hind : ∀ x ∈ L', ∀ y ∈ L',
      ¬ (SimpleGraph.addCayley (generatingSet A)).Adj x y := by
    intro x hx y hy hadj
    by_cases h : x = y
    · subst h
      exact (SimpleGraph.addCayley (generatingSet A)).irrefl hadj
    · exact hL' hx hy h hadj
  have := h1 L' hind
  omega

def solutionDensities (r : ℕ) : Set ℝ :=
  {x | ∃ (m n : ℕ) (A : PartialMatrix (ZMod 2) (Fin m) (Fin n))
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (f : Fin m → (Fin n → ZMod 2) → ZMod 2),
      minRank A = r ∧ IsCompletion A M ∧ Consistent A f ∧
        x = ((solutions M f).card : ℝ) / 2 ^ n}

def cliqueNumbers (r : ℕ) : Set ℕ :=
  {k | ∃ (m n : ℕ) (A : PartialMatrix (ZMod 2) (Fin m) (Fin n)), minRank A = r ∧
    (SimpleGraph.addCayley (generatingSet A)).cliqueNum = k}

theorem le_cliqueNum_of_isNClique {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {s : Finset V} (h : G.IsNClique k s) : k ≤ G.cliqueNum := by
  rw [← h.card_eq]
  exact h.isClique.card_le_cliqueNum

theorem cliqueNum_lt_of_cliqueFree {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.CliqueFree k) : G.cliqueNum < k := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  by_contra hk
  exact (h.mono (not_lt.1 hk)) s hs

theorem card_solutions_le (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (f : Fin m → (Fin n → ZMod 2) → ZMod 2) : (solutions M f).card ≤ 2 ^ n := by
  have := (solutions M f).card_le_univ
  simpa using this

theorem density_le {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    {f : Fin m → (Fin n → ZMod 2) → ZMod 2} {k : ℕ} (hk : 0 < k)
    (h : k * (solutions M f).card ≤ 2 ^ n) :
    ((solutions M f).card : ℝ) / 2 ^ n ≤ 1 / k := by
  have h' : (k : ℝ) * (solutions M f).card ≤ 2 ^ n := by exact_mod_cast h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, one_mul, le_div_iff₀ hk']
  linarith [mul_comm (k : ℝ) ((solutions M f).card : ℝ)]

theorem cor_extremal_zero :
    IsLeast (cliqueNumbers 0) 1 ∧ IsGreatest (solutionDensities 0) 1 := by
  let A : PartialMatrix (ZMod 2) (Fin 0) (Fin 0) := fun i => i.elim0
  have hK : generatingSet A = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun _ ⟨i, _⟩ => i.elim0
  have h0 : minRank A = 0 := (thm_density.1 0 0 A).1.2 hK
  refine ⟨⟨⟨0, 0, A, h0, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · have hbot : SimpleGraph.addCayley (generatingSet A) = ⊥ := by
      ext x y
      rw [adj_iff, hK]
      simp
    rw [hbot, SimpleGraph.cliqueNum_bot]
  · rintro k ⟨m, n, A', -, rfl⟩
    exact Nat.one_le_iff_ne_zero.2 (SimpleGraph.cliqueNum_ne_zero_of_finite _)
  · obtain ⟨M, f, hM, hf, hcard⟩ := (thm_density.1 0 0 A).2.1 h0
    exact ⟨0, 0, A, M, f, h0, hM, hf, by rw [hcard]; norm_num⟩
  · rintro x ⟨m, n, A', M, f, -, -, -, rfl⟩
    have h := card_solutions_le M f
    have h' : ((solutions M f).card : ℝ) ≤ 2 ^ n := by exact_mod_cast h
    rw [div_le_one (by positivity)]
    exact h'

theorem cor_extremal_one :
    IsLeast (cliqueNumbers 1) 2 ∧ IsGreatest (solutionDensities 1) (1 / 2) := by
  obtain ⟨n, A, h1, hfree, M, f, hM, hf, hcard⟩ := thm_density.2.2
  refine ⟨⟨⟨1, n, A, h1, ?_⟩, ?_⟩, ⟨⟨1, n, A, M, f, h1, hM, hf, ?_⟩, ?_⟩⟩
  · obtain ⟨s, hs⟩ := ((thm_density.1 1 n A).2.2.1 h1.ge).1
    have := le_cliqueNum_of_isNClique hs
    have := cliqueNum_lt_of_cliqueFree hfree
    omega
  · rintro k ⟨m', n', A', hA', rfl⟩
    obtain ⟨s, hs⟩ := ((thm_density.1 m' n' A').2.2.1 hA'.ge).1
    exact le_cliqueNum_of_isNClique hs
  · have hc : (2 : ℝ) * (solutions M f).card = 2 ^ n := by exact_mod_cast hcard
    rw [eq_div_iff (by positivity)]
    linarith
  · rintro x ⟨m', n', A', M', f', hA', hM', hf', rfl⟩
    simpa using density_le (k := 2) (by norm_num)
      (((thm_density.1 m' n' A').2.2.1 hA'.ge).2 M' f' hM' hf')

theorem cor_extremal_ge_two {r : ℕ} (hr : 2 ≤ r) :
    IsLeast (cliqueNumbers r) 4 ∧ IsLUB (solutionDensities r) (1 / 4) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨m, n, A, hA, hfree, -⟩ := thm_density.2.1 r 1 hr one_pos
    obtain ⟨s, hs⟩ := ((thm_density.1 m n A).2.2.2 (by omega)).1
    have := le_cliqueNum_of_isNClique hs
    have := cliqueNum_lt_of_cliqueFree hfree
    exact ⟨m, n, A, hA, by omega⟩
  · rintro k ⟨m, n, A, hA, rfl⟩
    obtain ⟨s, hs⟩ := ((thm_density.1 m n A).2.2.2 (by omega)).1
    exact le_cliqueNum_of_isNClique hs
  · rintro x ⟨m, n, A, M, f, hA, hM, hf, rfl⟩
    simpa using density_le (k := 4) (by norm_num)
      (((thm_density.1 m n A).2.2.2 (by omega)).2 M f hM hf)
  · intro b hb
    by_contra hlt
    push Not at hlt
    obtain ⟨m, n, A, hA, -, M, f, hM, hf, hL⟩ :=
      thm_density.2.1 r ((1 / 4 - b) / 2) hr (by linarith)
    have hx := hb ⟨m, n, A, M, f, hA, hM, hf, rfl⟩
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    rw [div_le_iff₀ hpos] at hx
    nlinarith

theorem cor_extremal_two : IsGreatest (solutionDensities 2) (1 / 4) := by
  refine ⟨?_, (cor_extremal_ge_two le_rfl).2.1⟩
  let A : PartialMatrix (ZMod 2) (Fin 2) (Fin 2) :=
    fun i j => some ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j)
  have hc : IsCompletion A 1 := fun i j a h => Option.some.inj h
  have hA : minRank A = 2 := by
    obtain ⟨M, hM, hr⟩ := exists_rank_eq_minRank A
    have h1 : M = 1 := Matrix.ext fun i j => hM i j _ rfl
    rw [← hr, h1, Matrix.rank_one, Fintype.card_fin]
  have hs : solutions (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) (fun _ _ => 0) = {0} := by
    ext x
    simp only [solutions, mem_filter, mem_univ, true_and, Matrix.one_mulVec, mem_singleton]
    rfl
  refine ⟨2, 2, A, 1, fun _ _ => 0, hA, hc, fun _ _ _ _ => rfl, ?_⟩
  rw [hs, card_singleton]
  norm_num

theorem cor_density_bound (g : ℕ → ℝ)
    (hg : ∀ (m n : ℕ) (A : PartialMatrix (ZMod 2) (Fin m) (Fin n))
      (M : Matrix (Fin m) (Fin n) (ZMod 2)) (f : Fin m → (Fin n → ZMod 2) → ZMod 2),
      IsCompletion A M →
      Consistent A f → ((solutions M f).card : ℝ) ≤ g (minRank A) * 2 ^ n) :
    (∀ r, 2 ≤ r → 1 / 4 ≤ g r) ∧ ¬ Tendsto g atTop (𝓝 0) := by
  have h : ∀ r, 2 ≤ r → 1 / 4 ≤ g r := fun r hr => (cor_extremal_ge_two hr).2.2 (by
    rintro x ⟨m, n, A, M, f, hA, hM, hf, rfl⟩
    have := hg m n A M f hM hf
    rw [hA] at this
    rw [div_le_iff₀ (by positivity)]
    exact this)
  refine ⟨h, fun ht => ?_⟩
  obtain ⟨r, hr1, hr2⟩ := ((ht.eventually (eventually_lt_nhds
    (show (0 : ℝ) < 1 / 8 by norm_num))).and (eventually_ge_atTop 2)).exists
  have := h r hr2
  linarith

theorem cor_no_exponential_bound (c : ℝ) (hc : 0 < c) :
    ∃ (m n : ℕ) (A : PartialMatrix (ZMod 2) (Fin m) (Fin n))
      (M : Matrix (Fin m) (Fin n) (ZMod 2)) (f : Fin m → (Fin n → ZMod 2) → ZMod 2),
      IsCompletion A M ∧
      Consistent A f ∧ (2 : ℝ) ^ ((n : ℝ) - c * minRank A) < (solutions M f).card := by
  by_contra hne
  push Not at hne
  have h := (cor_density_bound (fun r => (2 : ℝ) ^ (-(c * r))) fun m n A M f hM hf => by
    have e : (2 : ℝ) ^ ((n : ℝ) - c * minRank A) = 2 ^ (-(c * minRank A)) * 2 ^ n := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast, mul_comm ((2 : ℝ) ^ n)]
    show _ ≤ 2 ^ (-(c * minRank A)) * 2 ^ n
    rw [← e]
    exact hne m n A M f hM hf).1
  have h4 := h (⌈2 / c⌉₊ + 2) (by omega)
  have h1 : 2 / c ≤ (⌈2 / c⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : c * (2 / c) = 2 := by field_simp
  have hr : 2 < c * ((⌈2 / c⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have h5 : (2 : ℝ) ^ (-(c * ((⌈2 / c⌉₊ + 2 : ℕ) : ℝ))) < 2 ^ (-(2 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h6 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  linarith

theorem four_mul_card_solutions_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : PartialMatrix (ZMod 2) I J) (hA : 2 ≤ minRank A) (M : Matrix I J (ZMod 2))
    (f : I → (J → ZMod 2) → ZMod 2) (hM : IsCompletion A M) (hf : Consistent A f) :
    4 * (solutions M f).card ≤ 2 ^ Fintype.card J := by
  let e₁ := Fintype.equivFin I
  let e₂ := Fintype.equivFin J
  let A' : PartialMatrix (ZMod 2) (Fin (Fintype.card I)) (Fin (Fintype.card J)) :=
    fun i j => A (e₁.symm i) (e₂.symm j)
  have hle : minRank A ≤ minRank A' := by
    obtain ⟨M', hM', hr⟩ := exists_rank_eq_minRank A'
    have hc : IsCompletion A (M'.submatrix e₁ e₂) := fun i j a h =>
      hM' (e₁ i) (e₂ j) a (by simp [A', h])
    have := minRank_le hc
    rw [Matrix.rank_submatrix] at this
    omega
  have hM' : IsCompletion A' (M.submatrix e₁.symm e₂.symm) := fun i j a h => hM _ _ a h
  have hf' : Consistent A' (fun i x => f (e₁.symm i) (x ∘ e₂)) := by
    intro i x y hxy
    exact hf _ _ _ fun j hj => hxy (e₂ j) (by simpa [A'] using hj)
  have key : ∀ x : Fin (Fintype.card J) → ZMod 2,
      x ∈ solutions (M.submatrix e₁.symm e₂.symm) (fun i x => f (e₁.symm i) (x ∘ e₂)) ↔
        x ∘ e₂ ∈ solutions M f := by
    intro x
    simp only [solutions, mem_filter, mem_univ, true_and, Matrix.submatrix_mulVec_equiv,
      Equiv.symm_symm]
    constructor
    · intro h
      funext i
      simpa using congrFun h (e₁ i)
    · intro h
      funext i
      simp [h]
  have hcard : (solutions (M.submatrix e₁.symm e₂.symm)
      (fun i x => f (e₁.symm i) (x ∘ e₂))).card = (solutions M f).card := by
    refine card_bij' (fun x _ => x ∘ e₂) (fun x _ => x ∘ e₂.symm) (fun x hx => (key x).1 hx)
      (fun x hx => (key _).2 ?_) (fun x _ => ?_) (fun x _ => ?_)
    · have e : (x ∘ e₂.symm) ∘ e₂ = x := funext fun j => by simp
      rw [e]
      exact hx
    · funext j
      simp
    · funext j
      simp
  have := ((thm_density.1 _ _ A').2.2.2 (by omega)).2 _ _ hM' hf'
  rw [hcard] at this
  exact this

end

end P0051
