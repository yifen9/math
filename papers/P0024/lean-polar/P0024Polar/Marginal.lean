module

public import P0024Polar.Theorems

@[expose] public section

namespace P0024Polar

open Finset Real Matrix B0061 B0139 Filter Topology

noncomputable def marginalDefect (p : ℕ) [NeZero p] {d : ℕ} {𝒴 : Type*} [Fintype 𝒴]
    [DecidableEq 𝒴] (A : Matrix (Fin d) (Fin d) (ZMod p)) (μ : ZMod p × 𝒴 → ℝ) (k : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, B0139.Statements.meanConditionalOutputEntropy p A μ k u *
    (1 - B0139.Statements.meanConditionalOutputEntropy p A μ k u)

theorem condEntropy_fst_snd {p : ℕ} [Fact p.Prime] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (μ : ZMod p × 𝒴 → ℝ) :
    B0139.Statements.condEntropy p μ Prod.fst Prod.snd = sourceEntropy (p := p) μ := by
  have h : entropyNats μ (fun ω : ZMod p × 𝒴 => (ω.1, ω.2)) = entropyNats μ id :=
    entropyNats_congr μ fun ω ω' => Iff.rfl
  rw [B0139.Statements.condEntropy, entropy_eq_entropyNats, entropy_eq_entropyNats, h,
    sourceEntropy, sub_div]

theorem pos_of_not_isMonomial {K : Type*} [Field K] {d : ℕ} {A : Matrix (Fin d) (Fin d) K}
    (hmono : ¬ B0034.Statements.IsMonomial A) : 0 < d :=
  Nat.pos_of_ne_zero fun h => hmono (by
    subst h
    exact ⟨fun i => i.elim0, fun j => j.elim0⟩)

theorem cor_marginal_gap (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) (ZMod p)) {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (μ : ZMod p × 𝒴 → ℝ) (hA : IsUnit A) (hμ : B0139.Statements.IsProbability μ) (k : ℕ)
    {γ s : ℝ} (hγ : 0 < γ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (s ≤ B0139.Statements.condEntropy p μ Prod.fst Prod.snd - γ →
      1 - B0139.Statements.meanConditionalOutputEntropy p A μ k s ≤
        marginalDefect p A μ k / γ) ∧
    (B0139.Statements.condEntropy p μ Prod.fst Prod.snd + γ ≤ s →
      B0139.Statements.meanConditionalOutputEntropy p A μ k s ≤
        marginalDefect p A μ k / γ) := by
  have hμ' : IsLaw μ := hμ
  have := nonempty_words hd k
  have hf : IsPolymatroid (outputEntropy μ (wordKron A k)) (sourceEntropy (p := p) μ) :=
    isPolymatroid_outputEntropy hμ' (wordKron_isUnit hA k)
  have hb : ∀ u, B0139.Statements.meanConditionalOutputEntropy p A μ k u =
      meanGradient (outputEntropy μ (wordKron A k)) u :=
    fun u => meanConditionalOutputEntropy_eq μ A k u
  have hJ : marginalDefect p A μ k = ∫ u in (0 : ℝ)..1,
      meanGradient (outputEntropy μ (wordKron A k)) u *
        (1 - meanGradient (outputEntropy μ (wordKron A k)) u) := by
    unfold marginalDefect
    simp only [hb]
  have hint := integral_meanGradient hf
  have hmem := meanGradient_mem_Icc hf hs0 hs1
  rw [hJ, hb, condEntropy_fst_snd]
  constructor
  · intro hs
    have h := integral_mul_one_sub_ge_of_le (continuous_meanGradient _)
      (meanGradient_antitoneOn hf) (fun u hu => (meanGradient_mem_Icc hf hu.1 hu.2).1)
      (fun u hu => (meanGradient_mem_Icc hf hu.1 hu.2).2) hs0 hs1 (sub_nonneg.2 hmem.2)
      (by linarith)
    rw [hint] at h
    have h2 := mul_le_mul_of_nonneg_left (show γ ≤ sourceEntropy (p := p) μ - s by linarith)
      (sub_nonneg.2 hmem.2)
    rw [le_div_iff₀ hγ]
    linarith
  · intro hs
    have h := integral_mul_one_sub_ge_of_ge (continuous_meanGradient _)
      (fun u hu => (meanGradient_mem_Icc hf hu.1 hu.2).1)
      (fun u hu => (meanGradient_mem_Icc hf hu.1 hu.2).2) (meanGradient_antitoneOn hf) hs0 hs1
      hmem.1 le_rfl
    rw [hint] at h
    have h2 := mul_le_mul_of_nonneg_left (show γ ≤ s - sourceEntropy (p := p) μ by linarith)
      hmem.1
    rw [le_div_iff₀ hγ]
    linarith

theorem cor_marginal_defect_tendsto (p : ℕ) [Fact p.Prime] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (ZMod p)) {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (μ : ZMod p × 𝒴 → ℝ) (hA : IsUnit A) (hmono : ¬ B0034.Statements.IsMonomial A)
    (hT : ∃ σ τ : Equiv.Perm (Fin d), (A.submatrix σ τ).BlockTriangular id)
    (hμ : B0139.Statements.IsProbability μ) :
    Tendsto (fun k => marginalDefect p A μ k) atTop (𝓝 0) := by
  obtain ⟨σ, τ, hBT⟩ := hT
  have hμ' : IsLaw μ := hμ
  have hlow : ∀ i j, i < j →
      A.submatrix (Fin.revPerm.trans σ) (Fin.revPerm.trans τ) i j = 0 :=
    fun i j hij => hBT (Fin.rev_lt_rev.2 hij)
  have hA' := isUnit_submatrix_equiv hA (Fin.revPerm.trans σ) (Fin.revPerm.trans τ)
  have hmono' : ¬ B0034.Statements.IsMonomial
      (A.submatrix (Fin.revPerm.trans σ) (Fin.revPerm.trans τ)) :=
    fun h => hmono (isMonomial_of_submatrix _ _ h)
  have hd := pos_of_not_isMonomial hmono
  have hF := isKroneckerFamily_outputEntropy hμ' hA' hlow hmono'
  have hc : (0 : ℝ) < 1 / (256 * (p : ℝ) ^ 5) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hcond : ∀ k s, B0139.Statements.meanConditionalOutputEntropy p A μ k s =
      meanGradient (outputEntropy μ
        (wordKron (A.submatrix (Fin.revPerm.trans σ) (Fin.revPerm.trans τ)) k)) s := by
    intro k s
    rw [meanConditionalOutputEntropy_eq, wordKron_submatrix, meanGradient_submatrix]
  refine Tendsto.congr (fun k => ?_) (hF.tendsto_integral_mul_one_sub hd hc)
  unfold marginalDefect
  simp only [hcond]

theorem cor_marginal_uniform (p : ℕ) [Fact p.Prime] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (ZMod p)) {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (μ : ZMod p × 𝒴 → ℝ) (hA : IsUnit A) (hmono : ¬ B0034.Statements.IsMonomial A)
    (hT : ∃ σ τ : Equiv.Perm (Fin d), (A.submatrix σ τ).BlockTriangular id)
    (hμ : B0139.Statements.IsProbability μ) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      (s ≤ B0139.Statements.condEntropy p μ Prod.fst Prod.snd - γ →
        1 - B0139.Statements.meanConditionalOutputEntropy p A μ k s ≤ ε) ∧
      (B0139.Statements.condEntropy p μ Prod.fst Prod.snd + γ ≤ s →
        B0139.Statements.meanConditionalOutputEntropy p A μ k s ≤ ε) := by
  have hd := pos_of_not_isMonomial hmono
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1
    ((cor_marginal_defect_tendsto p A μ hA hmono hT hμ).eventually
      (gt_mem_nhds (mul_pos hε hγ)))
  refine ⟨k₀, fun k hk s hs0 hs1 => ?_⟩
  have hJ : marginalDefect p A μ k / γ ≤ ε := by
    rw [div_le_iff₀ hγ]
    exact (hk₀ k hk).le
  obtain ⟨h1, h2⟩ := cor_marginal_gap p hd A μ hA hμ k hγ hs0 hs1
  exact ⟨fun hs => (h1 hs).trans hJ, fun hs => (h2 hs).trans hJ⟩

end P0024Polar
