module

public import B0098
public import P0009Marginal.Theorems
public import P0009Marginal.Corollaries

public section

namespace P0009Marginal

open Matrix B0098 B0098.Statements Filter Topology B0031 B0031.Statements B0036.Statements
open scoped ComplexOrder MatrixOrder

theorem laminar_of_normalised_balls {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {F : Finset (Finset Λ)}
    (hsm : ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        (ρ : Matrix (Cfg X) (Cfg X) ℂ), ρ.PosSemidef → ρ.trace = 1 → ∀ ε : ℝ, 0 < ε →
        ∃ σ : Matrix (Cfg X) (Cfg X) ℂ, Subnormalised σ ∧
          purifiedDistance ρ σ ≤ g ε ∧
          ∀ S ∈ F, smoothMinEntropyNormalised ε (marginal X S ρ) ≤
            minEntropy (marginal X S σ)) : Laminar F := by
  by_contra hF
  simp only [Laminar, not_forall] at hF
  obtain ⟨S, hS, T, hT, hST⟩ := hF
  obtain ⟨a, haS, haT⟩ := Finset.not_disjoint_iff.mp fun h => hST (Or.inr (Or.inr h))
  obtain ⟨b, hbS, hbT⟩ := Finset.not_subset.mp fun h => hST (Or.inl h)
  obtain ⟨c, hcT, hcS⟩ := Finset.not_subset.mp fun h => hST (Or.inr (Or.inl h))
  have hab : a ≠ b := fun h => hbT (h ▸ haT)
  have hac : a ≠ c := fun h => hcS (h ▸ haS)
  obtain ⟨g, hg, hsm⟩ := hsm
  obtain ⟨ε, hgε, hε⟩ : ∃ ε, g ε < 1 / 2 ∧ ε ∈ Set.Ioi (0 : ℝ) :=
    ((hg.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hα : 0 < 2 * (1 / 2000 : ℝ) ^ 2 / Real.log 3 ^ 2 := div_pos (by norm_num) (pow_pos hL 2)
  obtain ⟨N₁, hN₁⟩ := exists_nat_exp_le hα (half_pos (pow_pos hε0 2))
  obtain ⟨N₂, hN₂⟩ := exists_nat_exp_le hα (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₃, hN₃⟩ := exists_nat_exp_le (α := 1 / 2000000) (δ := 3 / 4) (by norm_num)
    (by norm_num)
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt (2000 * Real.log 2)
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ : ∃ n, N₁ ≤ n ∧ N₂ ≤ n ∧ N₃ ≤ n ∧ N₄ ≤ n :=
    ⟨max (max N₁ N₂) (max N₃ N₄), le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hrw : ∀ m : ℕ, -(2 * (m : ℝ) * (1 / 2000) ^ 2 / Real.log 3 ^ 2) =
      -(2 * (1 / 2000) ^ 2 / Real.log 3 ^ 2 * m) := fun m => by ring
  have hη1 : Real.exp (-(2 * n * (1 / 2000) ^ 2 / Real.log 3 ^ 2)) ≤ ε ^ 2 := by
    rw [hrw]
    linarith [hN₁ n hn1, pow_pos hε0 2]
  have hη2 : Real.exp (-(2 * n * (1 / 2000) ^ 2 / Real.log 3 ^ 2)) ≤ 1 / 2 := by
    rw [hrw]
    exact hN₂ n hn2
  have hexp : Real.exp (-(n : ℝ) / 2000000) ≤ 3 / 4 := by
    rw [show -(n : ℝ) / 2000000 = -(1 / 2000000 * n) by ring]
    exact hN₃ n hn3
  have hn2c : 2 * Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) ≤
      Real.exp (-(n * rate)) := by
    have e2 : 2 * Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) =
        Real.exp (Real.log 2 + -(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    have hn4' : 2000 * Real.log 2 ≤ n := by
      have : (N₄ : ℝ) ≤ n := by exact_mod_cast hn4
      linarith
    rw [e2, rate]
    exact Real.exp_le_exp.mpr (by linarith)
  have hτ := posSemidef_self_mul_conjTranspose (Matrix.of (embeddedState n a b c cutAB))
  have hmS := marginal_embeddedState_eq_mul (n := n) cutAB haS hbS hab hcS
    (pairMarginal_cutAB_rhoPow n)
  have htr : (Matrix.of (embeddedState n a b c cutAB) *
      (Matrix.of (embeddedState n a b c cutAB))ᴴ).trace.re = 1 := by
    rw [← trace_marginal (copyLabels Λ n) S, hmS,
      trace_mul_diagonal_mul_conjTranspose (isometry_extension_mul haS hbS hab), sum_prod_weight]
  have htrC : (Matrix.of (embeddedState n a b c cutAB) *
      (Matrix.of (embeddedState n a b c cutAB))ᴴ).trace = 1 := by
    rw [trace_eq_ofReal hτ, htr, Complex.ofReal_one]
  obtain ⟨σ, hσsub, hP, hS'⟩ := hsm (copyLabels Λ n) _ hτ htrC ε hε0
  have hσS := posSemidef_smul_one_sub_marginal_normalised (n := n) cutAB haS hbS hab hcS
    (pairMarginal_cutAB_rhoPow n) hε0 hη1 hη2 hn2c hσsub.1 (hS' S hS)
  have hσT : (Real.exp (-(n * rate)) •
      (1 : Matrix (CfgIn (copyLabels Λ n) T) (CfgIn (copyLabels Λ n) T) ℂ) -
        marginal (copyLabels Λ n) T σ).PosSemidef := by
    have h := hS' T hT
    rw [← embeddedState_cutAC a b c] at h
    exact posSemidef_smul_one_sub_marginal_normalised (n := n) cutAC haT hcT hac hbT
      (pairMarginal_cutAC_rhoPow n) hε0 hη1 hη2 hn2c hσsub.1 h
  have hge := half_le_purifiedDistance haS haT hbS hbT hcT hcS hexp htr hσsub hσS hσT
  linarith

theorem thm_all_normalised (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)) :
    Laminar F ↔ ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        (ρ : Matrix (Cfg X) (Cfg X) ℂ), ρ.PosSemidef → ρ.trace = 1 → ∀ ε : ℝ, 0 < ε →
        ∃ σ : Matrix (Cfg X) (Cfg X) ℂ, Subnormalised σ ∧
          purifiedDistance ρ σ ≤ g ε ∧
          ∀ S ∈ F, smoothMinEntropyNormalised ε (marginal X S ρ) ≤
            minEntropy (marginal X S σ) := by
  refine ⟨fun hF => ?_, laminar_of_normalised_balls⟩
  obtain ⟨g, hg, h⟩ := (thm_all_iff Λ F).mp hF
  refine ⟨g, hg, ?_⟩
  intro X _ _ ρ hρ htr ε hε
  obtain ⟨σ, hσ, hP, hS⟩ := h X ρ ⟨hρ, by rw [htr, Complex.one_re]⟩ ε hε
  exact ⟨σ, hσ, hP, fun S hS' => (smoothMinEntropyNormalised_le ε _).trans (hS S hS')⟩

theorem thm_all_normalised_balls (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (F : Finset (Finset Λ)) :
    Laminar F ↔ ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        (ρ : Matrix (Cfg X) (Cfg X) ℂ), Subnormalised ρ → ∀ ε : ℝ, 0 < ε →
        ∃ σ : Matrix (Cfg X) (Cfg X) ℂ, Subnormalised σ ∧
          purifiedDistance ρ σ ≤ g ε ∧
          ∀ S ∈ F, smoothMinEntropyNormalised ε (marginal X S ρ) ≤
            minEntropy (marginal X S σ) := by
  constructor
  swap
  · rintro ⟨g, hg, h⟩
    refine laminar_of_normalised_balls ⟨g, hg, ?_⟩
    intro X _ _ ρ hρ htr ε hε
    exact h X ρ ⟨hρ, by rw [htr, Complex.one_re]⟩ ε hε
  intro hF
  obtain ⟨g, hg, h⟩ := (thm_all_iff Λ F).mp hF
  refine ⟨g, hg, ?_⟩
  intro X _ _ ρ hρ ε hε
  obtain ⟨σ, hσ, hP, hS⟩ := h X ρ hρ ε hε
  exact ⟨σ, hσ, hP, fun S hS' => (smoothMinEntropyNormalised_le ε _).trans (hS S hS')⟩

theorem not_crossing_of_normalised_balls {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {F : Finset (Finset Λ)}
    (hsm : ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        (ψ : Cfg X → ℂ), (star ψ ⬝ᵥ ψ).re = 1 → ∀ ε : ℝ, 0 < ε →
        ∃ σ : Matrix (Cfg X) (Cfg X) ℂ, Subnormalised σ ∧
          purifiedDistance (vecMulVec ψ (star ψ)) σ ≤ g ε ∧
          ∀ S ∈ F, smoothMinEntropyNormalised ε (marginal X S (vecMulVec ψ (star ψ))) ≤
            minEntropy (marginal X S σ)) :
    ∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T := by
  intro S hS T hT hST
  obtain ⟨⟨a, haST⟩, ⟨b, hbST⟩, ⟨c, hcTS⟩, ⟨d, hd⟩⟩ := hST
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and,
    not_or] at haST hbST hcTS hd
  obtain ⟨haS, haT⟩ := haST
  obtain ⟨hbS, hbT⟩ := hbST
  obtain ⟨hcT, hcS⟩ := hcTS
  obtain ⟨hdS, hdT⟩ := hd
  have hab : a ≠ b := fun h => hbT (h ▸ haT)
  have hac : a ≠ c := fun h => hcS (h ▸ haS)
  have hda : d ≠ a := fun h => hdS (h ▸ haS)
  have hdb : d ≠ b := fun h => hdS (h ▸ hbS)
  have hdc : d ≠ c := fun h => hdT (h ▸ hcT)
  obtain ⟨g, hg, hsm⟩ := hsm
  obtain ⟨ε, hgε, hε⟩ : ∃ ε, g ε < 1 / 2 ∧ ε ∈ Set.Ioi (0 : ℝ) :=
    ((hg.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hα : 0 < 2 * (1 / 2000 : ℝ) ^ 2 / Real.log 3 ^ 2 := div_pos (by norm_num) (pow_pos hL 2)
  obtain ⟨N₁, hN₁⟩ := exists_nat_exp_le hα (half_pos (pow_pos hε0 2))
  obtain ⟨N₂, hN₂⟩ := exists_nat_exp_le hα (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₃, hN₃⟩ := exists_nat_exp_le (α := 1 / 2000000) (δ := 3 / 4) (by norm_num)
    (by norm_num)
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt (2000 * Real.log 2)
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ : ∃ n, N₁ ≤ n ∧ N₂ ≤ n ∧ N₃ ≤ n ∧ N₄ ≤ n :=
    ⟨max (max N₁ N₂) (max N₃ N₄), le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hrw : ∀ m : ℕ, -(2 * (m : ℝ) * (1 / 2000) ^ 2 / Real.log 3 ^ 2) =
      -(2 * (1 / 2000) ^ 2 / Real.log 3 ^ 2 * m) := fun m => by ring
  have hη1 : Real.exp (-(2 * n * (1 / 2000) ^ 2 / Real.log 3 ^ 2)) ≤ ε ^ 2 := by
    rw [hrw]
    linarith [hN₁ n hn1, pow_pos hε0 2]
  have hη2 : Real.exp (-(2 * n * (1 / 2000) ^ 2 / Real.log 3 ^ 2)) ≤ 1 / 2 := by
    rw [hrw]
    exact hN₂ n hn2
  have hexp : Real.exp (-(n : ℝ) / 2000000) ≤ 3 / 4 := by
    rw [show -(n : ℝ) / 2000000 = -(1 / 2000000 * n) by ring]
    exact hN₃ n hn3
  have hn2c : 2 * Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) ≤
      Real.exp (-(n * rate)) := by
    have e2 : 2 * Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) =
        Real.exp (Real.log 2 + -(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    have hn4' : 2000 * Real.log 2 ≤ n := by
      have : (N₄ : ℝ) ≤ n := by exact_mod_cast hn4
      linarith
    rw [e2, rate]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmS := marginal_pureEmbeddedState (n := n) (R := S) hda hdb hdc hdS
  have hmT := marginal_pureEmbeddedState (n := n) (R := T) hda hdb hdc hdT
  have hE := marginal_embeddedState_eq_mul (n := n) cutAB haS hbS hab hcS
    (pairMarginal_cutAB_rhoPow n)
  have htrE : (Matrix.of (embeddedState n a b c cutAB) *
      (Matrix.of (embeddedState n a b c cutAB))ᴴ).trace.re = 1 := by
    rw [← trace_marginal (copyLabels Λ n) S, hE,
      trace_mul_diagonal_mul_conjTranspose (isometry_extension_mul haS hbS hab), sum_prod_weight]
  have hψ1 : (star (pureEmbeddedState n a b c d) ⬝ᵥ pureEmbeddedState n a b c d).re = 1 := by
    rw [← trace_vecMulVec_star, ← trace_marginal (copyLabels Λ n) S, hmS, trace_marginal]
    exact htrE
  obtain ⟨σ, hσ, hP, hS'⟩ := hsm (copyLabels Λ n) _ hψ1 ε hε0
  have hσS := posSemidef_smul_one_sub_marginal_normalised (n := n) cutAB haS hbS hab hcS
    (pairMarginal_cutAB_rhoPow n) hε0 hη1 hη2 hn2c hσ.1 (by rw [← hmS]; exact hS' S hS)
  have hσT : (Real.exp (-(n * rate)) •
      (1 : Matrix (CfgIn (copyLabels Λ n) T) (CfgIn (copyLabels Λ n) T) ℂ) -
        marginal (copyLabels Λ n) T σ).PosSemidef := by
    have h := hS' T hT
    rw [hmT, ← embeddedState_cutAC a b c] at h
    exact posSemidef_smul_one_sub_marginal_normalised (n := n) cutAC haT hcT hac hbT
      (pairMarginal_cutAC_rhoPow n) hε0 hη1 hη2 hn2c hσ.1 h
  have hPSD := hσ.1.submatrix (unswapEquiv (Λ := Λ) n)
  have htr' : ((σ.submatrix (unswapEquiv n) (unswapEquiv n)).trace).re ≤ 1 := by
    rw [trace_submatrix_equiv]
    exact hσ.2
  obtain ⟨-, -, hle⟩ := B0036.crossing_marginals Λ a b c d S T haS haT hbS hbT hcT hcS hdS hdT n
    _ hPSD htr' (Or.inr ⟨posSemidef_smul_one_sub_marginalOn_unswap hσS,
      posSemidef_smul_one_sub_marginalOn_unswap hσT⟩)
  have hΦ : embeddedPow a b c d n = fun z => pureEmbeddedState n a b c d (unswapEquiv n z) :=
    funext fun z => embeddedPow_eq_pureEmbeddedState hda hdb hdc z
  rw [hΦ, star_comp_dotProduct_submatrix_mulVec (unswapEquiv n)] at hle
  have hF2 := (fidelity_sq_le_of_unit hψ1 hσ.1).trans hle
  have hPge : 1 / 2 ≤ purifiedDistance (vecMulVec (pureEmbeddedState n a b c d)
      (star (pureEmbeddedState n a b c d))) σ := by
    unfold purifiedDistance
    have hsq : 1 / 4 ≤ 1 - fidelity (vecMulVec (pureEmbeddedState n a b c d)
        (star (pureEmbeddedState n a b c d))) σ ^ 2 := by
      linarith
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  linarith

theorem thm_pure_normalised (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)) :
    (∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T) ↔ ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        (ψ : Cfg X → ℂ), (star ψ ⬝ᵥ ψ).re = 1 → ∀ ε : ℝ, 0 < ε →
        ∃ σ : Matrix (Cfg X) (Cfg X) ℂ, Subnormalised σ ∧
          purifiedDistance (vecMulVec ψ (star ψ)) σ ≤ g ε ∧
          ∀ S ∈ F, smoothMinEntropyNormalised ε (marginal X S (vecMulVec ψ (star ψ))) ≤
            minEntropy (marginal X S σ) := by
  refine ⟨fun hF => ?_, not_crossing_of_normalised_balls⟩
  obtain ⟨g, hg, h⟩ := (thm_pure_iff Λ F).mp hF
  refine ⟨g, hg, ?_⟩
  intro X _ _ ψ hψ ε hε
  obtain ⟨σ, hσ, hP, hS⟩ := h X ψ hψ.le ε hε
  exact ⟨σ, hσ, hP, fun S hS' => (smoothMinEntropyNormalised_le ε _).trans (hS S hS')⟩

theorem thm_pure_normalised_balls (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (F : Finset (Finset Λ)) :
    (∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T) ↔ ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        (ψ : Cfg X → ℂ), (star ψ ⬝ᵥ ψ).re ≤ 1 → ∀ ε : ℝ, 0 < ε →
        ∃ σ : Matrix (Cfg X) (Cfg X) ℂ, Subnormalised σ ∧
          purifiedDistance (vecMulVec ψ (star ψ)) σ ≤ g ε ∧
          ∀ S ∈ F, smoothMinEntropyNormalised ε (marginal X S (vecMulVec ψ (star ψ))) ≤
            minEntropy (marginal X S σ) := by
  constructor
  swap
  · rintro ⟨g, hg, h⟩
    refine not_crossing_of_normalised_balls ⟨g, hg, ?_⟩
    intro X _ _ ψ hψ ε hε
    exact h X ψ hψ.le ε hε
  intro hF
  obtain ⟨g, hg, h⟩ := (thm_pure_iff Λ F).mp hF
  refine ⟨g, hg, ?_⟩
  intro X _ _ ψ hψ ε hε
  obtain ⟨σ, hσ, hP, hS⟩ := h X ψ hψ ε hε
  exact ⟨σ, hσ, hP, fun S hS' => (smoothMinEntropyNormalised_le ε _).trans (hS S hS')⟩

end P0009Marginal
