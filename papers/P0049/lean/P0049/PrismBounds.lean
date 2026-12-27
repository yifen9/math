module

public import P0049.Theorems

@[expose] public section

namespace P0049

open B0155 Matrix Finset SimpleGraph

noncomputable section

theorem prism_interchange_test_eq (t : ℝ) :
    (transitionMatrix (generator (interchangeRates 6 prismRates)) t *ᵥ prismLayerTest)
        (Function.Embedding.refl _) =
      2 * Real.exp (-2 * t) -
        (Real.sqrt 13 - 1) * (4 + Real.sqrt 13) / (6 * Real.sqrt 13) *
          Real.exp (-(7 - Real.sqrt 13) * t) -
        (Real.sqrt 13 + 1) * (4 - Real.sqrt 13) / (6 * Real.sqrt 13) *
          Real.exp (-(7 + Real.sqrt 13) * t) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt 13 := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg 13
  have hs2 : s ^ 2 = 13 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  have hs3 : 3 < s := by nlinarith
  have hsne : s ≠ 0 := by linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (s - 1) / (2 * s) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (s + 1) / (2 * s) := ⟨_, rfl⟩
  have hαβ : α + β = 1 := by rw [hα, hβ]; field_simp; ring
  have hμ : α * ((3 + s) / 2) + β * ((3 - s) / 2) = 1 := by
    rw [hα, hβ]; field_simp; ring
  have hp : ((3 + s) / 2) ^ 2 = 3 * ((3 + s) / 2) + 1 := by linear_combination hs2 / 4
  have hm : ((3 - s) / 2) ^ 2 = 3 * ((3 - s) / 2) + 1 := by linear_combination hs2 / 4
  have ep := prismLayerPlane_eigen hp
  have em := prismLayerPlane_eigen hm
  rw [show (10 : ℝ) - 2 * ((3 + s) / 2) = 7 - s by ring] at ep
  rw [show (10 : ℝ) - 2 * ((3 - s) / 2) = 7 + s by ring] at em
  have h3 : transitionMatrix (generator (interchangeRates 6 prismRates)) t *ᵥ
      ((3 : ℝ) • prismLayerTest) = (2 : ℝ) • (Real.exp (-2 * t) • prismLayerFirst) +
      (α • (Real.exp (-(7 - s) * t) • (prismLayerSecond + ((3 + s) / 2) • prismLayerThird)) +
        β • (Real.exp (-(7 + s) * t) •
          (prismLayerSecond + ((3 - s) / 2) • prismLayerThird))) := by
    rw [prismLayerTest_decomposition hαβ hμ, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      transitionMatrix_mulVec prismLayerFirst_eigen, transitionMatrix_mulVec ep,
      transitionMatrix_mulVec em]
  have hv := congrFun h3 (Function.Embedding.refl _)
  rw [Matrix.mulVec_smul] at hv
  obtain ⟨r1, r2, r3⟩ := prismLayer_refl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, prismLayerFirst, prismLayerSecond,
    prismLayerThird, r1, r2, r3] at hv
  push_cast at hv
  subst hα hβ
  linear_combination hv / 3

theorem cor_prism_interchange_bounds : ∀ t : ℝ, 0 ≤ t →
    Real.exp (-2 * t) -
        (Real.sqrt 13 - 1) * (4 + Real.sqrt 13) / (12 * Real.sqrt 13) *
          Real.exp (-(7 - Real.sqrt 13) * t) -
        (Real.sqrt 13 + 1) * (4 - Real.sqrt 13) / (12 * Real.sqrt 13) *
          Real.exp (-(7 + Real.sqrt 13) * t) ≤
      worstCaseDistance (generator (interchangeRates 6 prismRates)) t ∧
    worstCaseDistance (generator (interchangeRates 6 prismRates)) t ≤
      Real.exp (-2 * t) + Real.sqrt 714 / 2 * Real.exp (-5 / 2 * t) := by
  intro t ht
  refine ⟨?_, ?_⟩
  · rw [worstCaseDistance_interchange]
    refine le_trans ?_ (totalVariation_ge_of_abs_le_one _ _ prismLayerTest abs_prismLayerTest_le)
    have hsum : ∑ s, (transitionMatrix (generator (interchangeRates 6 prismRates)) t
        (Function.Embedding.refl _) s - 1 / (Fintype.card (Fin 6 ↪ Fin 6) : ℝ)) *
          prismLayerTest s =
        (transitionMatrix (generator (interchangeRates 6 prismRates)) t *ᵥ prismLayerTest)
          (Function.Embedding.refl _) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, prismLayerTest_sum, mul_zero,
        sub_zero]
      rfl
    rw [hsum, prism_interchange_test_eq]
    exact le_of_eq (by ring)
  · set L := generator (interchangeRates 6 prismRates)
    set P := transitionMatrix L t
    have hsymm : P.IsSymm := transitionMatrix_isSymm (generator_isSymm
      (isReversibleRates_interchange_unitRates 6 triangularPrism).1) t
    rw [worstCaseDistance_interchange, card_embedding_six]
    set ρ := Function.Embedding.refl (Fin 6)
    have hrow : ∀ y, 720 * P ρ y - 1 = 5 / 3 * Real.exp (-2 * t) * prismLayerFirst y +
        (P *ᵥ prismResidual) y := by
      intro y
      have hdec : prismResidual = (fun z => (if z = ρ then (720 : ℝ) else 0)) - (fun _ => 1) -
          (5 / 3 : ℝ) • prismLayerFirst := by
        funext z
        simp [prismResidual, ρ]
      have h1 : (P *ᵥ fun z => if z = ρ then (720 : ℝ) else 0) y = 720 * P ρ y := by
        simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        rw [hsymm.apply ρ y]
        ring
      have h2 : (P *ᵥ fun _ => (1 : ℝ)) y = 1 := by
        rw [transitionMatrix_mulVec_one]
      have h3 : (P *ᵥ prismLayerFirst) y = Real.exp (-2 * t) * prismLayerFirst y := by
        rw [transitionMatrix_mulVec prismLayerFirst_eigen]
        simp
      rw [hdec, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [h1, h2, h3]
      ring
    unfold totalVariation
    have hterm : ∀ y, |P ρ y - 1 / ((720 : ℕ) : ℝ)| ≤ (5 / 3 * Real.exp (-2 * t) *
        |prismLayerFirst y| + |(P *ᵥ prismResidual) y|) / 720 := by
      intro y
      have e : P ρ y - 1 / ((720 : ℕ) : ℝ) = (720 * P ρ y - 1) / 720 := by
        push_cast
        ring
      rw [e, hrow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 720)]
      refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (by norm_num)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 / 3 * Real.exp (-2 * t))]
    have hsum := Finset.sum_le_sum fun y (_ : y ∈ univ) => hterm y
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_abs_prismLayerFirst] at hsum
    have h7 : Real.sqrt 714 ^ 2 = 714 := Real.sq_sqrt (by norm_num)
    have hcs : ∑ y, |(P *ᵥ prismResidual) y| ≤
        720 * Real.sqrt 714 * Real.exp (-5 / 2 * t) := by
      have h1 : (∑ y, |(P *ᵥ prismResidual) y|) ^ 2 ≤
          720 * (Real.exp (-5 * t) * 514080) := by
        refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
        simp only [sq_abs, Finset.card_univ, card_embedding_six]
        push_cast
        exact mul_le_mul_of_nonneg_left (prism_residual_decay ht) (by norm_num)
      have h2 : 720 * (Real.exp (-5 * t) * 514080) =
          (720 * Real.sqrt 714 * Real.exp (-5 / 2 * t)) ^ 2 := by
        have e : Real.exp (-5 * t) = Real.exp (-5 / 2 * t) ^ 2 := by
          rw [← Real.exp_nat_mul]
          ring_nf
        rw [e]
        linear_combination (518400 * Real.exp (-5 / 2 * t) ^ 2) * h7.symm
      exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        two_ne_zero).1 (h1.trans h2.le)
    calc (∑ y, |P ρ y - 1 / ((720 : ℕ) : ℝ)|) / 2
        ≤ ((5 / 3 * Real.exp (-2 * t) * 864 + ∑ y, |(P *ᵥ prismResidual) y|) / 720) / 2 :=
          div_le_div_of_nonneg_right hsum (by norm_num)
      _ ≤ ((5 / 3 * Real.exp (-2 * t) * 864 +
            720 * Real.sqrt 714 * Real.exp (-5 / 2 * t)) / 720) / 2 := by
          gcongr
      _ = Real.exp (-2 * t) + Real.sqrt 714 / 2 * Real.exp (-5 / 2 * t) := by ring

end

end P0049
