module

public import P0043.Theorems

@[expose] public section

namespace P0043

open B0114 Matrix

theorem cor_minrank_card (F : Type) [Field F] {R S : Type} [Fintype R] [DecidableEq R]
    [Fintype S] [DecidableEq S] (D : R → S → ℤˣ) :
    7 * (Fintype.card R * Fintype.card S) ≤ 12 * minrank (conflictGraph D) F ∧
      7 * ((Fintype.card R : ℝ) * Fintype.card S) / 12 ≤ fractionalHaemers (conflictGraph D) F := by
  obtain ⟨h1, h2⟩ := conflictGraphMinrank F R S D
  rw [card_signVertex] at h1 h2
  push_cast at h2
  constructor
  · linarith
  · linarith

theorem cor_inner_product_haemers (F : Type) [Field F] (h : ℕ) :
    7 * 2 ^ (2 * h + 1) / 24 ≤ fractionalHaemers (conflictGraph (innerProductSign h)) F := by
  have h2 := (conflictGraphMinrank F (Fin h → ZMod 2) (Fin h → ZMod 2) (innerProductSign h)).2
  rwa [card_signVertex_eq] at h2

theorem arcsin_lt_pi_div_twelve {h : ℕ} (hh : 3 ≤ h) :
    Real.arcsin (1 / (h + 1)) < Real.pi / 12 := by
  have hpi : (157 / 50 : ℝ) < Real.pi := by
    have := Real.pi_gt_d2
    norm_num at this ⊢
    linarith
  have hpi4 := Real.pi_le_four
  have hx1 : (157 / 600 : ℝ) < Real.pi / 12 := by linarith
  have hx2 : Real.pi / 12 ≤ 1 / 3 := by linarith
  have hsin := Real.sin_gt_sub_cube (show 0 < Real.pi / 12 by linarith)
  have hsq : (Real.pi / 12) ^ 2 ≤ 1 / 9 := by nlinarith
  have hcube : (Real.pi / 12) ^ 3 ≤ Real.pi / 12 / 9 := by
    have he : (Real.pi / 12) ^ 3 = Real.pi / 12 * (Real.pi / 12) ^ 2 := by ring
    rw [he]
    nlinarith
  have hh' : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hle : (1 : ℝ) / (h + 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hnn : (0 : ℝ) ≤ 1 / (h + 1) := by positivity
  rw [Real.arcsin_lt_iff_lt_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
  linarith

theorem cor_inner_product_haemers_gt {h : ℕ} (hh : 3 ≤ h) :
    2 ^ (2 * h + 1) * (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi)) <
      7 * 2 ^ (2 * h + 1) / 24 := by
  have ha := arcsin_lt_pi_div_twelve hh
  have hpi := Real.pi_pos
  have hb : Real.arcsin (1 / (h + 1)) / (2 * Real.pi) < 1 / 24 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h2 : (0 : ℝ) < 2 ^ (2 * h + 1) := by positivity
  have := mul_lt_mul_of_pos_left hb h2
  linarith

theorem sum_sum_mul_mul {V : Type*} [Fintype V] (c : ℝ) (f : V → ℝ) :
    ∑ v, ∑ w, c * (f v * f w) = c * ((∑ v, f v) * ∑ w, f w) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum]

theorem indepNum_le_lovaszTheta {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : (G.indepNum : ℝ) ≤ lovaszTheta G := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hone : 1 ≤ G.indepNum := by
    have hs : G.IsIndepSet (({v₀} : Finset V) : Set V) := by
      simp [Set.pairwise_singleton]
    simpa using hs.card_le_indepNum
  have hα : (G.indepNum : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ G.indepNum := by exact_mod_cast hone
    linarith
  set u : V → ℝ := fun v => if v ∈ I then 1 else 0 with hu
  have hsumu : ∑ v, u v = G.indepNum := by
    simp only [hu]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      hI.card_eq]
  have huu : ∀ v, u v * u v = u v := fun v => by
    by_cases hv : v ∈ I
    · simp [hu, hv]
    · simp [hu, hv]
  let B : Matrix V V ℝ := fun v w => (G.indepNum : ℝ)⁻¹ * (u v * u w)
  have hB : B.PosSemidef := by
    refine posSemidef_of_quadratic (fun v w => by simp only [B]; ring) fun x => ?_
    have hrw : ∀ v w, B v w * x v * x w =
        (G.indepNum : ℝ)⁻¹ * ((u v * x v) * (u w * x w)) := fun v w => by
      simp only [B]
      ring
    simp_rw [hrw]
    rw [sum_sum_mul_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (mul_self_nonneg _)
  have htr : B.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, B, huu]
    rw [← Finset.mul_sum, hsumu, inv_mul_cancel₀ hα]
  have hadj : ∀ i j, G.Adj i j → B i j = 0 := by
    intro i j hij
    simp only [B]
    by_cases hi : i ∈ I
    · by_cases hj : j ∈ I
      · exact absurd hij (hI.isIndepSet hi hj (G.ne_of_adj hij))
      · simp [hu, hj]
    · simp [hu, hi]
  have hle := le_lovaszTheta G B hB htr hadj
  have hsum : ∑ i, ∑ j, B i j = G.indepNum := by
    simp only [B]
    rw [sum_sum_mul_mul, hsumu, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
  rwa [hsum] at hle

instance (h : ℕ) : Nonempty (SignVertex (innerProductSign h)) :=
  ⟨⟨0, 0, 1, innerProductSign h 0 0, one_mul _⟩⟩

theorem cor_conflict_indepNum_lovaszTheta (h : ℕ) :
    ((conflictGraph (innerProductSign h)).indepNum : ℝ) ≤
        lovaszTheta (conflictGraph (innerProductSign h)) ∧
      lovaszTheta (conflictGraph (innerProductSign h)) ≤
        2 ^ (2 * h + 1) * (1 + 2 ^ (-(h : ℝ) / 2)) / 4 :=
  ⟨indepNum_le_lovaszTheta _, lovaszTheta_conflictGraph_le h⟩

theorem two_rpow_neg_half_le {h : ℕ} (hh : 6 ≤ h) : (2 : ℝ) ^ (-(h : ℝ) / 2) ≤ 1 / 8 := by
  have hh' : (6 : ℝ) ≤ h := by exact_mod_cast hh
  have hle : (2 : ℝ) ^ (-(h : ℝ) / 2) ≤ 2 ^ (-(3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h8 : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
    rw [Real.rpow_neg (by norm_num), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  rwa [h8] at hle

theorem cor_lovaszTheta_lt_haemers (F : Type) [Field F] {h : ℕ} (hh : 6 ≤ h) :
    lovaszTheta (conflictGraph (innerProductSign h)) <
      fractionalHaemers (conflictGraph (innerProductSign h)) F := by
  have h1 := lovaszTheta_conflictGraph_le h
  have h2 := cor_inner_product_haemers F h
  have ht := two_rpow_neg_half_le hh
  have hp : (0 : ℝ) < 2 ^ (2 * h + 1) := by positivity
  have hlt : (2 : ℝ) ^ (2 * h + 1) * (1 + 2 ^ (-(h : ℝ) / 2)) / 4 < 7 * 2 ^ (2 * h + 1) / 24 := by
    nlinarith
  linarith

end P0043
