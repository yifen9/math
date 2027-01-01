module

public import P0059.Chamber

@[expose] public section

namespace P0059

open MeasureTheory ProbabilityTheory B0172 B0172.Statements Real
open scoped RealInnerProductSpace

variable {n : ℕ}

noncomputable def labelWeight (B : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![(sqDist B 0 1 + sqDist B 2 0 - sqDist B 1 2) / 2,
    (sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0) / 2,
    (sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1) / 2]

noncomputable def halfSpaces (e : EuclideanSpace ℝ (Fin n)) (i j m : Fin 3) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  if m = i then {x | 0 ≤ ⟪e, x⟫} else if m = j then {x | ⟪e, x⟫ < 0} else ∅

theorem phi_zero_sq_eq : phi 0 ^ 2 = 1 / (2 * π) := by
  rw [phi, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  simp

theorem formula_of_chamber (hn : 2 ≤ n) {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.PosSemidef)
    (h : Chamber B) :
    (∀ A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A → kernelValue B A ≤
      sixteenAreaSq B / (16 * π) *
        (1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1) +
          1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2) +
          1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0))) ∧
    ∃ A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧ kernelValue B A =
      sixteenAreaSq B / (16 * π) *
        (1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1) +
          1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2) +
          1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0)) := by
  have h0 := thm_formula n B hn hB
  dsimp only at h0
  exact h0.2 h

theorem value_identity {p q r : ℝ} (h1 : 0 < p + q + r - 2 * p) (h2 : 0 < p + q + r - 2 * q)
    (h3 : 0 < p + q + r - 2 * r) :
    (2 * (p * q + q * r + r * p) - p ^ 2 - q ^ 2 - r ^ 2) / (16 * π) *
        (1 / (p + q + r - 2 * p) + 1 / (p + q + r - 2 * q) + 1 / (p + q + r - 2 * r)) =
      ((p + r - q) / 2 * ((p + q - r) / 2) + (p + q - r) / 2 * ((q + r - p) / 2) +
          (q + r - p) / 2 * ((p + r - q) / 2)) ^ 2 /
        (8 * π * ((p + r - q) / 2 * ((p + q - r) / 2) * ((q + r - p) / 2))) := by
  obtain ⟨x, y, z, rfl, rfl, rfl⟩ : ∃ x y z : ℝ, p = x + y ∧ q = y + z ∧ r = z + x :=
    ⟨(p + r - q) / 2, (p + q - r) / 2, (q + r - p) / 2, by ring, by ring, by ring⟩
  have ex : (x + y + (z + x) - (y + z)) / 2 = x := by ring
  have ey : (x + y + (y + z) - (z + x)) / 2 = y := by ring
  have ez : (y + z + (z + x) - (x + y)) / 2 = z := by ring
  have e1 : x + y + (y + z) + (z + x) - 2 * (x + y) = 2 * z := by ring
  have e2 : x + y + (y + z) + (z + x) - 2 * (y + z) = 2 * x := by ring
  have e3 : x + y + (y + z) + (z + x) - 2 * (z + x) = 2 * y := by ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [ex, ey, ez, e1, e2, e3]
  have hx : x ≠ 0 := ne_of_gt (by linarith)
  have hy : y ≠ 0 := ne_of_gt (by linarith)
  have hz : z ≠ 0 := ne_of_gt (by linarith)
  have hπ : π ≠ 0 := pi_pos.ne'
  field_simp
  ring

theorem symm_of_posSemidef {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.PosSemidef) (i j : Fin 3) :
    B i j = B j i := by
  simpa using hB.1.apply j i

theorem kernelValue_eq_weights {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.PosSemidef)
    {A : Fin 3 → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) :
    kernelValue B A = labelWeight B 0 * ‖moment (A 0)‖ ^ 2 +
      labelWeight B 1 * ‖moment (A 1)‖ ^ 2 + labelWeight B 2 * ‖moment (A 2)‖ ^ 2 := by
  have hz : moment (A 0) + moment (A 1) + moment (A 2) = 0 := by
    simpa [Fin.sum_univ_three] using sum_moment hA
  have h2 : moment (A 2) = -(moment (A 0) + moment (A 1)) := eq_neg_of_add_eq_zero_right hz
  have w0 : labelWeight B 0 = (sqDist B 0 1 + sqDist B 2 0 - sqDist B 1 2) / 2 := rfl
  have w1 : labelWeight B 1 = (sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0) / 2 := rfl
  have w2 : labelWeight B 2 = (sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1) / 2 := rfl
  rw [w0, w1, w2]
  simp only [kernelValue, Fin.sum_univ_three, sqDist]
  rw [h2, symm_of_posSemidef hB 1 0, symm_of_posSemidef hB 2 0, symm_of_posSemidef hB 2 1]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_neg_left,
    inner_neg_right, real_inner_comm (moment (A 0)) (moment (A 1))]
  ring

theorem sqDist_nonneg_of_posSemidef {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.PosSemidef) :
    0 ≤ sqDist B 0 1 ∧ 0 ≤ sqDist B 1 2 ∧ 0 ≤ sqDist B 2 0 := by
  have h01 := hB.dotProduct_mulVec_nonneg ![1, -1, 0]
  have h12 := hB.dotProduct_mulVec_nonneg ![0, 1, -1]
  have h20 := hB.dotProduct_mulVec_nonneg ![-1, 0, 1]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h01 h12 h20
  have s10 := symm_of_posSemidef hB 1 0
  have s21 := symm_of_posSemidef hB 2 1
  have s02 := symm_of_posSemidef hB 0 2
  simp only [sqDist]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem norm_moment_sq_le {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    ‖moment S‖ ^ 2 ≤ 1 / (2 * π) := by
  rw [← phi_zero_sq_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_moment_le_phi_zero hS) 2

theorem value_of_chamber (hn : 2 ≤ n) {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.PosSemidef)
    (h : Chamber B) :
    (∀ A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A → kernelValue B A ≤
      (labelWeight B 0 * labelWeight B 1 + labelWeight B 1 * labelWeight B 2 +
        labelWeight B 2 * labelWeight B 0) ^ 2 /
          (8 * π * (labelWeight B 0 * labelWeight B 1 * labelWeight B 2))) ∧
    ∃ A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧ kernelValue B A =
      (labelWeight B 0 * labelWeight B 1 + labelWeight B 1 * labelWeight B 2 +
        labelWeight B 2 * labelWeight B 0) ^ 2 /
          (8 * π * (labelWeight B 0 * labelWeight B 1 * labelWeight B 2)) := by
  obtain ⟨hup, A, hA, hval⟩ := formula_of_chamber hn hB h
  obtain ⟨h1, h2, h3, -, -, -⟩ := h
  have hC := value_identity h1 h2 h3
  have e : sixteenAreaSq B = 2 * (sqDist B 0 1 * sqDist B 1 2 + sqDist B 1 2 * sqDist B 2 0 +
      sqDist B 2 0 * sqDist B 0 1) - sqDist B 0 1 ^ 2 - sqDist B 1 2 ^ 2 - sqDist B 2 0 ^ 2 := rfl
  rw [← e] at hC
  exact ⟨fun A' hA' ↦ (hup A' hA').trans_eq hC, A, hA, hval.trans hC⟩

theorem diag_value (hn : 2 ≤ n) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {A : Fin 3 → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) :
    x * ‖moment (A 0)‖ ^ 2 + y * ‖moment (A 1)‖ ^ 2 + x * y / (x + y) * ‖moment (A 2)‖ ^ 2 ≤
      (x + y) / (2 * π) := by
  set w := x * y / (x + y) with hw_def
  have hxy : 0 < x + y := by linarith
  have hw : 0 < w := by positivity
  have hwx : w * (x + y) = x * y := by rw [hw_def]; exact div_mul_cancel₀ _ hxy.ne'
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![x, y, w] with hD_def
  have hDpsd : D.PosSemidef := by
    rw [hD_def, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp [hx.le, hy.le, hw.le]
  have s01 : sqDist D 0 1 = x + y := by simp [hD_def, sqDist]
  have s12 : sqDist D 1 2 = y + w := by simp [hD_def, sqDist]
  have s20 : sqDist D 2 0 = w + x := by simp [hD_def, sqDist]
  have hwxle : w ≤ x := by
    rw [hw_def, div_le_iff₀ hxy]
    nlinarith
  have hwyle : w ≤ y := by
    rw [hw_def, div_le_iff₀ hxy]
    nlinarith
  have hch : Chamber D := by
    unfold Chamber
    rw [s01, s12, s20]
    have e1 : x + y + (y + w) + (w + x) - 2 * (x + y) = 2 * w := by ring
    have e2 : x + y + (y + w) + (w + x) - 2 * (y + w) = 2 * x := by ring
    have e3 : x + y + (y + w) + (w + x) - 2 * (w + x) = 2 * y := by ring
    rw [e1, e2, e3]
    have hinv : 1 / (2 * w) = 1 / (2 * x) + 1 / (2 * y) := by
      rw [hw_def]
      field_simp
      ring
    refine ⟨by positivity, by positivity, by positivity, hinv.le, ?_, ?_⟩
    · rw [hinv]
      have : 0 ≤ 1 / (2 * y) := by positivity
      linarith
    · rw [hinv]
      have : 0 ≤ 1 / (2 * x) := by positivity
      linarith
  have hval := (value_of_chamber hn hDpsd hch).1 A hA
  have w0 : labelWeight D 0 = x := by
    show (sqDist D 0 1 + sqDist D 2 0 - sqDist D 1 2) / 2 = x
    rw [s01, s12, s20]
    ring
  have w1 : labelWeight D 1 = y := by
    show (sqDist D 0 1 + sqDist D 1 2 - sqDist D 2 0) / 2 = y
    rw [s01, s12, s20]
    ring
  have w2 : labelWeight D 2 = w := by
    show (sqDist D 1 2 + sqDist D 2 0 - sqDist D 0 1) / 2 = w
    rw [s01, s12, s20]
    ring
  rw [w0, w1, w2] at hval
  have hkv : kernelValue D A = x * ‖moment (A 0)‖ ^ 2 + y * ‖moment (A 1)‖ ^ 2 +
      w * ‖moment (A 2)‖ ^ 2 := by
    simp [kernelValue, hD_def, Matrix.diagonal_apply, Fin.sum_univ_three]
  have hfin : (x * y + y * w + w * x) ^ 2 / (8 * π * (x * y * w)) = (x + y) / (2 * π) := by
    have e : x * y + y * w + w * x = 2 * (x * y) := by linear_combination hwx
    rw [e, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-8 * π * x * y) * hwx
  rw [hkv, hfin] at hval
  exact hval

theorem weighted_le_of_fail (hn : 2 ≤ n) {A : Fin 3 → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) {i j l : Fin 3} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {x y c : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc : c ≤ x * y / (x + y)) :
    x * ‖moment (A i)‖ ^ 2 + y * ‖moment (A j)‖ ^ 2 + c * ‖moment (A l)‖ ^ 2 ≤
      (x + y) / (2 * π) := by
  have hτ := injective_vecCons_three hij hjl hil
  have hsurj := Finite.surjective_of_injective hτ
  have hA' := isPartition_comp hA ⟨![i, j, l], hτ⟩ fun m hm ↦ by
    obtain ⟨p, hp⟩ := hsurj m
    exact (hm p hp).elim
  have e : (fun p ↦ A ((⟨![i, j, l], hτ⟩ : Fin 3 ↪ Fin 3) p)) = ![A i, A j, A l] := by
    funext p
    fin_cases p <;> rfl
  rw [e] at hA'
  have h := diag_value hn hx hy hA'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h
  have h2 := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖moment (A l)‖)
  linarith

theorem weighted_le_of_nonpos {A : Fin 3 → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (i j l : Fin 3) {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : c ≤ 0) :
    x * ‖moment (A i)‖ ^ 2 + y * ‖moment (A j)‖ ^ 2 + c * ‖moment (A l)‖ ^ 2 ≤
      (x + y) / (2 * π) := by
  have h1 := mul_le_mul_of_nonneg_left (norm_moment_sq_le (hA.1 i)) hx
  have h2 := mul_le_mul_of_nonneg_left (norm_moment_sq_le (hA.1 j)) hy
  have h3 : c * ‖moment (A l)‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖moment (A l)‖]
  rw [add_div]
  have e1 : x * (1 / (2 * π)) = x / (2 * π) := by ring
  have e2 : y * (1 / (2 * π)) = y / (2 * π) := by ring
  linarith

theorem weight_le_of_not_le {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (h : ¬ 1 / (2 * c) ≤ 1 / (2 * x) + 1 / (2 * y)) : c ≤ x * y / (x + y) := by
  push Not at h
  rw [le_div_iff₀ (by linarith)]
  have e : 1 / (2 * x) + 1 / (2 * y) = (x + y) / (2 * (x * y)) := by
    field_simp
    ring
  rw [e, div_lt_div_iff₀ (by positivity) (by positivity)] at h
  nlinarith

theorem isPartition_halfSpaces (e : EuclideanSpace ℝ (Fin n)) {i j : Fin 3} (hij : i ≠ j) :
    IsPartition (halfSpaces e i j) := by
  refine ⟨fun m ↦ ?_, Filter.Eventually.of_forall fun x ↦ ?_⟩
  · unfold halfSpaces
    split_ifs
    · exact measurableSet_le measurable_const (by fun_prop)
    · exact measurableSet_lt (by fun_prop) measurable_const
    · exact MeasurableSet.empty
  · by_cases hx : 0 ≤ ⟪e, x⟫
    · refine ⟨i, by simp [halfSpaces, hx], fun m hm ↦ ?_⟩
      beta_reduce at hm
      unfold halfSpaces at hm
      split_ifs at hm with h1 h2
      · exact h1
      · exact absurd (show ⟪e, x⟫ < 0 from hm) (not_lt.2 hx)
      · exact absurd hm (Set.notMem_empty x)
    · refine ⟨j, by simp [halfSpaces, Ne.symm hij, not_le.1 hx], fun m hm ↦ ?_⟩
      beta_reduce at hm
      unfold halfSpaces at hm
      split_ifs at hm with h1 h2
      · exact absurd (show 0 ≤ ⟪e, x⟫ from hm) hx
      · exact h2
      · exact absurd hm (Set.notMem_empty x)

theorem moment_halfSpaces {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (i j m : Fin 3) :
    moment (halfSpaces e i j m) =
      if m = i then phi 0 • e else if m = j then -(phi 0 • e) else 0 := by
  have hS : moment {x : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪e, x⟫} = phi 0 • e :=
    setIntegral_inner_Ici_id he 0
  have hT : moment {x : EuclideanSpace ℝ (Fin n) | ⟪e, x⟫ < 0} = -(phi 0 • e) := by
    have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪e, x⟫} :=
      measurableSet_le measurable_const (by fun_prop)
    have hc : {x : EuclideanSpace ℝ (Fin n) | ⟪e, x⟫ < 0} =
        {x : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪e, x⟫}ᶜ := by
      ext x
      simp [not_le]
    have h := integral_add_compl hm (integrable_id_stdGaussian (n := n))
    rw [integral_id_stdGaussian] at h
    rw [hc, ← hS, eq_neg_iff_add_eq_zero, add_comm]
    exact h
  unfold halfSpaces
  split_ifs
  · exact hS
  · exact hT
  · simp [B0172.moment]

theorem norm_moment_halfSpaces_sq {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (i j m : Fin 3) :
    ‖moment (halfSpaces e i j m)‖ ^ 2 = if m = i ∨ m = j then 1 / (2 * π) else 0 := by
  have hsq : ‖phi 0 • e‖ ^ 2 = 1 / (2 * π) := by
    rw [norm_smul, mul_pow, he, one_pow, mul_one, Real.norm_eq_abs, sq_abs, phi_zero_sq_eq]
  rw [moment_halfSpaces he]
  by_cases h1 : m = i
  · rw [ite_eq_left h1, ite_eq_left (Or.inl h1), hsq]
  · by_cases h2 : m = j
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2), norm_neg, hsq]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.2 ⟨h1, h2⟩), norm_zero]
      norm_num

theorem kernelValue_halfSpaces {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.PosSemidef)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {i j : Fin 3} (hij : i ≠ j) :
    kernelValue B (halfSpaces e i j) = ∑ m, (if m = i ∨ m = j then labelWeight B m else 0) /
      (2 * π) := by
  rw [kernelValue_eq_weights hB (isPartition_halfSpaces e hij), Fin.sum_univ_three,
    norm_moment_halfSpaces_sq he i j, norm_moment_halfSpaces_sq he i j,
    norm_moment_halfSpaces_sq he i j]
  split_ifs <;> ring

theorem value_of_not_chamber_le (hn : 2 ≤ n) {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.PosSemidef)
    (h : ¬ Chamber B) {A : Fin 3 → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) :
    kernelValue B A ≤ max (max (sqDist B 0 1) (sqDist B 1 2)) (sqDist B 2 0) / (2 * π) := by
  have w0 : labelWeight B 0 = (sqDist B 0 1 + sqDist B 2 0 - sqDist B 1 2) / 2 := rfl
  have w1 : labelWeight B 1 = (sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0) / 2 := rfl
  have w2 : labelWeight B 2 = (sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1) / 2 := rfl
  have e01 : sqDist B 0 1 = labelWeight B 0 + labelWeight B 1 := by rw [w0, w1]; ring
  have e12 : sqDist B 1 2 = labelWeight B 1 + labelWeight B 2 := by rw [w1, w2]; ring
  have e20 : sqDist B 2 0 = labelWeight B 2 + labelWeight B 0 := by rw [w2, w0]; ring
  obtain ⟨n01, n12, n20⟩ := sqDist_nonneg_of_posSemidef hB
  have hπ : 0 < 2 * π := by positivity
  have m01 : sqDist B 0 1 / (2 * π) ≤
      max (max (sqDist B 0 1) (sqDist B 1 2)) (sqDist B 2 0) / (2 * π) :=
    div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hπ.le
  have m12 : sqDist B 1 2 / (2 * π) ≤
      max (max (sqDist B 0 1) (sqDist B 1 2)) (sqDist B 2 0) / (2 * π) :=
    div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hπ.le
  have m20 : sqDist B 2 0 / (2 * π) ≤
      max (max (sqDist B 0 1) (sqDist B 1 2)) (sqDist B 2 0) / (2 * π) :=
    div_le_div_of_nonneg_right (le_max_right _ _) hπ.le
  rw [kernelValue_eq_weights hB hA]
  set a0 := labelWeight B 0
  set a1 := labelWeight B 1
  set a2 := labelWeight B 2
  by_cases c2 : a2 ≤ 0
  · have := weighted_le_of_nonpos hA 0 1 2 (x := a0) (y := a1) (by linarith) (by linarith) c2
    rw [← e01] at this
    linarith
  by_cases c0 : a0 ≤ 0
  · have := weighted_le_of_nonpos hA 1 2 0 (x := a1) (y := a2) (by linarith) (by linarith) c0
    rw [← e12] at this
    linarith
  by_cases c1 : a1 ≤ 0
  · have := weighted_le_of_nonpos hA 2 0 1 (x := a2) (y := a0) (by linarith) (by linarith) c1
    rw [← e20] at this
    linarith
  push Not at c0 c1 c2
  have f1 : sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1 = 2 * a2 := by
    rw [w2]; ring
  have f2 : sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2 = 2 * a0 := by
    rw [w0]; ring
  have f3 : sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0 = 2 * a1 := by
    rw [w1]; ring
  have hfail : ¬ 1 / (2 * a2) ≤ 1 / (2 * a0) + 1 / (2 * a1) ∨
      ¬ 1 / (2 * a0) ≤ 1 / (2 * a1) + 1 / (2 * a2) ∨
      ¬ 1 / (2 * a1) ≤ 1 / (2 * a2) + 1 / (2 * a0) := by
    by_contra hc
    push Not at hc
    apply h
    unfold Chamber
    rw [f1, f2, f3]
    exact ⟨by positivity, by positivity, by positivity, hc.1, hc.2.1, hc.2.2⟩
  rcases hfail with t | t | t
  · have := weighted_le_of_fail hn hA (i := 0) (j := 1) (l := 2) (by decide) (by decide)
      (by decide) c0 c1 (weight_le_of_not_le c0 c1 c2 t)
    rw [← e01] at this
    linarith
  · have := weighted_le_of_fail hn hA (i := 1) (j := 2) (l := 0) (by decide) (by decide)
      (by decide) c1 c2 (weight_le_of_not_le c1 c2 c0 t)
    rw [← e12] at this
    linarith
  · have := weighted_le_of_fail hn hA (i := 2) (j := 0) (l := 1) (by decide) (by decide)
      (by decide) c2 c0 (weight_le_of_not_le c2 c0 c1 t)
    rw [← e20] at this
    linarith

theorem cor_value (n : ℕ) (hn : 2 ≤ n) (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosSemidef) :
    (∀ A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
      kernelValue B A = labelWeight B 0 * ‖moment (A 0)‖ ^ 2 +
        labelWeight B 1 * ‖moment (A 1)‖ ^ 2 + labelWeight B 2 * ‖moment (A 2)‖ ^ 2) ∧
    (Chamber B →
      (∀ A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A → kernelValue B A ≤
        (labelWeight B 0 * labelWeight B 1 + labelWeight B 1 * labelWeight B 2 +
          labelWeight B 2 * labelWeight B 0) ^ 2 /
            (8 * π * (labelWeight B 0 * labelWeight B 1 * labelWeight B 2))) ∧
      ∃ A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧ kernelValue B A =
        (labelWeight B 0 * labelWeight B 1 + labelWeight B 1 * labelWeight B 2 +
          labelWeight B 2 * labelWeight B 0) ^ 2 /
            (8 * π * (labelWeight B 0 * labelWeight B 1 * labelWeight B 2))) ∧
    (¬ Chamber B →
      (∀ A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A → kernelValue B A ≤
        max (max (sqDist B 0 1) (sqDist B 1 2)) (sqDist B 2 0) / (2 * π)) ∧
      ∃ (e : EuclideanSpace ℝ (Fin n)) (i j : Fin 3), ‖e‖ = 1 ∧ i ≠ j ∧
        IsPartition (halfSpaces e i j) ∧ kernelValue B (halfSpaces e i j) =
          max (max (sqDist B 0 1) (sqDist B 1 2)) (sqDist B 2 0) / (2 * π)) := by
  refine ⟨fun A hA ↦ kernelValue_eq_weights hB hA, value_of_chamber hn hB,
    fun h ↦ ⟨fun A hA ↦ value_of_not_chamber_le hn hB h hA, ?_⟩⟩
  obtain ⟨e, -, he, -, -⟩ := exists_orthonormal_pair hn
  have w0 : labelWeight B 0 = (sqDist B 0 1 + sqDist B 2 0 - sqDist B 1 2) / 2 := rfl
  have w1 : labelWeight B 1 = (sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0) / 2 := rfl
  have w2 : labelWeight B 2 = (sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1) / 2 := rfl
  have key : ∀ i j : Fin 3, i ≠ j → ∀ s : ℝ,
      kernelValue B (halfSpaces e i j) = s / (2 * π) →
      s = max (max (sqDist B 0 1) (sqDist B 1 2)) (sqDist B 2 0) →
      ∃ (e : EuclideanSpace ℝ (Fin n)) (i j : Fin 3), ‖e‖ = 1 ∧ i ≠ j ∧
        IsPartition (halfSpaces e i j) ∧ kernelValue B (halfSpaces e i j) =
          max (max (sqDist B 0 1) (sqDist B 1 2)) (sqDist B 2 0) / (2 * π) :=
    fun i j hij s hs hm ↦ ⟨e, i, j, he, hij, isPartition_halfSpaces e hij, by rw [← hm]; exact hs⟩
  rcases max_choice (max (sqDist B 0 1) (sqDist B 1 2)) (sqDist B 2 0) with hM | hM
  · rcases max_choice (sqDist B 0 1) (sqDist B 1 2) with hM' | hM'
    · refine key 0 1 (by decide) (sqDist B 0 1) ?_ (by rw [hM, hM'])
      rw [kernelValue_halfSpaces hB he (by decide), Fin.sum_univ_three,
        ite_eq_left (show ((0 : Fin 3) = 0 ∨ (0 : Fin 3) = 1) by decide),
        ite_eq_left (show ((1 : Fin 3) = 0 ∨ (1 : Fin 3) = 1) by decide),
        ite_eq_right (show ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1) by decide), w0, w1]
      ring
    · refine key 1 2 (by decide) (sqDist B 1 2) ?_ (by rw [hM, hM'])
      rw [kernelValue_halfSpaces hB he (by decide), Fin.sum_univ_three,
        ite_eq_right (show ¬ ((0 : Fin 3) = 1 ∨ (0 : Fin 3) = 2) by decide),
        ite_eq_left (show ((1 : Fin 3) = 1 ∨ (1 : Fin 3) = 2) by decide),
        ite_eq_left (show ((2 : Fin 3) = 1 ∨ (2 : Fin 3) = 2) by decide), w1, w2]
      ring
  · refine key 2 0 (by decide) (sqDist B 2 0) ?_ (by rw [hM])
    rw [kernelValue_halfSpaces hB he (by decide), Fin.sum_univ_three,
      ite_eq_left (show ((0 : Fin 3) = 2 ∨ (0 : Fin 3) = 0) by decide),
      ite_eq_right (show ¬ ((1 : Fin 3) = 2 ∨ (1 : Fin 3) = 0) by decide),
      ite_eq_left (show ((2 : Fin 3) = 2 ∨ (2 : Fin 3) = 0) by decide), w2, w0]
    ring

end P0059
