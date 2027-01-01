module

public import P0059.Value
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex

@[expose] public section

namespace P0059

open MeasureTheory ProbabilityTheory B0172 B0172.Statements Real
open scoped RealInnerProductSpace

variable {n : ℕ}

noncomputable def chamberValue (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  sixteenAreaSq B / (16 * π) *
    (1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1) +
      1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2) +
      1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0))

noncomputable def scoreVector (B : Matrix (Fin 3) (Fin 3) ℝ)
    (A : Fin 3 → Set (EuclideanSpace ℝ (Fin n))) (i : Fin 3) : EuclideanSpace ℝ (Fin n) :=
  ∑ l, B i l • moment (A l)

theorem edgeWeight_of_chamber {B : Matrix (Fin 3) (Fin 3) ℝ} (h : Chamber B) :
    0 < sixteenAreaSq B ∧ 0 < edgeWeight B 0 1 2 ∧ 0 < edgeWeight B 1 2 0 ∧
      0 < edgeWeight B 2 0 1 ∧ chamberValue B = (phi 0 / 2) ^ 2 *
        (1 / edgeWeight B 0 1 2 + 1 / edgeWeight B 1 2 0 + 1 / edgeWeight B 2 0 1) := by
  obtain ⟨h₁, h₂, h₃, -, -, -⟩ := h
  have hc₁ : 0 < sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1 := by linarith
  have hc₂ : 0 < sqDist B 2 0 + sqDist B 0 1 - sqDist B 1 2 := by linarith
  have hc₃ : 0 < sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0 := by linarith
  have hs₁ : 0 < sqDist B 0 1 := by linarith
  have hs₂ : 0 < sqDist B 1 2 := by linarith
  have hs₃ : 0 < sqDist B 2 0 := by linarith
  have hDpos : 0 < sixteenAreaSq B := by
    have e : sixteenAreaSq B = sqDist B 0 1 * (sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1) +
        sqDist B 1 2 * (sqDist B 2 0 + sqDist B 0 1 - sqDist B 1 2) +
        sqDist B 2 0 * (sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0) := by
      unfold sixteenAreaSq
      ring
    rw [e]
    have := mul_pos hs₁ hc₁
    have := mul_pos hs₂ hc₂
    have := mul_pos hs₃ hc₃
    linarith
  refine ⟨hDpos, div_pos (by linarith) hDpos, div_pos (by linarith) hDpos,
    div_pos (by linarith) hDpos, ?_⟩
  rw [chamberValue,
    show sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1 =
      sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1 by ring,
    show sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2 =
      sqDist B 2 0 + sqDist B 0 1 - sqDist B 1 2 by ring,
    show sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0 =
      sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0 by ring]
  have e : ∀ x : ℝ, 1 / (2 * x / sixteenAreaSq B) = sixteenAreaSq B / 2 * x⁻¹ :=
    fun x ↦ by rw [one_div_div]; ring
  simp only [edgeWeight, e]
  rw [div_pow, phi_zero_sq_eq]
  ring

theorem injective_three {α : Type*} {y : Fin 3 → α} (h01 : y 0 ≠ y 1) (h12 : y 1 ≠ y 2)
    (h20 : y 2 ≠ y 0) : Function.Injective y := by
  intro p q hpq
  fin_cases p <;> fin_cases q <;> simp_all

theorem injective_of_dist {y : Fin 3 → EuclideanSpace ℝ (Fin n)} {a b c : ℝ}
    (h1 : ‖y 0 - y 1‖ = a) (h2 : ‖y 1 - y 2‖ = b) (h3 : ‖y 2 - y 0‖ = c) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) : Function.Injective y := by
  refine injective_three (fun e ↦ ?_) (fun e ↦ ?_) (fun e ↦ ?_)
  · rw [e, sub_self, norm_zero] at h1
    linarith
  · rw [e, sub_self, norm_zero] at h2
    linarith
  · rw [e, sub_self, norm_zero] at h3
    linarith

theorem cor_gap {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.PosSemidef) (h : Chamber B)
    {A : Fin 3 → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) :
    chamberValue B - kernelValue B A =
      edgeWeight B 0 1 2 * (‖scoreVector B A 0 - scoreVector B A 1‖ -
          phi 0 / 2 / edgeWeight B 0 1 2) ^ 2 +
        edgeWeight B 1 2 0 * (‖scoreVector B A 1 - scoreVector B A 2‖ -
          phi 0 / 2 / edgeWeight B 1 2 0) ^ 2 +
        edgeWeight B 2 0 1 * (‖scoreVector B A 2 - scoreVector B A 0‖ -
          phi 0 / 2 / edgeWeight B 2 0 1) ^ 2 +
        2 * (∫ x, maxInner (scoreVector B A) x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) -
          kernelValue B A) ∧
    (chamberValue B = kernelValue B A ↔
      (‖scoreVector B A 0 - scoreVector B A 1‖ = phi 0 / 2 / edgeWeight B 0 1 2 ∧
        ‖scoreVector B A 1 - scoreVector B A 2‖ = phi 0 / 2 / edgeWeight B 1 2 0 ∧
        ‖scoreVector B A 2 - scoreVector B A 0‖ = phi 0 / 2 / edgeWeight B 2 0 1) ∧
      ∀ i, A i =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))]
        scoreCell (scoreVector B A) Finset.univ i) := by
  obtain ⟨hD, hl₁, hl₂, hl₃, hC⟩ := edgeWeight_of_chamber h
  have h10 := symm_of_posSemidef hB 1 0
  have h21 := symm_of_posSemidef hB 2 1
  have h02 := symm_of_posSemidef hB 0 2
  set z : Fin 3 → EuclideanSpace ℝ (Fin n) := fun i ↦ moment (A i) with hz_def
  set y := scoreVector B A with hy_def
  have hz : z 0 + z 1 + z 2 = 0 := by simpa [Fin.sum_univ_three] using sum_moment hA
  have hy : ∀ i, y i = B i 0 • z 0 + B i 1 • z 1 + B i 2 • z 2 := fun i ↦ by
    simp [hy_def, scoreVector, Fin.sum_univ_three, hz_def]
  have hF : kernelValue B A = weightedInner B z z := rfl
  have hE := edge_sum_eq_weightedInner B h10 h21 h02 hD.ne' z hz y hy
  have hI := sum_inner_eq_weightedInner B h10 h21 h02 z y hy
  have hW := integral_maxInner_three (n := n) y
  have hle := sum_inner_moment_le hA y
  rw [Fin.sum_univ_three] at hle
  set a := phi 0 / 2 with ha_def
  set l₁ := edgeWeight B 0 1 2
  set l₂ := edgeWeight B 1 2 0
  set l₃ := edgeWeight B 2 0 1
  set d₁ := ‖y 0 - y 1‖
  set d₂ := ‖y 1 - y 2‖
  set d₃ := ‖y 2 - y 0‖
  have hsq : ∀ l d : ℝ, 0 < l → l * (d - a / l) ^ 2 = l * d ^ 2 - 2 * a * d + a ^ 2 * (1 / l) :=
    fun l d hl ↦ by
      have := hl.ne'
      field_simp
      ring
  have hid : chamberValue B - kernelValue B A =
      l₁ * (d₁ - a / l₁) ^ 2 + l₂ * (d₂ - a / l₂) ^ 2 + l₃ * (d₃ - a / l₃) ^ 2 +
        2 * (∫ x, maxInner y x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) - kernelValue B A) := by
    rw [hsq l₁ d₁ hl₁, hsq l₂ d₂ hl₂, hsq l₃ d₃ hl₃, hW, hC, hF]
    linear_combination (-1 : ℝ) * hE
  refine ⟨hid, ?_⟩
  have t₁ : 0 ≤ l₁ * (d₁ - a / l₁) ^ 2 := mul_nonneg hl₁.le (sq_nonneg _)
  have t₂ : 0 ≤ l₂ * (d₂ - a / l₂) ^ 2 := mul_nonneg hl₂.le (sq_nonneg _)
  have t₃ : 0 ≤ l₃ * (d₃ - a / l₃) ^ 2 := mul_nonneg hl₃.le (sq_nonneg _)
  have t₄ : kernelValue B A ≤ ∫ x, maxInner y x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rw [hF, ← hI]
    exact hle
  have hpos : ∀ l d : ℝ, 0 < l → (l * (d - a / l) ^ 2 = 0 ↔ d = a / l) := fun l d hl ↦ by
    rw [mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hl.ne', Or.inr⟩
  have ha : 0 < a := by rw [ha_def]; exact half_pos (phi_pos 0)
  constructor
  · intro heq
    have h0 : l₁ * (d₁ - a / l₁) ^ 2 = 0 ∧ l₂ * (d₂ - a / l₂) ^ 2 = 0 ∧
        l₃ * (d₃ - a / l₃) ^ 2 = 0 ∧
        kernelValue B A = ∫ x, maxInner y x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    obtain ⟨e₁, e₂, e₃, e₄⟩ := h0
    have hd₁ := (hpos l₁ d₁ hl₁).1 e₁
    have hd₂ := (hpos l₂ d₂ hl₂).1 e₂
    have hd₃ := (hpos l₃ d₃ hl₃).1 e₃
    refine ⟨⟨hd₁, hd₂, hd₃⟩, ?_⟩
    have hinj : Function.Injective y := injective_of_dist hd₁ hd₂ hd₃ (div_pos ha hl₁)
      (div_pos ha hl₂) (div_pos ha hl₃)
    have hsum : ∑ i, ⟪y i, z i⟫ =
        ∫ x, maxInner y x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
      rw [Fin.sum_univ_three, ← e₄, hF, ← hI]
    exact ae_eq_of_ae_subset hA (isPartition_scoreCell hinj)
      (ae_mem_scoreCell_of_sum_inner_eq hA y hsum)
  · rintro ⟨⟨hd₁, hd₂, hd₃⟩, hae⟩
    have hinj : Function.Injective y := injective_of_dist hd₁ hd₂ hd₃ (div_pos ha hl₁)
      (div_pos ha hl₂) (div_pos ha hl₃)
    have hm : ∀ i, moment (A i) = moment (scoreCell y Finset.univ i) := fun i ↦
      setIntegral_congr_set (hae i)
    have hsum := sum_inner_moment_scoreCell hinj
    simp only [← hm, Fin.sum_univ_three] at hsum
    have e₄ : kernelValue B A = ∫ x, maxInner y x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
      rw [hF, ← hI]
      exact hsum
    rw [(hpos l₁ d₁ hl₁).2 hd₁, (hpos l₂ d₂ hl₂).2 hd₂, (hpos l₃ d₃ hl₃).2 hd₃, e₄] at hid
    linarith

theorem collinear_of_chamberFamily_tenth (hn : 2 ≤ n) :
    (chamberFamily (1 / 10)).PosSemidef ∧
    (∀ i j, |chamberFamily (1 / 10) i j - if i = j then 1 else 0| = 1 / 10) ∧
    Chamber (chamberFamily (1 / 10)) ∧
    1 / (sqDist (chamberFamily (1 / 10)) 0 1 + sqDist (chamberFamily (1 / 10)) 1 2 +
        sqDist (chamberFamily (1 / 10)) 2 0 - 2 * sqDist (chamberFamily (1 / 10)) 0 1) =
      1 / (sqDist (chamberFamily (1 / 10)) 0 1 + sqDist (chamberFamily (1 / 10)) 1 2 +
        sqDist (chamberFamily (1 / 10)) 2 0 - 2 * sqDist (chamberFamily (1 / 10)) 1 2) +
      1 / (sqDist (chamberFamily (1 / 10)) 0 1 + sqDist (chamberFamily (1 / 10)) 1 2 +
        sqDist (chamberFamily (1 / 10)) 2 0 - 2 * sqDist (chamberFamily (1 / 10)) 2 0) ∧
    ∀ A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
      (∀ A' : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
        kernelValue (chamberFamily (1 / 10)) A' ≤ kernelValue (chamberFamily (1 / 10)) A) →
      Collinear ℝ ({scoreVector (chamberFamily (1 / 10)) A 0,
        scoreVector (chamberFamily (1 / 10)) A 1, scoreVector (chamberFamily (1 / 10)) A 2} :
          Set (EuclideanSpace ℝ (Fin n))) ∧
      ¬ AffineIndependent ℝ (scoreVector (chamberFamily (1 / 10)) A) := by
  set B := chamberFamily (1 / 10) with hBdef
  have hB : B.PosSemidef := chamberFamily_posSemidef (by norm_num) (by norm_num)
  have s01 : sqDist B 0 1 = 12 / 5 := by
    rw [hBdef]
    norm_num [sqDist, chamberFamily]
  have s12 : sqDist B 1 2 = 9 / 5 := by
    rw [hBdef]
    norm_num [sqDist, chamberFamily]
  have s20 : sqDist B 2 0 = 9 / 5 := by
    rw [hBdef]
    norm_num [sqDist, chamberFamily]
  have hsix : sixteenAreaSq B = 288 / 25 := by
    rw [sixteenAreaSq, s01, s12, s20]
    norm_num
  have hCh : Chamber B := by
    unfold Chamber
    rw [s01, s12, s20]
    norm_num
  refine ⟨hB, chamberFamily_entry (by norm_num), hCh, by rw [s01, s12, s20]; norm_num,
    fun A hA hmax ↦ ?_⟩
  obtain ⟨hup, A0, hA0, hv0⟩ := formula_of_chamber hn hB hCh
  have hcv : chamberValue B = kernelValue B A :=
    le_antisymm (by rw [chamberValue, ← hv0]; exact hmax A0 hA0)
      (by rw [chamberValue]; exact hup A hA)
  obtain ⟨⟨hd1, hd2, hd3⟩, -⟩ := (cor_gap hB hCh hA).2.1 hcv
  have hl1 : edgeWeight B 0 1 2 = 5 / 24 := by
    rw [edgeWeight, hsix, s12, s20, s01]
    norm_num
  have hl2 : edgeWeight B 1 2 0 = 5 / 12 := by
    rw [edgeWeight, hsix, s12, s20, s01]
    norm_num
  have hl3 : edgeWeight B 2 0 1 = 5 / 12 := by
    rw [edgeWeight, hsix, s12, s20, s01]
    norm_num
  rw [hl1] at hd1
  rw [hl2] at hd2
  rw [hl3] at hd3
  set y := scoreVector B A with hy
  have hdist : dist (y 0) (y 2) + dist (y 2) (y 1) = dist (y 0) (y 1) := by
    simp only [dist_eq_norm]
    rw [norm_sub_rev (y 0) (y 2), norm_sub_rev (y 2) (y 1), hd1, hd2, hd3]
    ring
  have hcol : Collinear ℝ ({y 0, y 2, y 1} : Set (EuclideanSpace ℝ (Fin n))) :=
    (dist_add_dist_eq_iff.1 hdist).collinear
  rw [Set.pair_comm] at hcol
  refine ⟨hcol, fun h ↦ ?_⟩
  have e : y = ![y 0, y 1, y 2] := by
    funext i
    fin_cases i <;> rfl
  rw [e, affineIndependent_iff_not_collinear_set] at h
  exact h hcol

end P0059
