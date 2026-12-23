module

public import B0049

public section

namespace P0015

open B0049 Real

theorem thm_cone : Statements.ConeFirstMoment := B0049.R0107

theorem thm_cone_bound : ∀ d : ℕ, 1 ≤ d → ∀ K : Set (EuclideanSpace ℝ (Fin d)),
    IsClosedConvexCone K → sin (π * gaussianMass K) / √(2 * π) ≤ ‖gaussianFirstMoment K‖ :=
  thm_cone.1

theorem thm_cone_sector : ∀ (d : ℕ) (hd : 2 ≤ d) (p : ℝ), 0 < p → p ≤ 1 / 2 →
    gaussianMass (planarSector d hd (π * p)) = p ∧
      ‖gaussianFirstMoment (planarSector d hd (π * p))‖ = sin (π * p) / √(2 * π) :=
  thm_cone.2

theorem thm_median : Statements.MedianFirstIntrinsicVolume := B0049.R0108

theorem thm_median_upper : ∀ d k : ℕ, 1 ≤ d → 1 ≤ k →
    ∀ (w : Fin k → ℝ) (x : Fin k → EuclideanSpace ℝ (Fin d)),
      (∀ i, 0 ≤ w i) → medianValue w x ≤ bestBlockValue w * firstIntrinsicVolume x :=
  thm_median.1

theorem thm_median_attained : ∀ k : ℕ, 2 ≤ k → ∀ w : Fin k → ℝ, (∀ i, 0 ≤ w i) →
    ∃ β : Fin k → Fin 3, blockValue w β = bestBlockValue w ∧
      ∃ y : Fin 3 → EuclideanSpace ℝ (Fin 2), 0 < firstIntrinsicVolume (fun i ↦ y (β i)) ∧
        medianValue w (fun i ↦ y (β i)) =
          bestBlockValue w * firstIntrinsicVolume (fun i ↦ y (β i)) :=
  thm_median.2.1

theorem thm_median_odd : ∀ m : ℕ, 1 ≤ m →
    (∀ d : ℕ, 1 ≤ d → ∀ x : Fin (2 * m + 1) → EuclideanSpace ℝ (Fin d),
      medianValue (fun _ ↦ 1) x ≤ (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) * firstIntrinsicVolume x) ∧
    ∃ y : Fin 3 → EuclideanSpace ℝ (Fin 2), 0 < firstIntrinsicVolume (fun i ↦ y (oddSplit m i)) ∧
      medianValue (fun _ ↦ 1) (fun i ↦ y (oddSplit m i)) =
        (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) * firstIntrinsicVolume (fun i ↦ y (oddSplit m i)) :=
  thm_median.2.2

theorem cor_cone_arcsin (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsClosedConvexCone K)
    (hKu : K ≠ Set.univ) :
    gaussianMass K ≤ 1 / 2 ∧ √(2 * π) * ‖gaussianFirstMoment K‖ ≤ 1 ∧
      π * gaussianMass K ≤ arcsin (√(2 * π) * ‖gaussianFirstMoment K‖) := by
  have hnorm : ‖scaledFirstMoment K‖ = √(2 * π) * ‖gaussianFirstMoment K‖ := by
    rw [scaledFirstMoment, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hhalf : gaussianMass K ≤ 1 / 2 := by
    rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
    · norm_num [gaussianMass]
    have hK0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ K := by simpa using hK.2.2 k₀ hk₀ 0 le_rfl
    obtain ⟨x₀, hx₀⟩ : ∃ x, x ∉ K := by
      by_contra h
      push Not at h
      exact hKu (Set.eq_univ_of_forall h)
    obtain ⟨y, hy1, -, hyK⟩ := exists_separating hK.1 hK.2.1 hK0 hK.2.2 hx₀
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy1
    exact gaussianMass_le_half hy0 fun k hk ↦ hyK k hk
  have hm1 : √(2 * π) * ‖gaussianFirstMoment K‖ ≤ 1 := by
    rw [← hnorm]
    exact norm_scaledFirstMoment_le_one hK.1.measurableSet
  have hsin := scaledFirstMoment_bound_of_poly polyhedralBound hK.1 hK.2.1 hK.2.2
  rw [hnorm] at hsin
  have hp0 : 0 ≤ gaussianMass K := ENNReal.toReal_nonneg
  exact ⟨hhalf, hm1, (sin_le_iff_arcsin hp0 hhalf (by positivity) hm1).1 hsin⟩

theorem arcsin_le_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : arcsin t ≤ π / 2 * t := by
  have h := convexOn_arcsin.2 (Set.right_mem_Icc.2 zero_le_one) (Set.left_mem_Icc.2 zero_le_one)
    ht0 (sub_nonneg.2 ht1) (by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, arcsin_one, arcsin_zero] at h
  linarith

theorem orderedBlockValue_le_half {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    orderedBlockValue a b c ≤ (a + b + c) / 2 := by
  unfold orderedBlockValue
  split_ifs with h
  · have h1 := min_le_left a (b + c)
    have h2 := min_le_right a (b + c)
    linarith
  rw [not_le] at h
  have hbb : b * b ≤ a * a := mul_le_mul hba hba (hc.trans hcb) ((hc.trans hcb).trans hba)
  have hcc : c * c ≤ b * b := mul_le_mul hcb hcb hc (hc.trans hcb)
  have hc0 : 0 < c := by
    rcases hc.eq_or_lt with h0 | h0
    · subst h0
      nlinarith
    · exact h0
  have hb0 : 0 < b := hc0.trans_le hcb
  have ha0 : 0 < a := hb0.trans_le hba
  have h2 : b ^ 2 < a ^ 2 + c ^ 2 := by nlinarith
  have h3 : c ^ 2 < a ^ 2 + b ^ 2 := by nlinarith
  obtain ⟨hla, hlb, hlc, hsum⟩ := acute_arcsin ha0 hb0 hc0 h h2 h3
  set D := 2 * a * b * c / √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c))
  have hD0 : 0 < D := ha0.trans hla
  have hx : ∀ x : ℝ, 0 < x → x < D → arcsin (x / D) ≤ π / 2 * (x / D) := fun x hx0 hxD ↦
    arcsin_le_mul (div_nonneg hx0.le hD0.le) ((div_le_one hD0).2 hxD.le)
  have h4 : π * D ≤ π / 2 * (a + b + c) := by
    calc π * D = (arcsin (a / D) + arcsin (b / D) + arcsin (c / D)) * D := by rw [hsum]
      _ ≤ (π / 2 * (a / D) + π / 2 * (b / D) + π / 2 * (c / D)) * D :=
          mul_le_mul_of_nonneg_right
            (by linarith [hx a ha0 hla, hx b hb0 hlb, hx c hc0 hlc]) hD0.le
      _ = π / 2 * (a + b + c) * (D⁻¹ * D) := by ring
      _ = π / 2 * (a + b + c) := by rw [inv_mul_cancel₀ hD0.ne', mul_one]
  nlinarith [pi_pos]

theorem sum_blockSum {k : ℕ} (w : Fin k → ℝ) (β : Fin k → Fin 3) :
    blockSum w β 0 + blockSum w β 1 + blockSum w β 2 = ∑ i, w i := by
  unfold blockSum
  rw [← Finset.sum_fiberwise Finset.univ β w, Fin.sum_univ_three]

theorem blockValue_le_half {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (β : Fin k → Fin 3) :
    blockValue w β ≤ (∑ i, w i) / 2 := by
  obtain ⟨σ, hv, h01, h12⟩ := blockValue_eq w β
  have hs0 : 0 ≤ blockSum w β (σ 0) := Finset.sum_nonneg fun i _ ↦ hw i
  rw [hv]
  have h := orderedBlockValue_le_half hs0 h01 h12
  have e1 := sum_blockSum w β
  have e2 := sum_perm_three σ (blockSum w β)
  linarith

theorem bestBlockValue_le_half {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    bestBlockValue w ≤ (∑ i, w i) / 2 :=
  Finset.sup'_le _ _ fun β _ ↦ blockValue_le_half w hw β

theorem cor_half_weight : ∀ d k : ℕ, 1 ≤ k →
    ∀ (w : Fin k → ℝ) (x : Fin k → EuclideanSpace ℝ (Fin d)),
      (∀ i, 0 ≤ w i) → medianValue w x ≤ (∑ i, w i) / 2 * firstIntrinsicVolume x := by
  intro d k hk w x hw
  have : NeZero k := ⟨by omega⟩
  exact (medianValue_le d k hk w x hw).trans
    (mul_le_mul_of_nonneg_right (bestBlockValue_le_half w hw) (firstIntrinsicVolume_nonneg x))

theorem cor_even_unit : ∀ m : ℕ, 1 ≤ m → ∀ d : ℕ,
    ∀ x : Fin (2 * m) → EuclideanSpace ℝ (Fin d),
    medianValue (fun _ ↦ 1) x ≤ (m : ℝ) * firstIntrinsicVolume x := by
  intro m hm d x
  have h := cor_half_weight d (2 * m) (by omega) (fun _ ↦ 1) x fun _ ↦ zero_le_one
  have e : (∑ _i : Fin (2 * m), (1 : ℝ)) / 2 = m := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring
  rwa [e] at h

end P0015
