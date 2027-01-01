module

public import P0059.Theorems

@[expose] public section

namespace P0059

open MeasureTheory ProbabilityTheory B0172 B0172.Statements Filter Topology
open scoped RealInnerProductSpace

variable {n k : ℕ}

noncomputable def stabilitySum (ρ : ℝ) (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∑ i, ∫ x, (A i).indicator 1 x * ornsteinUhlenbeck ρ ((A i).indicator 1) x
    ∂stdGaussian (EuclideanSpace ℝ (Fin n))

theorem sum_real_eq_one {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) :
    ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) = 1 := by
  have h := sum_setIntegral hA (integrable_const (1 : ℝ))
  simpa using h

theorem noiseStabilitySlope_eq {ρ : ℝ} (hρ : ρ ≠ 0) (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) :
    noiseStabilitySlope ρ A = ρ⁻¹ * (stabilitySum ρ A -
      ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2) := by
  rw [noiseStabilitySlope, ite_eq_right hρ, stabilitySum, Finset.sum_sub_distrib]

theorem sum_real_propeller_sq {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (σ : Fin 3 ↪ Fin k) :
    ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (propeller u v σ i) ^ 2 = 1 / 3 := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.map σ), Finset.sum_map]
  have h1 : ∀ j : Fin 3,
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real (propeller u v σ (σ j)) ^ 2 = 1 / 9 := by
    intro j
    rw [propeller_apply_self]
    have h := measureReal_propellerCell hu hv huv j
    rw [propellerCell] at h
    rw [h]
    norm_num
  have h2 : ∑ i ∈ (Finset.univ.map σ)ᶜ,
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real (propeller u v σ i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : ∀ j, σ j ≠ i := fun j hj ↦ by
      rw [Finset.mem_compl, Finset.mem_map] at hi
      exact hi ⟨j, Finset.mem_univ j, hj⟩
    rw [propeller_apply_of_notMem u v σ hi']
    simp
  simp only [h1, h2, Fin.sum_univ_three]
  norm_num

theorem abs_stabilitySum_sub_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    |stabilitySum ρ A - ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
      ρ * ∑ i, ‖moment (A i)‖ ^ 2| ≤ ρ ^ 2 := by
  have e : stabilitySum ρ A - ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
      ρ * ∑ i, ‖moment (A i)‖ ^ 2 = ∑ i, (∫ x, (A i).indicator 1 x *
        ornsteinUhlenbeck ρ ((A i).indicator 1) x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) -
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 - ρ * ‖moment (A i)‖ ^ 2) := by
    rw [stabilitySum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  rw [e]
  calc _ ≤ ∑ i, |∫ x, (A i).indicator 1 x *
        ornsteinUhlenbeck ρ ((A i).indicator 1) x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) -
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 - ρ * ‖moment (A i)‖ ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ρ ^ 2 * (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) :=
        Finset.sum_le_sum fun i _ ↦ abs_cell_term_le (A i) (hA.1 i) hρ
    _ = ρ ^ 2 := by rw [← Finset.mul_sum, sum_real_eq_one hA, mul_one]

theorem hasDerivAt_stabilitySum {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) :
    HasDerivAt (fun ρ ↦ stabilitySum ρ A) (∑ i, ‖moment (A i)‖ ^ 2) 0 := by
  have h0 : stabilitySum 0 A = ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 := by
    have h := abs_stabilitySum_sub_le hA (ρ := 0) (by simp)
    rw [zero_mul, sub_zero, zero_pow two_ne_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun ρ : ℝ ↦ (ρ - 0) ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with ρ hρ
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hρ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sq_nonneg (ρ - 0)), h0,
      sub_zero, smul_eq_mul]
    exact abs_stabilitySum_sub_le hA hρ
  · simp only [sub_zero]
    exact Asymptotics.isLittleO_pow_id (by norm_num)

theorem cor_raw : ∃ c ρ₀ : ℝ, 0 < c ∧ 0 < ρ₀ ∧ ∀ (d k : ℕ)
    (A : Fin k → Set (EuclideanSpace ℝ (Fin d))), 2 ≤ d → 3 ≤ k → IsPartition A →
    (∀ (r : ℝ) (u v : EuclideanSpace ℝ (Fin d)) (σ : Fin 3 ↪ Fin k), 0 < r → r ≤ min 1 ρ₀ →
      ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 →
      c * r * (propellerDistance A ^ 2 + massOutsideThreeLargest A ^ ((3 : ℝ) / 2)) + 1 / 3 -
          ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i) ^ 2 ≤
        stabilitySum r (propeller u v σ) - stabilitySum r A ∧
      c * r * (propellerDistance A ^ 2 + massOutsideThreeLargest A ^ ((3 : ℝ) / 2)) +
          ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i) ^ 2 - 1 / 3 ≤
        stabilitySum (-r) A - stabilitySum (-r) (propeller u v σ)) ∧
    (k = 3 → massOutsideThreeLargest A = 0 ∧
      ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i) ^ 2 - 1 / 3 =
        ∑ i, ((stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i) - 1 / 3) ^ 2) ∧
    (∀ ρ : ℝ, |ρ| ≤ 1 →
      |stabilitySum ρ A - ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i) ^ 2 -
        ρ * ∑ i, ‖moment (A i)‖ ^ 2| ≤ ρ ^ 2) ∧
    HasDerivAt (fun ρ ↦ stabilitySum ρ A) (∑ i, ‖moment (A i)‖ ^ 2) 0 := by
  obtain ⟨c, ρ₀, hc, hρ₀, hB⟩ := thm_stability
  refine ⟨c, ρ₀, hc, hρ₀, fun d k A hd hk hA ↦ ⟨fun r u v σ hr hr1 hu hv huv ↦ ?_, fun hk3 ↦ ?_,
    fun ρ hρ ↦ abs_stabilitySum_sub_le hA hρ, hasDerivAt_stabilitySum hA⟩⟩
  · obtain ⟨hB1, -, -⟩ := hB d k A hd hk hA
    set U := propellerDistance A ^ 2 + massOutsideThreeLargest A ^ ((3 : ℝ) / 2)
    set sA := ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i) ^ 2
    have hr0 : r ≠ 0 := hr.ne'
    have hrρ : r ≤ ρ₀ := hr1.trans (min_le_right _ _)
    have hp := hB1 r u v σ (by rw [abs_of_pos hr]; exact hrρ) hu hv huv
    have hm := hB1 (-r) u v σ (by rw [abs_neg, abs_of_pos hr]; exact hrρ) hu hv huv
    rw [noiseStabilitySlope_eq hr0, noiseStabilitySlope_eq hr0,
      sum_real_propeller_sq hu hv huv] at hp
    rw [noiseStabilitySlope_eq (neg_ne_zero.2 hr0), noiseStabilitySlope_eq (neg_ne_zero.2 hr0),
      sum_real_propeller_sq hu hv huv] at hm
    have hr1' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0
    have hr2' : r * (-r)⁻¹ = -1 := by rw [inv_neg, mul_neg, mul_inv_cancel₀ hr0]
    have ep : r * (r⁻¹ * (stabilitySum r (propeller u v σ) - 1 / 3) - r⁻¹ *
        (stabilitySum r A - sA)) = stabilitySum r (propeller u v σ) - 1 / 3 -
          (stabilitySum r A - sA) := by
      linear_combination (stabilitySum r (propeller u v σ) - 1 / 3 -
        (stabilitySum r A - sA)) * hr1'
    have em : r * ((-r)⁻¹ * (stabilitySum (-r) (propeller u v σ) - 1 / 3) - (-r)⁻¹ *
        (stabilitySum (-r) A - sA)) = stabilitySum (-r) A - sA -
          (stabilitySum (-r) (propeller u v σ) - 1 / 3) := by
      linear_combination (stabilitySum (-r) (propeller u v σ) - 1 / 3 -
        (stabilitySum (-r) A - sA)) * hr2'
    have hp' := mul_le_mul_of_nonneg_left hp hr.le
    have hm' := mul_le_mul_of_nonneg_left hm hr.le
    rw [ep] at hp'
    rw [em] at hm'
    constructor
    · linarith
    · linarith
  · subst hk3
    have hJ : ∀ J : {J : Finset (Fin 3) // J.card = 3},
        ∑ i ∈ J.1ᶜ, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i) = 0 := by
      intro J
      have : J.1 = Finset.univ := Finset.eq_univ_of_card _ (by simpa using J.2)
      rw [this, Finset.compl_univ, Finset.sum_empty]
    have : Nonempty {J : Finset (Fin 3) // J.card = 3} := ⟨⟨Finset.univ, by simp⟩⟩
    refine ⟨?_, ?_⟩
    · rw [massOutsideThreeLargest]
      simp only [hJ]
      exact ciInf_const
    · have h1 := sum_real_eq_one hA
      simp only [Fin.sum_univ_three] at h1 ⊢
      linear_combination (2 / 3 : ℝ) * h1

theorem abs_cell_term_le_sharp (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    |∫ x, A.indicator 1 x * ornsteinUhlenbeck ρ (A.indicator 1) x
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) -
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ^ 2 - ρ * ‖moment A‖ ^ 2| ≤
      ρ ^ 2 * ((stdGaussian (EuclideanSpace ℝ (Fin n))).real A -
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ^ 2 - ‖moment A‖ ^ 2) := by
  have hh := linearGrowth_indicator (n := n) hA
  have ha := integral_indicator_one_eq A hA
  have hw := integral_indicator_smul_id (n := n) hA
  have hsq := integral_indicator_one_sq A hA
  have hr : LinearGrowth (fun x ↦ A.indicator 1 x -
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real A - ⟪B0172.moment A, x⟫) :=
    (hh.sub (linearGrowth_const _)).sub (linearGrowth_inner _)
  have hρ' := abs_le.1 hρ
  have e1 := integral_mul_ornsteinUhlenbeck_eq_add hh ha hw (t := ρ) ⟨hρ'.1, hρ'.2⟩
  have e2 := integral_mul_ornsteinUhlenbeck_eq_add hh ha hw (t := 1) ⟨by norm_num, le_rfl⟩
  simp only [ornsteinUhlenbeck_one] at e2
  have hsq' : ∫ x, A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x * A.indicator 1 x
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
    rw [← hsq]
    simp_rw [sq]
  have hr2 : ∫ x, (A.indicator 1 x - (stdGaussian (EuclideanSpace ℝ (Fin n))).real A -
      ⟪B0172.moment A, x⟫) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, (A.indicator 1 x - (stdGaussian (EuclideanSpace ℝ (Fin n))).real A -
        ⟪B0172.moment A, x⟫) * (A.indicator 1 x - (stdGaussian (EuclideanSpace ℝ (Fin n))).real A -
          ⟪B0172.moment A, x⟫) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    simp_rw [sq]
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ x, (A.indicator 1 x - (stdGaussian (EuclideanSpace ℝ (Fin n))).real A -
        ⟪B0172.moment A, x⟫) *
        ornsteinUhlenbeck t (fun y ↦ A.indicator 1 y -
          (stdGaussian (EuclideanSpace ℝ (Fin n))).real A - ⟪B0172.moment A, y⟫) x
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
        t ^ 2 * ∫ x, (A.indicator 1 x - (stdGaussian (EuclideanSpace ℝ (Fin n))).real A -
          ⟪B0172.moment A, x⟫) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    fun t ht ↦ integral_mul_ornsteinUhlenbeck_le_of_orthogonal hr
      (integral_sub_sub_inner_eq_zero hh ha _) (integral_inner_mul_sub_sub_inner_eq_zero hh hw _) ht
  have hbound : |∫ x, (A.indicator 1 x - (stdGaussian (EuclideanSpace ℝ (Fin n))).real A -
      ⟪B0172.moment A, x⟫) * ornsteinUhlenbeck ρ (fun y ↦ A.indicator 1 y -
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real A - ⟪B0172.moment A, y⟫) x
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))| ≤
      ρ ^ 2 * ∫ x, (A.indicator 1 x - (stdGaussian (EuclideanSpace ℝ (Fin n))).real A -
        ⟪B0172.moment A, x⟫) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rcases le_total 0 ρ with h0 | h0
    · rw [abs_of_nonneg (integral_mul_ornsteinUhlenbeck_nonneg hr ⟨h0, hρ'.2⟩)]
      exact hle ρ ⟨h0, hρ'.2⟩
    · have hs : -ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have h3 := abs_integral_mul_ornsteinUhlenbeck_neg_le hr hs
      rw [neg_neg] at h3
      have h4 := hle (-ρ) hs
      rw [neg_sq] at h4
      exact h3.trans h4
  have hc : ∀ a b c : ℝ, a + b + c - a - b = c := fun _ _ _ ↦ by ring
  rw [e1, hc, show (stdGaussian (EuclideanSpace ℝ (Fin n))).real A -
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ^ 2 - ‖moment A‖ ^ 2 =
      ∫ x, (A.indicator 1 x - (stdGaussian (EuclideanSpace ℝ (Fin n))).real A -
        ⟪B0172.moment A, x⟫) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) by
    rw [hr2]
    linarith]
  exact hbound

theorem abs_stabilitySum_sub_le_sharp {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    |stabilitySum ρ A - ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
      ρ * ∑ i, ‖moment (A i)‖ ^ 2| ≤
      ρ ^ 2 * (1 - ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
        ∑ i, ‖moment (A i)‖ ^ 2) ∧
    |noiseStabilitySlope ρ A - ∑ i, ‖moment (A i)‖ ^ 2| ≤
      |ρ| * (1 - ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
        ∑ i, ‖moment (A i)‖ ^ 2) := by
  have h1 : |stabilitySum ρ A - ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
      ρ * ∑ i, ‖moment (A i)‖ ^ 2| ≤
      ρ ^ 2 * (1 - ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
        ∑ i, ‖moment (A i)‖ ^ 2) := by
    have e1 : stabilitySum ρ A - ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
        ρ * ∑ i, ‖moment (A i)‖ ^ 2 = ∑ i, (∫ x, (A i).indicator 1 x *
          ornsteinUhlenbeck ρ ((A i).indicator 1) x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) -
          (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 - ρ * ‖moment (A i)‖ ^ 2) := by
      rw [stabilitySum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have e2 : ρ ^ 2 * (1 - ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
        ∑ i, ‖moment (A i)‖ ^ 2) = ∑ i, ρ ^ 2 * ((stdGaussian (EuclideanSpace ℝ (Fin n))).real
          (A i) - (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
            ‖moment (A i)‖ ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_real_eq_one hA]
    rw [e1, e2]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_cell_term_le_sharp (A i) (hA.1 i) hρ)
  refine ⟨h1, ?_⟩
  by_cases hρ0 : ρ = 0
  · subst hρ0
    simp [noiseStabilitySlope]
  have hpos : 0 < |ρ| := abs_pos.2 hρ0
  rw [noiseStabilitySlope_eq hρ0]
  have e3 : ρ⁻¹ * (stabilitySum ρ A -
      ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2) -
      ∑ i, ‖moment (A i)‖ ^ 2 = ρ⁻¹ * (stabilitySum ρ A -
        ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
        ρ * ∑ i, ‖moment (A i)‖ ^ 2) := by
    linear_combination (∑ i, ‖moment (A i)‖ ^ 2) * inv_mul_cancel₀ hρ0
  rw [e3, abs_mul, abs_inv]
  calc |ρ|⁻¹ * |stabilitySum ρ A -
        ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
        ρ * ∑ i, ‖moment (A i)‖ ^ 2| ≤ |ρ|⁻¹ * (|ρ| * |ρ| *
        (1 - ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
          ∑ i, ‖moment (A i)‖ ^ 2)) := by
        rw [← sq, sq_abs]
        exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (abs_nonneg _))
    _ = |ρ| * (1 - ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
          ∑ i, ‖moment (A i)‖ ^ 2) := by
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

theorem measureReal_normalCdf_lt {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (gaussianReal 0 1).real {t : ℝ | 2 * B0070.normalCdf |t| - 1 < c} = c := by
  have hhalf : ∀ t : ℝ, 1 / 2 ≤ B0070.normalCdf |t| := fun t ↦ by
    rw [← B0070.normalCdf_zero]
    exact B0070.strictMono_normalCdf.monotone (abs_nonneg t)
  rcases hc0.eq_or_lt with rfl | hc0'
  · have e : {t : ℝ | 2 * B0070.normalCdf |t| - 1 < 0} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      linarith [hhalf t]
    rw [e, measureReal_empty]
  rcases hc1.eq_or_lt with rfl | hc1'
  · have e : {t : ℝ | 2 * B0070.normalCdf |t| - 1 < 1} = Set.univ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      linarith [B0070.normalCdf_lt_one |t|]
    rw [e, probReal_univ]
  have hq : (1 + c) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨q, hq_def⟩ : ∃ q, q = B0070.normalQuantile ((1 + c) / 2) := ⟨_, rfl⟩
  have hΦq : B0070.normalCdf q = (1 + c) / 2 := by
    rw [hq_def]
    exact B0070.normalCdf_normalQuantile hq
  have hq0 : 0 < q := by
    rw [← B0070.strictMono_normalCdf.lt_iff_lt (a := 0) (b := q), B0070.normalCdf_zero, hΦq]
    linarith
  have e : {t : ℝ | 2 * B0070.normalCdf |t| - 1 < c} = Set.Ioo (-q) q := by
    ext t
    rw [Set.mem_ofPred_eq, Set.mem_Ioo, ← abs_lt,
      ← B0070.strictMono_normalCdf.lt_iff_lt (a := |t|) (b := q), hΦq]
    constructor <;> intro h <;> linarith
  rw [e, B0070.gaussianReal_real_eq_setIntegral measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_interval_sub_left (B0070.continuous_phi.intervalIntegrable 0 q)
      (B0070.continuous_phi.intervalIntegrable 0 (-q))]
  have h1 := B0070.normalCdf_eq q
  have h2 := B0070.normalCdf_eq (-q)
  have h3 := B0070.normalCdf_neg q
  linarith

theorem moment_eq_zero_of_symm {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (h : ∀ x, x ∈ S ↔ -x ∈ S) : moment S = 0 := by
  have e1 : moment S = ∫ x, S.indicator (fun y ↦ y) x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    (integral_indicator hS).symm
  have e2 : ∫ x, S.indicator (fun y ↦ y) x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, S.indicator (fun y ↦ y) (-x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    conv_lhs => rw [← stdGaussian_map_neg]
    rw [integral_map measurable_neg.aemeasurable
      (measurable_id'.indicator hS).aestronglyMeasurable]
  have e3 : (fun x ↦ S.indicator (fun y ↦ y) (-x)) = fun x ↦ -S.indicator (fun y ↦ y) x := by
    funext x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem ((h x).1 hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (fun h' ↦ hx ((h x).2 h')), Set.indicator_of_notMem hx, neg_zero]
  have e4 : ∫ x, S.indicator (fun y ↦ y) x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      -∫ x, S.indicator (fun y ↦ y) x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    calc _ = ∫ x, S.indicator (fun y ↦ y) (-x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := e2
      _ = ∫ x, -S.indicator (fun y ↦ y) x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by rw [e3]
      _ = _ := integral_neg _
  have h2 : (2 : ℝ) • ∫ x, S.indicator (fun y ↦ y) x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      0 := by
    rw [two_smul]
    nth_rewrite 2 [e4]
    exact add_neg_cancel _
  rw [e1]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem ornsteinUhlenbeck_neg_one (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ornsteinUhlenbeck (-1) f x = f (-x) := by
  simp [ornsteinUhlenbeck]

theorem shells_sharp (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧
      (∀ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) = 1 / k) ∧
      (∀ i x, x ∈ A i ↔ -x ∈ A i) ∧
      ∑ i, ‖moment (A i)‖ ^ 2 = 0 ∧
      noiseStabilitySlope (-1) A = -(1 - 1 / k) ∧
      |noiseStabilitySlope (-1) A - ∑ i, ‖moment (A i)‖ ^ 2| =
        |(-1 : ℝ)| * (1 - ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 -
          ∑ i, ‖moment (A i)‖ ^ 2) := by
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 :=
    ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  obtain ⟨V, hV⟩ : ∃ V : EuclideanSpace ℝ (Fin n) → ℝ,
      V = fun x ↦ 2 * B0070.normalCdf |⟪e, x⟫| - 1 := ⟨_, rfl⟩
  have hVc : Continuous V := by
    rw [hV]
    exact (continuous_const.mul (B0070.continuous_normalCdf.comp
      (continuous_abs.comp (continuous_const.inner continuous_id)))).sub continuous_const
  have hV0 : ∀ x, 0 ≤ V x := fun x ↦ by
    have h := B0070.strictMono_normalCdf.monotone (abs_nonneg ⟪e, x⟫)
    rw [B0070.normalCdf_zero] at h
    rw [hV]
    linarith
  have hV1 : ∀ x, V x < 1 := fun x ↦ by
    have h := B0070.normalCdf_lt_one |⟪e, x⟫|
    rw [hV]
    linarith
  have hVneg : ∀ x, V (-x) = V x := fun x ↦ by
    rw [hV]
    simp only [inner_neg_right, abs_neg]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  obtain ⟨A, hA⟩ : ∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)),
      A = fun i : Fin k ↦ {x | ((i : ℕ) : ℝ) / k ≤ V x ∧ V x < (((i : ℕ) : ℝ) + 1) / k} :=
        ⟨_, rfl⟩
  have hmem : ∀ i x, x ∈ A i ↔ ((i : ℕ) : ℝ) / k ≤ V x ∧ V x < (((i : ℕ) : ℝ) + 1) / k :=
    fun i x ↦ by rw [hA]; rfl
  have hmeas : ∀ i, MeasurableSet (A i) := fun i ↦ by
    rw [hA]
    exact (measurableSet_le measurable_const hVc.measurable).inter
      (measurableSet_lt hVc.measurable measurable_const)
  have hpart : IsPartition A := by
    refine ⟨hmeas, ae_of_all _ fun x ↦ ?_⟩
    have h0 : 0 ≤ (k : ℝ) * V x := mul_nonneg hkpos.le (hV0 x)
    have hm : ⌊(k : ℝ) * V x⌋₊ < k := by
      rw [Nat.floor_lt h0]
      have := hV1 x
      nlinarith
    refine ⟨⟨⌊(k : ℝ) * V x⌋₊, hm⟩, (hmem _ x).2 ⟨?_, ?_⟩, fun j hj ↦ ?_⟩
    · show ((⌊(k : ℝ) * V x⌋₊ : ℕ) : ℝ) / k ≤ V x
      rw [div_le_iff₀ hkpos]
      have := Nat.floor_le h0
      linarith
    · show V x < (((⌊(k : ℝ) * V x⌋₊ : ℕ) : ℝ) + 1) / k
      rw [lt_div_iff₀ hkpos]
      have := Nat.lt_floor_add_one ((k : ℝ) * V x)
      linarith
    · obtain ⟨h1, h2⟩ := (hmem j x).1 hj
      rw [div_le_iff₀ hkpos] at h1
      rw [lt_div_iff₀ hkpos] at h2
      refine Fin.ext ?_
      show (j : ℕ) = ⌊(k : ℝ) * V x⌋₊
      exact ((Nat.floor_eq_iff h0).2 ⟨by linarith, by linarith⟩).symm
  have hsym : ∀ i x, x ∈ A i ↔ -x ∈ A i := fun i x ↦ by rw [hmem, hmem, hVneg]
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x ↦ ⟪e, x⟫) = gaussianReal 0 1 := by
    rw [map_inner_stdGaussian, he]
    simp
  have hlt : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | V x < c} = c := fun c hc0 hc1 ↦ by
    have hS : MeasurableSet {t : ℝ | 2 * B0070.normalCdf |t| - 1 < c} :=
      measurableSet_lt ((continuous_const.mul (B0070.continuous_normalCdf.comp
        continuous_abs)).sub continuous_const).measurable measurable_const
    calc (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | V x < c} =
          (gaussianReal 0 1).real {t : ℝ | 2 * B0070.normalCdf |t| - 1 < c} := by
          rw [← hmap, map_measureReal_apply (by fun_prop) hS, hV]
          rfl
      _ = c := measureReal_normalCdf_lt hc0 hc1
  have hreal : ∀ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) = 1 / k := fun i ↦ by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have e : A i = {x | V x < (((i : ℕ) : ℝ) + 1) / k} \ {x | V x < ((i : ℕ) : ℝ) / k} := by
      ext x
      rw [hmem, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt]
      tauto
    have hsub : {x | V x < ((i : ℕ) : ℝ) / k} ⊆ {x | V x < (((i : ℕ) : ℝ) + 1) / k} :=
      fun x hx ↦ lt_of_lt_of_le hx ((div_le_div_iff_of_pos_right hkpos).2 (by linarith))
    rw [e, measureReal_sdiff hsub (measurableSet_lt hVc.measurable measurable_const),
      hlt _ (by positivity) ((div_le_one₀ hkpos).2 hi),
      hlt _ (by positivity) ((div_le_one₀ hkpos).2 (by linarith))]
    ring
  have hmom : ∀ i, moment (A i) = 0 := fun i ↦ moment_eq_zero_of_symm (hmeas i) (hsym i)
  have hF : ∑ i, ‖moment (A i)‖ ^ 2 = 0 := by simp [hmom]
  have hcell : ∀ i, ∫ x, (A i).indicator 1 x * ornsteinUhlenbeck (-1) ((A i).indicator 1) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) :=
    fun i ↦ by
      rw [← integral_indicator_one_sq (A i) (hmeas i)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      beta_reduce
      rw [ornsteinUhlenbeck_neg_one, sq]
      by_cases hx : x ∈ A i
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hsym i x).1 hx)]
        rfl
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h ↦ hx ((hsym i x).2 h)]
  have hstab : stabilitySum (-1) A = 1 := by
    rw [stabilitySum]
    simp only [hcell]
    exact sum_real_eq_one hpart
  have hsq : ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2 = 1 / k := by
    simp only [hreal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sq, ← mul_assoc, mul_one_div_cancel hkpos.ne', one_mul]
  have hslope : noiseStabilitySlope (-1) A = -(1 - 1 / k) := by
    rw [noiseStabilitySlope_eq (ρ := -1) (by norm_num), hstab, hsq]
    ring
  have hk1 : 1 / (k : ℝ) ≤ 1 := (div_le_one₀ hkpos).2 (by linarith)
  refine ⟨A, hpart, hreal, hsym, hF, hslope, ?_⟩
  rw [hslope, hF, hsq, sub_zero, sub_zero, abs_neg, abs_neg, abs_one, one_mul,
    abs_of_nonneg (sub_nonneg.2 hk1)]

end P0059
