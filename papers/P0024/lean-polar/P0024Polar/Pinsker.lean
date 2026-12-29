module

public import P0024Polar.Gain
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

namespace P0024Polar

open Finset Real B0139

section Binary

noncomputable def pinskerGap (a t : ℝ) : ℝ :=
  a * (Real.log a - Real.log t) + (1 - a) * (Real.log (1 - a) - Real.log (1 - t)) -
    2 * ((a - t) * (a - t))

theorem hasDerivAt_pinskerGap (a : ℝ) {t : ℝ} (ht0 : t ≠ 0) (ht1 : 1 - t ≠ 0) :
    HasDerivAt (pinskerGap a)
      (a * -t⁻¹ + (1 - a) * -(-1 / (1 - t)) - 2 * (-1 * (a - t) + (a - t) * -1)) t := by
  have h1 := ((hasDerivAt_log ht0).const_sub (Real.log a)).const_mul a
  have h3 := ((((hasDerivAt_id' t).const_sub 1).log ht1).const_sub (Real.log (1 - a))).const_mul
    (1 - a)
  have h5 := (hasDerivAt_id' t).const_sub a
  exact (h1.add h3).sub ((h5.mul h5).const_mul 2)

theorem pinskerGap_deriv_eq {a t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    a * -t⁻¹ + (1 - a) * -(-1 / (1 - t)) - 2 * (-1 * (a - t) + (a - t) * -1) =
      (t - a) * (t⁻¹ * (1 - t)⁻¹ - 4) := by
  have h_tu : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
  have h_v : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ (sub_pos.2 ht1).ne'
  rw [neg_div, neg_neg, one_div]
  linear_combination (-(1 - t)⁻¹ + a * (1 - t)⁻¹) * h_tu + (a * t⁻¹) * h_v

theorem four_le_inv_mul_inv {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 4 ≤ t⁻¹ * (1 - t)⁻¹ := by
  have h_tu : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
  have h_v : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ (sub_pos.2 ht1).ne'
  have hPQ : (t * (1 - t)) * (t⁻¹ * (1 - t)⁻¹) = 1 := by
    rw [mul_mul_mul_comm, h_tu, h_v, one_mul]
  have hP : 0 < t * (1 - t) := mul_pos ht0 (sub_pos.2 ht1)
  have hP4 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  nlinarith

theorem continuousAt_pinskerGap {a t : ℝ} (h0 : a = 0 ∨ t ≠ 0) (h1 : a = 1 ∨ t ≠ 1) :
    ContinuousAt (pinskerGap a) t := by
  by_cases ht : t ≠ 0 ∧ t ≠ 1
  · exact (hasDerivAt_pinskerGap a ht.1 (sub_ne_zero.2 (Ne.symm ht.2))).continuousAt
  · rcases not_and_or.1 ht with ht0 | ht1
    · have ht0' : t = 0 := not_not.1 ht0
      have ha : a = 0 := h0.resolve_right (not_not.2 ht0')
      subst ha
      have e : pinskerGap 0 = fun t => (1 - 0) * (Real.log (1 - 0) - Real.log (1 - t)) -
          2 * ((0 - t) * (0 - t)) :=
        funext fun t => by simp only [pinskerGap, zero_mul, zero_add]
      rw [e]
      have hl : ContinuousAt (fun t : ℝ => Real.log (1 - t)) t :=
        (continuousAt_const.sub continuousAt_id).log (by rw [ht0']; norm_num)
      exact (continuousAt_const.mul (continuousAt_const.sub hl)).sub
        (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).mul
          (continuousAt_const.sub continuousAt_id)))
    · have ht1' : t = 1 := not_not.1 ht1
      have ha : a = 1 := h1.resolve_right (not_not.2 ht1')
      subst ha
      have e : pinskerGap 1 = fun t => 1 * (Real.log 1 - Real.log t) -
          2 * ((1 - t) * (1 - t)) :=
        funext fun t => by simp only [pinskerGap, sub_self, zero_mul, add_zero]
      rw [e]
      have hl : ContinuousAt (fun t : ℝ => Real.log t) t :=
        continuousAt_log (by rw [ht1']; norm_num)
      exact (continuousAt_const.mul (continuousAt_const.sub hl)).sub
        (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).mul
          (continuousAt_const.sub continuousAt_id)))

theorem pinskerGap_self (a : ℝ) : pinskerGap a a = 0 := by
  simp [pinskerGap]

theorem binary_pinsker {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    0 ≤ pinskerGap a b := by
  rcases le_total a b with hab | hab
  · have ha1' : a < 1 := lt_of_le_of_lt hab hb1
    have hmono : MonotoneOn (pinskerGap a) (Set.Ico a 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico a 1)
        (f' := fun t => a * -t⁻¹ + (1 - a) * -(-1 / (1 - t)) -
          2 * (-1 * (a - t) + (a - t) * -1)) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
      · refine (continuousAt_pinskerGap ?_ (Or.inr (ne_of_lt ht.2))).continuousWithinAt
        rcases ha0.eq_or_lt with h | h
        · exact Or.inl h.symm
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h ht.1))
      · rw [interior_Ico] at ht
        have ht0 : 0 < t := lt_of_le_of_lt ha0 ht.1
        exact (hasDerivAt_pinskerGap a ht0.ne' (sub_pos.2 ht.2).ne').hasDerivWithinAt
      · rw [interior_Ico] at ht
        have ht0 : 0 < t := lt_of_le_of_lt ha0 ht.1
        show 0 ≤ a * -t⁻¹ + (1 - a) * -(-1 / (1 - t)) - 2 * (-1 * (a - t) + (a - t) * -1)
        rw [pinskerGap_deriv_eq ht0 ht.2]
        exact mul_nonneg (sub_nonneg.2 ht.1.le) (sub_nonneg.2 (four_le_inv_mul_inv ht0 ht.2))
    have h := hmono ⟨le_rfl, ha1'⟩ ⟨hab, hb1⟩ hab
    rwa [pinskerGap_self] at h
  · have ha0' : 0 < a := lt_of_lt_of_le hb0 hab
    have hanti : AntitoneOn (pinskerGap a) (Set.Ioc 0 a) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 a)
        (f' := fun t => a * -t⁻¹ + (1 - a) * -(-1 / (1 - t)) -
          2 * (-1 * (a - t) + (a - t) * -1)) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
      · refine (continuousAt_pinskerGap (Or.inr (ne_of_gt ht.1)) ?_).continuousWithinAt
        rcases ha1.eq_or_lt with h | h
        · exact Or.inl h
        · exact Or.inr (ne_of_lt (lt_of_le_of_lt ht.2 h))
      · rw [interior_Ioc] at ht
        exact (hasDerivAt_pinskerGap a ht.1.ne'
          (sub_pos.2 (lt_of_lt_of_le ht.2 ha1)).ne').hasDerivWithinAt
      · rw [interior_Ioc] at ht
        have ht1 : t < 1 := lt_of_lt_of_le ht.2 ha1
        show a * -t⁻¹ + (1 - a) * -(-1 / (1 - t)) - 2 * (-1 * (a - t) + (a - t) * -1) ≤ 0
        rw [pinskerGap_deriv_eq ht.1 ht1]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht.2.le)
          (sub_nonneg.2 (four_le_inv_mul_inv ht.1 ht1))
    have h := hanti ⟨hb0, hab⟩ ⟨ha0', le_rfl⟩ hab
    rwa [pinskerGap_self] at h

end Binary

section LogSum

variable {ι : Type*}

theorem mul_log_sub_eq_of_pos {x y : ℝ} (hy : 0 < y) (hx : 0 ≤ x) :
    x * Real.log (x / y) = x * (Real.log x - Real.log y) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · rw [Real.log_div h.ne' hy.ne']

theorem log_sum_le_pos (s : Finset ι) (q M : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hM : ∀ i ∈ s, 0 < M i) :
    (∑ i ∈ s, q i) * (Real.log (∑ i ∈ s, q i) - Real.log (∑ i ∈ s, M i)) ≤
      ∑ i ∈ s, q i * (Real.log (q i) - Real.log (M i)) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hT : 0 < ∑ i ∈ s, M i := sum_pos hM hne
  have hQ : 0 ≤ ∑ i ∈ s, q i := sum_nonneg hq
  have hJ := Real.convexOn_mul_log.map_sum_le (t := s) (w := fun i => M i / ∑ j ∈ s, M j)
    (p := fun i => q i / M i) (fun i hi => div_nonneg (hM i hi).le hT.le)
    (by rw [← sum_div, div_self hT.ne']) (fun i hi => Set.mem_Ici.2 (div_nonneg (hq i hi)
      (hM i hi).le))
  have e1 : ∑ i ∈ s, M i / (∑ j ∈ s, M j) * (q i / M i) = (∑ i ∈ s, q i) / ∑ j ∈ s, M j := by
    rw [sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [div_mul_div_comm, mul_comm (M i), mul_div_mul_right _ _ (hM i hi).ne']
  have e2 : ∑ i ∈ s, M i / (∑ j ∈ s, M j) * (q i / M i * Real.log (q i / M i)) =
      (∑ i ∈ s, q i * (Real.log (q i) - Real.log (M i))) / ∑ j ∈ s, M j := by
    rw [sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_log_sub_eq_of_pos (hM i hi) (hq i hi), ← mul_assoc,
      div_mul_div_comm, mul_comm (M i), mul_div_mul_right _ _ (hM i hi).ne']
    ring
  simp only [smul_eq_mul] at hJ
  rw [e1, e2] at hJ
  rw [← mul_log_sub_eq_of_pos hT hQ]
  have h := mul_le_mul_of_nonneg_left hJ hT.le
  rw [mul_div_assoc', mul_div_cancel_left₀ _ hT.ne'] at h
  calc (∑ i ∈ s, q i) * Real.log ((∑ i ∈ s, q i) / ∑ i ∈ s, M i)
      = (∑ i ∈ s, M i) * ((∑ i ∈ s, q i) / (∑ j ∈ s, M j) *
          Real.log ((∑ i ∈ s, q i) / ∑ j ∈ s, M j)) := by
        rw [← mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hT.ne']
    _ ≤ _ := h

theorem log_sum_le (s : Finset ι) (q M : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hM : ∀ i ∈ s, 0 ≤ M i) (hsupp : ∀ i ∈ s, M i = 0 → q i = 0) :
    (∑ i ∈ s, q i) * (Real.log (∑ i ∈ s, q i) - Real.log (∑ i ∈ s, M i)) ≤
      ∑ i ∈ s, q i * (Real.log (q i) - Real.log (M i)) := by
  have hpos : ∀ i ∈ s, q i ≠ 0 → 0 < M i := fun i hi hqi =>
    lt_of_le_of_ne (hM i hi) (fun h => hqi (hsupp i hi h.symm))
  have e1 : ∑ i ∈ s.filter (fun i => 0 < M i), q i = ∑ i ∈ s, q i :=
    sum_filter_of_ne fun i hi hqi => hpos i hi hqi
  have e2 : ∑ i ∈ s.filter (fun i => 0 < M i), M i = ∑ i ∈ s, M i :=
    sum_filter_of_ne fun i hi hMi => lt_of_le_of_ne (hM i hi) (Ne.symm hMi)
  have e3 : ∑ i ∈ s.filter (fun i => 0 < M i), q i * (Real.log (q i) - Real.log (M i)) =
      ∑ i ∈ s, q i * (Real.log (q i) - Real.log (M i)) :=
    sum_filter_of_ne fun i hi hne => hpos i hi (left_ne_zero_of_mul hne)
  rw [← e1, ← e2, ← e3]
  exact log_sum_le_pos _ q M (fun i hi => hq i (mem_filter.1 hi).1)
    (fun i hi => (mem_filter.1 hi).2)

theorem sum_sq_le_sq_sum (s : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, x i) ^ 2 := by
  rw [sq, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum hx hi) (hx i hi)

end LogSum

section Kullback

variable {ι : Type*} [Fintype ι]

theorem sum_sq_sub_le_kl (q M : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hM : ∀ i, 0 ≤ M i)
    (hsq : ∑ i, q i = 1) (hsM : ∑ i, M i = 1) (hsupp : ∀ i, M i = 0 → q i = 0) :
    ∑ i, (q i - M i) ^ 2 ≤ ∑ i, q i * (Real.log (q i) - Real.log (M i)) := by
  classical
  set A := univ.filter (fun i => M i < q i)
  set a := ∑ i ∈ A, q i
  set b := ∑ i ∈ A, M i
  have hqc : ∑ i ∈ Aᶜ, q i = 1 - a := by
    rw [← hsq, ← sum_add_sum_compl A q]
    ring
  have hMc : ∑ i ∈ Aᶜ, M i = 1 - b := by
    rw [← hsM, ← sum_add_sum_compl A M]
    ring
  have hAM : ∀ i ∈ A, 0 < M i := fun i hi => by
    have h := (mem_filter.1 hi).2
    refine lt_of_le_of_ne (hM i) fun h0 => ?_
    have := hsupp i h0.symm
    linarith
  have hcomp : ∀ i ∈ Aᶜ, q i ≤ M i := fun i hi => by
    simp only [A, mem_compl, mem_filter, mem_univ, true_and, not_lt] at hi
    exact hi
  have hL1 : ∑ i ∈ A, (q i - M i) ^ 2 ≤ (a - b) ^ 2 := by
    have h := sum_sq_le_sq_sum A (x := fun i => q i - M i)
      (fun i hi => sub_nonneg.2 (mem_filter.1 hi).2.le)
    rwa [sum_sub_distrib] at h
  have hL2 : ∑ i ∈ Aᶜ, (q i - M i) ^ 2 ≤ (a - b) ^ 2 := by
    have h := sum_sq_le_sq_sum Aᶜ (x := fun i => M i - q i)
      (fun i hi => sub_nonneg.2 (hcomp i hi))
    rw [sum_sub_distrib, hMc, hqc] at h
    calc ∑ i ∈ Aᶜ, (q i - M i) ^ 2 = ∑ i ∈ Aᶜ, (M i - q i) ^ 2 :=
          sum_congr rfl fun i _ => by ring
      _ ≤ ((1 - b) - (1 - a)) ^ 2 := h
      _ = (a - b) ^ 2 := by ring
  have hL : ∑ i, (q i - M i) ^ 2 ≤ 2 * (a - b) ^ 2 := by
    rw [← sum_add_sum_compl A]
    linarith
  have hR1 := log_sum_le A q M (fun i _ => hq i) (fun i _ => hM i) (fun i _ => hsupp i)
  have hR2 := log_sum_le Aᶜ q M (fun i _ => hq i) (fun i _ => hM i) (fun i _ => hsupp i)
  rw [hqc, hMc] at hR2
  have hR : a * (Real.log a - Real.log b) + (1 - a) * (Real.log (1 - a) - Real.log (1 - b)) ≤
      ∑ i, q i * (Real.log (q i) - Real.log (M i)) := by
    rw [← sum_add_sum_compl A]
    linarith
  have ha0 : 0 ≤ a := sum_nonneg fun i _ => hq i
  have ha1 : a ≤ 1 := by linarith [sum_nonneg fun i (_ : i ∈ Aᶜ) => hq i]
  have hb0 : 0 ≤ b := sum_nonneg fun i _ => hM i
  have hb1 : b ≤ 1 := by linarith [sum_nonneg fun i (_ : i ∈ Aᶜ) => hM i]
  have hK : 2 * (a - b) ^ 2 ≤
      a * (Real.log a - Real.log b) + (1 - a) * (Real.log (1 - a) - Real.log (1 - b)) := by
    rcases hb0.eq_or_lt with hb | hb
    · have hA : A = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hne
        have : 0 < b := sum_pos hAM ⟨i, hi⟩
        linarith
      have ha : a = 0 := by
        show ∑ i ∈ A, q i = 0
        rw [hA, sum_empty]
      rw [ha, ← hb]
      simp
    · rcases hb1.eq_or_lt with hb' | hb'
      · have hz : ∑ i ∈ Aᶜ, M i = 0 := by
          rw [hMc, hb']
          ring
        have hM0 := (sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Aᶜ) => hM i).1 hz
        have hq0 : ∑ i ∈ Aᶜ, q i = 0 := sum_eq_zero fun i hi => hsupp i (hM0 i hi)
        have ha : a = 1 := by linarith
        rw [ha, hb']
        simp
      · have h := binary_pinsker ha0 ha1 hb hb'
        unfold pinskerGap at h
        nlinarith [h]
  linarith

theorem sum_kl_eq (q M : ι → ℝ) (hsq : ∑ i, q i = 1) (hsM : ∑ i, M i = 1) :
    ∑ i, (q i * Real.log (q i) - q i * Real.log (M i) - q i + M i) =
      ∑ i, q i * (Real.log (q i) - Real.log (M i)) := by
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hsq, hsM]
  simp only [mul_sub, sum_sub_distrib]
  ring

end Kullback

section Mix

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem sum_sqDist_le_one {m w : G → ℝ} (hm : IsLaw m) (hw : IsLaw w) :
    ∑ t, w t * sqDist (shiftLaw m t) (convLaw m w) ≤
      lawEntropy (convLaw m w) - lawEntropy m := by
  set M := convLaw m w
  have hpt : ∀ t, w t * sqDist (shiftLaw m t) M ≤
      w t * ∑ z, (shiftLaw m t z * log (shiftLaw m t z) - shiftLaw m t z * log (M z) -
        shiftLaw m t z + M z) := by
    intro t
    rcases (hw.1 t).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hw.1 t)
    have hsupp : ∀ z, M z = 0 → shiftLaw m t z = 0 := by
      intro z hM
      have hle : w t * m (z - t) ≤ M z :=
        single_le_sum (f := fun t => w t * m (z - t))
          (fun t _ => mul_nonneg (hw.1 t) (hm.1 _)) (mem_univ t)
      rw [hM] at hle
      have := hm.1 (z - t)
      show m (z - t) = 0
      nlinarith
    have hq1 : ∑ z, shiftLaw m t z = 1 := (sum_shiftLaw m t).trans hm.2
    have hM1 : ∑ z, M z = 1 := (isLaw_convLaw hm hw).2
    rw [sum_kl_eq _ _ hq1 hM1]
    exact sum_sq_sub_le_kl (shiftLaw m t) M (fun z => hm.1 _) (convLaw_nonneg hm hw) hq1 hM1 hsupp
  have hR : ∑ t, ∑ z, w t * (shiftLaw m t z * log (shiftLaw m t z) -
      shiftLaw m t z * log (M z) - shiftLaw m t z + M z) = lawEntropy M - lawEntropy m := by
    have e1 : ∀ t, ∑ z, shiftLaw m t z * log (shiftLaw m t z) = -lawEntropy m := by
      intro t
      rw [← lawEntropy_shift m t, lawEntropy, ← sum_neg_distrib]
      exact sum_congr rfl fun z _ => by unfold negMulLog; ring
    have e2 : ∑ t, ∑ z, w t * (shiftLaw m t z * log (M z)) = -lawEntropy M := by
      rw [sum_comm, lawEntropy, ← sum_neg_distrib]
      refine sum_congr rfl fun z _ => ?_
      have : ∑ t, w t * (shiftLaw m t z * log (M z)) = M z * log (M z) := by
        rw [show M z = ∑ t, w t * shiftLaw m t z from rfl, sum_mul]
        exact sum_congr rfl fun t _ => by ring
      rw [this]
      unfold negMulLog
      ring
    have e3 : ∀ t, ∑ z, shiftLaw m t z = 1 := fun t => (sum_shiftLaw m t).trans hm.2
    have e4 : ∑ z, M z = 1 := (isLaw_convLaw hm hw).2
    have e5 : ∑ t, ∑ z, w t * (shiftLaw m t z * log (shiftLaw m t z) -
        shiftLaw m t z * log (M z) - shiftLaw m t z + M z) =
        ∑ t, w t * (∑ z, shiftLaw m t z * log (shiftLaw m t z)) -
          ∑ t, ∑ z, w t * (shiftLaw m t z * log (M z)) -
          ∑ t, w t * (∑ z, shiftLaw m t z) + ∑ t, w t * ∑ z, M z := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => sum_congr rfl fun z _ => ?_
      ring
    rw [e5, e2]
    simp only [e1, e3, e4, mul_one]
    rw [← sum_mul, hw.2]
    ring
  calc ∑ t, w t * sqDist (shiftLaw m t) M ≤ ∑ t, w t * ∑ z, (shiftLaw m t z *
          log (shiftLaw m t z) - shiftLaw m t z * log (M z) - shiftLaw m t z + M z) :=
        sum_le_sum fun t _ => hpt t
    _ = _ := by
      simp only [mul_sum]
      exact hR

end Mix

end P0024Polar
