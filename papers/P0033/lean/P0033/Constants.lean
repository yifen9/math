module

public import P0033.Groups

public section

namespace P0033

open B0103 Finset

theorem log_pow_sub_one {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    Nat.log p (p ^ k - 1) = k - 1 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    have h1 := pow_pos (show 0 < p by omega) j
    have h2 : p ^ j * 2 ≤ p ^ j * p := Nat.mul_le_mul_left _ hp
    omega
  · rw [Nat.sub_add_cancel hk]
    have h1 := pow_pos (show 0 < p by omega) k
    omega

theorem sum_Ico_ite_le (t R w : ℕ) (ht : 1 ≤ t) :
    ∑ v ∈ Ico 1 R, (if t ≤ v then w else 0) = (R - t) * w := by
  rw [← Finset.sum_filter]
  have h : (Ico 1 R).filter (fun v => t ≤ v) = Ico t R := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [h, Finset.sum_const, Nat.card_Ico, smul_eq_mul]

theorem term_le_layerWeight {p n : ℕ} (e r : Fin n → ℕ) (v : ℕ) (i : Fin n)
    (h : 0 < r i ∧ e i - Nat.log p (r i) ≤ v) :
    (p - 1) * p ^ Nat.log p (r i) ≤ layerWeight p e r v := by
  unfold layerWeight
  have h1 := Finset.le_sup (f := fun j => if 0 < r j ∧ e j - Nat.log p (r j) ≤ v then
    (p - 1) * p ^ Nat.log p (r j) else 0) (mem_univ i)
  rw [ite_eq_left h] at h1
  exact h1

theorem layerWeight_le {p n : ℕ} (e r : Fin n → ℕ) (v c : ℕ)
    (h : ∀ i, 0 < r i → e i - Nat.log p (r i) ≤ v → (p - 1) * p ^ Nat.log p (r i) ≤ c) :
    layerWeight p e r v ≤ c := by
  unfold layerWeight
  refine Finset.sup_le fun i _ => ?_
  split_ifs with hi
  · exact h i hi.1 hi.2
  · exact Nat.zero_le c

theorem orderExponent_eq_of_rootDegree {p n : ℕ} (hp : p.Prime) {e r : Fin n → ℕ}
    (hr : r ∈ binomialIndices p e) {s t w k : ℕ} (ht : 1 ≤ t) (hw : 0 < w) (hs : s ≤ k)
    (hD : ∀ R, 1 ≤ R → rootDegree p e r R = s + (R - t) * w) :
    orderExponent p e r k = t + (k - s) / w := by
  obtain ⟨q, hq⟩ : ∃ q, q = (k - s) / w := ⟨_, rfl⟩
  rw [← hq]
  have hq1 : q * w ≤ k - s := hq ▸ Nat.div_mul_le_self _ _
  have hq2 : ∀ x, x * w ≤ k - s → x ≤ q := fun x hx => hq ▸ (Nat.le_div_iff_mul_le hw).2 hx
  apply le_antisymm
  · by_cases h0 : orderExponent p e r k = 0
    · omega
    · have h1 := (le_orderExponent_iff hp hr (k := k) (R := orderExponent p e r k)
        (by omega)).1 le_rfl
      rw [hD _ (by omega)] at h1
      have h2 := hq2 (orderExponent p e r k - t) (by omega)
      omega
  · apply (le_orderExponent_iff hp hr (by omega)).2
    rw [hD _ (by omega), show t + q - t = q by omega]
    omega

theorem orderExponent_eq_zero_of_lt {p n : ℕ} (hp : p.Prime) {e r : Fin n → ℕ}
    (hr : r ∈ binomialIndices p e) {k : ℕ} (hk : k < ∑ i, r i) : orderExponent p e r k = 0 := by
  by_contra h
  have := (cor_orderExponent_pos hp hr k).1 (by omega)
  omega

theorem exists_ne_zero_of_mem {p n : ℕ} {e r : Fin n → ℕ} (hr : r ∈ binomialIndices p e) :
    ∃ i, 0 < r i := by
  by_contra h
  push Not at h
  exact (mem_binomialIndices.1 hr).1 (funext fun i => Nat.eq_zero_of_le_zero (h i))

theorem layerWeight_allOne {p n : ℕ} {e r : Fin n → ℕ} (he : ∀ i, e i = 1)
    (hr : r ∈ binomialIndices p e) {v : ℕ} (hv : 1 ≤ v) : layerWeight p e r v = p - 1 := by
  have hlog : ∀ j, Nat.log p (r j) = 0 := fun j => Nat.log_eq_zero_iff.2 (Or.inl (by
    have := (mem_binomialIndices.1 hr).2 j
    rw [he j, pow_one] at this
    exact this))
  obtain ⟨i, hi⟩ := exists_ne_zero_of_mem hr
  apply le_antisymm
  · refine layerWeight_le e r v _ fun j _ _ => ?_
    exact (show (p - 1) * p ^ Nat.log p (r j) = p - 1 by rw [hlog j, pow_zero, mul_one]).le
  · have h := term_le_layerWeight (p := p) e r v i ⟨hi, by rw [he i, hlog i]; omega⟩
    rw [hlog i, pow_zero, mul_one] at h
    exact h

theorem cor_specialisation_unit {p n : ℕ} {e r : Fin n → ℕ} (he : ∀ i, e i = 1)
    (hr : r ∈ binomialIndices p e) (R : ℕ) :
    rootDegree p e r R = ∑ i, r i + (R - 1) * (p - 1) := by
  have h : ∑ v ∈ Ico 1 R, layerWeight p e r v = ∑ v ∈ Ico 1 R, (p - 1) :=
    Finset.sum_congr rfl fun v hv => layerWeight_allOne he hr (Finset.mem_Ico.1 hv).1
  rw [rootDegree, h, Finset.sum_const, Nat.card_Ico, smul_eq_mul]

theorem layerWeight_top {p n : ℕ} (hp : p.Prime) (hn : 0 < n) {e : Fin n → ℕ}
    (he : ∀ i, 1 ≤ e i) {v : ℕ} (hv : 1 ≤ v) :
    layerWeight p e (fun i => p ^ e i - 1) v = (p - 1) * p ^ (univ.sup e - 1) := by
  have hlog : ∀ i, Nat.log p (p ^ e i - 1) = e i - 1 := fun i => log_pow_sub_one hp.two_le (he i)
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup univ ⟨⟨0, hn⟩, mem_univ _⟩ e
  apply le_antisymm
  · refine layerWeight_le e _ v _ fun i _ _ => ?_
    simp only [hlog]
    have := Finset.le_sup (f := e) (mem_univ i)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
  · have h1 := Nat.one_lt_pow (show e i0 ≠ 0 by have := he i0; omega) hp.one_lt
    have h := term_le_layerWeight (p := p) e (fun i => p ^ e i - 1) v i0
      ⟨by omega, by simp only [hlog]; omega⟩
    simp only [hlog] at h
    rw [hi0]
    exact h

theorem cor_specialisation_top {p n : ℕ} (hp : p.Prime) (hn : 0 < n) {e : Fin n → ℕ}
    (he : ∀ i, 1 ≤ e i) (R : ℕ) :
    rootDegree p e (fun i => p ^ e i - 1) R =
      ∑ i, (p ^ e i - 1) + (R - 1) * ((p - 1) * p ^ (univ.sup e - 1)) := by
  have h : ∑ v ∈ Ico 1 R, layerWeight p e (fun i => p ^ e i - 1) v =
      ∑ v ∈ Ico 1 R, (p - 1) * p ^ (univ.sup e - 1) :=
    Finset.sum_congr rfl fun v hv => layerWeight_top hp hn he (Finset.mem_Ico.1 hv).1
  rw [rootDegree, h, Finset.sum_const, Nat.card_Ico, smul_eq_mul]

theorem cor_largestRootDegree {p n : ℕ} (hp : p.Prime) (hn : 0 < n) {e : Fin n → ℕ}
    (he : ∀ i, 1 ≤ e i) (R : ℕ) :
    (fun i => p ^ e i - 1) ∈ binomialIndices p e ∧
      (∀ r ∈ binomialIndices p e,
        rootDegree p e r R ≤ rootDegree p e (fun i => p ^ e i - 1) R) ∧
      (binomialIndices p e).sup (fun r => rootDegree p e r R) =
        ∑ i, (p ^ e i - 1) + (R - 1) * ((p - 1) * p ^ (univ.sup e - 1)) := by
  have hlog : ∀ i, Nat.log p (p ^ e i - 1) = e i - 1 := fun i => log_pow_sub_one hp.two_le (he i)
  have hpow : ∀ i, 1 < p ^ e i := fun i =>
    Nat.one_lt_pow (show e i ≠ 0 by have := he i; omega) hp.one_lt
  have hmem : (fun i => p ^ e i - 1) ∈ binomialIndices p e := by
    refine mem_binomialIndices.2 ⟨fun h => ?_, fun i => ?_⟩
    · have h1 := congrFun h ⟨0, hn⟩
      have h2 := hpow ⟨0, hn⟩
      simp only [Pi.zero_apply] at h1
      omega
    · have := hpow i
      omega
  have hle : ∀ r ∈ binomialIndices p e,
      rootDegree p e r R ≤ rootDegree p e (fun i => p ^ e i - 1) R := by
    intro r hr
    have hlt := (mem_binomialIndices.1 hr).2
    unfold rootDegree
    apply Nat.add_le_add
    · exact Finset.sum_le_sum fun i _ => by
        have := hlt i
        omega
    · refine Finset.sum_le_sum fun v hv => ?_
      rw [layerWeight_top hp hn he (Finset.mem_Ico.1 hv).1]
      refine layerWeight_le e r v _ fun i _ _ => ?_
      have h1 : Nat.log p (r i) ≤ e i - 1 := by
        rw [← hlog i]
        exact Nat.log_mono_right (by have := hlt i; omega)
      have h2 := Finset.le_sup (f := e) (mem_univ i)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
  refine ⟨hmem, hle, le_antisymm (Finset.sup_le fun r hr => ?_) ?_⟩
  · rw [← cor_specialisation_top hp hn he R]
    exact hle r hr
  · rw [← cor_specialisation_top hp hn he R]
    exact Finset.le_sup (f := fun r => rootDegree p e r R) hmem

theorem layerWeight_single {p : ℕ} (e r : Fin 1 → ℕ) (v : ℕ) :
    layerWeight p e r v = if 0 < r 0 ∧ e 0 - Nat.log p (r 0) ≤ v then
      (p - 1) * p ^ Nat.log p (r 0) else 0 := by
  unfold layerWeight
  rw [Finset.univ_unique, Finset.sup_singleton]
  rfl

theorem log_le_of_lt_pow {p x m : ℕ} (hp : p.Prime) (hx : 0 < x) (hxm : x < p ^ m) :
    1 ≤ m ∧ Nat.log p x ≤ m - 1 := by
  have hm : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    rw [this, pow_zero] at hxm
    omega
  refine ⟨hm, ?_⟩
  rw [← log_pow_sub_one hp.two_le hm]
  exact Nat.log_mono_right (by omega)

theorem cor_specialisation_single {p : ℕ} (hp : p.Prime) {e r : Fin 1 → ℕ} (hr0 : 0 < r 0)
    (hre : r 0 < p ^ e 0) (R : ℕ) :
    rootDegree p e r R =
      r 0 + (R + Nat.log p (r 0) - e 0) * ((p - 1) * p ^ Nat.log p (r 0)) := by
  obtain ⟨he0, ha⟩ := log_le_of_lt_pow hp hr0 hre
  have h : ∑ v ∈ Ico 1 R, layerWeight p e r v = ∑ v ∈ Ico 1 R,
      (if e 0 - Nat.log p (r 0) ≤ v then (p - 1) * p ^ Nat.log p (r 0) else 0) :=
    Finset.sum_congr rfl fun v _ => by
      rw [layerWeight_single]
      exact if_congr ⟨fun h => h.2, fun h => ⟨hr0, h⟩⟩ rfl rfl
  rw [rootDegree, Fin.sum_univ_one, h, sum_Ico_ite_le _ _ _ (by omega),
    show R - (e 0 - Nat.log p (r 0)) = R + Nat.log p (r 0) - e 0 by omega]

theorem cor_orderExponent_single {p : ℕ} (hp : p.Prime) {e r : Fin 1 → ℕ} (hr0 : 0 < r 0)
    (hre : r 0 < p ^ e 0) (k : ℕ) :
    orderExponent p e r k = if r 0 ≤ k then
      e 0 - Nat.log p (r 0) + (k - r 0) / ((p - 1) * p ^ Nat.log p (r 0)) else 0 := by
  have hr : r ∈ binomialIndices p e := mem_binomialIndices.2
    ⟨fun h => (Nat.pos_iff_ne_zero.1 hr0) (congrFun h 0), Fin.forall_fin_one.2 hre⟩
  obtain ⟨he0, ha⟩ := log_le_of_lt_pow hp hr0 hre
  split_ifs with hk
  · refine orderExponent_eq_of_rootDegree hp hr (by omega)
      (mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)) hk fun R _ => ?_
    rw [cor_specialisation_single hp hr0 hre R,
      show R + Nat.log p (r 0) - e 0 = R - (e 0 - Nat.log p (r 0)) by omega]
  · exact orderExponent_eq_zero_of_lt hp hr (by rw [Fin.sum_univ_one]; omega)

theorem log_two_cases {x : ℕ} (h0 : 0 < x) (h4 : x < 4) :
    (x = 1 ∧ Nat.log 2 x = 0) ∨ (2 ≤ x ∧ Nat.log 2 x = 1) := by
  rcases Nat.lt_or_ge x 2 with h | h
  · left
    refine ⟨by omega, ?_⟩
    rw [show x = 1 by omega, Nat.log_one_right]
  · right
    exact ⟨h, Nat.log_eq_of_pow_le_of_lt_pow (by rw [pow_one]; exact h) (by norm_num; omega)⟩

theorem lt_four_of_mem {n : ℕ} {e r : Fin n → ℕ} (he : ∀ i, e i = 2)
    (hr : r ∈ binomialIndices 2 e) (i : Fin n) : r i < 4 := by
  have h := (mem_binomialIndices.1 hr).2 i
  rw [he i] at h
  exact h

theorem cor_specialisation_two_high {n : ℕ} {e r : Fin n → ℕ} (he : ∀ i, e i = 2)
    (hr : r ∈ binomialIndices 2 e) (h2 : ∃ i, 2 ≤ r i) (R : ℕ) :
    rootDegree 2 e r R = ∑ i, r i + 2 * (R - 1) := by
  have hlayer : ∀ v, 1 ≤ v → layerWeight 2 e r v = 2 := by
    intro v hv
    apply le_antisymm
    · refine layerWeight_le e r v 2 fun i hi _ => ?_
      rcases log_two_cases hi (lt_four_of_mem he hr i) with ⟨-, h⟩ | ⟨-, h⟩
      · simp [h]
      · simp [h]
    · obtain ⟨i, hi⟩ := h2
      have hl : Nat.log 2 (r i) = 1 :=
        ((log_two_cases (by omega) (lt_four_of_mem he hr i)).resolve_left
          fun h => by have := h.1; omega).2
      have h := term_le_layerWeight (p := 2) e r v i ⟨by omega, by rw [he i, hl]; omega⟩
      simpa [hl] using h
  have h : ∑ v ∈ Ico 1 R, layerWeight 2 e r v = ∑ v ∈ Ico 1 R, 2 :=
    Finset.sum_congr rfl fun v hv => hlayer v (Finset.mem_Ico.1 hv).1
  rw [rootDegree, h, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  omega

theorem cor_specialisation_two_low {n : ℕ} {e r : Fin n → ℕ} (he : ∀ i, e i = 2)
    (hr : r ∈ binomialIndices 2 e) (h1 : ∀ i, r i ≤ 1) (R : ℕ) :
    rootDegree 2 e r R = ∑ i, r i + (R - 2) := by
  obtain ⟨i0, hi0⟩ := exists_ne_zero_of_mem hr
  have hlog : ∀ i, Nat.log 2 (r i) = 0 := fun i =>
    Nat.log_eq_zero_iff.2 (Or.inl (by have := h1 i; omega))
  have hlayer : ∀ v, layerWeight 2 e r v = if 2 ≤ v then 1 else 0 := by
    intro v
    by_cases hv : 2 ≤ v
    · rw [ite_eq_left hv]
      apply le_antisymm
      · exact layerWeight_le e r v 1 fun i _ _ => by simp [hlog i]
      · have h := term_le_layerWeight (p := 2) e r v i0
          ⟨hi0, by rw [he i0, hlog i0]; omega⟩
        simpa [hlog i0] using h
    · rw [ite_eq_right hv]
      apply Nat.eq_zero_of_le_zero
      exact layerWeight_le e r v 0 fun i _ hc => by
        rw [he i, hlog i] at hc
        omega
  have h : ∑ v ∈ Ico 1 R, layerWeight 2 e r v = ∑ v ∈ Ico 1 R, (if 2 ≤ v then 1 else 0) :=
    Finset.sum_congr rfl fun v _ => hlayer v
  rw [rootDegree, h, sum_Ico_ite_le _ _ _ (by norm_num), mul_one]

theorem cor_orderExponent_two_high {n : ℕ} {e r : Fin n → ℕ} (he : ∀ i, e i = 2)
    (hr : r ∈ binomialIndices 2 e) (h2 : ∃ i, 2 ≤ r i) {k : ℕ} (hk : ∑ i, r i ≤ k) :
    orderExponent 2 e r k = 1 + (k - ∑ i, r i) / 2 :=
  orderExponent_eq_of_rootDegree Nat.prime_two hr le_rfl (by norm_num) hk fun R _ => by
    rw [cor_specialisation_two_high he hr h2 R]
    omega

theorem cor_orderExponent_two_low {n : ℕ} {e r : Fin n → ℕ} (he : ∀ i, e i = 2)
    (hr : r ∈ binomialIndices 2 e) (h1 : ∀ i, r i ≤ 1) {k : ℕ} (hk : ∑ i, r i ≤ k) :
    orderExponent 2 e r k = k - ∑ i, r i + 2 := by
  rw [orderExponent_eq_of_rootDegree (s := ∑ i, r i) (t := 2) (w := 1) Nat.prime_two hr
    (by norm_num) (by norm_num) hk fun R _ => by
      rw [cor_specialisation_two_low he hr h1 R]
      omega, Nat.div_one]
  omega

end P0033
