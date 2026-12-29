module

public import P0033.Transport
public import P0033.Constants

public section

namespace P0033

open B0103 Finset

theorem cor_annihilator_unordered {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ}
    (he : ∀ i, 1 ≤ e i) (k N : ℕ) :
    (∀ P : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k P → P 0 = 0 → N • P = 0) ↔
      p ^ (binomialIndices p e).sup (fun r => orderExponent p e r k) ∣ N := by
  obtain ⟨⟨Q, hQ1, hQ2, -⟩, -⟩ := cor_structure_unordered p hp n e he k
  constructor
  · intro h
    rcases (binomialIndices p e).eq_empty_or_nonempty with hI | hI
    · rw [hI, Finset.sup_empty, Nat.bot_eq_zero, pow_zero]
      exact one_dvd N
    · obtain ⟨r, hr, hsup⟩ := Finset.exists_mem_eq_sup _ hI (fun r => orderExponent p e r k)
      rw [hsup, ← (hQ1 r hr).2.2.1]
      exact addOrderOf_dvd_of_nsmul_eq_zero (h (Q r) (hQ1 r hr).1 (hQ1 r hr).2.1)
  · intro hN P hP hP0
    obtain ⟨A, ⟨-, -, hA⟩, -⟩ := hQ2 P hP hP0
    rw [hA, Finset.smul_sum]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hdvd : addOrderOf (Q r) ∣ N := by
      rw [(hQ1 r hr).2.2.1]
      exact (pow_dvd_pow p (Finset.le_sup (f := fun r => orderExponent p e r k) hr)).trans hN
    rw [smul_comm, addOrderOf_dvd_iff_nsmul_eq_zero.1 hdvd, smul_zero]

theorem cor_exponent_unordered {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ} (he : ∀ i, 1 ≤ e i)
    (k : ℕ) :
    AddMonoid.exponent (normalizedPolynomials (CyclicProduct p e) UnitAddCircle k) =
      p ^ (binomialIndices p e).sup (fun r => orderExponent p e r k) := by
  have key : ∀ N : ℕ,
      (∀ P : normalizedPolynomials (CyclicProduct p e) UnitAddCircle k, N • P = 0) ↔
        p ^ (binomialIndices p e).sup (fun r => orderExponent p e r k) ∣ N := by
    intro N
    rw [← cor_annihilator_unordered hp he k N]
    constructor
    · intro hN P hP hP0
      exact congrArg Subtype.val (hN ⟨P, mem_normalizedPolynomials.2 ⟨hP, hP0⟩⟩)
    · intro hN P
      exact Subtype.ext (hN P.1 (mem_normalizedPolynomials.1 P.2).1
        (mem_normalizedPolynomials.1 P.2).2)
  exact Nat.dvd_antisymm (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.2 ((key _).2 dvd_rfl))
    ((key _).1 (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.1 dvd_rfl))

theorem cor_rootDegree_lower {p n : ℕ} (hp : p.Prime) {e r : Fin n → ℕ}
    (hr : r ∈ binomialIndices p e) {i : Fin n} (hi : 0 < r i) (R : ℕ) :
    ∑ j, r j + (R - (e i - Nat.log p (r i))) * (p - 1) ≤ rootDegree p e r R := by
  obtain ⟨he1, ha⟩ := log_le_of_lt_pow hp hi ((mem_binomialIndices.1 hr).2 i)
  unfold rootDegree
  apply Nat.add_le_add_left
  rw [← sum_Ico_ite_le _ R (p - 1) (by omega : 1 ≤ e i - Nat.log p (r i))]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with hv
  · exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
      (term_le_layerWeight e r v i ⟨hi, hv⟩)
  · exact Nat.zero_le _

theorem cor_orderExponent_upper {p n : ℕ} (hp : p.Prime) {e r : Fin n → ℕ}
    (hr : r ∈ binomialIndices p e) {i : Fin n} (hi : 0 < r i) {k : ℕ} (hk : ∑ j, r j ≤ k) :
    orderExponent p e r k ≤ (e i - Nat.log p (r i)) + (k - ∑ j, r j) / (p - 1) := by
  obtain ⟨q, hq⟩ : ∃ q, q = (k - ∑ j, r j) / (p - 1) := ⟨_, rfl⟩
  rw [← hq]
  by_cases h0 : orderExponent p e r k = 0
  · omega
  · have h1 := (le_orderExponent_iff hp hr (k := k) (R := orderExponent p e r k)
      (by omega)).1 le_rfl
    have h2 := cor_rootDegree_lower hp hr hi (orderExponent p e r k)
    have h3 : orderExponent p e r k - (e i - Nat.log p (r i)) ≤ q :=
      hq ▸ (Nat.le_div_iff_mul_le (by have := hp.two_le; omega)).2 (by omega)
    omega

theorem cor_maxOrderExponent {p n : ℕ} (hp : p.Prime) (hn : 0 < n) {e : Fin n → ℕ}
    (he : ∀ i, 1 ≤ e i) {k : ℕ} (hk : 1 ≤ k) :
    (binomialIndices p e).sup (fun r => orderExponent p e r k) =
        univ.sup e + (k - 1) / (p - 1) ∧
      ∃ i, e i = univ.sup e ∧ (Pi.single i 1 : Fin n → ℕ) ∈ binomialIndices p e ∧
        orderExponent p e (Pi.single i 1) k = univ.sup e + (k - 1) / (p - 1) := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup univ ⟨⟨0, hn⟩, mem_univ _⟩ e
  have hE1 : 1 ≤ univ.sup e := by rw [hi0]; exact he i0
  have hj0 : ∀ j, 0 < (Pi.single i0 1 : Fin n → ℕ) j → j = i0 := by
    intro j hj
    by_contra h
    rw [Pi.single_eq_of_ne h] at hj
    omega
  have hmem : (Pi.single i0 1 : Fin n → ℕ) ∈ binomialIndices p e := by
    refine mem_binomialIndices.2 ⟨fun h => ?_, fun j => ?_⟩
    · have h1 := congrFun h i0
      simp at h1
    · by_cases hj : j = i0
      · rw [hj, Pi.single_eq_same]
        exact Nat.one_lt_pow (by have := he i0; omega) hp.one_lt
      · rw [Pi.single_eq_of_ne hj]
        exact pow_pos hp.pos _
  have hsum : ∑ j, (Pi.single i0 1 : Fin n → ℕ) j = 1 := by simp
  have hlayer : ∀ v, layerWeight p e (Pi.single i0 1) v =
      if univ.sup e ≤ v then p - 1 else 0 := by
    intro v
    by_cases hv : univ.sup e ≤ v
    · rw [ite_eq_left hv]
      apply le_antisymm
      · exact layerWeight_le e _ v _ fun j hj _ =>
          (show (p - 1) * p ^ Nat.log p ((Pi.single i0 1 : Fin n → ℕ) j) = p - 1 by
            rw [hj0 j hj, Pi.single_eq_same, Nat.log_one_right, pow_zero, mul_one]).le
      · have h := term_le_layerWeight (p := p) e (Pi.single i0 1) v i0
          ⟨by rw [Pi.single_eq_same]; omega,
            by rw [Pi.single_eq_same, Nat.log_one_right, Nat.sub_zero, ← hi0]; exact hv⟩
        rw [Pi.single_eq_same, Nat.log_one_right, pow_zero, mul_one] at h
        exact h
    · rw [ite_eq_right hv]
      apply Nat.eq_zero_of_le_zero
      exact layerWeight_le e _ v 0 fun j hj hc => by
        rw [hj0 j hj, Pi.single_eq_same, Nat.log_one_right, Nat.sub_zero, ← hi0] at hc
        exact absurd hc hv
  have hD : ∀ R, 1 ≤ R → rootDegree p e (Pi.single i0 1) R = 1 + (R - univ.sup e) * (p - 1) := by
    intro R _
    have h : ∑ v ∈ Ico 1 R, layerWeight p e (Pi.single i0 1) v =
        ∑ v ∈ Ico 1 R, (if univ.sup e ≤ v then p - 1 else 0) :=
      Finset.sum_congr rfl fun v _ => hlayer v
    rw [rootDegree, hsum, h, sum_Ico_ite_le _ _ _ hE1]
  have hoe : orderExponent p e (Pi.single i0 1) k = univ.sup e + (k - 1) / (p - 1) :=
    orderExponent_eq_of_rootDegree hp hmem hE1 (by have := hp.two_le; omega) hk hD
  refine ⟨le_antisymm (Finset.sup_le fun r hr => ?_) ?_, i0, hi0.symm, hmem, hoe⟩
  · obtain ⟨i, hi⟩ := exists_ne_zero_of_mem hr
    by_cases hrk : ∑ j, r j ≤ k
    · have h1 := cor_orderExponent_upper hp hr hi hrk
      have h2 : e i ≤ univ.sup e := Finset.le_sup (f := e) (mem_univ i)
      have h3 : r i ≤ ∑ j, r j := Finset.single_le_sum (f := r) (fun j _ => Nat.zero_le _)
        (mem_univ i)
      have h4 : (k - ∑ j, r j) / (p - 1) ≤ (k - 1) / (p - 1) :=
        Nat.div_le_div_right (by omega)
      omega
    · rw [orderExponent_eq_zero_of_lt hp hr (by omega)]
      exact Nat.zero_le _
  · rw [← hoe]
    exact Finset.le_sup (f := fun r => orderExponent p e r k) hmem

theorem cor_exponent_value {p n : ℕ} (hp : p.Prime) (hn : 0 < n) {e : Fin n → ℕ}
    (he : ∀ i, 1 ≤ e i) {k : ℕ} (hk : 1 ≤ k) :
    AddMonoid.exponent (normalizedPolynomials (CyclicProduct p e) UnitAddCircle k) =
      p ^ (univ.sup e + (k - 1) / (p - 1)) := by
  rw [cor_exponent_unordered hp he k, (cor_maxOrderExponent hp hn he hk).1]

end P0033
