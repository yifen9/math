module

public import P0076.Theorems

@[expose] public section

namespace P0076

open B0199.Cyclic Filter Topology

theorem pow_le_split {x T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) {h : ℕ} (hh : 1 ≤ h) :
    x ^ h ≤ T ^ h * (if 0 < x then 1 else 0) + x ^ (2 * h) / T ^ h := by
  have hTh : 0 < T ^ h := pow_pos hT h
  by_cases hx0 : 0 < x
  · rw [ite_eq_left hx0, mul_one]
    rcases le_or_gt x T with hxT | hxT
    · have h1 : x ^ h ≤ T ^ h := pow_le_pow_left₀ hx hxT h
      have h2 : 0 ≤ x ^ (2 * h) / T ^ h := by positivity
      linarith
    · have h1 : x ^ h ≤ x ^ (2 * h) / T ^ h := by
        rw [le_div_iff₀ hTh, two_mul, pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hxT.le h) (by positivity)
      linarith
  · have hx' : x = 0 := le_antisymm (not_lt.mp hx0) hx
    rw [ite_eq_right hx0, mul_zero, zero_add, hx', zero_pow (by omega : h ≠ 0)]
    positivity

theorem average_split {α : Type} (s : Set α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) {T : ℝ}
    (hT : 0 < T) {h : ℕ} (hh : 1 ≤ h) :
    (∑ᶠ a ∈ s, f a ^ h) / (s.ncard : ℝ) ≤
      T ^ h * (({a | a ∈ s ∧ 0 < f a}.ncard : ℝ) / (s.ncard : ℝ)) +
        ((∑ᶠ a ∈ s, f a ^ (2 * h)) / (s.ncard : ℝ)) / T ^ h := by
  by_cases hs : s.Finite
  · have hcount : (∑ᶠ a ∈ s, if 0 < f a then (1 : ℝ) else 0) =
        ({a | a ∈ s ∧ 0 < f a}.ncard : ℝ) := by
      rw [← finsum_mem_indicator hs]
    have hsum : ∑ᶠ a ∈ s, f a ^ h ≤
        ∑ᶠ a ∈ s, (T ^ h * (if 0 < f a then 1 else 0) + f a ^ (2 * h) / T ^ h) :=
      finsum_mem_le_of_le hs fun a ha => pow_le_split (hf a ha) hT hh
    have hsplit : ∑ᶠ a ∈ s, (T ^ h * (if 0 < f a then 1 else 0) + f a ^ (2 * h) / T ^ h) =
        T ^ h * (∑ᶠ a ∈ s, if 0 < f a then (1 : ℝ) else 0) +
          (∑ᶠ a ∈ s, f a ^ (2 * h)) / T ^ h := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs,
        finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_add_distrib, Finset.mul_sum,
        Finset.sum_div]
    rw [hsplit, hcount] at hsum
    calc (∑ᶠ a ∈ s, f a ^ h) / (s.ncard : ℝ)
        ≤ (T ^ h * ({a | a ∈ s ∧ 0 < f a}.ncard : ℝ) +
            (∑ᶠ a ∈ s, f a ^ (2 * h)) / T ^ h) / (s.ncard : ℝ) :=
          div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
      _ = _ := by ring
  · rw [Set.Infinite.ncard hs]
    simp

theorem tendsto_zero_of_split {a δ m : ℝ → ℝ} {h : ℕ} (hh : 1 ≤ h) {C : ℝ}
    (ha : ∀ᶠ x in atTop, 0 ≤ a x) (hδ : Tendsto δ atTop (𝓝 0)) (hm : ∀ᶠ x in atTop, m x ≤ C)
    (hsplit : ∀ T : ℝ, 0 < T → ∀ᶠ x in atTop, a x ≤ T ^ h * δ x + m x / T ^ h) :
    Tendsto a atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => ha.mono fun x hx => lt_of_lt_of_le hb hx,
    fun ε hε => ?_⟩
  set T : ℝ := max 1 (2 * (|C| + 1) / ε)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := by linarith
  have hTh : T ≤ T ^ h := le_self_pow₀ hT1 (by omega)
  have hTh0 : 0 < T ^ h := pow_pos hT0 h
  have hbig : 2 * (|C| + 1) ≤ T ^ h * ε := by
    have h1 : 2 * (|C| + 1) / ε ≤ T ^ h := (le_max_right _ _).trans hTh
    rwa [div_le_iff₀ hε] at h1
  have hC : |C| / T ^ h < ε / 2 := by
    rw [div_lt_iff₀ hTh0]
    nlinarith [abs_nonneg C]
  have hδ' : ∀ᶠ x in atTop, δ x < ε / 2 / T ^ h := (tendsto_order.1 hδ).2 _ (by positivity)
  filter_upwards [hsplit T hT0, hm, hδ'] with x h1 h2 h3
  have e1 : T ^ h * δ x < ε / 2 := by
    rw [lt_div_iff₀ hTh0, mul_comm] at h3
    exact h3
  have e2 : m x / T ^ h ≤ |C| / T ^ h :=
    div_le_div_of_nonneg_right (h2.trans (le_abs_self C)) hTh0.le
  linarith

theorem restricted_average_le {α : Type} {s V : Set α} {f : α → ℝ} (hs : s.Finite)
    (hf : ∀ a ∈ s, 0 ≤ f a) {c : ℝ} (hc : 0 < c) (hpos : 0 < (s.ncard : ℝ))
    (hcs : c * (s.ncard : ℝ) ≤ ({a | a ∈ s ∧ a ∈ V}.ncard : ℝ)) :
    (∑ᶠ a ∈ {a | a ∈ s ∧ a ∈ V}, f a) / ({a | a ∈ s ∧ a ∈ V}.ncard : ℝ) ≤
      c⁻¹ * ((∑ᶠ a ∈ s, f a) / (s.ncard : ℝ)) := by
  have ht : {a | a ∈ s ∧ a ∈ V}.Finite := hs.subset fun a ha => ha.1
  have hle : ∑ᶠ a ∈ {a | a ∈ s ∧ a ∈ V}, f a ≤ ∑ᶠ a ∈ s, f a := by
    rw [finsum_mem_eq_finite_toFinset_sum _ ht, finsum_mem_eq_finite_toFinset_sum _ hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun a ha => hs.mem_toFinset.mpr (ht.mem_toFinset.mp ha).1)
      fun a ha _ => hf a (hs.mem_toFinset.mp ha)
  have h0 : 0 ≤ ∑ᶠ a ∈ {a | a ∈ s ∧ a ∈ V}, f a :=
    finsum_nonneg fun a => finsum_nonneg fun ha => hf a ha.1
  have hcs0 : 0 < c * (s.ncard : ℝ) := mul_pos hc hpos
  have hc0 := hc.ne'
  have hp0 := hpos.ne'
  calc (∑ᶠ a ∈ {a | a ∈ s ∧ a ∈ V}, f a) / ({a | a ∈ s ∧ a ∈ V}.ncard : ℝ)
      ≤ (∑ᶠ a ∈ s, f a) / ({a | a ∈ s ∧ a ∈ V}.ncard : ℝ) :=
        div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)
    _ ≤ (∑ᶠ a ∈ s, f a) / (c * (s.ncard : ℝ)) := div_le_div_of_nonneg_left (h0.trans hle) hcs0 hcs
    _ = c⁻¹ * ((∑ᶠ a ∈ s, f a) / (s.ncard : ℝ)) := by field_simp

end P0076
