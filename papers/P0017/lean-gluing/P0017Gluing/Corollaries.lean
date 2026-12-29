module

public import P0017Gluing.Theorems
public import Mathlib.NumberTheory.PrimeCounting

public section

universe u

namespace P0017Gluing

open B0073 Filter Topology
open scoped ENNReal

theorem cor_characteristic_separation : Statements.CharacteristicSeparation.{u} := by
  intro p hp
  obtain ⟨N, hN⟩ := thm_simultaneous.{u} {p} (Finset.singleton_nonempty p)
    (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hp)
  have hε : Tendsto (fun k : ℕ => 1158 / (k : ℝ) + 2304 / (k : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (1158 : ℝ)
    have h2 : Tendsto (fun k : ℕ => 2304 / (k : ℝ) ^ 2) atTop (𝓝 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (48 : ℝ)).mul
        (tendsto_const_div_atTop_nhds_zero_nat (48 : ℝ))
      rw [mul_zero] at h
      refine h.congr fun k => ?_
      show 48 / (k : ℝ) * (48 / (k : ℝ)) = 2304 / (k : ℝ) ^ 2
      ring
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  refine ⟨N, fun k => 1158 / (k : ℝ) + 2304 / (k : ℝ) ^ 2, 6,
    31 + Real.logb 2 (99 * ({p} : Finset ℕ).card) +
      5 * Real.logb 2 (6 * (2 * ({p} : Finset ℕ).card + 3) * ({p} : Finset ℕ).card *
        ((({p} : Finset ℕ).sup id : ℕ) : ℝ) ^ 2), by norm_num, hε, fun k hk => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hN k hk
  have e : (5 * (({p} : Finset ℕ).card : ℝ) - 2 +
      (1158 / k + 2304 / k ^ 2) * ({p} : Finset ℕ).card) / (k + 3) =
        (3 + (1158 / (k : ℝ) + 2304 / (k : ℝ) ^ 2)) / (k + 3) := by
    rw [Finset.card_singleton]
    push_cast
    ring
  have h8' := h8
  rw [e] at h8' h9
  refine ⟨h1, h2, h3, h4, h5, h6, fun K _ _ => ⟨(h7 p (Finset.mem_singleton_self p) K).1,
    2 * Nat.clog p (k ^ 3), ?_, (h7 p (Finset.mem_singleton_self p) K).2⟩, h8', h9⟩
  have h8k : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
  have := Nat.clog_pos hp.one_lt (by omega : 2 ≤ k ^ 3)
  omega

theorem bound_le_div (r : ℝ) (hr : 0 ≤ r) (k : ℕ) (hk : 2 ≤ k) :
    (5 * r - 2 + (1158 / k + 2304 / k ^ 2) * r) / (k + 3) ≤ 1160 * r / k := by
  have hx : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx0 : (0 : ℝ) < k := by linarith
  have hkne : (k : ℝ) ≠ 0 := hx0.ne'
  have h1 : 2304 / (k : ℝ) ≤ 1152 := by
    rw [div_le_iff₀ hx0]
    linarith
  have e : (5 * r - 2 + (1158 / k + 2304 / k ^ 2) * r) * k =
      5 * r * k - 2 * k + 1158 * r + 2304 / k * r := by
    field_simp
    ring
  rw [div_le_div_iff₀ (by positivity) hx0, e]
  nlinarith [mul_le_mul_of_nonneg_right h1 hr]

theorem cor_simultaneous_lt_one (r : ℝ) (k : ℕ) (hk : 0 < k) :
    (5 * r - 2 + (1158 / k + 2304 / k ^ 2) * r) / (k + 3) < 1 ↔
      5 * (r - 1) * (k : ℝ) ^ 2 + 1158 * r * k + 2304 * r < (k : ℝ) ^ 3 := by
  have hx0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := hx0.ne'
  have e : 5 * r - 2 + (1158 / k + 2304 / k ^ 2) * r =
      ((5 * r - 2) * (k : ℝ) ^ 2 + 1158 * r * k + 2304 * r) / (k : ℝ) ^ 2 := by
    field_simp
    ring
  rw [div_lt_one (by positivity), e, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem cor_finite_primes (P : Finset ℕ) (hP : P.Nonempty) (hPp : ∀ p ∈ P, p.Prime)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : Network, N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧
      N.HasLeafTerminals ∧ N.fractionalFlowRate ≤ ENNReal.ofReal δ ∧
      ∀ (K : Type u) [Field K],
        ((∃ p ∈ P, CharP K p) →
          N.linearCodingCapacity K = 1 ∧ ∃ m, 0 < m ∧ N.AchievesRate K m m) ∧
        (CharZero K → N.linearCodingCapacity K ≤ ENNReal.ofReal δ) := by
  obtain ⟨N, hN⟩ := thm_simultaneous.{u} P hP hPp
  set k : ℕ := max 2 ⌈1160 * (P.card : ℝ) / δ⌉₊
  have hk : 2 ≤ k := le_max_left _ _
  have hkr : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hr : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hkδ : 1160 * (P.card : ℝ) / k ≤ δ := by
    rw [div_le_iff₀ hkr]
    have hk2 : ⌈1160 * (P.card : ℝ) / δ⌉₊ ≤ k := le_max_right _ _
    have h1 : 1160 * (P.card : ℝ) / δ ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk2)
    rw [div_le_iff₀ hδ] at h1
    linarith
  have hB := (bound_le_div (P.card : ℝ) hr k hk).trans hkδ
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9⟩ := hN k hk
  refine ⟨N k, h1, h2, h3, h4, h9.trans (ENNReal.ofReal_le_ofReal hB), fun K _ =>
    ⟨fun ⟨p, hp, hKp⟩ => ?_, fun hK0 => (h8 K).trans (ENNReal.ofReal_le_ofReal hB)⟩⟩
  have h8k : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
  have hc := Nat.clog_pos (hPp p hp).one_lt (by omega : 2 ≤ k ^ 3)
  exact ⟨(h7 p hp K).1, 2 * Nat.clog p (k ^ 3), by omega, (h7 p hp K).2⟩

theorem cor_finite_primes_vertices (P : Finset ℕ) (hP : P.Nonempty) (hPp : ∀ p ∈ P, p.Prime)
    (δ : ℝ) (hδ : 0 < δ) (M : ℕ) :
    ∃ N : Network, N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧
      N.HasLeafTerminals ∧ M ≤ Fintype.card N.V ∧ N.fractionalFlowRate ≤ ENNReal.ofReal δ ∧
      ∀ (K : Type u) [Field K],
        ((∃ p ∈ P, CharP K p) →
          N.linearCodingCapacity K = 1 ∧ ∃ m, 0 < m ∧ N.AchievesRate K m m) ∧
        (CharZero K → N.linearCodingCapacity K ≤ ENNReal.ofReal δ) := by
  obtain ⟨N, hN⟩ := thm_simultaneous.{u} P hP hPp
  set k : ℕ := max (max 2 ⌈1160 * (P.card : ℝ) / δ⌉₊) M
  have hk : 2 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hkM : M ≤ k := le_max_right _ _
  have hk2 : ⌈1160 * (P.card : ℝ) / δ⌉₊ ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hkr2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkr : (0 : ℝ) < k := by linarith
  have hr : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hkδ : 1160 * (P.card : ℝ) / k ≤ δ := by
    rw [div_le_iff₀ hkr]
    have h1 : 1160 * (P.card : ℝ) / δ ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk2)
    rw [div_le_iff₀ hδ] at h1
    linarith
  have hB := (bound_le_div (P.card : ℝ) hr k hk).trans hkδ
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9⟩ := hN k hk
  have hl : 0 < Real.log k := Real.log_pos (by linarith)
  have hle0 : Real.log k ≤ 6 * (k * Real.log k) := by nlinarith
  have hle : Real.log k ≤ Real.log (Fintype.card (N k).V) := hle0.trans h5
  have hpos : (0 : ℝ) < Fintype.card (N k).V := by
    rcases Nat.eq_zero_or_pos (Fintype.card (N k).V) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero] at hle
      linarith
    · exact_mod_cast h0
  have hV : (k : ℝ) ≤ Fintype.card (N k).V := (Real.log_le_log_iff hkr hpos).mp hle
  have hV' : k ≤ Fintype.card (N k).V := by exact_mod_cast hV
  refine ⟨N k, h1, h2, h3, h4, hkM.trans hV', h9.trans (ENNReal.ofReal_le_ofReal hB),
    fun K _ => ⟨fun ⟨p, hp, hKp⟩ => ?_, fun hK0 => (h8 K).trans (ENNReal.ofReal_le_ofReal hB)⟩⟩
  have h8k : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
  have hc := Nat.clog_pos (hPp p hp).one_lt (by omega : 2 ≤ k ^ 3)
  exact ⟨(h7 p hp K).1, 2 * Nat.clog p (k ^ 3), by omega, (h7 p hp K).2⟩

theorem cor_first_primes : ∀ n : ℕ, 1 ≤ n → ∃ N : Network, N.IsSimple ∧
    N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
    N.fractionalFlowRate ≤ (2 ^ n)⁻¹ ∧
    ∀ (K : Type u) [Field K],
      ((∃ i < n, CharP K (Nat.nth Nat.Prime i)) →
        N.linearCodingCapacity K = 1 ∧ ∃ m, 0 < m ∧ N.AchievesRate K m m) ∧
      (CharZero K → N.linearCodingCapacity K ≤ (2 ^ n)⁻¹) := by
  intro n hn
  have hP : (Finset.image (Nat.nth Nat.Prime) (Finset.range n)).Nonempty :=
    (Finset.nonempty_range_iff.mpr (by omega)).image _
  have hPp : ∀ p ∈ Finset.image (Nat.nth Nat.Prime) (Finset.range n), p.Prime := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.prime_nth_prime i
  have e : ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal ((2 ^ n)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  obtain ⟨N, h1, h2, h3, h4, h5, h6⟩ := cor_finite_primes.{u} _ hP hPp ((2 : ℝ) ^ n)⁻¹
    (by positivity)
  rw [← e] at h5
  refine ⟨N, h1, h2, h3, h4, h5, fun K _ => ⟨fun ⟨i, hi, hK⟩ => (h6 K).1 ⟨Nat.nth Nat.Prime i,
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩, hK⟩, fun hK0 => ?_⟩⟩
  rw [e]
  exact (h6 K).2 hK0

theorem flow_le_one (N : Network) (hleaf : N.HasLeafTerminals) (hcap : ∀ e, N.cap e = 1)
    (i : N.S) : N.fractionalFlowRate ≤ 1 := by
  unfold Network.fractionalFlowRate
  refine iSup_le fun r => iSup_le fun _ => iSup_le fun ⟨f, hf⟩ => ENNReal.ofReal_le_one.mpr ?_
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (hleaf.2.2.2 i).1
  have hsrc : N.netOutflow (f i) (N.src i) = r := by
    rw [hf.2.2 i (N.src i), ite_eq_left_of_eq_true _ _ (eq_self _),
      ite_eq_right_of_eq_false _ _ (eq_false (hleaf.2.2.1 i i)), sub_zero]
  have hzero : ∀ e, e ≠ e₀ → (f i e true - f i e false) *
      ((if (N.ends e).1 = N.src i then 1 else 0) -
        (if (N.ends e).2 = N.src i then 1 else 0) : ℝ) = 0 := by
    intro e he
    have hnot : ¬((N.ends e).1 = N.src i ∨ (N.ends e).2 = N.src i) := by
      intro h
      have hmem : e ∈ Finset.univ.filter
          fun e => (N.ends e).1 = N.src i ∨ (N.ends e).2 = N.src i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact h
      rw [he₀, Finset.mem_singleton] at hmem
      exact he hmem
    obtain ⟨hn1, hn2⟩ := not_or.1 hnot
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2)]
    ring
  have hsum : N.netOutflow (f i) (N.src i) = (f i e₀ true - f i e₀ false) *
      ((if (N.ends e₀).1 = N.src i then 1 else 0) -
        (if (N.ends e₀).2 = N.src i then 1 else 0) : ℝ) := by
    unfold Network.netOutflow
    exact Finset.sum_eq_single e₀ (fun e _ he => hzero e he)
      (fun h => absurd (Finset.mem_univ e₀) h)
  have hcoef : |((if (N.ends e₀).1 = N.src i then 1 else 0) -
      (if (N.ends e₀).2 = N.src i then 1 else 0) : ℝ)| ≤ 1 := by
    split_ifs <;> norm_num
  have hnn := hf.1
  have hle : f i e₀ true + f i e₀ false ≤ 1 := by
    have h1 := hf.2.1 e₀
    rw [hcap e₀, Nat.cast_one] at h1
    refine le_trans ?_ h1
    exact Finset.single_le_sum (f := fun j => f j e₀ true + f j e₀ false)
      (fun j _ => add_nonneg (hnn j e₀ true) (hnn j e₀ false)) (Finset.mem_univ i)
  have hdiff : |f i e₀ true - f i e₀ false| ≤ f i e₀ true + f i e₀ false := by
    rw [abs_le]
    constructor <;> linarith [hnn i e₀ true, hnn i e₀ false]
  have key : |N.netOutflow (f i) (N.src i)| ≤ 1 := by
    rw [hsum, abs_mul]
    calc _ ≤ (f i e₀ true + f i e₀ false) * 1 :=
          mul_le_mul hdiff hcoef (abs_nonneg _) (add_nonneg (hnn i e₀ true) (hnn i e₀ false))
      _ ≤ 1 := by linarith
  have habs := le_abs_self (N.netOutflow (f i) (N.src i))
  rw [hsrc] at habs key
  linarith

theorem cor_simultaneous_degenerate (r : ℝ) (k : ℕ) (hk : 0 < k)
    (h : (k : ℝ) ^ 3 ≤ 5 * (r - 1) * (k : ℝ) ^ 2 + 1158 * r * k + 2304 * r) (N : Network)
    (hleaf : N.HasLeafTerminals) (hcap : ∀ e, N.cap e = 1) (hS : Nonempty N.S) :
    (∀ (K : Type u) [Field K], N.linearCodingCapacity K ≤
      ENNReal.ofReal ((5 * r - 2 + (1158 / k + 2304 / k ^ 2) * r) / (k + 3))) ∧
    N.fractionalFlowRate ≤
      ENNReal.ofReal ((5 * r - 2 + (1158 / k + 2304 / k ^ 2) * r) / (k + 3)) := by
  obtain ⟨i⟩ := hS
  have h1 : (1 : ℝ) ≤ (5 * r - 2 + (1158 / k + 2304 / k ^ 2) * r) / (k + 3) :=
    not_lt.mp fun hlt => absurd ((cor_simultaneous_lt_one r k hk).mp hlt) (not_lt.mpr h)
  have h1' : (1 : ENNReal) ≤
      ENNReal.ofReal ((5 * r - 2 + (1158 / k + 2304 / k ^ 2) * r) / (k + 3)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1
  exact ⟨fun K _ => (N.linearCodingCapacity_le_one (K := K) hleaf hcap i).trans h1',
    (flow_le_one N hleaf hcap i).trans h1'⟩

end P0017Gluing
