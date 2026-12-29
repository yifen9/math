module

public import P0017Gluing.Corollaries
public import P0017Gluing.Simultaneous
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.CharP.Basic

public section

universe u

namespace P0017Gluing

open B0073 B0073.Network
open scoped ENNReal

theorem nonempty_session_of_capacity_eq_one {N : Network} {K : Type*} [Field K]
    (h : N.linearCodingCapacity K = 1) : Nonempty N.S := by
  by_contra hS
  rw [not_nonempty_iff] at hS
  have h2 : N.AchievesRate K 2 1 :=
    ⟨[], ⟨fun l₁ t l₂ hl => by simp at hl, fun j => isEmptyElim j.1⟩, fun e => by simp [load]⟩
  have hle : ((2 : ℕ) : ℝ≥0∞) / ((1 : ℕ) : ℝ≥0∞) ≤ N.linearCodingCapacity K := by
    unfold linearCodingCapacity
    exact le_iSup₂_of_le 2 1 (le_iSup₂_of_le one_pos h2 le_rfl)
  rw [h, Nat.cast_one, div_one] at hle
  have h12 : (1 : ℝ≥0∞) < ((2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by norm_num : (1 : ℕ) < 2)
  exact absurd hle (not_le.mpr h12)

theorem cor_finite_primes_degree_three (P : Finset ℕ) (hPp : ∀ p ∈ P, p.Prime)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ X : Network, X.IsSimple ∧ X.underlyingGraph.Connected ∧ (∀ e, X.cap e = 1) ∧
      X.HasLeafTerminals ∧
      (∀ v, (Finset.univ.filter fun e => (X.ends e).1 = v ∨ (X.ends e).2 = v).card ≤ 3) ∧
      X.fractionalFlowRate ≤ ENNReal.ofReal δ ∧
      ∀ (K : Type u) [Field K],
        ((∃ p ∈ P, CharP K p) → X.linearCodingCapacity K = 1 ∧ X.AchievesRate K 1 1) ∧
        (CharZero K → X.linearCodingCapacity K ≤ ENNReal.ofReal δ) := by
  have hP' : (insert 2 P).Nonempty := Finset.insert_nonempty 2 P
  have hPp' : ∀ p ∈ insert 2 P, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact Nat.prime_two
    · exact hPp p hp
  obtain ⟨N, hN⟩ := thm_simultaneous.{u} (insert 2 P) hP' hPp'
  set k : ℕ := max 2 ⌈1160 * ((insert 2 P).card : ℝ) / δ⌉₊
  have hk : 2 ≤ k := le_max_left _ _
  have hkr : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hr : (0 : ℝ) ≤ (insert 2 P).card := Nat.cast_nonneg _
  have hkδ : 1160 * ((insert 2 P).card : ℝ) / k ≤ δ := by
    rw [div_le_iff₀ hkr]
    have hk2 : ⌈1160 * ((insert 2 P).card : ℝ) / δ⌉₊ ≤ k := le_max_right _ _
    have h1 : 1160 * ((insert 2 P).card : ℝ) / δ ≤ k :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hk2)
    rw [div_le_iff₀ hδ] at h1
    linarith
  have hB := (bound_le_div ((insert 2 P).card : ℝ) hr k hk).trans hkδ
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9⟩ := hN k hk
  have hpos : ∀ p ∈ insert 2 P, 0 < 2 * Nat.clog p (k ^ 3) := by
    intro p hp
    have h8k : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
    have := Nat.clog_pos (hPp' p hp).one_lt (by omega : 2 ≤ k ^ 3)
    omega
  have hb : 0 < ∏ p ∈ insert 2 P, 2 * Nat.clog p (k ^ 3) := Finset.prod_pos hpos
  have hS : Nonempty (N k).S :=
    nonempty_session_of_capacity_eq_one
      (h7 2 (Finset.mem_insert_self 2 P) (ULift.{u} (ZMod 2))).1
  obtain ⟨X, hs, hc, hl, hdeg, hconn, -, -, -, -, -, -, hK, hKle, hflow⟩ :=
    cor_simultaneous_degree_three.{u} (N k) (insert 2 P) _ hb h3 h1.1 hS (fun K _ hK => by
      obtain ⟨p, hp, hKp⟩ := hK
      exact ⟨2 * Nat.clog p (k ^ 3), hpos p hp, Finset.dvd_prod_of_mem _ hp, (h7 p hp K).2⟩)
  refine ⟨X, hs, hconn h2, hc, hl, hdeg, hflow.trans (h9.trans (ENNReal.ofReal_le_ofReal hB)),
    fun K _ => ⟨fun ⟨p, hp, hKp⟩ => hK K ⟨p, Finset.mem_insert_of_mem hp, hKp⟩,
      fun hK0 => (hKle K).trans ((h8 K).trans (ENNReal.ofReal_le_ofReal hB))⟩⟩

theorem cor_first_primes_degree_three : ∀ n : ℕ, 1 ≤ n → ∃ X : Network, X.IsSimple ∧
    X.underlyingGraph.Connected ∧ (∀ e, X.cap e = 1) ∧ X.HasLeafTerminals ∧
    (∀ v, (Finset.univ.filter fun e => (X.ends e).1 = v ∨ (X.ends e).2 = v).card ≤ 3) ∧
    X.fractionalFlowRate ≤ (2 ^ n)⁻¹ ∧
    ∀ (K : Type u) [Field K],
      ((∃ i < n, CharP K (Nat.nth Nat.Prime i)) →
        X.linearCodingCapacity K = 1 ∧ X.AchievesRate K 1 1) ∧
      (CharZero K → X.linearCodingCapacity K ≤ (2 ^ n)⁻¹) := by
  intro n _
  have hPp : ∀ p ∈ Finset.image (Nat.nth Nat.Prime) (Finset.range n), p.Prime := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.prime_nth_prime i
  have e : ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal ((2 ^ n)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  obtain ⟨X, h1, h2, h3, h4, h5, h6, h7⟩ :=
    cor_finite_primes_degree_three.{u} _ hPp ((2 : ℝ) ^ n)⁻¹ (by positivity)
  rw [← e] at h6
  refine ⟨X, h1, h2, h3, h4, h5, h6, fun K _ => ⟨fun ⟨i, hi, hK⟩ => (h7 K).1 ⟨Nat.nth Nat.Prime i,
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩, hK⟩, fun hK0 => ?_⟩⟩
  rw [e]
  exact (h7 K).2 hK0

end P0017Gluing
