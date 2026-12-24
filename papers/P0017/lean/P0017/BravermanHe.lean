module

public import P0017.Girth

public section

universe u

namespace P0017

open B0073 B0073.BravermanHe
open scoped ENNReal NNReal

theorem cor_braverman_he_vertices : Fintype.card BravermanHe.network.V = 182 :=
  Fintype.card_fin 182

theorem cor_braverman_he_edges : Fintype.card BravermanHe.network.E = 735 :=
  card_edges

theorem cor_braverman_he_sessions : Fintype.card BravermanHe.network.S = 157 :=
  card_sessions

theorem cor_braverman_he_cap (e : BravermanHe.network.E) : BravermanHe.network.cap e = 1 :=
  rfl

theorem cor_braverman_he_cap_sum : ∑ e, BravermanHe.network.cap e = 735 := by
  calc ∑ e, BravermanHe.network.cap e = ∑ _e : BravermanHe.network.E, 1 := rfl
    _ = 735 := by rw [Finset.sum_const, Finset.card_univ, card_edges, smul_eq_mul, mul_one]

theorem cor_braverman_he_girth_ge :
    ∀ (n : ℕ) (c : Fin (n + 1) → BravermanHe.network.E ⊕ BravermanHe.network.S)
      (v : Fin (n + 1) → BravermanHe.network.V),
      B0073.IsCycle BravermanHe.network.augmentedEnds c v → 6 ≤ n + 1 :=
  cycle_length_ge_six

def hexagonArcs : Fin (5 + 1) → BravermanHe.network.E ⊕ BravermanHe.network.S :=
  ![Sum.inl (⟨0, by decide⟩ : {q : Fin 910 // q.val ∉ deleted}),
    Sum.inl (⟨101, by decide⟩ : {q : Fin 910 // q.val ∉ deleted}),
    Sum.inl (⟨100, by decide⟩ : {q : Fin 910 // q.val ∉ deleted}),
    Sum.inl (⟨10, by decide⟩ : {q : Fin 910 // q.val ∉ deleted}),
    Sum.inl (⟨11, by decide⟩ : {q : Fin 910 // q.val ∉ deleted}),
    Sum.inl (⟨1, by decide⟩ : {q : Fin 910 // q.val ∉ deleted})]

def hexagonVertices : Fin (5 + 1) → BravermanHe.network.V :=
  (![0, 92, 10, 91, 1, 101] : Fin 6 → Fin 182)

theorem isCycle_hexagon :
    B0073.IsCycle BravermanHe.network.augmentedEnds hexagonArcs hexagonVertices := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem cor_braverman_he_girth :
    (∀ (n : ℕ) (c : Fin (n + 1) → BravermanHe.network.E ⊕ BravermanHe.network.S)
      (v : Fin (n + 1) → BravermanHe.network.V),
      B0073.IsCycle BravermanHe.network.augmentedEnds c v → 6 ≤ n + 1) ∧
    ∃ (c : Fin (5 + 1) → BravermanHe.network.E ⊕ BravermanHe.network.S)
      (v : Fin (5 + 1) → BravermanHe.network.V),
      B0073.IsCycle BravermanHe.network.augmentedEnds c v :=
  ⟨cycle_length_ge_six, hexagonArcs, hexagonVertices, isCycle_hexagon⟩

theorem ratio_eq_coe : (147 / 157 : ℝ≥0∞) = (((147 : ℝ≥0) / 157 : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num)]
  simp

theorem cor_braverman_he_capacity (K : Type u) [Field K] [CharZero K] :
    BravermanHe.network.linearCodingCapacity K ≤ 147 / 157 := by
  unfold Network.linearCodingCapacity
  refine iSup_le fun k => iSup_le fun n => iSup_le fun hn => iSup_le fun h => ?_
  have h1 := cor_girth_rate BravermanHe.network K 6 cycle_length_ge_six h
  rw [cor_braverman_he_cap_sum, card_sessions] at h1
  have h2 : k * 157 ≤ 147 * n := by omega
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : (k : ℝ≥0∞) / n = (((k : ℝ≥0) / n : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div hn']
    simp
  rw [e1, ratio_eq_coe, ENNReal.coe_le_coe, div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast h2

theorem cor_braverman_he_char_three (K : Type*) [Field K] [CharP K 3] :
    BravermanHe.network.AchievesRate K 2 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact BravermanHe.network.achievesRate_of_basis
    (Module.finBasisOfFinrankEq (ZMod 3) (GaloisField 3 2) (GaloisField.finrank 3 (by norm_num)))
    thm_braverman_he_code K

theorem cor_braverman_he_capacity_char_three (K : Type*) [Field K] [CharP K 3] :
    1 ≤ BravermanHe.network.linearCodingCapacity K := by
  unfold Network.linearCodingCapacity
  refine le_iSup₂_of_le 2 2 (le_iSup₂_of_le (by norm_num) (cor_braverman_he_char_three K) ?_)
  rw [ENNReal.div_self (Nat.cast_ne_zero.mpr (by norm_num)) (ENNReal.natCast_ne_top 2)]

theorem cor_braverman_he_separation (K L : Type u) [Field K] [CharP K 3] [Field L]
    [CharZero L] :
    BravermanHe.network.linearCodingCapacity L ≤ 147 / 157 ∧
      (147 / 157 : ℝ≥0∞) < 1 ∧ 1 ≤ BravermanHe.network.linearCodingCapacity K := by
  refine ⟨cor_braverman_he_capacity L, ?_, cor_braverman_he_capacity_char_three K⟩
  rw [ratio_eq_coe, ENNReal.coe_lt_one_iff, div_lt_one (by norm_num)]
  norm_num

end P0017
