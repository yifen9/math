module

public import P0020Product.Theorems

@[expose] public section

namespace P0020Product

open B0076 B0076.Statements
open B0059.Statements (Op IsLOStar IsLOCCChannel)
open scoped ENNReal

theorem cor_cost_order {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Op (A × B)) :
    cost IsLOStar N ≤ cost IsSignedLO N ∧ cost IsSEPStar N ≤ cost IsLOCCChannel N :=
  ⟨cost_mono (fun _ hG => isLOStar_of_isSignedLO hG) N,
    cost_mono (fun _ hG => B0059.IsLOCCChannel.isSEPStar hG) N⟩

theorem cor_min_bound {A B A' B' : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Nonempty B] [Fintype A'] [Fintype B'] (N : Map (A × B) (A' × B')) :
    cost IsSignedLO N ≤ min ((Fintype.card A : ℝ≥0∞) * Fintype.card B)
      (16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B)) * cost IsSEPStar N := by
  rcases le_total ((Fintype.card A : ℝ≥0∞) * Fintype.card B)
      (16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B)) with h | h
  · rw [min_eq_left h]
    exact thm_product_cost_elementary A B A' B' N
  · rw [min_eq_right h]
    exact thm_product_cost_bound A B A' B' N

theorem cor_min_bound_locc {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Nonempty B] (N : Op (A × B)) :
    cost IsLOStar N ≤ min ((Fintype.card A : ℝ≥0∞) * Fintype.card B)
      (16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B)) * cost IsLOCCChannel N := by
  have h := cor_cost_order N
  refine h.1.trans ((cor_min_bound (A' := A) (B' := B) N).trans ?_)
  exact mul_le_mul_of_nonneg_left h.2 zero_le

theorem cor_equal_dim {A B A' B' : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Nonempty B] [Fintype A'] [Fintype B'] (n : ℕ) (hA : Fintype.card A = n)
    (hB : Fintype.card B = n) (N : Map (A × B) (A' × B')) :
    cost IsSignedLO N ≤ min ((n : ℝ≥0∞) ^ 2) (32 * n) * cost IsSEPStar N := by
  have h := cor_min_bound N
  rw [hA, hB] at h
  calc cost IsSignedLO N
      ≤ min ((n : ℝ≥0∞) * n) (16 * ((n : ℝ≥0∞) + n)) * cost IsSEPStar N := h
    _ = min ((n : ℝ≥0∞) ^ 2) (32 * n) * cost IsSEPStar N := by
        rw [sq, show (16 : ℝ≥0∞) * (n + n) = 32 * n by ring]

theorem cor_bound_comparison (a b : ℕ) :
    (16 * (a + b) < a * b → 17 ≤ a ∧ 17 ≤ b) ∧ (32 * a < a ^ 2 ↔ 33 ≤ a) := by
  refine ⟨fun h => ⟨?_, ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra ha
    have e := mul_le_mul_of_nonneg_right (show a ≤ 16 by omega) (Nat.zero_le b)
    linarith
  · by_contra hb
    have e := mul_le_mul_of_nonneg_left (show b ≤ 16 by omega) (Nat.zero_le a)
    linarith
  · by_contra ha
    have e := mul_le_mul_of_nonneg_right (show a ≤ 32 by omega) (Nat.zero_le a)
    nlinarith
  · have e := mul_le_mul_of_nonneg_right h (Nat.zero_le a)
    nlinarith

theorem map_zero_of_isSEPStar {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [Fintype B'] {G : Map (A × B) (A' × B')} (hG : IsSEPStar G) :
    G 0 = 0 := by
  obtain ⟨_, _, _, _, -, -, h⟩ := hG
  refine (h 0).unique ?_
  convert hasSum_zero using 1
  funext i
  simp

theorem map_zero_of_isSignedLO {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [Fintype B'] {G : Map (A × B) (A' × B')} (hG : IsSignedLO G) :
    G 0 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, h⟩ := hG
  rw [h 0]
  simp

theorem map_zero_of_isLOStar {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {G : Op (A × B)} (hG : IsLOStar G) : G 0 = 0 := by
  obtain ⟨_, _, _, _, _, -, -, -, h⟩ := hG
  refine (h 0).unique ?_
  convert hasSum_zero using 1
  funext p
  simp

theorem cost_eq_top_of_map_zero {ι κ : Type} {S : Map ι κ → Prop} (hS : ∀ G, S G → G 0 = 0)
    {N : Map ι κ} (hN : N 0 ≠ 0) : cost S N = ⊤ := by
  unfold cost
  refine top_le_iff.mp (le_iInf fun _ => le_iInf fun _ => le_iInf fun G => le_iInf fun h => ?_)
  refine absurd ?_ hN
  rw [h.2 0]
  exact Finset.sum_eq_zero fun t _ => by rw [hS _ (h.1 t), smul_zero]

theorem cor_cost_top {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [Fintype B'] (N : Map (A × B) (A' × B')) (hN : N 0 ≠ 0) :
    cost IsSEPStar N = ⊤ ∧ cost IsSignedLO N = ⊤ :=
  ⟨cost_eq_top_of_map_zero (fun _ hG => map_zero_of_isSEPStar hG) hN,
    cost_eq_top_of_map_zero (fun _ hG => map_zero_of_isSignedLO hG) hN⟩

theorem cor_cost_top_square {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Op (A × B)) (hN : N 0 ≠ 0) :
    cost IsLOCCChannel N = ⊤ ∧ cost IsLOStar N = ⊤ :=
  ⟨cost_eq_top_of_map_zero (fun G hG => map_zero_of_isSEPStar (A' := A) (B' := B) (G := G)
      (B0059.IsLOCCChannel.isSEPStar hG)) hN,
    cost_eq_top_of_map_zero (fun _ hG => map_zero_of_isLOStar hG) hN⟩

noncomputable def maxCostRatio (A B : Type) [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] : ℝ≥0∞ :=
  ⨆ (N : Op (A × B)) (_ : cost IsLOCCChannel N ≠ 0) (_ : cost IsLOCCChannel N ≠ ⊤),
    cost IsLOStar N / cost IsLOCCChannel N

theorem maxCostRatio_le (A B : Type) [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Nonempty B] :
    maxCostRatio A B ≤ 16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B) := by
  unfold maxCostRatio
  refine iSup_le fun N => iSup_le fun _ => iSup_le fun _ => ?_
  exact ENNReal.div_le_of_le_mul (thm_local_cost_ratio.1 A B N)

end P0020Product
