module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace P0019

open Filter Topology

theorem sum_range_add_one_mul_two (n : ℕ) :
    (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

theorem card_sigma_Iic_fin (n : ℕ) :
    (Finset.univ.sigma fun b : Fin n => Finset.Iic b).card = n * (n + 1) / 2 := by
  have h1 : (Finset.univ.sigma fun b : Fin n => Finset.Iic b).card =
      ∑ i ∈ Finset.range n, (i + 1) := by
    rw [Finset.card_sigma, ← Fin.sum_univ_eq_sum_range (fun i => i + 1) n]
    exact Finset.sum_congr rfl fun b _ => by simp
  rw [h1]
  exact (Nat.div_eq_of_eq_mul_left (by norm_num) (sum_range_add_one_mul_two n).symm).symm

theorem card_interval_le (n : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) =>
      ∃ a b : Fin (n + 1), ∀ i : Fin n, i ∈ S ↔ a.val ≤ i.val ∧ i.val < b.val)).card ≤
      n * (n + 1) / 2 + 1 := by
  have hsub : Finset.univ.filter (fun S : Finset (Fin n) =>
      ∃ a b : Fin (n + 1), ∀ i : Fin n, i ∈ S ↔ a.val ≤ i.val ∧ i.val < b.val) ⊆
      insert ∅ ((Finset.univ.sigma fun b : Fin n => Finset.Iic b).image
        fun p => Finset.Icc p.2 p.1) := by
    intro S hS
    obtain ⟨a, b, hab⟩ := (Finset.mem_filter.mp hS).2
    by_cases h0 : S = ∅
    · rw [h0]
      exact Finset.mem_insert_self _ _
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have hi' := (hab i).1 hi
    obtain ⟨lo, hlo⟩ : ∃ lo : Fin n, lo.val = a.val :=
      ⟨⟨a.val, lt_of_le_of_lt hi'.1 i.isLt⟩, rfl⟩
    obtain ⟨hi2, hhi⟩ : ∃ h : Fin n, h.val = b.val - 1 :=
      ⟨⟨b.val - 1, lt_of_lt_of_le (Nat.sub_lt (by omega) Nat.one_pos)
        (Nat.le_of_lt_succ b.isLt)⟩, rfl⟩
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨hi2, lo⟩, ?_, ?_⟩)
    · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_Iic.mpr (Fin.le_iff_val_le_val.mpr (by omega) : lo ≤ hi2)⟩
    · ext j
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val, hab j]
      constructor
      · intro h
        exact ⟨by omega, by omega⟩
      · intro h
        exact ⟨by omega, by omega⟩
  calc _ ≤ (insert ∅ ((Finset.univ.sigma fun b : Fin n => Finset.Iic b).image
        fun p => Finset.Icc p.2 p.1)).card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ.sigma fun b : Fin n => Finset.Iic b).image
        fun p => Finset.Icc p.2 p.1).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.univ.sigma fun b : Fin n => Finset.Iic b).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ = n * (n + 1) / 2 + 1 := by rw [card_sigma_Iic_fin]

theorem one_sub_le_div_of_card (n X Y : ℕ) (hX : X ≤ n * (n + 1) / 2 + 1)
    (hXY : X + Y = 2 ^ n) :
    1 - ((n : ℝ) ^ 2 / 2 ^ n / 2 + (n : ℝ) ^ 1 / 2 ^ n / 2 + (n : ℝ) ^ 0 / 2 ^ n) ≤
      (Y : ℝ) / 2 ^ n := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hX2 : 2 * X ≤ n * (n + 1) + 2 := by omega
  have hXr : (2 : ℝ) * X ≤ n * (n + 1) + 2 := by exact_mod_cast hX2
  have hY : (Y : ℝ) = 2 ^ n - X := by
    have h : ((X + Y : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by rw [hXY]
    push_cast at h
    linarith
  rw [hY, sub_div, div_self hp.ne']
  have key : (n : ℝ) ^ 2 / 2 ^ n / 2 + (n : ℝ) ^ 1 / 2 ^ n / 2 + (n : ℝ) ^ 0 / 2 ^ n =
      ((n : ℝ) ^ 2 + n + 2) / 2 / 2 ^ n := by ring
  rw [key]
  have hle : (X : ℝ) ≤ ((n : ℝ) ^ 2 + n + 2) / 2 := by nlinarith
  have h := div_le_div_of_nonneg_right hle hp.le
  linarith

theorem div_le_one_of_card (n X Y : ℕ) (hXY : X + Y = 2 ^ n) : (Y : ℝ) / 2 ^ n ≤ 1 := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ hp, one_mul]
  have h : Y ≤ 2 ^ n := by omega
  exact_mod_cast h

theorem tendsto_card_not_interval :
    Tendsto (fun n : ℕ => ((Finset.univ.filter (fun S : Finset (Fin n) =>
      ¬ ∃ a b : Fin (n + 1), ∀ i : Fin n, i ∈ S ↔ a.val ≤ i.val ∧ i.val < b.val)).card : ℝ) /
        2 ^ n) atTop (𝓝 1) := by
  have h2 := tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two : (1 : ℝ) < 2)
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1 : ℝ) < 2)
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two : (1 : ℝ) < 2)
  have hlow := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
    (((h2.div_const 2).add (h1.div_const 2)).add h0)
  rw [show (1 : ℝ) - (0 / 2 + 0 / 2 + 0) = 1 by norm_num] at hlow
  have hcard : ∀ n : ℕ, (Finset.univ.filter (fun S : Finset (Fin n) =>
      ∃ a b : Fin (n + 1), ∀ i : Fin n, i ∈ S ↔ a.val ≤ i.val ∧ i.val < b.val)).card +
      (Finset.univ.filter (fun S : Finset (Fin n) =>
      ¬ ∃ a b : Fin (n + 1), ∀ i : Fin n, i ∈ S ↔ a.val ≤ i.val ∧ i.val < b.val)).card =
      2 ^ n := by
    intro n
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro n
    exact one_sub_le_div_of_card n _ _ (card_interval_le n) (hcard n)
  · intro n
    exact div_le_one_of_card n _ _ (hcard n)

end P0019
