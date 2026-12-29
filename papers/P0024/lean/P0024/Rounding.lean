module

public import P0024.Theorems

@[expose] public section

namespace P0024

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0061

theorem abs_integral_sub_min_le_one {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc 0 1))
    (hanti : AntitoneOn b (Set.Icc 0 1)) (h0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b u)
    (h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, b u ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |(∫ u in (0 : ℝ)..s, b u) - min s (∫ u in (0 : ℝ)..1, b u)| ≤
      ∫ u in (0 : ℝ)..1, b u * (1 - b u) := by
  have hII : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Set.Icc 0 1) → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∀ y ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable φ MeasureTheory.volume x y :=
    fun hφ x hx y hy => (hφ.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have hc1 : ContinuousOn (fun u => 1 - b u) (Set.Icc 0 1) := continuousOn_const.sub hb
  have hcb : ContinuousOn (fun u => b u * (1 - b u)) (Set.Icc 0 1) := hb.mul hc1
  have hcc : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) := continuousOn_const
  have hI0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have hIs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, hs1⟩
  have hβ0 : 0 ≤ b s := h0 s hIs
  have hβ1 : b s ≤ 1 := h1 s hIs
  have hX : (∫ u in (0 : ℝ)..s, (1 - b u)) = s - ∫ u in (0 : ℝ)..s, b u := by
    rw [intervalIntegral.integral_sub (hII hcc 0 hI0 s hIs) (hII hb 0 hI0 s hIs),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  have hY : (∫ u in s..1, b u) = (∫ u in (0 : ℝ)..1, b u) - ∫ u in (0 : ℝ)..s, b u :=
    (intervalIntegral.integral_interval_sub_left (hII hb 0 hI0 1 hI1) (hII hb 0 hI0 s hIs)).symm
  have hsplit : (∫ u in (0 : ℝ)..1, b u * (1 - b u)) =
      (∫ u in (0 : ℝ)..s, b u * (1 - b u)) + ∫ u in s..1, b u * (1 - b u) :=
    (intervalIntegral.integral_add_adjacent_intervals (hII hcb 0 hI0 s hIs)
      (hII hcb s hIs 1 hI1)).symm
  have hL : b s * ∫ u in (0 : ℝ)..s, (1 - b u) ≤ ∫ u in (0 : ℝ)..s, b u * (1 - b u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs0 ((hII hc1 0 hI0 s hIs).const_mul (b s))
      (hII hcb 0 hI0 s hIs) fun u hu => ?_
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hs1⟩
    have hbu : b s ≤ b u := hanti hu' hIs hu.2
    have hb1 := h1 u hu'
    nlinarith
  have hR : (1 - b s) * ∫ u in s..1, b u ≤ ∫ u in s..1, b u * (1 - b u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs1 ((hII hb s hIs 1 hI1).const_mul (1 - b s))
      (hII hcb s hIs 1 hI1) fun u hu => ?_
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.trans hu.1, hu.2⟩
    have hbu : b u ≤ b s := hanti hIs hu' hu.1
    have hb0 := h0 u hu'
    nlinarith
  have hXn : 0 ≤ ∫ u in (0 : ℝ)..s, (1 - b u) :=
    intervalIntegral.integral_nonneg hs0 fun u hu => sub_nonneg.mpr (h1 u ⟨hu.1, hu.2.trans hs1⟩)
  have hYn : 0 ≤ ∫ u in s..1, b u :=
    intervalIntegral.integral_nonneg hs1 fun u hu => h0 u ⟨hs0.trans hu.1, hu.2⟩
  rw [hsplit]
  rw [hX] at hL hXn
  rw [hY] at hR hYn
  rcases le_total s (∫ u in (0 : ℝ)..1, b u) with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ1) (show (0 : ℝ) ≤
      ((∫ u in (0 : ℝ)..1, b u) - ∫ u in (0 : ℝ)..s, b u) - (s - ∫ u in (0 : ℝ)..s, b u) by
        linarith)]
  · rw [min_eq_right h, abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg hβ0 (show (0 : ℝ) ≤
      (s - ∫ u in (0 : ℝ)..s, b u) - ((∫ u in (0 : ℝ)..1, b u) - ∫ u in (0 : ℝ)..s, b u) by
        linarith)]

end P0024
