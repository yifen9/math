module

public import B0139.Polarization.Frozen
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

namespace P0024Polar

open Finset Real Matrix B0061 B0139

section Scalar

theorem negMulLog_scale (s u : ℝ) :
    negMulLog (s * u) + negMulLog (s * (1 - u)) - negMulLog s = s * binEntropy u := by
  rw [negMulLog_mul, negMulLog_mul, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

theorem two_mul_log_two_le_binEntropy {u : ℝ} (hu0 : 0 ≤ u) (hu : 2 * u ≤ 1) :
    2 * u * Real.log 2 ≤ binEntropy u := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (2⁻¹ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hc := strictConcave_binEntropy.concaveOn.2 h0 h1
    (show (0 : ℝ) ≤ 1 - 2 * u by linarith) (show (0 : ℝ) ≤ 2 * u by linarith) (by ring)
  simp only [smul_eq_mul, binEntropy_zero, binEntropy_two_inv, mul_zero, zero_add] at hc
  have e : 2 * u * 2⁻¹ = u := by ring
  rw [e] at hc
  exact hc

theorem log_two_mul_two_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.log 2 * (2 * a) ≤ negMulLog a + negMulLog b - negMulLog (a + b) := by
  rcases ha.eq_or_lt with h0 | h0
  · subst h0
    simp
  have hs : 0 < a + b := by linarith
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = a / (a + b) := ⟨_, rfl⟩
  have ha' : a = (a + b) * u := by
    rw [hu_def, mul_div_assoc', eq_div_iff hs.ne', mul_comm]
  have hb' : b = (a + b) * (1 - u) := by
    rw [mul_one_sub, ← ha']
    ring
  have hu0 : 0 ≤ u := by
    rw [hu_def]
    exact div_nonneg ha hs.le
  have hu2 : 2 * u ≤ 1 := by
    rw [hu_def, ← mul_div_assoc, div_le_one hs]
    linarith
  have hent : negMulLog a + negMulLog b - negMulLog (a + b) = (a + b) * binEntropy u := by
    have h := negMulLog_scale (a + b) u
    rw [← ha', ← hb'] at h
    exact h
  rw [hent]
  have hk := two_mul_log_two_le_binEntropy hu0 hu2
  have hl : (a + b) * (2 * u * Real.log 2) = Real.log 2 * (2 * ((a + b) * u)) := by ring
  rw [← ha'] at hl
  rw [← hl]
  exact mul_le_mul_of_nonneg_left hk hs.le

theorem log_two_mul_two_min_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log 2 * (2 * min a b) ≤ negMulLog a + negMulLog b - negMulLog (a + b) := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab]
    exact log_two_mul_two_le_of_le ha hab
  · rw [min_eq_right hab]
    have := log_two_mul_two_le_of_le hb hab
    rw [add_comm b a] at this
    linarith

theorem log_two_mul_two_sum_min_le {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (u : Ω → ZMod 2) (O : Ω → β) :
    Real.log 2 * (2 * ∑ o, min (law P (fun ω => (u ω, O ω)) (0, o))
        (law P (fun ω => (u ω, O ω)) (1, o))) ≤
      entropyNats P (fun ω => (u ω, O ω)) - entropyNats P O := by
  have hO : ∀ o, law P O o =
      law P (fun ω => (u ω, O ω)) (0, o) + law P (fun ω => (u ω, O ω)) (1, o) := fun o => by
    rw [← sum_zmod_two (fun a => law P (fun ω => (u ω, O ω)) (a, o)), sum_law_fst]
  unfold entropyNats
  rw [Fintype.sum_prod_type, sum_zmod_two, ← sum_add_distrib, mul_sum, mul_sum,
    ← sum_sub_distrib]
  refine sum_le_sum fun o _ => ?_
  rw [hO]
  exact log_two_mul_two_min_le (law_nonneg hP _ _) (law_nonneg hP _ _)

end Scalar

section Frozen

variable {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {N : ℕ}

theorem two_mul_bitError_le_grad (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴)
    {B : Matrix (Fin N) (Fin N) (ZMod 2)} (hB : IsUnit B) {F : Finset (Fin N)} {i : Fin N}
    (hi : i ∉ F) :
    2 * bitError C B F i ≤
      grad (outputEntropy (p := 2) (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) B) i F := by
  rw [← condEntropy_eq_grad, B0139.Statements.condEntropy, entropy_eq_entropyNats,
    entropy_eq_entropyNats, ← sub_div, bitError_eq_sum_min C hB hi]
  have hP := isLaw_prodLaw fun _ : Fin N => isLaw_uniformSource C
  have h := log_two_mul_two_sum_min_le hP.1
    (fun ω : Fin N → ZMod 2 × 𝒴 => (B *ᵥ fun l => (ω l).1) i)
    (fun ω => ((fun l : ↥(F.erase i) => (B *ᵥ fun l => (ω l).1) l), fun l => (ω l).2))
  simp only [Fintype.sum_prod_type, law_eq_jointOutputLaw] at h
  have hl : (0 : ℝ) < Real.log ((2 : ℕ) : ℝ) := by
    push_cast
    exact Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl]
  push_cast at h ⊢
  linarith

theorem cor_frozen_values (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴)
    {B : Matrix (Fin N) (Fin N) (ZMod 2)} (hB : IsUnit B) {F : Finset (Fin N)} {i : Fin N}
    (hi : i ∉ F) :
    bitError C B F i ≤
      grad (outputEntropy (p := 2) (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) B) i F / 2 := by
  have h := two_mul_bitError_le_grad C hB hi
  linarith

end Frozen

end P0024Polar
