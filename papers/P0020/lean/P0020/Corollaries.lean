module

public import P0020.Costs

@[expose] public section

namespace P0020

open Matrix B0059.Statements

theorem le_of_four_bounds_all {P B x β cT : ℝ} (hB0 : 0 ≤ B) (hβ0 : 0 ≤ β) (hx1 : x ≤ 1)
    (h3 : P ≤ cT - 3 / 4 * B) (h6 : P ≤ x * B) (h7 : P ≤ (2 * x - 1) * β + (1 - x) * B)
    (h8 : 3844 * x * β ^ 2 ≤ 1600 * β * cT) : P ≤ 23 / 50 * cT := by
  rcases lt_or_ge 0 cT with hcT | hcT
  · exact B0059.le_of_four_bounds hcT hB0 hβ0 hx1 h3 h6 h7 h8
  · linarith

theorem zeroSwap_zeroSwap (d : ℕ) (p : Fin (d + 1) × Fin (d + 1)) :
    zeroSwap d (zeroSwap d p) = p := by
  obtain ⟨a, b⟩ := p
  by_cases h : a ≠ 0 ∧ b ≠ 0
  · have h1 : zeroSwap d (a, b) = (a, b) := by
      unfold zeroSwap
      exact ite_eq_left h
    rw [h1]
    exact h1
  · have h1 : zeroSwap d (a, b) = (b, a) := by
      unfold zeroSwap
      exact ite_eq_right h
    have h2 : zeroSwap d (b, a) = (a, b) := by
      unfold zeroSwap
      exact ite_eq_right fun h' => h ⟨h'.2, h'.1⟩
    rw [h1, h2]

theorem zeroSwapMap_zeroSwapMap (d k : ℕ) (q : TensorIndex d k × TensorIndex d k) :
    B0059.zeroSwapMap d k (B0059.zeroSwapMap d k q) = q := by
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;>
    simp only [B0059.zeroSwapMap, Prod.mk.eta, zeroSwap_zeroSwap]

theorem zeroSwapPower_apply (d k : ℕ) (p q : TensorIndex d k × TensorIndex d k) :
    zeroSwapPower d k p q = if p = B0059.zeroSwapMap d k q then 1 else 0 :=
  congr_fun (congr_fun (B0059.zeroSwapPower_eq d k) p) q

theorem zeroSwapPower_unitary (d k : ℕ) :
    (zeroSwapPower d k)ᴴ * zeroSwapPower d k = 1 ∧
      zeroSwapPower d k * (zeroSwapPower d k)ᴴ = 1 := by
  have hs : (zeroSwapPower d k)ᴴ = zeroSwapPower d k := by
    ext p q
    have e : q = B0059.zeroSwapMap d k p ↔ p = B0059.zeroSwapMap d k q :=
      ⟨fun h => by rw [h, zeroSwapMap_zeroSwapMap], fun h => by rw [h, zeroSwapMap_zeroSwapMap]⟩
    rw [conjTranspose_apply, zeroSwapPower_apply, zeroSwapPower_apply]
    by_cases h : p = B0059.zeroSwapMap d k q
    · rw [ite_eq_left (e.mpr h), ite_eq_left h, star_one]
    · rw [ite_eq_right (fun h' => h (e.mp h')), ite_eq_right h, star_zero]
  have hm : zeroSwapPower d k * zeroSwapPower d k = 1 := by
    ext p q
    rw [Matrix.mul_apply, Finset.sum_eq_single (B0059.zeroSwapMap d k q)]
    · rw [zeroSwapPower_apply, zeroSwapPower_apply,
        ite_eq_left (rfl : B0059.zeroSwapMap d k q = _), mul_one, Matrix.one_apply,
        zeroSwapMap_zeroSwapMap]
    · intro r _ hr
      rw [zeroSwapPower_apply d k r q, ite_eq_right hr, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact ⟨by rw [hs, hm], by rw [hs, hm]⟩

theorem controlledPhase_unitary :
    controlledPhaseᴴ * controlledPhase = 1 ∧ controlledPhase * controlledPhaseᴴ = 1 := by
  have h : ∀ p : Fin 4 × Target, star (phase p.2 p.1) * phase p.2 p.1 = 1 :=
    fun p => B0059.star_phase_mul_self p.2 p.1
  have h' : ∀ p : Fin 4 × Target, phase p.2 p.1 * star (phase p.2 p.1) = 1 := fun p => by
    rw [mul_comm]
    exact h p
  rw [controlledPhase, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact ⟨by simp only [Pi.star_apply, h, diagonal_one],
    by simp only [Pi.star_apply, h', diagonal_one]⟩

end P0020
