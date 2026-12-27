module

public import P0035.Theorems

@[expose] public section

namespace P0035

open Finset Matrix B0088
open scoped ComplexOrder

def excitation (n : ℕ) (k : Fin n) : Fin n → Fin 2 := fun l => if l = k then 1 else 0

noncomputable def excitationVector (n : ℕ) (c : Fin n → ℂ) : (Fin n → Fin 2) → ℂ :=
  fun x => ∑ k, c k * (if x = excitation n k then 1 else 0)

theorem excitation_injective (n : ℕ) : Function.Injective (excitation n) := by
  intro k k' h
  by_contra hne
  have h1 : excitation n k k = excitation n k' k := congrFun h k
  rw [show excitation n k k = 1 from ite_eq_left rfl,
    show excitation n k' k = 0 from ite_eq_right hne] at h1
  exact absurd h1 (by decide)

theorem excitationVector_excitation (n : ℕ) (c : Fin n → ℂ) (k : Fin n) :
    excitationVector n c (excitation n k) = c k := by
  simp only [excitationVector]
  rw [sum_eq_single k (fun b _ hb => by
      rw [ite_eq_right (fun h => hb (excitation_injective n h).symm), mul_zero])
    (fun h => (h (mem_univ _)).elim), ite_eq_left rfl, mul_one]

theorem excitationVector_of_forall_ne (n : ℕ) (c : Fin n → ℂ) {x : Fin n → Fin 2}
    (hx : ∀ k, x ≠ excitation n k) : excitationVector n c x = 0 :=
  sum_eq_zero fun k _ => by rw [ite_eq_right (hx k), mul_zero]

theorem excitation_comp_swap (n : ℕ) (i j k : Fin n) :
    excitation n k ∘ Equiv.swap i j = excitation n (Equiv.swap i j k) := by
  funext l
  simp only [Function.comp_apply, excitation, Equiv.swap_apply_eq_iff]

theorem sum_sq_excitationVector (n : ℕ) (c : Fin n → ℂ) {i j : Fin n} (hij : i ≠ j) :
    ∑ x, ‖excitationVector n c (x ∘ Equiv.swap i j) - excitationVector n c x‖ ^ 2 =
      2 * ‖c i - c j‖ ^ 2 := by
  have h0 : ∀ x ∈ (univ : Finset (Fin n → Fin 2)), x ∉ univ.image (excitation n) →
      ‖excitationVector n c (x ∘ Equiv.swap i j) - excitationVector n c x‖ ^ 2 = 0 := by
    intro x _ hx
    have hx' : ∀ k, x ≠ excitation n k := fun k h =>
      hx (mem_image.mpr ⟨k, mem_univ _, h.symm⟩)
    have hx'' : ∀ k, x ∘ Equiv.swap i j ≠ excitation n k := fun k h => by
      apply hx' (Equiv.swap i j k)
      rw [← excitation_comp_swap, ← h, comp_swap_comp_swap]
    rw [excitationVector_of_forall_ne n c hx', excitationVector_of_forall_ne n c hx'', sub_zero,
      norm_zero]
    norm_num
  calc ∑ x, ‖excitationVector n c (x ∘ Equiv.swap i j) - excitationVector n c x‖ ^ 2
      = ∑ x ∈ univ.image (excitation n),
          ‖excitationVector n c (x ∘ Equiv.swap i j) - excitationVector n c x‖ ^ 2 :=
        (sum_subset (subset_univ _) h0).symm
    _ = ∑ k, ‖excitationVector n c (excitation n k ∘ Equiv.swap i j) -
          excitationVector n c (excitation n k)‖ ^ 2 :=
        sum_image (excitation_injective n).injOn
    _ = ∑ k, ‖c (Equiv.swap i j k) - c k‖ ^ 2 := sum_congr rfl fun k _ => by
        rw [excitation_comp_swap, excitationVector_excitation, excitationVector_excitation]
    _ = ‖c j - c i‖ ^ 2 + ‖c i - c j‖ ^ 2 := by
        rw [Fintype.sum_eq_add i j hij fun k hk => by
          simp [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]]
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    _ = 2 * ‖c i - c j‖ ^ 2 := by
        rw [norm_sub_rev (c j)]
        ring

theorem quadratic_excitationVector (n : ℕ) (w : Fin n → Fin n → ℝ) (c : Fin n → ℂ) :
    star (excitationVector n c) ⬝ᵥ (quantumCutHamiltonian n 2 w *ᵥ excitationVector n c) =
      ((∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        w p.1 p.2 * ‖c p.1 - c p.2‖ ^ 2 : ℝ) : ℂ) := by
  rw [quadratic_quantumCutHamiltonian, Complex.ofReal_inj]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_sq_excitationVector n c (ne_of_lt (mem_filter.mp hp).2)]
  ring

theorem cor_single_excitation (n : ℕ) (hn : 2 ≤ n) (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ w' i j) ∧ (∀ i j, w i j = 0 → w' i j = 0) ∧
      ((univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w' p.1 p.2 ≠ 0).card : ℝ) ≤
        2 ^ 76 * n * Real.log n / ε ^ 2 ∧
      ∀ c : Fin n → ℂ,
        (1 - ε) * ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            w p.1 p.2 * ‖c p.1 - c p.2‖ ^ 2 ≤
          ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            w' p.1 p.2 * ‖c p.1 - c p.2‖ ^ 2 ∧
        ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            w' p.1 p.2 * ‖c p.1 - c p.2‖ ^ 2 ≤
          (1 + ε) * ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            w p.1 p.2 * ‖c p.1 - c p.2‖ ^ 2 := by
  obtain ⟨w', h0, hs, hc, hd⟩ := thm_quantum_cut_sparsifiers n hn w hw ε hε0 hε1
  refine ⟨w', h0, hs, hc, fun c => ?_⟩
  have h1 := (hd 2).1.dotProduct_mulVec_nonneg (excitationVector n c)
  have h2 := (hd 2).2.dotProduct_mulVec_nonneg (excitationVector n c)
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, quadratic_excitationVector,
    quadratic_excitationVector, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.zero_le_real] at h1 h2
  exact ⟨by linarith, by linarith⟩

end P0035
