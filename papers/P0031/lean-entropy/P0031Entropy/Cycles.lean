module

public import B0139.Sofic.Main

@[expose] public section

namespace P0031

open Finset Real B0139 B0139.Statements

variable {n : ℕ}

theorem bits_add_add_cancel (a x : Fin n → Fin 2) : a + x + x = a := by
  rw [add_assoc, bits_add_self, add_zero]

theorem permuteCoords_add_self_eq_iff (γ : Equiv.Perm (Fin n)) (x x' : Fin n → Fin 2) :
    permuteCoords γ x' + x' = permuteCoords γ x + x ↔
      permuteCoords γ (x' + x) = x' + x := by
  have key : ∀ a b c d : Fin 2, a + b = c + d ↔ a + c = b + d := by decide
  constructor
  · intro h
    funext j
    have h1 : x' (γ.symm j) + x' j = x (γ.symm j) + x j := congrFun h j
    show x' (γ.symm j) + x (γ.symm j) = x' j + x j
    exact (key _ _ _ _).mp h1
  · intro h
    funext j
    have h1 : x' (γ.symm j) + x (γ.symm j) = x' j + x j := congrFun h j
    show x' (γ.symm j) + x' j = x (γ.symm j) + x j
    exact (key _ _ _ _).mpr h1

theorem law_permuteCoords_add_self (γ : Equiv.Perm (Fin n)) (x : Fin n → Fin 2) :
    law (uniformLaw n) (fun x => permuteCoords γ x + x) (permuteCoords γ x + x) =
      (univ.filter fun z : Fin n → Fin 2 => permuteCoords γ z = z).card / 2 ^ n := by
  have e : (univ.filter fun x' : Fin n → Fin 2 =>
      permuteCoords γ x' + x' = permuteCoords γ x + x) =
      (univ.filter fun z : Fin n → Fin 2 => permuteCoords γ z = z).image (fun z => z + x) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    rw [permuteCoords_add_self_eq_iff]
    constructor
    · intro h
      exact ⟨y + x, h, bits_add_add_cancel y x⟩
    · rintro ⟨z, hz, rfl⟩
      rw [bits_add_add_cancel]
      exact hz
  show ∑ ω ∈ univ.filter (fun x' : Fin n → Fin 2 =>
    permuteCoords γ x' + x' = permuteCoords γ x + x), (1 : ℝ) / 2 ^ n = _
  rw [sum_const, nsmul_eq_mul, e, card_image_of_injective _ (add_left_injective x)]
  ring

theorem card_fixedBits (γ : Equiv.Perm (Fin n)) :
    (univ.filter fun z : Fin n → Fin 2 => permuteCoords γ z = z).card =
      2 ^ Nat.card (Quotient (Equiv.Perm.SameCycle.setoid γ)) := by
  have hinv : ∀ z : Fin n → Fin 2, permuteCoords γ z = z →
      ∀ i : ℤ, ∀ a, z ((γ ^ i) a) = z a := by
    intro z hz
    have h1 : ∀ a, z (γ a) = z a := by
      intro a
      have h : z (γ.symm (γ a)) = z (γ a) := congrFun hz (γ a)
      rw [Equiv.symm_apply_apply] at h
      exact h.symm
    have h2 : ∀ a, z (γ⁻¹ a) = z a := by
      intro a
      have h := h1 (γ.symm a)
      rw [Equiv.apply_symm_apply] at h
      rw [Equiv.Perm.inv_def]
      exact h.symm
    intro i
    induction i using Int.induction_on with
    | zero =>
      intro a
      rw [zpow_zero, Equiv.Perm.one_apply]
    | succ k ih =>
      intro a
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h1]
    | pred k ih =>
      intro a
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, h2]
  let e : {z : Fin n → Fin 2 // permuteCoords γ z = z} ≃
      (Quotient (Equiv.Perm.SameCycle.setoid γ) → Fin 2) :=
    { toFun := fun z => Quotient.lift z.1 fun a b h => by
        obtain ⟨i, hi⟩ := h
        rw [← hi]
        exact (hinv z.1 z.2 i a).symm
      invFun := fun g => ⟨fun j => g (Quotient.mk _ j), by
        funext j
        show g (Quotient.mk _ (γ.symm j)) = g (Quotient.mk _ j)
        exact congrArg g (Quotient.sound
          (Equiv.Perm.sameCycle_symm_apply_left.mpr (Equiv.Perm.SameCycle.refl γ j)))⟩
      left_inv := fun z => Subtype.ext rfl
      right_inv := fun g => funext fun q => Quotient.inductionOn q fun _ => rfl }
  have hc : (univ.filter fun z : Fin n → Fin 2 => permuteCoords γ z = z).card =
      Nat.card {z : Fin n → Fin 2 // permuteCoords γ z = z} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hc, Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 2),
    Fintype.card_fin]

theorem permEntropy_eq_cycles (α β : Equiv.Perm (Fin n)) :
    permEntropy α β =
      ((n : ℝ) - Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (β⁻¹ * α)))) * log 2 := by
  rw [permEntropy_eq, entropyNats_of_law_eq (isLaw_uniformLaw n)
    (fun x => permuteCoords (β⁻¹ * α) x + x)
    ((2 : ℝ) ^ Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (β⁻¹ * α))) / 2 ^ n)
    fun x _ => by
      refine (law_permuteCoords_add_self (β⁻¹ * α) x).trans ?_
      rw [card_fixedBits]
      norm_cast]
  rw [log_div (by positivity) (by positivity), log_pow, log_pow]
  ring

theorem card_moved_add_two_mul_le (γ : Equiv.Perm (Fin n)) :
    (univ.filter fun i => γ i ≠ i).card +
      2 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid γ)) ≤ 2 * n := by
  classical
  set M := univ.filter fun i => γ i ≠ i with hM
  set F := univ.filter fun i => γ i = i with hF
  have hFM : F.card + M.card = n := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => γ i = i)
    rw [card_univ, Fintype.card_fin] at h
    exact h
  have hcov : (univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid γ))) ⊆
      F.image (Quotient.mk _) ∪ M.image (Quotient.mk _) := by
    intro q _
    obtain ⟨i, rfl⟩ := Quotient.mk_surjective q
    by_cases hi : γ i = i
    · exact mem_union_left _ (mem_image_of_mem _ (by simp [hF, hi]))
    · exact mem_union_right _ (mem_image_of_mem _ (by simp [hM, hi]))
  have hc1 := (card_le_card hcov).trans (card_union_le _ _)
  have hc2 : (F.image (Quotient.mk (Equiv.Perm.SameCycle.setoid γ))).card ≤ F.card :=
    card_image_le
  have hc3 : 2 * (M.image (Quotient.mk (Equiv.Perm.SameCycle.setoid γ))).card ≤ M.card := by
    refine mul_card_image_le_card M 2 fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    have haM : γ a ≠ a := (mem_filter.mp ha).2
    have hγa : γ a ∈ M := by
      refine mem_filter.mpr ⟨mem_univ _, fun h => haM (γ.injective h)⟩
    have hsub : ({a, γ a} : Finset (Fin n)) ⊆
        M.filter fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid γ) x =
          Quotient.mk (Equiv.Perm.SameCycle.setoid γ) a := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨ha, rfl⟩
      · rw [mem_singleton.mp hx]
        exact mem_filter.mpr ⟨hγa, Quotient.sound
          (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl γ a))⟩
    have h2 : ({a, γ a} : Finset (Fin n)).card = 2 := card_pair_eq_two_iff.mpr (Ne.symm haM)
    rw [← h2]
    exact card_le_card hsub
  have hQ : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid γ)) =
      (univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid γ))).card := by
    rw [Nat.card_eq_fintype_card, card_univ]
  rw [hQ]
  omega

theorem card_le_two_mul_permEntropy (α β : Equiv.Perm (Fin n)) :
    ((univ.filter fun i => α i ≠ β i).card : ℝ) * log 2 ≤ 2 * permEntropy α β := by
  rw [permEntropy_eq_cycles, ← filter_mul_ne_eq]
  have h := card_moved_add_two_mul_le (β⁻¹ * α)
  have h2 : (((univ.filter fun i => (β⁻¹ * α) i ≠ i).card : ℕ) : ℝ) +
      2 * (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (β⁻¹ * α))) : ℝ) ≤ 2 * n := by
    exact_mod_cast h
  have hl := log_pos one_lt_two
  nlinarith

theorem card_le_two_mul_kernelDistance_permuteCoords (hn : 0 < n) (α β : Equiv.Perm (Fin n)) :
    ((univ.filter fun i => α i ≠ β i).card : ℝ) ≤
      2 * (n * kernelDistance (deterministicKernel (permuteCoords α))
        (deterministicKernel (permuteCoords β))) := by
  have h := permEntropy_le_mul_kernelDistance hn (isDoublyStochasticKernel_permuteCoords α)
    (isDoublyStochasticKernel_permuteCoords β) α β
  rw [kernelDeviation_permuteCoords, kernelDeviation_permuteCoords, sub_zero, sub_zero] at h
  have h2 := card_le_two_mul_permEntropy α β
  have hl := log_pos one_lt_two
  rw [div_le_iff₀ hl] at h
  have h3 : ((univ.filter fun i => α i ≠ β i).card : ℝ) * log 2 ≤
      (2 * (n * kernelDistance (deterministicKernel (permuteCoords α))
        (deterministicKernel (permuteCoords β)))) * log 2 := by
    linarith
  exact le_of_mul_le_mul_right h3 hl

end P0031
