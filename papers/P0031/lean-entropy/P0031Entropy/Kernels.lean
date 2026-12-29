module

public import P0031Entropy.Coupling

@[expose] public section

namespace P0031

open Finset Real B0139 B0139.Statements

theorem perm_fin_two_eq_add (t : Equiv.Perm (Fin 2)) (a : Fin 2) : t a = a + t 0 := by
  have h := (perm_fin_two_apply t a (t a)).mp rfl
  rw [h, ← add_assoc, fin_two_add_self, zero_add]

theorem cor_zero_defect_kernel {n : ℕ} {K : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ}
    (hK : IsDoublyStochasticKernel K) :
    meanMinVariationOfInformation (kernelLaw K) = 0 ↔
      ∃ (σ : Equiv.Perm (Fin n)) (z : Fin n → Fin 2),
        K = fun x y => if y = (fun j => x (σ.symm j) + z j) then 1 else 0 := by
  rw [cor_zero_defect n 2 (kernelLaw K) le_rfl (isUniformCoupling_kernelLaw hK)]
  constructor
  · rintro ⟨ρ, τ, h⟩
    refine ⟨ρ, fun j => τ (ρ.symm j) 0, ?_⟩
    have hdet : ∀ x y, 0 < K x y → y = fun j => x (ρ.symm j) + τ (ρ.symm j) 0 := by
      intro x y hxy
      have h1 := h x y (div_pos hxy (by positivity))
      funext j
      have h2 := h1 (ρ.symm j)
      rw [Equiv.apply_symm_apply] at h2
      rw [h2, perm_fin_two_eq_add]
    funext x y
    by_cases hy : y = fun j => x (ρ.symm j) + τ (ρ.symm j) 0
    · rw [ite_eq_left hy]
      have hs := hK.2.1 x
      rw [sum_eq_single (fun j => x (ρ.symm j) + τ (ρ.symm j) 0) (fun b _ hb =>
        le_antisymm (not_lt.mp fun hlt => hb (hdet x b hlt)) (hK.1 x b))
        (fun h => absurd (mem_univ _) h)] at hs
      rw [hy, hs]
    · rw [ite_eq_right hy]
      exact le_antisymm (not_lt.mp fun hlt => hy (hdet x y hlt)) (hK.1 x y)
  · rintro ⟨σ, z, rfl⟩
    refine ⟨σ, fun i => Equiv.addRight (z (σ i)), fun x y hxy i => ?_⟩
    have hy : y = fun j => x (σ.symm j) + z j := by
      by_contra hne
      simp [kernelLaw, hne] at hxy
    subst hy
    simp

def flipKernel (n : ℕ) : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ :=
  fun x y => if y = x + 1 then 1 else 0

theorem flipKernel_eq (n : ℕ) :
    flipKernel n = deterministicKernel (Equiv.addRight (1 : Fin n → Fin 2)) := by
  funext x y
  unfold flipKernel deterministicKernel
  exact if_congr (by rw [Equiv.coe_addRight]) rfl rfl

theorem isDoublyStochasticKernel_flipKernel (n : ℕ) :
    IsDoublyStochasticKernel (flipKernel n) := by
  rw [flipKernel_eq]
  exact isDoublyStochasticKernel_deterministicKernel _

theorem isDoublyStochasticKernel_identityKernel (n : ℕ) :
    IsDoublyStochasticKernel (identityKernel n) := by
  rw [identityKernel_eq]
  exact isDoublyStochasticKernel_permuteCoords 1

theorem fin_two_add_one_ne (a : Fin 2) : a + 1 ≠ a := by
  revert a
  decide

theorem fin_two_add_one_add_one (a : Fin 2) : a + 1 + 1 = a := by
  revert a
  decide

theorem two_mul_card_filter_ne {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    2 * (univ.filter fun x : Fin n → Fin 2 => (x + 1) j ≠ x k).card = 2 ^ n := by
  have hAB : (univ.filter fun x : Fin n → Fin 2 => (x + 1) j ≠ x k).card +
      (univ.filter fun x : Fin n → Fin 2 => ¬ (x + 1) j ≠ x k).card =
        (univ : Finset (Fin n → Fin 2)).card :=
    card_filter_add_card_filter_not _
  have hcard : (univ : Finset (Fin n → Fin 2)).card = 2 ^ n := by simp
  have hkj : k ≠ j := hjk.symm
  have hinv : ∀ x : Fin n → Fin 2,
      Function.update (Function.update x j (x j + 1)) j (Function.update x j (x j + 1) j + 1) =
        x := by
    intro x
    rw [Function.update_self, Function.update_idem, fin_two_add_one_add_one,
      Function.update_eq_self]
  have heq : (univ.filter fun x : Fin n → Fin 2 => (x + 1) j ≠ x k).card =
      (univ.filter fun x : Fin n → Fin 2 => ¬ (x + 1) j ≠ x k).card := by
    refine card_nbij' (fun x => Function.update x j (x j + 1))
      (fun x => Function.update x j (x j + 1)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_coe, mem_filter, mem_univ, true_and, Pi.add_apply, Pi.one_apply] at hx ⊢
      rw [Function.update_self, Function.update_of_ne hkj]
      revert hx
      generalize x j = a
      generalize x k = b
      revert a b
      decide
    · intro x hx
      simp only [mem_coe, mem_filter, mem_univ, true_and, Pi.add_apply, Pi.one_apply] at hx ⊢
      rw [Function.update_self, Function.update_of_ne hkj]
      revert hx
      generalize x j = a
      generalize x k = b
      revert a b
      decide
    · intro x _
      exact hinv x
    · intro x _
      exact hinv x
  omega

theorem cor_flip_hamming (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    2 * ∑ x : Fin n → Fin 2, (univ.filter fun j => (x + 1) j ≠ x (σ.symm j)).card =
      2 ^ n * (n + (univ.filter fun j => σ j = j).card) := by
  have hswap : ∑ x : Fin n → Fin 2, (univ.filter fun j => (x + 1) j ≠ x (σ.symm j)).card =
      ∑ j : Fin n, (univ.filter fun x : Fin n → Fin 2 => (x + 1) j ≠ x (σ.symm j)).card := by
    simp only [card_filter]
    exact sum_comm
  have hterm : ∀ j : Fin n,
      2 * (univ.filter fun x : Fin n → Fin 2 => (x + 1) j ≠ x (σ.symm j)).card =
        if σ j = j then 2 * 2 ^ n else 2 ^ n := by
    intro j
    split_ifs with hj
    · have hs : σ.symm j = j := (σ.symm_apply_eq).mpr hj.symm
      rw [hs]
      have hall : (univ.filter fun x : Fin n → Fin 2 => (x + 1) j ≠ x j) = univ :=
        filter_true_of_mem fun x _ => by
          simp only [Pi.add_apply, Pi.one_apply]
          exact fin_two_add_one_ne (x j)
      rw [hall]
      simp
    · exact two_mul_card_filter_ne fun h => hj ((σ.symm_apply_eq).mp h.symm).symm
  rw [hswap, mul_sum, sum_congr rfl fun j _ => hterm j, sum_ite, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul]
  have hFN : (univ.filter fun j => σ j = j).card +
      (univ.filter fun j => ¬ σ j = j).card = n := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  generalize 2 ^ n = M
  generalize (univ.filter fun j => σ j = j).card = F at hFN ⊢
  generalize (univ.filter fun j => ¬ σ j = j).card = N at hFN ⊢
  rw [← hFN]
  ring

theorem cor_flip (n : ℕ) (hn : 0 < n) :
    IsDoublyStochasticKernel (flipKernel n) ∧ flipKernel n ≠ identityKernel n ∧
      (∀ x y, 0 < flipKernel n x y → ∀ j, y j ≠ x j) ∧
      meanMinVariationOfInformation (kernelLaw (flipKernel n)) = 0 ∧
      kernelDistance (flipKernel n) (identityKernel n) = 0 ∧
      ∀ σ : Equiv.Perm (Fin n),
        2 * ∑ x : Fin n → Fin 2, (univ.filter fun j => (x + 1) j ≠ x (σ.symm j)).card =
          2 ^ n * (n + (univ.filter fun j => σ j = j).card) := by
  have hK := isDoublyStochasticKernel_flipKernel n
  have hI := isDoublyStochasticKernel_identityKernel n
  have hy : ∀ x y, 0 < flipKernel n x y → y = x + 1 := by
    intro x y hxy
    by_contra hne
    simp [flipKernel, hne] at hxy
  refine ⟨hK, ?_, ?_, ?_, ?_, cor_flip_hamming n⟩
  · intro h
    have h1 : flipKernel n 0 0 = 0 := by
      unfold flipKernel
      rw [ite_eq_right]
      intro h0
      have h2 := congrFun h0 ⟨0, hn⟩
      simp only [Pi.zero_apply, Pi.add_apply, Pi.one_apply, zero_add] at h2
      exact absurd h2 (by decide)
    have h2 : identityKernel n 0 0 = 1 := by simp [identityKernel]
    rw [h] at h1
    linarith
  · intro x y hxy j
    rw [hy x y hxy, Pi.add_apply, Pi.one_apply]
    exact fin_two_add_one_ne (x j)
  · refine (cor_zero_defect n 2 _ le_rfl (isUniformCoupling_kernelLaw hK)).mpr
      ⟨1, fun _ => Equiv.addRight 1, fun x y hxy i => ?_⟩
    have h1 := hy x y (by
      have h2 : 0 < flipKernel n x y / 2 ^ n := hxy
      exact (div_pos_iff_of_pos_right (by positivity)).mp h2)
    subst h1
    simp
  · have hC := isKernelCoupling_productCoupling hK hI
    have h0 : couplingEntropy (productCoupling (flipKernel n) (identityKernel n)) = 0 := by
      unfold couplingEntropy
      refine entropyNats_eq_zero_of_eq (isLaw_couplingLaw hK hC) _ 1 fun ω hω => ?_
      have h1 : ω.2.1 = ω.1 + 1 := by
        by_contra hne
        simp [couplingLaw, productCoupling, flipKernel, hne] at hω
      have h2 : ω.2.2 = ω.1 := by
        by_contra hne
        simp [couplingLaw, productCoupling, identityKernel, hne] at hω
      show ω.2.1 + ω.2.2 = 1
      rw [h1, h2, add_comm, ← add_assoc, bits_add_self, zero_add]
    have hle := mul_kernelDistance_le hn hK hC
    rw [h0, zero_div] at hle
    have hnn := kernelDistance_nonneg hK hI
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact le_antisymm (by nlinarith) hnn

end P0031
