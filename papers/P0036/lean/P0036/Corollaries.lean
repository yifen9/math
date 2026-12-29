module

public import P0036.Theorems

@[expose] public section

universe u

namespace P0036

open B0082

theorem cor_interpolation {F : Type u} [Field F] [Fintype F] {m : ℕ} [Fact (1 < m)] {h : ℕ}
    (hF : IsFrobeniusInvolution F h)
    (α : {g : CongruenceElement F m // levelOneMap h g = 0} → F) :
    ∃ f : CongruenceElement F m → F,
      (∀ g, (fun t => f (g * unipotentRow h t)) ∈ reedSolomonCode F (2 * h)) ∧
      (∀ g, (fun t => f (g * unipotentColumn t)) ∈ reedSolomonCode F (2 * h)) ∧
      ∀ δ : {g : CongruenceElement F m // levelOneMap h g = 0}, f δ.1 = α δ := by
  classical
  choose f hrow hcol hval using fun δ : {g : CongruenceElement F m // levelOneMap h g = 0} =>
    exists_interpolant hF δ.1
  have := Fintype.ofFinite {g : CongruenceElement F m // levelOneMap h g = 0}
  refine ⟨fun g => ∑ δ, α δ * f δ g, fun g => ?_, fun g => ?_, fun δ => ?_⟩
  · have := Submodule.sum_mem _ fun δ (_ : δ ∈ Finset.univ) =>
      Submodule.smul_mem (reedSolomonCode F (2 * h)) (α δ) (hrow δ g)
    convert this using 1
    funext t
    simp [Finset.sum_apply, smul_eq_mul]
  · have := Submodule.sum_mem _ fun δ (_ : δ ∈ Finset.univ) =>
      Submodule.smul_mem (reedSolomonCode F (2 * h)) (α δ) (hcol δ g)
    convert this using 1
    funext t
    simp [Finset.sum_apply, smul_eq_mul]
  · simp only
    rw [Fintype.sum_eq_single δ]
    · rw [hval δ δ.1 δ.2, ite_eq_left rfl, mul_one]
    · intro δ' hδ'
      rw [hval δ' δ.1 δ.2, ite_eq_right (fun h' => hδ' (Subtype.ext h'.symm)), mul_zero]

end P0036
