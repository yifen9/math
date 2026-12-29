module

public import P0033.Basic

public section

namespace P0033

open B0103

theorem cor_duality (A B : Type*) [AddCommGroup A] [AddCommGroup B] (k : ℕ) :
    ∃ φ : normalizedPolynomials A B k ≃+ (augmentationQuotient A 1 (k + 1) →+ B),
      ∀ (P : normalizedPolynomials A B k) (x : A),
        φ P (augmentationClass k (AddMonoidAlgebra.single x 1)) = (P : A → B) x := by
  refine ⟨
    { toFun := fun P => quotientFunctional 1 (mem_normalizedPolynomials.1 P.2).1
      invFun := fun χ => ⟨characterMap χ, mem_normalizedPolynomials.2
        ⟨hasDegreeAtMost_characterMap χ, characterMap_zero χ⟩⟩
      left_inv := fun P => by
        apply Subtype.ext
        funext x
        exact (quotientFunctional_augmentationClass (mem_normalizedPolynomials.1 P.2).1 x).trans
          (by rw [(mem_normalizedPolynomials.1 P.2).2, sub_zero])
      right_inv := fun χ => AddMonoidHom.ext fun z => quotientFunctional_characterMap χ z
      map_add' := fun P Q => AddMonoidHom.ext fun z =>
        quotientFunctional_add 1 (mem_normalizedPolynomials.1 P.2).1
          (mem_normalizedPolynomials.1 Q.2).1 z }, fun P x => ?_⟩
  exact (quotientFunctional_augmentationClass (mem_normalizedPolynomials.1 P.2).1 x).trans
    (by rw [(mem_normalizedPolynomials.1 P.2).2, sub_zero])

end P0033
