module

public import P0030Images.Theorems

@[expose] public section

namespace P0030Images

open Finset B0160 B0160.Statements

universe u v w w'

theorem pointwise_of_period_local {S : Type*} [CommRing S] [IsLocalRing S] [Finite S]
    {A : Type*} [AddCommGroup A] [Fintype A] {N : ℕ} (hN0 : 0 < N) (hN : IsUnit (N : S))
    {α β : Type*} [Fintype α] [Fintype β] (F : A → Matrix α β S) (a : A) (ha : N • a = 0) :
    (Fintype.card A : ℝ) ^ 2 * logImage (F a) ≤
      24 * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) +
        Fintype.card A * ∑ x, logImage (F (x + a) - F x - F a) := by
  have : NeZero N := ⟨hN0.ne'⟩
  have := free_adjoinRoot_cyclotomic S N
  have := finite_adjoinRoot_cyclotomic S N
  have := finite_type_adjoinRoot_cyclotomic S N
  have := nontrivial_adjoinRoot_cyclotomic S N hN0
  have hζ := isPrincipalRootOfUnity_root S N
  have hN' := isUnit_natCast_adjoinRoot S hN (Polynomial.cyclotomic N S)
  obtain ⟨D, _, _, _, U, hU, hin, hout, hrel⟩ := exists_prism_matrices N hζ.1
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ZMod N →+ A, ψ 1 = a :=
    ⟨ZMod.lift N ⟨zmultiplesHom A a, by simp [natCast_zsmul, ha]⟩,
      by rw [← Int.cast_one, ZMod.lift_coe]; simp⟩
  have key := card_sq_mul_logImage_le_of_prism (S := S) hζ hN'.val_inv_mul U hU hin hout hrel F ψ
  rw [hψ] at key
  exact key

theorem cor_unit_period {A : Type u} [AddCommGroup A] [Fintype A] {S : Type v} [CommRing S]
    [Finite S] {N : ℕ} (hN0 : 0 < N) (hN : IsUnit (N : S)) {m : Type w} {n : Type w'}
    [Fintype m] [Fintype n] (F : A → Matrix m n S) (a : A) (ha : N • a = 0) :
    (Fintype.card A : ℝ) ^ 2 * logImage (F a) ≤
      24 * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) +
        Fintype.card A * ∑ x, logImage (F (x + a) - F x - F a) := by
  obtain ⟨ι, _, R, _, _, _, ⟨e⟩⟩ := exists_ringEquiv_pi_isLocalRing S
  have h := fun i => pointwise_of_period_local hN0 (isUnit_natCast_ringEquiv_pi e hN i)
    (fun x => (F x).map fun r => e r i) a ha
  simp only [logImage_sub_sub_eq_sum e, logImage_eq_sum_of_ringEquiv e (F _)]
  exact mul_sum_le_of_forall_add _ _ _ _ _ _ h

theorem inEdge_succ_eq_outEdge : ∀ v : Fin (6 + 6),
    inEdge 0 ((![3, 4, 5, 2, 0, 1, 10, 11, 9, 6, 7, 8] : Fin (6 + 6) → Fin (6 + 6)) v) =
        outEdge 0 v ∧
      inEdge 1 ((![5, 3, 4, 9, 10, 11, 0, 1, 2, 7, 8, 6] : Fin (6 + 6) → Fin (6 + 6)) v) =
        outEdge 1 v := by
  decide

end P0030Images
