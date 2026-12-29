module

public import P0030Images.Theorems

@[expose] public section

namespace P0030Images

open Finset B0160 B0160.Statements
open scoped Matrix

theorem sum_imageFinrank_eq {S : Type*} {S' : Type*} [CommRing S] [CommRing S'] [Algebra S S']
    [IsLocalRing S] [Module.Free S S'] [Module.Finite S S'] [Finite S] [Finite S'] {D : Type*}
    [Fintype D] [DecidableEq D] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Matrix D D S') (hR : ∀ i j, R i * R j = if i = j then R i else 0)
    (h1 : ∑ i, R i = 1) :
    ∑ i, imageFinrank S (R i) = imageFinrank S (1 : Matrix D D S') := by
  refine le_antisymm (sum_imageFinrank_le R hR) ?_
  have hRR : ∀ i, R i * R i = R i := fun i => by rw [hR, ite_eq_left rfl]
  let ψ : (∀ i, LinearMap.range ((R i).mulVecLin.restrictScalars S)) → D → S' :=
    fun y => ∑ i, (y i : D → S')
  have hψ : Function.Surjective ψ := by
    intro v
    refine ⟨fun i => ⟨R i *ᵥ v, LinearMap.mem_range_self _ v⟩, ?_⟩
    show ∑ i, R i *ᵥ v = v
    rw [← Matrix.sum_mulVec, h1, Matrix.one_mulVec]
  have h2 : Nat.card (D → S') ≤
      Nat.card (∀ i, LinearMap.range ((R i).mulVecLin.restrictScalars S)) :=
    Nat.card_le_card_of_surjective ψ hψ
  rw [natCard_eq_pow_imageFinrank_one (S := S), Nat.card_pi,
    Finset.prod_congr rfl fun i _ => natCard_range_of_idempotent (S := S) (hRR i),
    Finset.prod_pow_eq_pow_sum] at h2
  exact (Nat.pow_le_pow_iff_right Finite.one_lt_card).1 h2

theorem sum_pairWeight_eq {S : Type*} [CommRing S] [IsLocalRing S] {S' : Type*} [CommRing S']
    [Algebra S S'] [Module.Free S S'] [Module.Finite S S'] [Finite S'] [Finite S] {N : ℕ}
    [NeZero N] {w ζ : S'} {D : Type*} [Fintype D] [DecidableEq D]
    (hζ : IsPrincipalRootOfUnity ζ N) (hw : w * N = 1) {X Y : Matrix D D S'}
    (hXY : Commute X Y) (hX : X ^ N = 1) (hY : Y ^ N = 1) :
    ∑ p, pairWeight S N w ζ X Y p = imageFinrank S (1 : Matrix D D S') :=
  sum_imageFinrank_eq
    (fun p : ZMod N × ZMod N => eigenprojection w ζ X p.1 * eigenprojection w ζ Y p.2)
    (eigenprojection_pair_mul hζ hw hXY hX hY) (by
      rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, sum_eigenprojection hζ hw,
        sum_eigenprojection hζ hw, one_mul])

end P0030Images
