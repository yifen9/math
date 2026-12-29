module

public import P0055.Theorems

@[expose] public section

namespace P0055

open Finset Function B0055 B0055.Statements

noncomputable def multilinearOfCircle {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {k : ℕ} {P : V → UnitAddCircle} {T : (Fin k → V) → ZMod p}
    (hT : ∀ h x, cubeDiff P h x = toCircle p (T h)) : (Fin k → V) →ₘₗ[ZMod p] ZMod p where
  toFun := T
  map_update_add' h i a b := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    exact (isMultilinearOn_of_toCircle hT).map_add h i (mem_univ i) a b
  map_update_smul' h i c a := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    exact (isMultilinearOn_of_toCircle hT).map_smul h i (mem_univ i) c a

theorem cor_diagonal (d : ℕ) : ∀ (p n R : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle)
    (T : (Fin (d + 1) → Fin n → ZMod p) → ZMod p),
    p.Prime → d + 1 < p → IsNonclassicalPoly (d + 1) P → (∃ s ≤ R, PartitionRankLE T s) →
    (∀ h x, cubeDiff P h x = toCircle p (T h)) →
    ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod p) → UnitAddCircle)
      (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      m ≤ 2 * R + 1 ∧ (∀ i, IsNonclassicalPoly d (Q i)) ∧ ∀ x, P x = F fun i => Q i x := by
  rintro p n R P T hp hpd - ⟨s, hs, A, a, b, hA, hTe⟩ hPT
  have : Fact p.Prime := ⟨hp⟩
  have hfac : ((d + 1).factorial : ZMod p) ≠ 0 := fun h0 =>
    absurd ((Nat.Prime.dvd_factorial hp).1 ((CharP.cast_eq_zero_iff (ZMod p) p _).1 h0))
      (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, c * ((d + 1).factorial : ZMod p) = 1 :=
    ⟨_, inv_mul_cancel₀ hfac⟩
  have hsym : ∀ (σ : Equiv.Perm (Fin (d + 1))) h, T (h ∘ σ) = T h := fun σ h =>
    isSymmetricOn_of_toCircle hPT σ (fun i hi => absurd (mem_univ i) hi) h
  have hinv : ∀ u : ZMod p, invFun (toCircle p) (toCircle p u) = u :=
    leftInverse_invFun toCircle_injective
  let Q₀ : (Fin n → ZMod p) → UnitAddCircle := fun y => P y - toCircle p (c * T fun _ => y)
  let qa : Fin s → (Fin n → ZMod p) → UnitAddCircle := fun j y => toCircle p (a j fun _ => y)
  let qb : Fin s → (Fin n → ZMod p) → UnitAddCircle := fun j y => toCircle p (b j fun _ => y)
  have hQ₀ : IsNonclassicalPoly d Q₀ := by
    intro h x
    have h1 : cubeDiff (fun y => toCircle p (c * T fun _ => y)) h x =
        toCircle p (c * cubeDiff (fun y => multilinearOfCircle hPT fun _ => y) h x) :=
      B0066.cubeDiff_comp_addMonoidHom ((toCircleHom p).comp (AddMonoidHom.mulLeft c))
        (fun y => multilinearOfCircle hPT fun _ => y) h x
    have h2 : cubeDiff (fun y => multilinearOfCircle hPT fun _ => y) h x =
        ((d + 1).factorial : ZMod p) * T h := by
      rw [B0066.cubeDiff_diagonal_eq_sum_perm]
      show ∑ π : Equiv.Perm (Fin (d + 1)), T (h ∘ π) = _
      rw [sum_congr rfl fun π _ => hsym π h, sum_const, card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
    show cubeDiff (fun y => P y - toCircle p (c * T fun _ => y)) h x = 0
    rw [B0066.cubeDiff_sub, h1, h2, ← mul_assoc, hc, one_mul, hPT, sub_self]
  have hqa : ∀ j, IsNonclassicalPoly d (qa j) := fun j =>
    (B0066.isNonclassicalPoly_diagonal (a j) (toCircleHom p)).mono (by
      have := (hA j).2.card_pos
      rw [card_compl, Fintype.card_fin] at this
      rw [Fintype.card_coe]
      omega)
  have hqb : ∀ j, IsNonclassicalPoly d (qb j) := fun j =>
    (B0066.isNonclassicalPoly_diagonal (b j) (toCircleHom p)).mono (by
      have := (hA j).1.card_pos
      rw [Fintype.card_coe, card_compl, Fintype.card_fin]
      omega)
  refine ⟨s + s + 1,
    Fin.snoc (α := fun _ => (Fin n → ZMod p) → UnitAddCircle) (Fin.append qa qb) Q₀,
    fun w => w (Fin.last (s + s)) + toCircle p (c * ∑ j : Fin s,
      invFun (toCircle p) (w (Fin.castSucc (Fin.castAdd s j))) *
        invFun (toCircle p) (w (Fin.castSucc (Fin.natAdd s j)))),
    by omega, fun i => ?_, fun x => ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hQ₀
    | cast i =>
      rw [Fin.snoc_castSucc]
      induction i using Fin.addCases with
      | left j => simpa only [Fin.append_left] using hqa j
      | right j => simpa only [Fin.append_right] using hqb j
  · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.append_left, Fin.append_right, Q₀, qa, qb,
      hinv]
    rw [hTe (fun _ => x), sub_add_cancel]

end P0055
