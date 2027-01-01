module

public import P0067.Theorems
public import B0187.Rank.Entry
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.RingTheory.NonUnitalSubring.Basic

@[expose] public section

namespace P0067

open B0187 B0187.Statements

universe u u'

def IsMatrixUnitFamily {R : Type u} [Mul R] [Zero R] {ι : Type*} [DecidableEq ι]
    (e : ι → ι → R) : Prop :=
  ∀ a b c d, e a b * e c d = if b = c then e a d else 0

theorem card_mul_entryRank_le {R : Type u} [Ring R] {r : RankFunction R}
    (hr : IsSylvesterRank r) {q : ℕ} {e : Fin q → Fin q → R} (he : IsMatrixUnitFamily e)
    (i : Fin q) : (q : ℝ) * entryRank r (e i i) ≤ 1 := by
  let M : Fin q → Matrix (Fin 1) (Fin 1) R := fun _ => Matrix.of fun _ _ => e i i
  let u : Matrix (Fin 1 × Fin q) (Fin 1) R := Matrix.of fun x _ => e i x.2
  let v : Matrix (Fin 1) (Fin 1 × Fin q) R := Matrix.of fun _ y => e y.2 i
  have huv : Matrix.blockDiagonal M = u * v := by
    ext ⟨a, x⟩ ⟨b, y⟩
    rw [Matrix.blockDiagonal_apply, Matrix.mul_apply, Fintype.sum_unique]
    simp only [u, v, M, Matrix.of_apply]
    rw [he]
  have h1 : rankOn r (Matrix.blockDiagonal M) = q * entryRank r (e i i) := by
    simp only [hr.rankOn_blockDiagonal, M, hr.rankOn_fin, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, entryRank]
  have h2 : rankOn r u ≤ 1 := by
    unfold rankOn
    exact (hr.rank_le_cols _).trans (by simp)
  calc (q : ℝ) * entryRank r (e i i) = rankOn r (Matrix.blockDiagonal M) := h1.symm
    _ = rankOn r (u * v) := by rw [huv]
    _ ≤ rankOn r u := hr.rankOn_mul_le_left u v
    _ ≤ 1 := h2

theorem cor_matrix_units {R : Type u} [Ring R] (p : R) (hp : p ≠ 0)
    (h : ∀ n : ℕ, ∃ e : Fin (n + 1) → Fin (n + 1) → R, IsMatrixUnitFamily e ∧ e 0 0 = p) :
    ¬ ∃ r : RankFunction R, IsSylvesterRank r ∧ r.IsFaithful := by
  rintro ⟨r, hr, hf⟩
  have hle : ∀ n : ℕ, ((n : ℝ) + 1) * entryRank r p ≤ 1 := fun n => by
    obtain ⟨e, he, h0⟩ := h n
    have hn := card_mul_entryRank_le hr he 0
    rw [h0] at hn
    push_cast at hn
    exact hn
  have hz : entryRank r p = 0 := by
    by_contra hne
    have hpos : 0 < entryRank r p := lt_of_le_of_ne (hr.entryRank_nonneg p) (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / entryRank r p)
    rw [div_lt_iff₀ hpos] at hn
    nlinarith [hle n]
  exact hp (hf p hz)

theorem cor_matrix_units_nat {R : Type u} [Ring R] (e : ℕ → ℕ → R) (he : IsMatrixUnitFamily e)
    (h0 : e 0 0 ≠ 0) : ¬ ∃ r : RankFunction R, IsSylvesterRank r ∧ r.IsFaithful := by
  refine cor_matrix_units (e 0 0) h0 fun n => ⟨fun a b => e a.val b.val, fun a b c d => ?_, ?_⟩
  · show e a.val b.val * e c.val d.val = _
    rw [he]
    by_cases hbc : b = c
    · simp [hbc]
    · have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
      simp only [hbc, hbc', ↓reduceIte]
  · simp

theorem cor_matrix_units_hom {M : Type u'} {R : Type u} [NonUnitalRing M] [Ring R]
    (φ : M →ₙ+* R) (hφ : Function.Injective φ) (e : ℕ → ℕ → M) (he : IsMatrixUnitFamily e)
    (h0 : e 0 0 ≠ 0) : ¬ ∃ r : RankFunction R, IsSylvesterRank r ∧ r.IsFaithful := by
  refine cor_matrix_units_nat (fun a b => φ (e a b)) (fun a b c d => ?_)
    fun h => h0 (hφ (h.trans (map_zero φ).symm))
  show φ (e a b) * φ (e c d) = _
  rw [← map_mul, he]
  by_cases hbc : b = c <;> simp [hbc]

noncomputable def entryMap {A : Type u} [Ring A] (i j : ℕ) (a : A) : AddMonoid.End (ℕ →₀ A) :=
  (Finsupp.singleAddHom i).comp ((AddMonoidHom.mulLeft a).comp (Finsupp.applyAddHom j))

noncomputable def finitaryMatrices (A : Type u) [Ring A] :
    NonUnitalSubring (AddMonoid.End (ℕ →₀ A)) :=
  NonUnitalSubring.closure (Set.range fun p : ℕ × ℕ × A => entryMap p.1 p.2.1 p.2.2)

noncomputable def finitaryUnit (A : Type u) [Ring A] (i j : ℕ) : finitaryMatrices A :=
  ⟨entryMap i j 1, NonUnitalSubring.subset_closure ⟨(i, j, 1), rfl⟩⟩

theorem isMatrixUnitFamily_finitaryUnit (A : Type u) [Ring A] :
    IsMatrixUnitFamily (finitaryUnit A) := by
  intro a b c d
  by_cases h : b = c
  · rw [ite_eq_left h]
    refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
    show Finsupp.single a (1 * (Finsupp.single c (1 * x d)) b) = Finsupp.single a (1 * x d)
    rw [h, Finsupp.single_eq_same, one_mul, one_mul]
  · rw [ite_eq_right h]
    refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
    show Finsupp.single a (1 * (Finsupp.single c (1 * x d)) b) = 0
    rw [Finsupp.single_eq_of_ne h, mul_zero, Finsupp.single_zero]

theorem finitaryUnit_ne_zero (A : Type u) [Ring A] [Nontrivial A] : finitaryUnit A 0 0 ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : finitaryMatrices A => (f.1 : AddMonoid.End (ℕ →₀ A))
    (Finsupp.single 0 1) 0) h
  change Finsupp.single 0 (1 * (Finsupp.single 0 (1 : A)) 0) 0 = 0 at h1
  rw [Finsupp.single_eq_same, one_mul, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

theorem cor_finitary_matrices (A : Type u) [Ring A] [Nontrivial A] {R : Type u'} [Ring R]
    (φ : finitaryMatrices A →ₙ+* R) (hφ : Function.Injective φ) :
    ¬ ∃ r : RankFunction R, IsSylvesterRank r ∧ r.IsFaithful :=
  cor_matrix_units_hom φ hφ (finitaryUnit A) (isMatrixUnitFamily_finitaryUnit A)
    (finitaryUnit_ne_zero A)

end P0067
