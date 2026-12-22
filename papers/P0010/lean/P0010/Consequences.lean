module

public import P0010.Theorems
public import B0044.Verify
public import Mathlib.Algebra.Field.ULift
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Algebra.Lie.Free
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace P0010

universe u

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type u} [Field K] {n : ℕ}

def normalizedRank (X : Matrix (Fin n) (Fin n) K) : ℝ :=
  (X.rank : ℝ) / n

def normalizedRankDist (A B : (Matrix (Fin n) (Fin n) K)ˣ) : ℝ :=
  normalizedRank ((A : Matrix (Fin n) (Fin n) K) - (B : Matrix (Fin n) (Fin n) K))

def zeroPad (m : ℕ) (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin m) (Fin m) K :=
  fun i j => if h : (i : ℕ) < n ∧ (j : ℕ) < n then X ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

def paddedRankDist {n' : ℕ} (X : Matrix (Fin n) (Fin n) K) (Y : Matrix (Fin n') (Fin n') K) : ℕ :=
  (zeroPad (max n n') X - zeroPad (max n n') Y).rank

variable (K)

def GroupPointwiseCondition {d : ℕ} (R : Finset (FreeGroup (Fin d))) (ε δ : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ A : Fin d → (Matrix (Fin n) (Fin n) K)ˣ,
    (∀ r ∈ R, normalizedRank (((FreeGroup.lift A r : (Matrix (Fin n) (Fin n) K)ˣ) :
      Matrix (Fin n) (Fin n) K) - 1) ≤ δ) →
    ∃ B : Fin d → (Matrix (Fin n) (Fin n) K)ˣ, (∀ r ∈ R, FreeGroup.lift B r = 1) ∧
      ∀ i, normalizedRank ((A i : Matrix (Fin n) (Fin n) K) - (B i : Matrix (Fin n) (Fin n) K)) ≤ ε

def GroupPointwiseStable {d : ℕ} (R : Finset (FreeGroup (Fin d))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ GroupPointwiseCondition K R ε δ

def GroupRankCondition {d : ℕ} (R : Finset (FreeGroup (Fin d))) (ε δ : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ A : Fin d → (Matrix (Fin n) (Fin n) K)ˣ,
    (∀ r ∈ R, normalizedRank (((FreeGroup.lift A r : (Matrix (Fin n) (Fin n) K)ˣ) :
      Matrix (Fin n) (Fin n) K) - 1) < δ) →
    ∃ n' : ℕ, 1 ≤ n' ∧ ∃ B : Fin d → (Matrix (Fin n') (Fin n') K)ˣ,
      (∀ i, (paddedRankDist (A i : Matrix (Fin n) (Fin n) K)
        (B i : Matrix (Fin n') (Fin n') K) : ℝ) < ε * n) ∧ ∀ r ∈ R, FreeGroup.lift B r = 1

def GroupRankStable {d : ℕ} (R : Finset (FreeGroup (Fin d))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ GroupRankCondition K R ε δ

def GLStableCondition {d : ℕ} (R : Finset (FreeGroup (Fin d))) (ε δ : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ A : Fin d → (Matrix (Fin n) (Fin n) K)ˣ,
    (∀ r ∈ R, normalizedRankDist (FreeGroup.lift A r) 1 < δ) →
    ∃ B : Fin d → (Matrix (Fin n) (Fin n) K)ˣ, (∀ r ∈ R, FreeGroup.lift B r = 1) ∧
      ∀ i, normalizedRankDist (A i) (B i) < ε

def GLStable {d : ℕ} (R : Finset (FreeGroup (Fin d))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ GLStableCondition K R ε δ

def AlgRankCondition {d : ℕ} (R : Finset (FreeAlgebra K (Fin d))) (ε δ : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ A : Fin d → Matrix (Fin n) (Fin n) K,
    (∀ r ∈ R, ((FreeAlgebra.lift K A r).rank : ℝ) < δ * n) →
    ∃ n' : ℕ, 1 ≤ n' ∧ ∃ B : Fin d → Matrix (Fin n') (Fin n') K,
      (∀ r ∈ R, FreeAlgebra.lift K B r = 0) ∧ ∀ i, (paddedRankDist (A i) (B i) : ℝ) < ε * n

def AlgRankStable {d : ℕ} (R : Finset (FreeAlgebra K (Fin d))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ AlgRankCondition K R ε δ

def LiePointwiseCondition {d : ℕ} (R : Finset (FreeLieAlgebra K (Fin d))) (ε δ : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ A : Fin d → Matrix (Fin n) (Fin n) K,
    (∀ r ∈ R, normalizedRank (FreeLieAlgebra.lift K A r) ≤ δ) →
    ∃ B : Fin d → Matrix (Fin n) (Fin n) K, (∀ r ∈ R, FreeLieAlgebra.lift K B r = 0) ∧
      ∀ i, normalizedRank (A i - B i) ≤ ε

def LiePointwiseStable {d : ℕ} (R : Finset (FreeLieAlgebra K (Fin d))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ LiePointwiseCondition K R ε δ

def commutatorRelator : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹

def commutatorRelation : FreeAlgebra K (Fin 2) :=
  FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0

def lieBracketRelation : FreeLieAlgebra K (Fin 2) :=
  ⁅FreeLieAlgebra.of K (0 : Fin 2), FreeLieAlgebra.of K (1 : Fin 2)⁆

open scoped Classical in
def laurentRelations : Finset (FreeAlgebra K (Fin 4)) :=
  {FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - 1, FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0 - 1,
    FreeAlgebra.ι K 2 * FreeAlgebra.ι K 3 - 1, FreeAlgebra.ι K 3 * FreeAlgebra.ι K 2 - 1,
    FreeAlgebra.ι K 0 * FreeAlgebra.ι K 2 - FreeAlgebra.ι K 2 * FreeAlgebra.ι K 0}

variable {K}

theorem normalizedRank_lt_iff (hn : 1 ≤ n) {c : ℝ} {X : Matrix (Fin n) (Fin n) K} :
    normalizedRank X < c ↔ (X.rank : ℝ) < c * n :=
  div_lt_iff₀ (Nat.cast_pos.2 hn)

theorem normalizedRank_le_iff (hn : 1 ≤ n) {c : ℝ} {X : Matrix (Fin n) (Fin n) K} :
    normalizedRank X ≤ c ↔ (X.rank : ℝ) ≤ c * n :=
  div_le_iff₀ (Nat.cast_pos.2 hn)

theorem paddedRankDist_eq_rank_sub (X Y : Matrix (Fin n) (Fin n) K) :
    paddedRankDist X Y = (X - Y).rank := by
  rw [paddedRankDist, max_self]
  congr 2 <;> ext <;> simp [zeroPad]

theorem rank_add_le {ι : Type*} [Fintype ι] (X Y : Matrix ι ι K) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_sub_le (X Y : Matrix (Fin n) (Fin n) K) : (X - Y).rank ≤ X.rank + Y.rank := by
  have := Matrix.rank_mul_le_right (-1 : Matrix (Fin n) (Fin n) K) Y
  rw [neg_one_mul] at this
  rw [sub_eq_add_neg]
  exact (rank_add_le X (-Y)).trans (by omega)

theorem exists_unit_rank_sub_le_rank_mul_sub_one (X Y : Matrix (Fin n) (Fin n) K) :
    ∃ U : (Matrix (Fin n) (Fin n) K)ˣ, (X - U).rank ≤ (X * Y - 1).rank ∧
      ∀ P : (Matrix (Fin n) (Fin n) K)ˣ,
        (X - P).rank ≤ (X * Y - 1).rank + (U - P : Matrix (Fin n) (Fin n) K).rank ∧
        (Y - ↑P⁻¹).rank ≤ 2 * (X * Y - 1).rank + (U - P : Matrix (Fin n) (Fin n) K).rank := by
  have h1 := rank_sub_le (X * Y) (X * Y - 1)
  rw [sub_sub_cancel, Matrix.rank_one, Fintype.card_fin] at h1
  have h2 := Matrix.rank_mul_le_left X Y
  suffices ∃ U : (Matrix (Fin n) (Fin n) K)ˣ, (X - U).rank + X.rank ≤ n by
    obtain ⟨U, hU⟩ := this
    refine ⟨U, by omega, fun P => ⟨?_, ?_⟩⟩
    · have := rank_add_le (X - U.val) (U.val - P.val)
      rw [sub_add_sub_cancel] at this
      omega
    · have e : Y - P⁻¹.val =
          U⁻¹.val * (X * Y - 1 - (X - U.val) * Y) - U⁻¹.val * (U.val - P.val) * P⁻¹.val := by
        simp [mul_sub, sub_mul, mul_assoc]
      have := rank_sub_le (U⁻¹.val * (X * Y - 1 - (X - U.val) * Y))
        (U⁻¹.val * (U.val - P.val) * P⁻¹.val)
      have := Matrix.rank_mul_le_right U⁻¹.val (X * Y - 1 - (X - U.val) * Y)
      have := rank_sub_le (X * Y - 1) ((X - U.val) * Y)
      have := Matrix.rank_mul_le_left (X - U.val) Y
      have := (Matrix.rank_mul_le_left (U⁻¹.val * (U.val - P.val)) P⁻¹.val).trans
        (Matrix.rank_mul_le_right _ _)
      rw [e]
      omega
  obtain ⟨_, _, _, ⟨V, rfl⟩, ⟨W, rfl⟩, h⟩ := Matrix.exists_rank_normal_form X
  have hD : V.val * X * W.val * (V.val * X * W.val) = V.val * X * W.val := by
    rw [h, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp
  have h3 := Matrix.rank_mul_ge (V.val * X * W.val) (V.val * X * W.val - 1)
  rw [mul_sub, mul_one, hD, sub_self, Matrix.rank_zero, Fintype.card_fin,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 W.isUnit),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 V.isUnit)]
    at h3
  refine ⟨V⁻¹ * W⁻¹, le_trans ?_ (show (V.val * X * W.val - 1).rank + X.rank ≤ n by omega)⟩
  rw [show X - (V⁻¹ * W⁻¹).val = V⁻¹.val * (V.val * X * W.val - 1) * W⁻¹.val by
    simp [mul_sub, sub_mul, mul_assoc]]
  exact Nat.add_le_add_right ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)) _

theorem exists_diagonal_rank_sub_le_two_mul (A : Matrix (Fin n) (Fin n) K)
    {A' : Matrix (Fin n) (Fin n) K} (S : (Matrix (Fin n) (Fin n) K)ˣ)
    (h : Matrix.IsDiag (S⁻¹.val * A' * S.val)) :
    ∃ d : Fin n → K, (IsUnit A → IsUnit (S.val * Matrix.diagonal d * S⁻¹.val)) ∧
      (A - S.val * Matrix.diagonal d * S⁻¹.val).rank ≤ 2 * (A - A').rank ∧
      (¬IsUnit A → S.val * Matrix.diagonal d * S⁻¹.val = A') := by
  classical
  obtain ⟨a, rfl⟩ : ∃ a, A' = S.val * Matrix.diagonal a * S⁻¹.val :=
    ⟨(S⁻¹.val * A' * S.val).diag, by rw [h.diagonal_diag]; simp [mul_assoc]⟩
  by_cases hA : IsUnit A
  · refine ⟨fun i => a i + if a i = 0 then 1 else 0, fun _ => ?_, ?_, fun h => (h hA).elim⟩
    · exact (S.isUnit.mul (Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i =>
        isUnit_iff_ne_zero.2 (by by_cases hi : a i = 0 <;> simp [hi])))).mul S⁻¹.isUnit
    rw [← Matrix.diagonal_add, mul_add, add_mul, sub_add_eq_sub_sub]
    have hED :
        (Matrix.diagonal fun i => if a i = 0 then (1 : K) else 0) * Matrix.diagonal a = 0 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
      congr 1
      funext i
      by_cases hi : a i = 0 <;> simp [hi]
    set E := Matrix.diagonal fun i => if a i = 0 then (1 : K) else 0
    have hF : S.val * E * S⁻¹.val * A =
        S.val * E * S⁻¹.val * (A - S.val * Matrix.diagonal a * S⁻¹.val) := by
      rw [mul_sub, sub_eq_self.2]
      rw [show S.val * E * S⁻¹.val * (S.val * Matrix.diagonal a * S⁻¹.val) =
        S.val * (E * Matrix.diagonal a) * S⁻¹.val by simp [mul_assoc], hED, mul_zero, zero_mul]
    have h1 := Matrix.rank_mul_eq_left_of_isUnit_det A (S.val * E * S⁻¹.val)
      ((Matrix.isUnit_iff_isUnit_det A).1 hA)
    rw [hF] at h1
    have := Matrix.rank_mul_le_right (S.val * E * S⁻¹.val) (A - S.val * Matrix.diagonal a * S⁻¹.val)
    have := rank_sub_le (A - S.val * Matrix.diagonal a * S⁻¹.val) (S.val * E * S⁻¹.val)
    omega
  · exact ⟨a, fun h => (hA h).elim, by omega, fun _ => rfl⟩

theorem exists_commute_of_simultaneously_diagonalizable (A B : Matrix (Fin n) (Fin n) K)
    {A' B' : Matrix (Fin n) (Fin n) K} (S : (Matrix (Fin n) (Fin n) K)ˣ)
    (hA' : Matrix.IsDiag (S⁻¹.val * A' * S.val)) (hB' : Matrix.IsDiag (S⁻¹.val * B' * S.val)) :
    ∃ A'' B'' : Matrix (Fin n) (Fin n) K, A'' * B'' = B'' * A'' ∧
      (IsUnit A → IsUnit A'') ∧ (IsUnit B → IsUnit B'') ∧
      (A - A'').rank ≤ 2 * (A - A').rank ∧ (B - B'').rank ≤ 2 * (B - B').rank ∧
      (¬IsUnit A → A'' = A') ∧ (¬IsUnit B → B'' = B') := by
  obtain ⟨a, ha⟩ := exists_diagonal_rank_sub_le_two_mul A S hA'
  obtain ⟨b, hb⟩ := exists_diagonal_rank_sub_le_two_mul B S hB'
  refine ⟨_, _, ?_, ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2, hb.2.2⟩
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (Matrix.diagonal a), ← mul_assoc (Matrix.diagonal b),
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp_rw [mul_comm (a _)]

theorem lift_commutatorRelator {G : Type*} [Group G] (a : Fin 2 → G) :
    FreeGroup.lift a commutatorRelator = a 0 * a 1 * (a 0)⁻¹ * (a 1)⁻¹ := by
  simp [commutatorRelator]

theorem lift_commutatorRelator_eq_one {G : Type*} [Group G] {a : Fin 2 → G}
    (h : a 0 * a 1 = a 1 * a 0) : FreeGroup.lift a commutatorRelator = 1 := by
  rw [lift_commutatorRelator, h, mul_inv_cancel_right, mul_inv_cancel]

theorem lift_commutatorRelation (a : Fin 2 → Matrix (Fin n) (Fin n) K) :
    FreeAlgebra.lift K a (commutatorRelation K) = a 0 * a 1 - a 1 * a 0 := by
  simp [commutatorRelation]

theorem lift_lieBracketRelation (a : Fin 2 → Matrix (Fin n) (Fin n) K) :
    FreeLieAlgebra.lift K a (lieBracketRelation K) =
      FreeAlgebra.lift K a (commutatorRelation K) := by
  rw [lift_commutatorRelation, lieBracketRelation, LieHom.map_lie, FreeLieAlgebra.lift_of_apply,
    FreeLieAlgebra.lift_of_apply, Ring.lie_def]

theorem rank_commutatorElement_sub_one (A B : (Matrix (Fin n) (Fin n) K)ˣ) :
    (((A * B * A⁻¹ * B⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) - 1).rank =
      ((A : Matrix (Fin n) (Fin n) K) * (B : Matrix (Fin n) (Fin n) K) -
        (B : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K)).rank := by
  rw [show ((A * B * A⁻¹ * B⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) - 1 =
    (↑A * ↑B - ↑B * ↑A : Matrix (Fin n) (Fin n) K) * ↑(A⁻¹ * B⁻¹) by
      simp only [sub_mul, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv],
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _))]

theorem exists_commute_units_of_rank_commutator_lt : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (K : Type u) [Field K] (n : ℕ) (A B : (Matrix (Fin n) (Fin n) K)ˣ),
      (((A : Matrix (Fin n) (Fin n) K) * (B : Matrix (Fin n) (Fin n) K) -
        (B : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K)).rank : ℝ) < δ * n →
      ∃ A' B' : (Matrix (Fin n) (Fin n) K)ˣ, A' * B' = B' * A' ∧
        (((A : Matrix (Fin n) (Fin n) K) - (A' : Matrix (Fin n) (Fin n) K)).rank : ℝ) < ε * n ∧
        (((B : Matrix (Fin n) (Fin n) K) - (B' : Matrix (Fin n) (Fin n) K)).rank : ℝ) < ε * n :=
  fun ε hε => (thm_main ε hε).imp fun _ ⟨hδ, h⟩ => ⟨hδ, fun K _ n A B hAB =>
    let ⟨_, _, hc, hA, hB, uA, uB⟩ := h K n A B hAB
    ⟨(uA A.isUnit).unit, (uB B.isUnit).unit, Units.ext hc, hA, hB⟩⟩

theorem thm_main_complex : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), ((A * B - B * A).rank : ℝ) < δ * n →
      ∃ A' B' : Matrix (Fin n) (Fin n) ℂ, A' * B' = B' * A' ∧
        ((A - A').rank : ℝ) < ε * n ∧ ((B - B').rank : ℝ) < ε * n :=
  fun ε hε => (thm_main.{0} ε hε).imp fun _ ⟨hδ, h⟩ => ⟨hδ, fun n A B hAB =>
    let ⟨A', B', hc, hA, hB, _, _⟩ := h ℂ n A B hAB
    ⟨A', B', hc, hA, hB⟩⟩

theorem cor_question : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (K : Type u) [Field K] (n : ℕ), 1 ≤ n → ∀ A B : (Matrix (Fin n) (Fin n) K)ˣ,
      normalizedRankDist (A * B) (B * A) < δ →
      ∃ A' B' : (Matrix (Fin n) (Fin n) K)ˣ, A' * B' = B' * A' ∧
        normalizedRankDist A A' < ε ∧ normalizedRankDist B B' < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_commute_units_of_rank_commutator_lt ε hε
  refine ⟨δ, hδ, fun K _ n hn A B hAB => ?_⟩
  simp only [normalizedRankDist, normalizedRank_lt_iff hn, Units.val_mul] at hAB ⊢
  exact h K n A B hAB

theorem laurent_rank_same_size : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (K : Type u) [Field K] (n : ℕ), 1 ≤ n → ∀ A : Fin 4 → Matrix (Fin n) (Fin n) K,
      (∀ P ∈ laurentRelations K, ((FreeAlgebra.lift K A P).rank : ℝ) < δ * n) →
      ∃ B : Fin 4 → Matrix (Fin n) (Fin n) K,
        (∀ P ∈ laurentRelations K, FreeAlgebra.lift K B P = 0) ∧
          ∀ i, ((A i - B i).rank : ℝ) < ε * n := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_commute_units_of_rank_commutator_lt (ε / 2) (by positivity)
  refine ⟨min (δ / 5) (ε / 4), by positivity, fun K _ n _ A hA => ?_⟩
  simp only [laurentRelations, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, map_sub, map_mul, map_one, FreeAlgebra.lift_ι_apply] at hA ⊢
  obtain ⟨h1, -, h3, -, h5⟩ := hA
  have hδn := mul_le_mul_of_nonneg_right (min_le_left (δ / 5) (ε / 4)) (Nat.cast_nonneg (α := ℝ) n)
  have hεn := mul_le_mul_of_nonneg_right (min_le_right (δ / 5) (ε / 4)) (Nat.cast_nonneg (α := ℝ) n)
  have bound : ∀ a r s : ℕ, a ≤ 2 * r + s → (r : ℝ) < min (δ / 5) (ε / 4) * n →
      (s : ℝ) < ε / 2 * n → (a : ℝ) < ε * n := fun a r s hrs hr hs => by
    have : (a : ℝ) ≤ 2 * r + s := by exact_mod_cast hrs
    linarith
  obtain ⟨U, hU, hUP⟩ := exists_unit_rank_sub_le_rank_mul_sub_one (A 0) (A 1)
  obtain ⟨V, hV, hVQ⟩ := exists_unit_rank_sub_le_rank_mul_sub_one (A 2) (A 3)
  have hc : (U.val * V.val - V.val * U.val).rank ≤
      (A 0 * A 2 - A 2 * A 0).rank + 2 * (A 0 * A 1 - 1).rank + 2 * (A 2 * A 3 - 1).rank := by
    rw [show U.val * V.val - V.val * U.val = A 0 * A 2 - A 2 * A 0 -
      ((A 0 - U.val) * V.val + A 0 * (A 2 - V.val)) + ((A 2 - V.val) * U.val + A 2 * (A 0 - U.val))
      by noncomm_ring]
    have := rank_add_le (A 0 * A 2 - A 2 * A 0 - ((A 0 - U.val) * V.val + A 0 * (A 2 - V.val)))
      ((A 2 - V.val) * U.val + A 2 * (A 0 - U.val))
    have := rank_sub_le (A 0 * A 2 - A 2 * A 0) ((A 0 - U.val) * V.val + A 0 * (A 2 - V.val))
    have := rank_add_le ((A 0 - U.val) * V.val) (A 0 * (A 2 - V.val))
    have := rank_add_le ((A 2 - V.val) * U.val) (A 2 * (A 0 - U.val))
    have := Matrix.rank_mul_le_left (A 0 - U.val) V.val
    have := Matrix.rank_mul_le_right (A 0) (A 2 - V.val)
    have := Matrix.rank_mul_le_left (A 2 - V.val) U.val
    have := Matrix.rank_mul_le_right (A 2) (A 0 - U.val)
    omega
  obtain ⟨P, Q, hPQ, hP, hQ⟩ := h K n U V (by
    have : ((U.val * V.val - V.val * U.val).rank : ℝ) ≤
        (A 0 * A 2 - A 2 * A 0).rank + 2 * (A 0 * A 1 - 1).rank + 2 * (A 2 * A 3 - 1).rank := by
      exact_mod_cast hc
    linarith)
  obtain ⟨hP0, hP1⟩ := hUP P
  obtain ⟨hQ2, hQ3⟩ := hVQ Q
  have g0 : ((A 0 - P.val).rank : ℝ) < ε * n := bound _ _ _ (by omega) h1 hP
  have g1 : ((A 1 - P⁻¹.val).rank : ℝ) < ε * n := bound _ _ _ hP1 h1 hP
  have g2 : ((A 2 - Q.val).rank : ℝ) < ε * n := bound _ _ _ (by omega) h3 hQ
  have g3 : ((A 3 - Q⁻¹.val).rank : ℝ) < ε * n := bound _ _ _ hQ3 h3 hQ
  have hPQ' : P.val * Q.val = Q.val * P.val := by rw [← Units.val_mul, hPQ, Units.val_mul]
  refine ⟨![P.val, P⁻¹.val, Q.val, Q⁻¹.val], by simp [hPQ'], fun i => ?_⟩
  fin_cases i
  exacts [g0, g1, g2, g3]

theorem laurent_rank_uniform : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (K : Type u) [Field K], AlgRankCondition K (laurentRelations K) ε δ := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := laurent_rank_same_size ε hε
  refine ⟨δ, hδ, fun K _ n hn A hA => ?_⟩
  obtain ⟨B, hB, hAB⟩ := h K n hn A hA
  refine ⟨n, hn, B, hB, fun i => ?_⟩
  rw [paddedRankDist_eq_rank_sub]
  exact hAB i

theorem z2_rank_same_size : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (K : Type u) [Field K] (n : ℕ), 1 ≤ n → ∀ A : Fin 2 → (Matrix (Fin n) (Fin n) K)ˣ,
      normalizedRank (((FreeGroup.lift A commutatorRelator : (Matrix (Fin n) (Fin n) K)ˣ) :
        Matrix (Fin n) (Fin n) K) - 1) < δ →
      ∃ B : Fin 2 → (Matrix (Fin n) (Fin n) K)ˣ, B 0 * B 1 = B 1 * B 0 ∧
        ∀ i, (((A i : Matrix (Fin n) (Fin n) K) - (B i : Matrix (Fin n) (Fin n) K)).rank : ℝ) <
          ε * n := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_commute_units_of_rank_commutator_lt ε hε
  refine ⟨δ, hδ, fun K _ n hn A hA => ?_⟩
  rw [normalizedRank_lt_iff hn, lift_commutatorRelator, rank_commutatorElement_sub_one] at hA
  obtain ⟨B0, B1, hc, h0, h1⟩ := h K n (A 0) (A 1) hA
  exact ⟨![B0, B1], hc, Fin.forall_fin_two.2 ⟨h0, h1⟩⟩

theorem z2_gl_uniform : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (K : Type u) [Field K], GLStableCondition K {commutatorRelator} ε δ := fun ε hε =>
  (z2_rank_same_size ε hε).imp fun _ ⟨hδ, h⟩ => ⟨hδ, fun K _ n hn A hA =>
    let ⟨B, hc, hB⟩ := h K n hn A (hA _ (Finset.mem_singleton_self _))
    ⟨B, fun r hr => by
      rw [Finset.mem_singleton.1 hr]
      exact lift_commutatorRelator_eq_one hc, fun i => (normalizedRank_lt_iff hn).2 (hB i)⟩⟩

theorem z2_pointwise_uniform : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (K : Type u) [Field K], GroupPointwiseCondition K {commutatorRelator} ε δ := fun ε hε =>
  let ⟨δ, hδ, h⟩ := z2_gl_uniform ε hε
  ⟨δ / 2, by positivity, fun K _ n hn A hA =>
    let ⟨B, hB, hd⟩ := h K n hn A fun r hr => (hA r hr).trans_lt (half_lt_self hδ)
    ⟨B, hB, fun i => (hd i).le⟩⟩

theorem z2_rank_uniform : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (K : Type u) [Field K], GroupRankCondition K {commutatorRelator} ε δ := fun ε hε =>
  (z2_rank_same_size ε hε).imp fun _ ⟨hδ, h⟩ => ⟨hδ, fun K _ n hn A hA =>
    let ⟨B, hc, hB⟩ := h K n hn A (hA _ (Finset.mem_singleton_self _))
    ⟨n, hn, B, fun i => by
      rw [paddedRankDist_eq_rank_sub]
      exact hB i, fun r hr => by
      rw [Finset.mem_singleton.1 hr]
      exact lift_commutatorRelator_eq_one hc⟩⟩

theorem poly_rank_same_size : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (K : Type u) [Field K] (n : ℕ) (A : Fin 2 → Matrix (Fin n) (Fin n) K),
      ((FreeAlgebra.lift K A (commutatorRelation K)).rank : ℝ) < δ * n →
      ∃ B : Fin 2 → Matrix (Fin n) (Fin n) K, FreeAlgebra.lift K B (commutatorRelation K) = 0 ∧
        ∀ i, ((A i - B i).rank : ℝ) < ε * n := fun ε hε =>
  (thm_main ε hε).imp fun _ ⟨hδ, h⟩ => ⟨hδ, fun K _ n A hA => by
    rw [lift_commutatorRelation] at hA
    obtain ⟨B0, B1, hc, h0, h1, -⟩ := h K n (A 0) (A 1) hA
    refine ⟨![B0, B1], ?_, Fin.forall_fin_two.2 ⟨h0, h1⟩⟩
    rw [lift_commutatorRelation]
    exact sub_eq_zero.2 hc⟩

theorem poly_rank_uniform : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (K : Type u) [Field K], AlgRankCondition K {commutatorRelation K} ε δ := fun ε hε =>
  (poly_rank_same_size ε hε).imp fun _ ⟨hδ, h⟩ => ⟨hδ, fun K _ n hn A hA =>
    let ⟨B, hB, hAB⟩ := h K n A (hA _ (Finset.mem_singleton_self _))
    ⟨n, hn, B, fun r hr => by
      rw [Finset.mem_singleton.1 hr]
      exact hB, fun i => by
      rw [paddedRankDist_eq_rank_sub]
      exact hAB i⟩⟩

theorem lie_pointwise_uniform : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (K : Type u) [Field K], LiePointwiseCondition K {lieBracketRelation K} ε δ := fun ε hε =>
  let ⟨δ, hδ, h⟩ := poly_rank_same_size ε hε
  ⟨δ / 2, by positivity, fun K _ n hn A hA => by
    have h1 := (hA _ (Finset.mem_singleton_self _)).trans_lt (half_lt_self hδ)
    rw [lift_lieBracketRelation, normalizedRank_lt_iff hn] at h1
    obtain ⟨B, hB, hAB⟩ := h K n A h1
    refine ⟨B, fun r hr => ?_, fun i => (normalizedRank_le_iff hn).2 (hAB i).le⟩
    rw [Finset.mem_singleton.1 hr, lift_lieBracketRelation]
    exact hB⟩

variable (K)

theorem cor_z2_a : GroupPointwiseStable K {commutatorRelator} :=
  fun ε hε => (z2_pointwise_uniform ε hε).imp fun _ h => ⟨h.1, h.2 K⟩

theorem cor_z2_b : GroupRankStable K {commutatorRelator} :=
  fun ε hε => (z2_rank_uniform ε hε).imp fun _ h => ⟨h.1, h.2 K⟩

theorem cor_z2_c : GLStable K {commutatorRelator} :=
  fun ε hε => (z2_gl_uniform ε hε).imp fun _ h => ⟨h.1, h.2 K⟩

theorem cor_poly_a : AlgRankStable K {commutatorRelation K} :=
  fun ε hε => (poly_rank_uniform ε hε).imp fun _ h => ⟨h.1, h.2 K⟩

theorem cor_poly_b : LiePointwiseStable K {lieBracketRelation K} :=
  fun ε hε => (lie_pointwise_uniform ε hε).imp fun _ h => ⟨h.1, h.2 K⟩

theorem cor_laurent : AlgRankStable K (laurentRelations K) :=
  fun ε hε => (laurent_rank_uniform ε hε).imp fun _ h => ⟨h.1, h.2 K⟩

theorem prop_delta : B0044.Statements.AlmostCommutingRankDistance.{u} := B0044.R0100

theorem cor_delta (ε δ : ℝ) (hε : 0 < ε)
    (h : ∀ (k : Type u) [Field k] (n : ℕ) (A B : Matrix (Fin n) (Fin n) k),
      ((A * B - B * A).rank : ℝ) < δ * n →
        ∃ A' B' : Matrix (Fin n) (Fin n) k, A' * B' = B' * A' ∧
          ((A - A').rank : ℝ) < ε * n ∧ ((B - B').rank : ℝ) < ε * n ∧
          (IsUnit A → IsUnit A') ∧ (IsUnit B → IsUnit B')) :
    (ε ≤ 1 / 4 → δ ≤ 1 / (⌊1 / (4 * ε)⌋₊ : ℝ) ^ 2) ∧ (ε ≤ 1 / 64 → δ < 19 * ε ^ 2) :=
  B0044.delta_le_of_stable (F := ULift.{u} ℚ) ε δ hε fun n A B hAB => by
    obtain ⟨A', B', hc, hA, hB, -⟩ := h (ULift.{u} ℚ) n A B hAB
    exact ⟨A', B', hc, hA, hB⟩

end

end P0010
