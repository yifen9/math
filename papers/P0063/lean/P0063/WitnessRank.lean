module

public import P0063.Theorems

@[expose] public section

noncomputable section

namespace P0063

open B0176

universe u v w

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

theorem exists_smallWitness_rank {r : ℕ} (h : ¬ FinitelyGeneratedInterpolation v r) :
    ∃ (C : Mat (PowerSeries (integer v)) (r + 1) (2 * r + 1))
      (A : Mat (PowerSeries (integer v)) (2 * r + 1) (2 * r + 1)),
      C * A = 0 ∧ ∀ (X : Type w) (x : X),
        innerRank (C.map (Series.ofPowerSeries x)) = r + 1 ∧
        r + 1 ≤ innerRank (A.map (Series.ofPowerSeries x)) ∧
        2 * r + 1 < innerRank (C.map (Series.ofPowerSeries x)) +
          innerRank (A.map (Series.ofPowerSeries x)) ∧
        ¬ FlatKernel (C.map (Series.ofPowerSeries x)) ∧
        innerRank ((A.map (Series.ofPowerSeries x)).map (Series.map (Subtype.val : integer v → K)))
          ≤ r := by
  obtain ⟨Cs, As, Rs, hCA, hAR, ⟨Pk, Qk, hPQ⟩, hrankC, hrankA, hflat⟩ := exists_blocks h
  let e : Fin (2 * r + 1) ≃ Fin r ⊕ Fin (r + 1) :=
    (finCongr (by omega : 2 * r + 1 = r + (r + 1))).trans finSumFinEquiv.symm
  let C : Mat (PowerSeries (integer v)) (r + 1) (2 * r + 1) := Cs.submatrix id e
  let A : Mat (PowerSeries (integer v)) (2 * r + 1) (2 * r + 1) := As.submatrix e e
  let R : Mat (PowerSeries (integer v)) (2 * r + 1) (r + 1) := Rs.submatrix e id
  have hCs : Cs = C.submatrix id e.symm := by
    refine Matrix.ext fun i j => ?_
    simp [C]
  have hAs : As = A.submatrix e.symm e.symm := by
    refine Matrix.ext fun i j => ?_
    simp [A]
  have hRs : Rs = R.submatrix e.symm id := by
    refine Matrix.ext fun i j => ?_
    simp [R]
  have hCA' : C * A = 0 := by
    simp only [C, A]
    rw [Matrix.submatrix_mul_equiv, hCA]
    rfl
  have hAR' : A * R = 0 := by
    simp only [A, R]
    rw [Matrix.submatrix_mul_equiv, hAR]
    rfl
  have hC : r + 1 ≤ innerRank C := le_innerRank fun s P Q hPQ =>
    hrankC s P (Q.submatrix id e.symm) (by rw [hCs, hPQ, mul_submatrix, Matrix.submatrix_id_id])
  have hA : r + 1 ≤ innerRank A := le_innerRank fun s P Q hPQ =>
    hrankA s (P.submatrix e.symm id) (Q.submatrix id e.symm) (by rw [hAs, hPQ, mul_submatrix])
  have hno : ∀ (l : ℕ) (U : Mat (PowerSeries (integer v)) (2 * r + 1) l)
      (D : Mat (PowerSeries (integer v)) l (2 * r + 1)), -C * U = 0 → A = U * D → D * R ≠ 0 := by
    intro l U D hU hUD hDR
    refine hflat l (U.submatrix e.symm id) (D.submatrix id e.symm) ?_ ?_ ?_
    · rw [hCs, submatrix_mul_submatrix_equiv]
      rw [Matrix.neg_mul, neg_eq_zero] at hU
      exact hU
    · rw [hAs, hUD, mul_submatrix]
    · rw [hRs, submatrix_mul_submatrix_equiv, hDR]
  have hAK : A.map (PowerSeries.map (integer v).subtype) =
      Pk.submatrix e id * Qk.submatrix id e := by
    simp only [A]
    rw [← Matrix.submatrix_map, hPQ, mul_submatrix]
  refine ⟨C, A, hCA', fun X x => ?_⟩
  have hφ := Series.restrictToLetter_ofPowerSeries (B := integer v) x
  have hCx : innerRank (C.map (Series.ofPowerSeries x)) = innerRank C := by
    rw [show C.map (Series.ofPowerSeries x) = C.map (Series.ofPowerSeriesHom x) from rfl,
      innerRank_map_eq_of_leftInverse _ (Series.restrictToLetter x) hφ]
  have hAx : innerRank (A.map (Series.ofPowerSeries x)) = innerRank A := by
    rw [show A.map (Series.ofPowerSeries x) = A.map (Series.ofPowerSeriesHom x) from rfl,
      innerRank_map_eq_of_leftInverse _ (Series.restrictToLetter x) hφ]
  have hCle : innerRank (C.map (Series.ofPowerSeries x)) ≤ r + 1 :=
    innerRank_le_of_eq_mul 1 (C.map (Series.ofPowerSeries x)) (Matrix.one_mul _).symm
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · have hTA : -C * A = 0 := by rw [Matrix.neg_mul, hCA', neg_zero]
    have key := flatKernel_descends (S := PowerSeries (integer v)) (T := Series (integer v) X)
      (Series.ofPowerSeriesHom x) (Series.restrictToLetter x) hφ (-C) A R hTA hAR' hno
    have e1 : (-C).map (Series.ofPowerSeries x) = (-C).map (Series.ofPowerSeriesHom x) :=
      Matrix.ext fun _ _ => (Series.ofPowerSeriesHom_apply x _).symm
    have e' : (-C).map (Series.ofPowerSeries x) = -C.map (Series.ofPowerSeries x) :=
      Matrix.map_neg _ (fun a => by
        rw [← Series.ofPowerSeriesHom_apply, ← Series.ofPowerSeriesHom_apply, map_neg]) C
    rw [e1] at e'
    rw [e'] at key
    exact fun hF => key hF.neg
  · have e1 : (A.map (Series.ofPowerSeries x)).map (Series.map (Subtype.val : integer v → K)) =
        (A.map (PowerSeries.map (integer v).subtype)).map (Series.ofPowerSeriesHom x) :=
      Matrix.ext fun i j => Series.map_ofPowerSeries (integer v).subtype x (A i j)
    rw [e1]
    exact innerRank_map_le_of_eq_mul _ _ _ hAK

variable [Nontrivial Γ]

theorem cor_witness_blocks (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hP : ¬ (InterpolationOver Γ ℕ ∧ NestedBallsCondition v)) :
    ∃ (r : ℕ) (C : Mat (PowerSeries (integer v)) (r + 1) (2 * r + 1))
      (A : Mat (PowerSeries (integer v)) (2 * r + 1) (2 * r + 1)),
      (r = 1 ∨ r = 2) ∧ C * A = 0 ∧ ∀ (X : Type w) (x : X),
        innerRank (C.map (Series.ofPowerSeries x)) = r + 1 ∧
        r + 1 ≤ innerRank (A.map (Series.ofPowerSeries x)) ∧
        2 * r + 1 < innerRank (C.map (Series.ofPowerSeries x)) +
          innerRank (A.map (Series.ofPowerSeries x)) ∧
        ¬ FlatKernel (C.map (Series.ofPowerSeries x)) ∧
        innerRank ((A.map (Series.ofPowerSeries x)).map (Series.map (Subtype.val : integer v → K)))
          ≤ r := by
  have hV := thm_valuation.{u, v, w}.1 K Γ v hsurj
  have hr : ¬ FinitelyGeneratedInterpolation v 1 ∨ ¬ FinitelyGeneratedInterpolation v 2 := by
    by_contra hcon
    push Not at hcon
    exact hP (hV.2.2.1.1 hcon)
  rcases hr with h1 | h2
  · obtain ⟨C, A, hCA, hX⟩ := exists_smallWitness_rank h1
    exact ⟨1, C, A, Or.inl rfl, hCA, hX⟩
  · obtain ⟨C, A, hCA, hX⟩ := exists_smallWitness_rank h2
    exact ⟨2, C, A, Or.inr rfl, hCA, hX⟩

end P0063
