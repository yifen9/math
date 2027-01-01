module

public import P0063.Principal

@[expose] public section

noncomputable section

namespace P0063

open B0176

universe u v w z

section General

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

theorem cor_preserved_rank (X : Type w) (h : InnerRanksPreserved v X) {m n : ℕ}
    (A : Mat (Series (integer v) X) m n) :
    InnerRankByFiniteSubalphabets (A.map (Series.map (Subtype.val : integer v → K)))
        (innerRank A) ∧
      ∀ (L : Type z) [Field L] (f : K →+* L),
        innerRank A = innerRank (A.map (Series.map (f ∘ (Subtype.val : integer v → K)))) := by
  set P := A.map (Series.map (Subtype.val : integer v → K))
  have hA : innerRank A = innerRank P := h A
  refine ⟨⟨hA.symm, fun J => ?_, ?_⟩, fun L _ f => ?_⟩
  · rw [hA]
    exact innerRank_map_le (Series.restrictRingHom J) P
  · obtain ⟨J, hJ⟩ := Series.finiteSubalphabetRank (K := K) (X := X) P
    exact ⟨J, hJ.trans hA.symm⟩
  · rw [hA]
    exact Series.innerRank_extension f P

variable [Nontrivial Γ]

theorem cor_one_alphabet (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (X : Type w) [Nonempty X]
    (h : WeakDimensionLETwo (Series (integer v) X) ∨ IsSylvesterDomain (Series (integer v) X) ∨
      InnerRanksPreserved v X) :
    (InterpolationOver Γ ℕ ∧ NestedBallsCondition v) ∧ InterpolationOver Γ (ℕ ⊕ X) ∧
      (∀ (Y : Type w) [Nonempty Y] [Countable Y],
        HasWeakGlobalDimension (Series (integer v) Y) 2 ∧
          IsSylvesterDomain (Series (integer v) Y) ∧ InnerRanksPreserved v Y) ∧
      ∀ r, FinitelyGeneratedInterpolation v r := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hP : InterpolationOver Γ ℕ ∧ NestedBallsCondition v := by
    by_contra hP
    have hn := not_criterion_properties hsurj hP X x
    rcases h with h | h | h
    · exact hn.1 h
    · exact hn.2.1 h
    · exact hn.2.2 h
  have hI : InterpolationOver Γ (ℕ ⊕ X) := by
    by_contra hI
    have hn := not_properties_of_not_interpolation hsurj hI
    rcases h with h | h | h
    · exact hn.1 h
    · exact hn.2.1 h
    · exact hn.2.2 h
  have hV := thm_valuation.{u, v, w}.1 K Γ v hsurj
  refine ⟨hP, hI, fun Y _ _ => ?_, hV.2.1.2 hP⟩
  have hY := hV.1 Y
  exact ⟨hY.1.2 hP, hY.2.1.2 hP, hY.2.2.1.2 hP⟩

theorem cor_weak_dimension_tests (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (X : Type w) [Nonempty X]
    [Countable X] :
    (WeakDimensionLETwo (Series (integer v) X) ↔
        InterpolationOver Γ ℕ ∧ NestedBallsCondition v) ∧
      (WeakDimensionLETwo (Series (integer v) X) ↔
        HasWeakGlobalDimension (Series (integer v) X) 2) ∧
      ((∀ A : Mat (Series (integer v) X) 2 3, FlatKernel A) ∧
          (∀ A : Mat (Series (integer v) X) 3 5, FlatKernel A) ↔
        InterpolationOver Γ ℕ ∧ NestedBallsCondition v) ∧
      ((∀ (P : Mat (Series (integer v) X) 2 3) (Q : Mat (Series (integer v) X) 3 3),
            P * Q = 0 → innerRank P + innerRank Q ≤ 3) ∧
          (∀ (P : Mat (Series (integer v) X) 3 5) (Q : Mat (Series (integer v) X) 5 5),
            P * Q = 0 → innerRank P + innerRank Q ≤ 5) ↔
        InterpolationOver Γ ℕ ∧ NestedBallsCondition v) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hV := thm_valuation.{u, v, w}.1 K Γ v hsurj
  have hX := hV.1 X
  have hW : WeakDimensionLETwo (Series (integer v) X) ↔
      InterpolationOver Γ ℕ ∧ NestedBallsCondition v := by
    refine ⟨fun h => ?_, fun hP => ?_⟩
    · by_contra hP
      exact hX.2.2.2 hP h
    · rcases hX.1.2 hP with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨-, h2, -⟩
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
      · exact h2
  have hD : WeakDimensionLETwo (Series (integer v) X) ↔
      HasWeakGlobalDimension (Series (integer v) X) 2 := by
    refine ⟨fun h => hX.1.2 (hW.1 h), fun h => ?_⟩
    rcases h with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨-, h2, -⟩
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)
    · exact h2
  refine ⟨hW, hD, ⟨fun h => ?_, fun hP => ?_⟩, ⟨fun h => ?_, fun hP => ?_⟩⟩
  · by_contra hP
    obtain ⟨r, C, A, hr, -, hw⟩ := hV.2.2.2.1 hP
    have hflat := (hw X x).2.2
    rcases hr with rfl | rfl
    · exact hflat (h.1 _)
    · exact hflat (h.2 _)
  · have h2 : WeakDimensionLETwo (Series (integer v) X) := hW.2 hP
    exact ⟨fun A => h2 A, fun A => h2 A⟩
  · by_contra hP
    obtain ⟨r, C, A, hr, hCA, hw⟩ := hV.2.2.2.1 hP
    have hsum := (hw X x).1
    have hz : C.map (Series.ofPowerSeriesHom x) * A.map (Series.ofPowerSeriesHom x) = 0 := by
      rw [← Matrix.map_mul, hCA, Matrix.map_zero _ (map_zero _)]
    rcases hr with rfl | rfl
    · have h3 : innerRank (C.map (Series.ofPowerSeries x)) +
          innerRank (A.map (Series.ofPowerSeries x)) ≤ 3 := h.1 _ _ hz
      omega
    · have h3 : innerRank (C.map (Series.ofPowerSeries x)) +
          innerRank (A.map (Series.ofPowerSeries x)) ≤ 5 := h.2 _ _ hz
      omega
  · have hS := hX.2.1.2 hP
    exact ⟨fun P Q hPQ => hS.2 P Q hPQ, fun P Q hPQ => hS.2 P Q hPQ⟩

end General

section Real

def RealCondition {K : Type u} [Field K] (Γ : AddSubgroup ℝ) (v : AddValuation K (WithTop Γ)) :
    Prop :=
  ((∃ d : Γ, 0 < d ∧ ∀ g : Γ, 0 < g → d ≤ g) ∨ Γ = ⊤) ∧ BoundedBallChainsIntersect v

variable (K : Type u) [Field K] (Γ : AddSubgroup ℝ) [Nontrivial Γ]
  (v : AddValuation K (WithTop Γ))

theorem cor_real_kernels (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (X : Type w) [Nonempty X] :
    (HasFreeRightKernels (Series (integer v) X) ↔ RealCondition Γ v) ∧
      (HasFreeRightKernels (Series (integer v) X)ᵐᵒᵖ ↔ RealCondition Γ v) := by
  have hR := thm_valuation.{u, 0, w}.2 K Γ v hsurj X
  exact ⟨⟨fun h => hR.2.1.1 (isRightCoherent_of_hasFreeRightKernels h), fun h => (hR.2.2.2 h).1⟩,
    ⟨fun h => hR.2.2.1.1 (isRightCoherent_of_hasFreeRightKernels h), fun h => (hR.2.2.2 h).2⟩⟩

theorem cor_real_degreewise (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (X : Type w) [Nonempty X] [Finite X] :
    (HasWeakGlobalDimension (Series.degreewiseFinite (integer v) X) 2 ↔ RealCondition Γ v) ∧
      (IsSylvesterDomain (Series.degreewiseFinite (integer v) X) ↔ RealCondition Γ v) ∧
      ((∀ {m n : ℕ} (A : Mat (Series.degreewiseFinite (integer v) X) m n),
          innerRank A =
            innerRank ((A.map Subtype.val).map (Series.map (Subtype.val : integer v → K)))) ↔
        RealCondition Γ v) ∧
      (¬ RealCondition Γ v → ¬ WeakDimensionLETwo (Series.degreewiseFinite (integer v) X)) ∧
      (IsRightCoherent (Series.degreewiseFinite (integer v) X) ↔ RealCondition Γ v) ∧
      (IsRightCoherent (Series.degreewiseFinite (integer v) X)ᵐᵒᵖ ↔ RealCondition Γ v) ∧
      (HasFreeRightKernels (Series.degreewiseFinite (integer v) X) ↔ RealCondition Γ v) ∧
      (HasFreeRightKernels (Series.degreewiseFinite (integer v) X)ᵐᵒᵖ ↔ RealCondition Γ v) := by
  have hR := thm_valuation.{u, 0, w}.2 K Γ v hsurj X
  have hF := cor_real_kernels K Γ v hsurj X
  set e := degreewiseEquiv (integer v) X
  have hrank : (∀ {m n : ℕ} (A : Mat (Series.degreewiseFinite (integer v) X) m n),
      innerRank A =
        innerRank ((A.map Subtype.val).map (Series.map (Subtype.val : integer v → K)))) ↔
      InnerRanksPreserved v X := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · intro m n A
      have hA : (A.map e.symm).map Subtype.val = A :=
        Matrix.ext fun i j => e.apply_symm_apply (A i j)
      rw [← innerRank_map_ringEquiv e.symm A, h (A.map e.symm), hA]
    · intro m n A
      rw [← innerRank_map_ringEquiv e A]
      exact h (A.map e)
  exact ⟨(HasWeakGlobalDimension.ringEquiv_iff e).trans hR.1.1,
    (IsSylvesterDomain.ringEquiv_iff e).trans hR.1.2.1, hrank.trans hR.1.2.2.1,
    fun h hW => hR.1.2.2.2 h (hW.of_ringEquiv e), (IsRightCoherent.ringEquiv_iff e).trans hR.2.1,
    (IsRightCoherent.ringEquiv_iff (RingEquiv.op e)).trans hR.2.2.1,
    (HasFreeRightKernels.ringEquiv_iff e).trans hF.1,
    (HasFreeRightKernels.ringEquiv_iff (RingEquiv.op e)).trans hF.2⟩

end Real

end P0063
