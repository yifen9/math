module

public import P0063.Theorems
public import Mathlib.Data.Set.Finite.List

@[expose] public section

noncomputable section

namespace P0063

open B0176

universe u v w z

section Transport

variable {S : Type u} {T : Type v} [Ring S] [Ring T]

theorem innerRank_map_ringEquiv (e : S ≃+* T) {m n : ℕ} (A : Mat S m n) :
    innerRank (A.map e) = innerRank A :=
  innerRank_map_eq_of_leftInverse (e : S →+* T) (e.symm : T →+* S) (fun a => by simp) A

theorem IsSylvesterDomain.of_ringEquiv (e : S ≃+* T) (h : IsSylvesterDomain S) :
    IsSylvesterDomain T := by
  have : Nontrivial S := h.1
  refine ⟨e.symm.surjective.nontrivial, fun P Q hPQ => ?_⟩
  have hz : P.map e.symm * Q.map e.symm = 0 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_zero _ (map_zero _)]
  have h2 := h.2 _ _ hz
  rwa [innerRank_map_ringEquiv e.symm, innerRank_map_ringEquiv e.symm] at h2

theorem IsSylvesterDomain.ringEquiv_iff (e : S ≃+* T) :
    IsSylvesterDomain S ↔ IsSylvesterDomain T :=
  ⟨IsSylvesterDomain.of_ringEquiv e, IsSylvesterDomain.of_ringEquiv e.symm⟩

theorem HasFreeRightKernels.ringEquiv_iff (e : S ≃+* T) :
    HasFreeRightKernels S ↔ HasFreeRightKernels T :=
  ⟨HasFreeRightKernels.of_ringEquiv e, HasFreeRightKernels.of_ringEquiv e.symm⟩

theorem WeakDimensionLETwo.ringEquiv_iff (e : S ≃+* T) :
    WeakDimensionLETwo S ↔ WeakDimensionLETwo T :=
  ⟨WeakDimensionLETwo.of_ringEquiv e, WeakDimensionLETwo.of_ringEquiv e.symm⟩

theorem HasWeakGlobalDimension.ringEquiv_iff (e : S ≃+* T) {n : ℕ} :
    HasWeakGlobalDimension S n ↔ HasWeakGlobalDimension T n :=
  ⟨HasWeakGlobalDimension.of_ringEquiv e, HasWeakGlobalDimension.of_ringEquiv e.symm⟩

theorem isRightCoherent_of_hasFreeRightKernels (h : HasFreeRightKernels S) :
    IsRightCoherent S := fun A => by
  obtain ⟨l, U, hU, -⟩ := h A
  exact ⟨l, U, hU⟩

end Transport

section Finite

variable {B : Type u} [Ring B] {X : Type w}

theorem mem_degreewiseFinite_of_finite [Finite X] (f : Series B X) :
    f ∈ Series.degreewiseFinite B X := by
  intro n
  exact (List.finite_length_eq X n).subset fun _ hw => hw.1

def degreewiseEquiv (B : Type u) [Ring B] (X : Type w) [Finite X] :
    Series.degreewiseFinite B X ≃+* Series B X :=
  RingEquiv.ofBijective (Series.degreewiseFinite B X).subtype
    ⟨Subtype.val_injective, fun f => ⟨⟨f, mem_degreewiseFinite_of_finite f⟩, rfl⟩⟩

theorem degreewiseEquiv_apply [Finite X] (f : Series.degreewiseFinite B X) :
    degreewiseEquiv B X f = f.1 := rfl

theorem cor_finite_alphabet [Finite X] :
    Series.degreewiseFinite B X = ⊤ ∧ Function.Bijective (Series.degreewiseFinite B X).subtype :=
  ⟨eq_top_iff.mpr fun f _ => mem_degreewiseFinite_of_finite f,
    ⟨Subtype.val_injective, fun f => ⟨⟨f, mem_degreewiseFinite_of_finite f⟩, rfl⟩⟩⟩

end Finite

section Principal

variable (B : Type u) [CommRing B] [IsDomain B] [IsPrincipalIdealRing B] (K : Type v) [Field K]
  [Algebra B K] [IsFractionRing B K] (X : Type w)

theorem cor_principal_coherent :
    IsRightCoherent (Series B X) ∧ IsRightCoherent (Series B X)ᵐᵒᵖ ∧
      IsRightCoherent (Series.degreewiseFinite B X) ∧
      IsRightCoherent (Series.degreewiseFinite B X)ᵐᵒᵖ ∧
      ∀ {a b : ℕ} (A : Mat (Series.degreewiseFinite B X) a b),
        innerRank (A.map (Series.degreewiseFinite B X).subtype) = innerRank A := by
  have h := thm_principal.{u, u, w, u} B (FractionRing B) (FractionRing B) (RingHom.id _) X
  exact ⟨isRightCoherent_of_hasFreeRightKernels h.1.2.1,
    isRightCoherent_of_hasFreeRightKernels h.1.2.2.1,
    isRightCoherent_of_hasFreeRightKernels h.2.1.2.1,
    isRightCoherent_of_hasFreeRightKernels h.2.1.2.2.1,
    fun A => Series.innerRank_includeMatrix A⟩

end Principal

section Subalphabets

theorem cor_maximizing_enlarge {K : Type v} [Field K] {X : Type w} {a b : ℕ}
    {P : Mat (Series K X) a b} {r : ℕ} (h : InnerRankByFiniteSubalphabets P r) {J J' : Finset X}
    (hJ : innerRank (P.map (Series.restrict J)) = r) (hJJ : J ⊆ J') :
    innerRank (P.map (Series.restrict J')) = r := by
  refine le_antisymm (h.2.1 J') ?_
  rw [← hJ]
  exact Series.innerRank_restrict_mono P hJJ

theorem exists_common_subalphabet {K : Type v} [Field K] {X : Type w} {k : ℕ}
    {a b : Fin k → ℕ} (P : ∀ i, Mat (Series K X) (a i) (b i)) (r : Fin k → ℕ)
    (h : ∀ i, InnerRankByFiniteSubalphabets (P i) (r i)) :
    ∃ J : Finset X, ∀ i, innerRank ((P i).map (Series.restrict J)) = r i := by
  classical
  choose J hJ using fun i => (h i).2.2
  exact ⟨Finset.univ.biUnion J, fun i =>
    cor_maximizing_enlarge (h i) (hJ i) (Finset.subset_biUnion_of_mem J (Finset.mem_univ i))⟩

variable (B : Type u) [CommRing B] [IsDomain B] [IsPrincipalIdealRing B] (K : Type v) [Field K]
  [Algebra B K] [IsFractionRing B K] (X : Type w)

theorem cor_common_subalphabet {k : ℕ} (a b : Fin k → ℕ) :
    (∀ A : ∀ i, Mat (Series B X) (a i) (b i), ∃ J : Finset X, ∀ i,
      innerRank (((A i).map (Series.map (algebraMap B K))).map (Series.restrict J)) =
        innerRank (A i)) ∧
    ∀ A : ∀ i, Mat (Series.degreewiseFinite B X) (a i) (b i), ∃ J : Finset X, ∀ i,
      innerRank ((((A i).map Subtype.val).map (Series.map (algebraMap B K))).map
        (Series.restrict J)) = innerRank (A i) := by
  have h := thm_principal.{u, v, w, v} B K K (RingHom.id K) X
  exact ⟨fun A => exists_common_subalphabet (fun i => (A i).map (Series.map (algebraMap B K)))
      (fun i => innerRank (A i)) fun i => h.1.2.2.2.2 (A i),
    fun A => exists_common_subalphabet
      (fun i => ((A i).map Subtype.val).map (Series.map (algebraMap B K)))
      (fun i => innerRank (A i)) fun i => h.2.1.2.2.2.2 (A i)⟩

theorem innerRank_restrict_integral {a b : ℕ} (A : Mat (Series B X) a b) (J : Finset X) :
    innerRank (A.map (Series.restrict J)) =
      innerRank ((A.map (Series.map (algebraMap B K))).map (Series.restrict J)) := by
  rw [← Series.innerRank_map_eq (K := K) (A.map (Series.restrict J))]
  rfl

theorem cor_integral_subalphabet {a b : ℕ} :
    (∀ A : Mat (Series B X) a b,
      (∀ J : Finset X, innerRank (A.map (Series.restrict J)) ≤ innerRank A) ∧
      (∃ J : Finset X, innerRank (A.map (Series.restrict J)) = innerRank A) ∧
      ∀ J : Finset X,
        innerRank ((A.map (Series.map (algebraMap B K))).map (Series.restrict J)) =
          innerRank A → innerRank (A.map (Series.restrict J)) = innerRank A) ∧
    ∀ A : Mat (Series.degreewiseFinite B X) a b,
      (∀ J : Finset X, innerRank ((A.map Subtype.val).map (Series.restrict J)) ≤ innerRank A) ∧
      (∃ J : Finset X, innerRank ((A.map Subtype.val).map (Series.restrict J)) = innerRank A) ∧
      ∀ J : Finset X,
        innerRank (((A.map Subtype.val).map (Series.map (algebraMap B K))).map
          (Series.restrict J)) = innerRank A →
        innerRank ((A.map Subtype.val).map (Series.restrict J)) = innerRank A ∧
        innerRank (((A.map Subtype.val).map (Series.restrict J)).map
          (degreewiseEquiv B J).symm) = innerRank A := by
  have h := thm_principal.{u, v, w, v} B K K (RingHom.id K) X
  have key : ∀ (A : Mat (Series B X) a b) (r : ℕ),
      InnerRankByFiniteSubalphabets (A.map (Series.map (algebraMap B K))) r →
      (∀ J : Finset X, innerRank (A.map (Series.restrict J)) ≤ r) ∧
      (∃ J : Finset X, innerRank (A.map (Series.restrict J)) = r) ∧
      ∀ J : Finset X, innerRank ((A.map (Series.map (algebraMap B K))).map
        (Series.restrict J)) = r → innerRank (A.map (Series.restrict J)) = r := by
    intro A r hr
    refine ⟨fun J => ?_, ?_, fun J hJ => ?_⟩
    · rw [innerRank_restrict_integral B K X]
      exact hr.2.1 J
    · obtain ⟨J, hJ⟩ := hr.2.2
      exact ⟨J, (innerRank_restrict_integral B K X A J).trans hJ⟩
    · exact (innerRank_restrict_integral B K X A J).trans hJ
  refine ⟨fun A => key A _ (h.1.2.2.2.2 A), fun A => ?_⟩
  obtain ⟨h1, h2, h3⟩ := key (A.map Subtype.val) _ (h.2.1.2.2.2.2 A)
  refine ⟨h1, h2, fun J hJ => ⟨h3 J hJ, ?_⟩⟩
  rw [innerRank_map_ringEquiv (degreewiseEquiv B J).symm]
  exact h3 J hJ

end Subalphabets

end P0063
