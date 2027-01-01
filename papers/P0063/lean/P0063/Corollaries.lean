module

public import P0063.Valuation
public import P0063.Completion
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

@[expose] public section

noncomputable section

namespace P0063

open B0176

universe u v w

section Letters

variable {B : Type u} [CommRing B] {X : Type w}

theorem letter_mem_augmentationIdeal (x : X) : FreeAlgebra.ι B x ∈ augmentationIdeal B X := by
  show FreeAlgebra.lift B (0 : X → B) (FreeAlgebra.ι B x) = 0
  rw [FreeAlgebra.lift_ι_apply]
  rfl

theorem span_letters_eq_augmentationIdeal :
    Ideal.span (Set.range (FreeAlgebra.ι B : X → FreeAlgebra B X)) = augmentationIdeal B X := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    exact letter_mem_augmentationIdeal x
  · intro p hp
    have hp1 : p ∈ lowIdeal 1 := mem_lowIdeal.mpr fun w hw => by
      cases w with
      | nil => exact (mem_augmentationIdeal p).mp hp
      | cons x w => simp at hw
    set e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := B) (X := X)
    have hsum : p = ∑ m ∈ (e p).coeff.support,
        e.symm (MonoidAlgebra.single m ((e p).coeff m)) := by
      conv_lhs => rw [← e.symm_apply_apply p, ← MonoidAlgebra.sum_coeff_single (e p)]
      rw [Finsupp.sum, map_sum]
    rw [hsum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [symm_single, Algebra.smul_def, FreeMonoid.lift_apply]
    refine Ideal.mul_mem_left _ _ ?_
    have hne : FreeMonoid.toList m ≠ [] := by
      intro h
      have h0 := mem_lowIdeal.mp hp1 (FreeMonoid.toList m) (by rw [h]; exact Nat.zero_lt_one)
      exact Finsupp.mem_support_iff.mp hm h0
    rw [← List.dropLast_append_getLast hne, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)

theorem twoSided_span_letters_eq_augmentationIdeal :
    (TwoSidedIdeal.span (Set.range (FreeAlgebra.ι B : X → FreeAlgebra B X))).asIdeal =
      augmentationIdeal B X := by
  apply le_antisymm
  · intro p hp
    rw [TwoSidedIdeal.mem_asIdeal] at hp
    have hle : TwoSidedIdeal.span (Set.range (FreeAlgebra.ι B : X → FreeAlgebra B X)) ≤
        TwoSidedIdeal.ker (FreeAlgebra.algebraMapInv (R := B) (X := X)) := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      exact RingHom.mem_ker.mp (letter_mem_augmentationIdeal x)
    exact RingHom.mem_ker.mpr ((TwoSidedIdeal.mem_ker _).mp (hle hp))
  · rw [← span_letters_eq_augmentationIdeal, Ideal.span_le]
    intro p hp
    exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hp)

end Letters

section Balls

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

theorem nestedBallsCondition_of_isSphericallyComplete (h : IsSphericallyComplete v) :
    NestedBallsCondition v := by
  intro c ρ hanti _ hempty
  exfalso
  obtain ⟨x, hx⟩ := h (Set.range fun n => (c n, ρ n)) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ _
    rcases le_total n m with hnm | hmn
    · exact Or.inr (hanti hnm)
    · exact Or.inl (hanti hmn))
  have hmem : x ∈ ⋂ n, closedBall v (c n) (ρ n) := Set.mem_iInter.mpr fun n => hx _ ⟨n, rfl⟩
  rw [hempty] at hmem
  exact hmem

end Balls

section Criterion

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

theorem sum_append_zero_mul {r t : ℕ} (f : Fin r → K) (g : Fin (r + t) → K) :
    ∑ k, Fin.append f (0 : Fin t → K) k * g k = ∑ k, f k * g (Fin.castAdd t k) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero]

theorem append_zero_mem {r t : ℕ} {f : Fin r → K} (hf : ∀ k, f k ∈ integer v)
    (k : Fin (r + t)) : Fin.append f (0 : Fin t → K) k ∈ integer v := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · rw [Fin.append_left]
    exact hf k
  · rw [Fin.append_right]
    exact zero_mem _

theorem finitelyGeneratedInterpolation_mono {r s : ℕ} (hrs : r ≤ s)
    (h : FinitelyGeneratedInterpolation v s) : FinitelyGeneratedInterpolation v r := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrs
  intro ℓ u hu ⟨a, ha0, haV, hℓa⟩ hℓu
  let ℓ' : ℕ → Fin (r + t) → K := fun i => Fin.append (ℓ i) 0
  let u' : ℕ → Fin (r + t) → K := fun j => Fin.append (u j) 0
  have hu' : ∀ j k, u' j k ∈ integer v := fun j k => append_zero_mem (hu j) k
  have hℓa' : ∀ i k, a * ℓ' i k ∈ integer v := by
    intro i k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [ℓ', Fin.append_left]
      exact hℓa i k
    · simp only [ℓ', Fin.append_right, Pi.zero_apply, mul_zero]
      exact zero_mem _
  have hℓu' : ∀ i j, (∑ k, ℓ' i k * u' j k) ∈ integer v := by
    intro i j
    simp only [ℓ']
    rw [sum_append_zero_mul]
    simpa only [u', Fin.append_left] using hℓu i j
  obtain ⟨m, C', hC', hℓC', hspan'⟩ := h ℓ' u' hu' ⟨a, ha0, haV, hℓa'⟩ hℓu'
  refine ⟨m, fun l k => C' l (Fin.castAdd t k), fun l k => hC' _ _, fun i l => ?_, fun j => ?_⟩
  · have h1 := hℓC' i l
    simp only [ℓ'] at h1
    rwa [sum_append_zero_mul] at h1
  · obtain ⟨d, hd, hdu⟩ := hspan' j
    refine ⟨d, hd, fun k => ?_⟩
    have h1 := hdu (Fin.castAdd t k)
    simpa only [u', Fin.append_left] using h1

variable [Nontrivial Γ]

theorem cor_witness_rank (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hP : ¬ (InterpolationOver Γ ℕ ∧ NestedBallsCondition v)) :
    ∃ (r : ℕ) (C : Mat (PowerSeries (integer v)) (r + 1) (2 * r + 1))
      (A : Mat (PowerSeries (integer v)) (2 * r + 1) (2 * r + 1)),
      (r = 1 ∨ r = 2) ∧ C * A = 0 ∧ ∀ (X : Type w) (x : X),
        2 * r + 1 < innerRank (C.map (Series.ofPowerSeries x)) +
          innerRank (A.map (Series.ofPowerSeries x)) ∧
        ¬ FlatKernel (C.map (Series.ofPowerSeries x)) ∧
        innerRank ((A.map (Series.ofPowerSeries x)).map
          (Series.map (Subtype.val : integer v → K))) ≤ r ∧
        r + 1 ≤ innerRank (A.map (Series.ofPowerSeries x)) ∧
        innerRank ((A.map (Series.ofPowerSeries x)).map
          (Series.map (Subtype.val : integer v → K))) <
          innerRank (A.map (Series.ofPowerSeries x)) := by
  obtain ⟨r, C, A, hr, hCA, hw⟩ := (thm_valuation.{u, v, w}.1 K Γ v hsurj).2.2.2.1 hP
  refine ⟨r, C, A, hr, hCA, fun X x => ?_⟩
  obtain ⟨hsum, hK, hflat⟩ := hw X x
  have hC : innerRank (C.map (Series.ofPowerSeries x)) ≤ r + 1 :=
    innerRank_le_of_eq_mul 1 (C.map (Series.ofPowerSeries x)) (Matrix.one_mul _).symm
  refine ⟨hsum, hflat, hK, by omega, by omega⟩

theorem cor_two_rows (hsurj : ∀ γ : Γ, ∃ x, v x = γ) :
    (FinitelyGeneratedInterpolation v 2 ↔ InterpolationOver Γ ℕ ∧ NestedBallsCondition v) ∧
      ∀ (X : Type w) [Nonempty X] [Countable X],
        ((∀ A : Mat (Series (integer v) X) 3 5, FlatKernel A) ↔
          InterpolationOver Γ ℕ ∧ NestedBallsCondition v) ∧
        ((∀ (P : Mat (Series (integer v) X) 3 5) (Q : Mat (Series (integer v) X) 5 5),
            P * Q = 0 → innerRank P + innerRank Q ≤ 5) ↔
          InterpolationOver Γ ℕ ∧ NestedBallsCondition v) := by
  have hV := thm_valuation.{u, v, w}.1 K Γ v hsurj
  have hF : FinitelyGeneratedInterpolation v 2 ↔
      InterpolationOver Γ ℕ ∧ NestedBallsCondition v :=
    ⟨fun h => hV.2.2.1.1 ⟨finitelyGeneratedInterpolation_mono (by norm_num) h, h⟩,
      fun hP => hV.2.1.2 hP 2⟩
  refine ⟨hF, fun X _ _ => ⟨⟨fun h => ?_, fun hP => ?_⟩, ⟨fun h => ?_, fun hP => ?_⟩⟩⟩
  · by_contra hP
    obtain ⟨C, A, -, hw⟩ := exists_smallWitness (fun h2 => hP (hF.1 h2))
    obtain ⟨x⟩ := ‹Nonempty X›
    exact (hw X x).2.1 (h _)
  · exact fun A => (cor_weak_dimension_tests hsurj X).1.2 hP A
  · by_contra hP
    obtain ⟨C, A, hCA, hw⟩ := exists_smallWitness (fun h2 => hP (hF.1 h2))
    obtain ⟨x⟩ := ‹Nonempty X›
    have hsum := (hw X x).1
    have hz : C.map (Series.ofPowerSeriesHom x) * A.map (Series.ofPowerSeriesHom x) = 0 := by
      rw [← Matrix.map_mul, hCA, Matrix.map_zero _ (map_zero _)]
    have h5 : innerRank (C.map (Series.ofPowerSeries x)) +
        innerRank (A.map (Series.ofPowerSeries x)) ≤ 5 := h _ _ hz
    omega
  · exact fun P Q hPQ => ((hV.1 X).2.1.2 hP).2 P Q hPQ

theorem cor_degreewise_valuation (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (X : Type w) [Nonempty X]
    [Finite X] :
    (HasWeakGlobalDimension (Series.degreewiseFinite (integer v) X) 2 ↔
        InterpolationOver Γ ℕ ∧ NestedBallsCondition v) ∧
      (IsSylvesterDomain (Series.degreewiseFinite (integer v) X) ↔
        InterpolationOver Γ ℕ ∧ NestedBallsCondition v) ∧
      ((∀ {m n : ℕ} (A : Mat (Series.degreewiseFinite (integer v) X) m n),
          innerRank A =
            innerRank ((A.map Subtype.val).map (Series.map (Subtype.val : integer v → K)))) ↔
        InterpolationOver Γ ℕ ∧ NestedBallsCondition v) ∧
      (HasWeakGlobalDimension (augmentationCompletion (integer v) X) 2 ↔
        InterpolationOver Γ ℕ ∧ NestedBallsCondition v) ∧
      (IsSylvesterDomain (augmentationCompletion (integer v) X) ↔
        InterpolationOver Γ ℕ ∧ NestedBallsCondition v) := by
  have hR := (thm_valuation.{u, v, w}.1 K Γ v hsurj).1 X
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
  have hD := (HasWeakGlobalDimension.ringEquiv_iff e).trans hR.1
  have hS := (IsSylvesterDomain.ringEquiv_iff e).trans hR.2.1
  exact ⟨hD, hS, hrank.trans hR.2.2.1,
    (HasWeakGlobalDimension.ringEquiv_iff (completionEquiv (integer v) X)).symm.trans hD,
    (IsSylvesterDomain.ringEquiv_iff (completionEquiv (integer v) X)).symm.trans hS⟩

end Criterion

section RealPowerSeries

variable (K : Type u) [Field K] (Γ : AddSubgroup ℝ) [Nontrivial Γ]
  (v : AddValuation K (WithTop Γ))

theorem cor_power_series_coherent (hsurj : ∀ γ : Γ, ∃ x, v x = γ) :
    IsRightCoherent (PowerSeries (integer v)) ↔ RealCondition Γ v :=
  (IsRightCoherent.ringEquiv_iff Series.toPowerSeries).symm.trans
    (thm_valuation.{u, 0, 0}.2 K Γ v hsurj Unit).2.1

end RealPowerSeries

section Hahn

theorem hahnCounterexample_of_valuation : Statements.HahnCounterexample.{u, w} := by
  intro k _ U hU v
  let Γ := Filter.Germ (U : Filter ℕ) ℤ
  let δ : Γ := ((fun _ => (1 : ℤ) : ℕ → ℤ) : Γ)
  let lam : Γ := ((fun i => (i : ℤ) : ℕ → ℤ) : Γ)
  let c : HahnSeries Γ k := HahnSeries.single δ 1
  let a : HahnSeries Γ k := HahnSeries.single lam 1
  have hvc : v c = δ := addVal_single Γ k δ
  have hva : v a = lam := addVal_single Γ k lam
  have ha0 : a ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hc : 0 < v c := by
    rw [hvc]
    exact WithTop.coe_lt_coe.mpr (germ_pos U)
  have hcTop : v c ≠ ⊤ := by
    rw [hvc]
    exact WithTop.coe_ne_top
  have hac : ∀ n : ℕ, n • v c < v a := by
    intro n
    rw [hvc, hva, ← WithTop.coe_nsmul]
    exact WithTop.coe_lt_coe.mpr (nsmul_lt_germ U hU n)
  have : Nontrivial Γ := nontrivial_of_lt _ _ (germ_pos U)
  have hsurj := addVal_surjective Γ k
  have hP : InterpolationOver Γ ℕ ∧ NestedBallsCondition v :=
    ⟨interpolationOver_germ U hU,
      nestedBallsCondition_of_isSphericallyComplete (isSphericallyComplete_addVal Γ k)⟩
  have hinc := higherRankIncoherence (HahnSeries Γ k) Γ v a c ha0 hc hac
  have hV := thm_valuation.{u, 0, w}.1 (HahnSeries Γ k) Γ v hsurj
  have hV0 := thm_valuation.{u, 0, 0}.1 (HahnSeries Γ k) Γ v hsurj
  refine ⟨isRightCoherent_integer v, hasWeakGlobalDimension_integer v hc hcTop, ?_, hinc.1,
    fun X _ _ => ?_⟩
  · exact ((hV0.1 Unit).1.2 hP).of_ringEquiv Series.toPowerSeries
  · exact ⟨(hV.1 X).1.2 hP, (hV.1 X).2.1.2 hP, (hV.1 X).2.2.1.2 hP, (hinc.2 X).1, (hinc.2 X).2⟩

end Hahn

end P0063
