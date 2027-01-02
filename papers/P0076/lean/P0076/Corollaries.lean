module

public import P0076.Theorems

public section

namespace P0076

open B0199 B0199.Cyclic B0198.Arithmetic B0198.Twists NumberField Filter Topology

theorem cor_sparse_self_dual (𝒜 : CyclicRealizationClass) (hE : SelmerHypotheses 𝒜)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (A : CyclicRealization p F L) (hA : A ∈ 𝒜 p F L)
    (hS : A.SelfDualConstituents) :
    (∀ H, {χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥}.Finite) ∧
      Tendsto (fun H => ({χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥}.ncard : ℝ) /
        scale p F L H) atTop (𝓝 0) :=
  selmer_bad thm_generating_classes hE hp2 hA hS

theorem cor_dual_selmer (𝒜 : CyclicRealizationClass) (hE : GeneralSelmerHypotheses 𝒜)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (A : CyclicRealization p F L) (hA : A ∈ 𝒜 p F L)
    (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
    (i j : Fin D.length) (hij : ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0)
    (χ : PChar p F L) :
    FiniteDimensional ℚ_[p] (partSelmer A D i χ) ∧ FiniteDimensional ℚ_[p] (partSelmer A D j χ) ∧
      Module.finrank ℚ_[p] (partSelmer A D i χ) = Module.finrank ℚ_[p] (partSelmer A D j χ) :=
  dualSelmer_of_lieBetti hE hp2 hA (lieBettiIdentity hE hA) D i j hij χ

theorem cor_sparse_general (𝒜 : CyclicRealizationClass) (hE : GeneralSelmerHypotheses 𝒜)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (A : CyclicRealization p F L) (hA : A ∈ 𝒜 p F L) :
    (∀ H, {χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥}.Finite) ∧
      Tendsto (fun H => ({χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥}.ncard : ℝ) /
        scale p F L H) atTop (𝓝 0) :=
  selmerSparse_of_dualSelmer thm_generating_classes hE.toSelmerHypotheses hp2 hA
    (dualSelmer_of_lieBetti hE hp2 hA (lieBettiIdentity hE hA))

theorem cor_moments_self_dual (𝒜 : CyclicRealizationClass) (hE : MomentHypotheses 𝒜)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (A : CyclicRealization p F L) (hA : A ∈ 𝒜 p F L)
    (hS : A.SelfDualConstituents) : A.NewCorankMomentsBounded :=
  newCorankMomentsBounded_of_selfDual thm_generating_classes hE hp2 hA hS

theorem cor_moments_general (𝒜 : CyclicRealizationClass) (hE : GeneralMomentHypotheses 𝒜)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (A : CyclicRealization p F L) (hA : A ∈ 𝒜 p F L) :
    A.NewCorankMomentsBounded :=
  boundedNewRankMoments_of_dualSelmer thm_generating_classes hE.toMomentHypotheses hp2 hA
    (dualSelmer_of_lieBetti hE.toGeneralSelmerHypotheses hp2 hA
      (lieBettiIdentity hE.toGeneralSelmerHypotheses hA))

theorem cor_single_stability_self_dual (𝒜 : CyclicRealizationClass)
    (𝒞 : CurveRealizationClass) (hE : StabilityHypotheses 𝒜 𝒞) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (A : CyclicRealization p F L) (hA : A ∈ 𝒜 p F L)
    (hS : A.SelfDualConstituents) :
    Tendsto (fieldMass p F L fun B => A.pointsOver B = A.pointsOver ⊥ ∧ A.corank B = A.corank ⊥)
      atTop (𝓝 1) := by
  have h := thm_diophantine_stability.1 𝒜 𝒞 hE p hp2 F L 1 0 (fun _ => A) Fin.elim0
    (fun _ => hA) (fun _ => hS) (fun j => j.elim0) (fun j => j.elim0)
  unfold StableAlmostAlways at h
  refine h.congr fun X => ?_
  congr 1
  funext B
  exact propext ⟨fun hB => hB.1 0, fun hB => ⟨fun _ => hB, fun j => j.elim0⟩⟩

theorem cor_single_stability_general (𝒜 : CyclicRealizationClass)
    (𝒞 : CurveRealizationClass) (hE : GeneralStabilityHypotheses 𝒜 𝒞) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (A : CyclicRealization p F L) (hA : A ∈ 𝒜 p F L) :
    Tendsto (fieldMass p F L fun B => A.pointsOver B = A.pointsOver ⊥ ∧ A.corank B = A.corank ⊥)
      atTop (𝓝 1) := by
  have h := thm_diophantine_stability.2 𝒜 𝒞 hE p hp2 F L 1 0 (fun _ => A) Fin.elim0
    (fun _ => hA) (fun j => j.elim0)
  unfold StableAlmostAlways at h
  refine h.congr fun X => ?_
  congr 1
  funext B
  exact propext ⟨fun hB => hB.1 0, fun hB => ⟨fun _ => hB, fun j => j.elim0⟩⟩

theorem cor_curve_stability_self_dual (𝒜 : CyclicRealizationClass)
    (𝒞 : CurveRealizationClass) (hE : StabilityHypotheses 𝒜 𝒞) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (l : ℕ) (X : Fin l → CurveRealization p F L) (hX : ∀ j, X j ∈ 𝒞 p F L)
    (hS : ∀ j, (X j).jacobian.SelfDualConstituents) :
    Tendsto (fieldMass p F L fun B => ∀ j,
      {x : (X j).Pts | ∀ g ∈ B.fixingSubgroup, g • x = x} = {x | ∀ g : Gal(L/F), g • x = x})
      atTop (𝓝 1) := by
  have h := thm_diophantine_stability.1 𝒜 𝒞 hE p hp2 F L 0 l Fin.elim0 X
    (fun i => i.elim0) (fun i => i.elim0) hX hS
  unfold StableAlmostAlways at h
  refine h.congr fun Y => ?_
  congr 1
  funext B
  exact propext ⟨fun hB => hB.2, fun hB => ⟨fun i => i.elim0, hB⟩⟩

theorem cor_curve_stability_general (𝒜 : CyclicRealizationClass)
    (𝒞 : CurveRealizationClass) (hE : GeneralStabilityHypotheses 𝒜 𝒞) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (l : ℕ) (X : Fin l → CurveRealization p F L)
    (hX : ∀ j, X j ∈ 𝒞 p F L) :
    Tendsto (fieldMass p F L fun B => ∀ j,
      {x : (X j).Pts | ∀ g ∈ B.fixingSubgroup, g • x = x} = {x | ∀ g : Gal(L/F), g • x = x})
      atTop (𝓝 1) := by
  have h := thm_diophantine_stability.2 𝒜 𝒞 hE p hp2 F L 0 l Fin.elim0 X
    (fun i => i.elim0) hX
  unfold StableAlmostAlways at h
  refine h.congr fun Y => ?_
  congr 1
  funext B
  exact propext ⟨fun hB => hB.2, fun hB => ⟨fun i => i.elim0, hB⟩⟩

end P0076
