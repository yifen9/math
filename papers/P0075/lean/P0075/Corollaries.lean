module

public import P0075.Theorems

public section

namespace P0075

open B0198 B0198.Arithmetic B0198.Twists B0198.Criteria NumberField Filter Topology

theorem cor_local_mass (F : Type) [Field F] [NumberField F] (S : Finset (PrimeIdeal F))
    (Ω : Set (LocalClasses S)) (hΩ : Ω.Nonempty) :
    PositiveLowerDensity (localFamily S Ω) ∧ ∀ P : LocalClasses S → Prop,
      Tendsto (mass (localFamily S Ω) fun a => P (localize S a)) atTop
        (𝓝 (localProbability S Ω P)) :=
  localFamilyMass F S Ω hΩ

theorem cor_full_span (𝒜 : RealizationClass) (w : RootNumbers) (hE : LatticeTheorems 𝒜 w)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (E : WeierstrassCurve F) [E.IsElliptic] (U : Set (SquareClass F))
    (hU : PositiveLowerDensity U) :
    (HasFullSpan L E → Vanishes U (fun a => rank (quadraticTwist E a) - 1) ∧
      ∀ A ∈ 𝒜 F L, Realizes A E → Vanishes U fun a => A.selmerCorank a - 1) ∧
    (ComplexMultiplication E → Vanishes U (fun a => rank (quadraticTwist E a)) ∧
      (ComplexMultiplicationFieldAtTwo E → ∀ A ∈ 𝒜 F L, Realizes A E →
        Vanishes U A.selmerCorank)) :=
  ellipticMinimalRank thm_generating_classes 𝒜 w hE F L E U hU

theorem cor_base_cm (𝒜 : RealizationClass) (w : RootNumbers) (hE : ExternalTheorems 𝒜 w)
    (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic]
    (U : Set (SquareClass F)) (hcm : ComplexMultiplication E) (hU : PositiveLowerDensity U) :
    Tendsto (mass U fun a => rank (quadraticTwist E a) = 0) atTop (𝓝 1) ∧
      Vanishes U fun a => rank (quadraticTwist E a) :=
  complexMultiplicationRanks thm_generating_classes 𝒜 w hE F E U hcm hU

theorem cor_base_cm_realizations (𝒜 : RealizationClass) (hE : RealizationHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (E : WeierstrassCurve F) [E.IsElliptic] (U : Set (SquareClass F))
    (hU : PositiveLowerDensity U) (hcm : ComplexMultiplication E) :
    Tendsto (mass U fun a => rank (quadraticTwist E a) = 0) atTop (𝓝 1) ∧
      Vanishes U (fun a => rank (quadraticTwist E a)) ∧
      (ComplexMultiplicationFieldAtTwo E → ∀ A ∈ 𝒜 F L, Realizes A E →
        Vanishes U A.selmerCorank) := by
  obtain ⟨h, h'⟩ :=
    complexMultiplicationRanksOfRealizations thm_generating_classes 𝒜 hE F L E U hU hcm
  exact ⟨tendsto_mass_zero_of_vanishes hU h, h, h'⟩

theorem cor_selmer_coranks (𝒜 : RealizationClass) (w : RootNumbers) (hE : LatticeTheorems 𝒜 w)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (E : WeierstrassCurve F) [E.IsElliptic] (U : Set (SquareClass F)) (hfs : HasFullSpan L E)
    (hU : PositiveLowerDensity U) (A : AbelianRealization F L) (hA : A ∈ 𝒜 F L)
    (hR : Realizes A E) :
    Tendsto (mass U fun a => A.selmerCorank a ≤ 1) atTop (𝓝 1) ∧
      Vanishes U fun a => A.selmerCorank a - 1 :=
  selmerCoranks thm_generating_classes 𝒜 w hE F L E U hfs hU A hA hR

theorem cor_gaussian_curve (𝒜 : RealizationClass) (w : RootNumbers) (hE : ExternalTheorems 𝒜 w)
    (L : Type) [Field L] [Algebra (CyclotomicField 4 ℚ) L]
    [IsAlgClosure (CyclotomicField 4 ℚ) L] (U : Set (SquareClass (CyclotomicField 4 ℚ)))
    (hU : PositiveLowerDensity U) :
    let E : WeierstrassCurve (CyclotomicField 4 ℚ) := ⟨0, 0, 0, -1, 0⟩
    Vanishes U (fun a => rank (quadraticTwist E a)) ∧
      ∀ A ∈ 𝒜 (CyclotomicField 4 ℚ) L, Realizes A E → Vanishes U A.selmerCorank :=
  gaussianCurveRanks thm_generating_classes 𝒜 w hE L U hU

theorem cor_gaussian_rank_zero (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (L : Type) [Field L] [Algebra (CyclotomicField 4 ℚ) L]
    [IsAlgClosure (CyclotomicField 4 ℚ) L] (U : Set (SquareClass (CyclotomicField 4 ℚ)))
    (hU : PositiveLowerDensity U) :
    let E : WeierstrassCurve (CyclotomicField 4 ℚ) := ⟨0, 0, 0, -1, 0⟩
    Tendsto (mass U fun a => rank (quadraticTwist E a) = 0) atTop (𝓝 1) := by
  intro E
  exact tendsto_mass_zero_of_vanishes hU (cor_gaussian_curve 𝒜 w hE L U hU).1

theorem cor_residual_symmetric (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : LatticeTheorems 𝒜 w) (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (E : WeierstrassCurve F) [E.IsElliptic] (U : Set (SquareClass F))
    (hU : PositiveLowerDensity U)
    (hres : ∀ f : torsion L E 1 ≃+ torsion L E 1, ∃ σ : Gal(L/F),
      ∀ P, torsionAction L E 1 σ P = f P) :
    (∀ (k : ℕ) (f : torsion L E k →+ torsion L E k),
      f ∈ AddSubgroup.closure (Set.range (torsionAction L E k))) ∧
    Vanishes U (fun a => rank (quadraticTwist E a) - 1) ∧
    ∀ A ∈ 𝒜 F L, Realizes A E →
      Tendsto (mass U fun a => A.selmerCorank a ≤ 1) atTop (𝓝 1) ∧
        Vanishes U fun a => A.selmerCorank a - 1 :=
  residualSymmetricImage thm_generating_classes 𝒜 w hE F L E U hU hres

theorem cor_cube_root_curve (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : LatticeTheorems 𝒜 w) (L : Type) [Field L] [Algebra ℚ L] [IsAlgClosure ℚ L]
    (U : Set (SquareClass ℚ)) (hU : PositiveLowerDensity U) :
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, -2⟩
    (∀ f : torsion L E 1 ≃+ torsion L E 1, ∃ σ : Gal(L/ℚ),
      ∀ P, torsionAction L E 1 σ P = f P) ∧
    (∀ (k : ℕ) (f : torsion L E k →+ torsion L E k),
      f ∈ AddSubgroup.closure (Set.range (torsionAction L E k))) ∧
    Vanishes U (fun a => rank (quadraticTwist E a) - 1) ∧
    ∀ A ∈ 𝒜 ℚ L, Realizes A E →
      Tendsto (mass U fun a => A.selmerCorank a ≤ 1) atTop (𝓝 1) ∧
        Vanishes U fun a => A.selmerCorank a - 1 :=
  cubeRootCurveRanks thm_generating_classes 𝒜 w hE L U hU

theorem cor_split_cubic (𝒜 : RealizationClass) (w : RootNumbers) (hE : LatticeTheorems 𝒜 w)
    (a b : ℚ) (hab : ∀ J : Finset (Fin 4), J.Nonempty → ¬ IsSquare (∏ i ∈ J, ![-1, a, b, b - a] i))
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (U : Set (SquareClass F)) (hU : PositiveLowerDensity U) :
    let E : WeierstrassCurve F := ⟨0, -((a + b : ℚ) : F), 0, ((a * b : ℚ) : F), 0⟩
    E.IsElliptic ∧ HasFullSpan L E ∧ Vanishes U (fun c => rank (quadraticTwist E c) - 1) ∧
    ∀ A ∈ 𝒜 F L, Realizes A E →
      Tendsto (mass U fun c => A.selmerCorank c ≤ 1) atTop (𝓝 1) ∧
        Vanishes U fun c => A.selmerCorank c - 1 :=
  splitCubicCurves thm_generating_classes 𝒜 w hE a b hab F L U hU

theorem cor_curve_three_five (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : LatticeTheorems 𝒜 w) (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (U : Set (SquareClass F)) (hU : PositiveLowerDensity U) :
    let E : WeierstrassCurve F := ⟨0, -((3 + 5 : ℚ) : F), 0, ((3 * 5 : ℚ) : F), 0⟩
    E.IsElliptic ∧ HasFullSpan L E ∧ Vanishes U (fun c => rank (quadraticTwist E c) - 1) ∧
    ∀ A ∈ 𝒜 F L, Realizes A E →
      Tendsto (mass U fun c => A.selmerCorank c ≤ 1) atTop (𝓝 1) ∧
        Vanishes U fun c => A.selmerCorank c - 1 :=
  curveThreeFive thm_generating_classes 𝒜 w hE F L U hU

theorem cor_selmer_corank_comparison (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : LatticeTheorems 𝒜 w) (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (A : AbelianRealization F L) (hA : A ∈ 𝒜 F L)
    (hfin : ∀ (a : SquareClass F) (v : Place F), FiniteDimensional ℚ_[2]
      (A.localKummer v ((quadraticCharacter L a).comp (decomposition L v).subtype)))
    (a : SquareClass F) :
    A.selmerCorank a =
      sSup {d | ∃ f : (Fin d → ℚ_[2] ⧸ (PadicInt.subring 2).toAddSubgroup) →+ primarySelmer A a,
        Function.Injective f} :=
  selmerCorankComparison thm_generating_classes 𝒜 w hE F L A hA hfin a

end P0075
