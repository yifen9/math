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

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

open scoped Classical in
theorem _root_.P0075.cor_grid_decomposition (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S)
    (Ks : List (IntermediateField F L)) (hKs : ∀ K ∈ Ks, FiniteDimensional F K ∧ IsGalois F K)
    (Is : List (ℝ → ℝ × ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (hIs : ∀ I ∈ Is, ∀ᶠ b : ℝ in atTop, b ^ (0.35 : ℝ) ≤ (I b).1 ∧ (I b).2 ≤ 0.9 * b ∧
      δ * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1)
    (C₀ w : ℝ) (hC₀ : 0 < C₀) (hw : 0 < w) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      let b := Real.log (Real.log X)
      let Z := Real.exp (b ^ 8)
      let ρ := 1 + Real.exp (-b)
      let cell : PrimeIdeal F → ℤ := fun p => ⌊Real.log (primeNorm p / Z) / Real.log ρ⌋
      let ll : PrimeIdeal F → ℝ := fun p =>
        if primeNorm p ≤ Z then Real.log (Real.log (primeNorm p))
        else Real.log (Real.log (Z * ρ ^ cell p))
      let split : IntermediateField F L → PrimeIdeal F → Prop := fun K p =>
        ∀ g ∈ decomposition L (.inl p), g ∈ K.fixingSubgroup
      let level : ℤ → ℝ := fun k => Real.log (Real.log (Z * ρ ^ k))
      let cand : ℤ × (Fin Ks.length → Bool) → Set (PrimeIdeal F) := fun e =>
        {p | p ∉ S ∧ Z < primeNorm p ∧ cell p = e.1 ∧ ∀ m, (split (Ks.get m) p ↔ e.2 m = true)}
      let valid : LocalClasses S × Finset (PrimeIdeal F) × List (ℤ × (Fin Ks.length → Bool)) →
          Prop := fun σ =>
        σ.2.2.Pairwise (fun x y => x.1 < y.1) ∧ (∀ x ∈ σ.2.2, 0 ≤ x.1) ∧
          ∀ q ∈ σ.2.1, q ∉ S ∧ primeNorm q ≤ Z
      let tuples : LocalClasses S × Finset (PrimeIdeal F) × List (ℤ × (Fin Ks.length → Bool)) →
          Set (List (PrimeIdeal F)) := fun σ =>
        {p | valid σ ∧ List.Forall₂ (fun q e => q ∈ cand e) p σ.2.2}
      let fibre : LocalClasses S × Finset (PrimeIdeal F) × List (ℤ × (Fin Ks.length → Bool)) →
          List (PrimeIdeal F) → Set (SquareClass F) := fun σ p =>
        {a | {q | q ∉ S ∧ ¬ Even (ord q (Quotient.out a))} = ↑σ.2.1 ∪ {q | q ∈ p} ∧
          localize S a = σ.1}
      let RegShape : LocalClasses S × Finset (PrimeIdeal F) × List (ℤ × (Fin Ks.length → Bool)) →
          Prop := fun σ =>
        valid σ ∧ ((σ.2.1.card + σ.2.2.length : ℕ) : ℝ) ≤ C₀ * b ∧
        (σ.2.1.card : ℝ) ≤ b ^ (1/10 : ℝ) ∧
        (∀ t : ℝ, (((σ.2.1.filter fun q => t ≤ ll q ∧ ll q ≤ t + w).card +
            σ.2.2.countP (fun x => t ≤ level x.1 ∧ level x.1 ≤ t + w) : ℕ) : ℝ) ≤
          b ^ (1/5 : ℝ)) ∧
        (σ.2.2.map fun x => Z * ρ ^ (x.1 + 1)).prod * (∏ q ∈ σ.2.1, primeNorm q) *
            (localWeight S σ.1)⁻¹ ≤ X ∧
        ∀ m : Fin Ks.length, ∀ I ∈ Is,
          ((σ.2.2.countP fun x => (I b).1 ≤ level x.1 ∧ level x.1 ≤ (I b).2 ∧ x.2 m = true : ℕ)
            : ℝ) ≥ ((I b).2 - (I b).1) / (8 * Module.finrank F (Ks.get m))
      (∀ σ, ∀ p ∈ tuples σ, ∀ a ∈ fibre σ p, (Regular S Ks Is C₀ w X a ↔ RegShape σ) ∧
        (RegShape σ → discriminantNorm a ≤ X)) ∧
      {σ | RegShape σ}.Finite ∧
      (∀ σ, RegShape σ → (tuples σ).Finite ∧ ∀ p ∈ tuples σ, (fibre σ p).Finite) ∧
      (∀ Φ : SquareClass F → ℂ,
        ∑ᶠ a ∈ {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Regular S Ks Is C₀ w X a},
            Φ a =
          ∑ᶠ σ ∈ {σ | RegShape σ}, ∑ᶠ p ∈ tuples σ, ∑ᶠ a ∈ fibre σ p, Φ a) := by
  obtain ⟨_, _, X₀, h⟩ := gridDecompositionAll F L S hS Ks hKs Is δ hδ hIs C₀ w hC₀ hw
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := h X hX
  exact ⟨h1, h2, h3, h4⟩

end B0198.Moment.Arith
