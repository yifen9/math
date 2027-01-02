module

public import B0204

public section

namespace P0075Components

open B0198.Arithmetic B0198.Twists B0204 NumberField Filter Topology

theorem thm_totally_real_selmer_excess : B0204.Statements.TotallyRealSelmerExcess := B0204.R0556

theorem thm_commutative_components : B0204.Statements.CommutativeSelmerComponents := B0204.R0557

theorem isCommutantIdempotent_one {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (A : AbelianRealization F L) : IsCommutantIdempotent A 1 :=
  ⟨mul_one 1, fun g => by rw [one_mul, mul_one]⟩

theorem cor_excess_components (𝒜 : RealizationClass) (hE : SemisimpleAbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (k : ℕ) (A : Fin k → AbelianRealization F L)
    (e : ∀ i, Module.End ℚ_[2] (Space (2 * (A i).dimension))) (U : Set (SquareClass F))
    (hA : ∀ i, A i ∈ 𝒜 F L) (hT : ∀ i, IsTotallyRealField (A i).Endomorphisms)
    (he : ∀ i, IsCommutantIdempotent (A i) (e i)) (hU : PositiveLowerDensity U) :
    Vanishes U fun a => ∑ i, (componentRank (A i) (e i) a - componentDegree (A i) (e i)) :=
  (B0204.R0556 𝒜 hE F L k A e U hA hT he hU).1

theorem cor_excess_total (𝒜 : RealizationClass) (hE : SemisimpleAbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (k : ℕ) (A : Fin k → AbelianRealization F L) (U : Set (SquareClass F))
    (hA : ∀ i, A i ∈ 𝒜 F L) (hT : ∀ i, IsTotallyRealField (A i).Endomorphisms)
    (hU : PositiveLowerDensity U) :
    Vanishes U fun a => ∑ i, ((A i).selmerCorank a - Module.finrank ℚ (A i).Endomorphisms) :=
  (B0204.R0556 𝒜 hE F L k A (fun _ => 1) U hA hT
    (fun i => isCommutantIdempotent_one (A i)) hU).2.1

theorem cor_components_event (𝒜 : RealizationClass) (hE : SemisimpleAbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (k : ℕ) (A : Fin k → AbelianRealization F L) (U : Set (SquareClass F))
    (hA : ∀ i, A i ∈ 𝒜 F L) (hT : ∀ i, IsTotallyRealField (A i).Endomorphisms)
    (hU : PositiveLowerDensity U) :
    Tendsto (mass U fun a => ∀ i, ∀ f, IsCommutantIdempotent (A i) f →
      componentRank (A i) f a ≤ componentDegree (A i) f) atTop (𝓝 1) :=
  (B0204.R0556 𝒜 hE F L k A (fun _ => 1) U hA hT
    (fun i => isCommutantIdempotent_one (A i)) hU).2.2

theorem cor_self_adjoint_component (𝒜 : RealizationClass) (hE : SemisimpleAbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (A : AbelianRealization F L) (e : Module.End ℚ_[2] (Space (2 * A.dimension)))
    (U : Set (SquareClass F)) (hA : A ∈ 𝒜 F L) (hc : ∀ x y : A.Endomorphisms, x * y = y * x)
    (he : IsPrimitiveIdempotent A e) (hU : PositiveLowerDensity U) (hs : IsWeilAdjoint A e e) :
    Vanishes U fun a => componentRank A e a - componentDegree A e :=
  (B0204.R0557 𝒜 hE F L A e U hA hc he hU).1 hs

theorem cor_skew_component (𝒜 : RealizationClass) (hE : SemisimpleAbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (A : AbelianRealization F L) (e : Module.End ℚ_[2] (Space (2 * A.dimension)))
    (U : Set (SquareClass F)) (hA : A ∈ 𝒜 F L) (hc : ∀ x y : A.Endomorphisms, x * y = y * x)
    (he : IsPrimitiveIdempotent A e) (hU : PositiveLowerDensity U) (hs : IsWeilAdjoint A e e)
    (hu : ∃ u, ¬ IsWeilAdjoint A (e * A.endAction u) (e * A.endAction u)) :
    Vanishes U (componentRank A e) :=
  (B0204.R0557 𝒜 hE F L A e U hA hc he hU).2.1 hs hu

theorem cor_exchanged_components (𝒜 : RealizationClass) (hE : SemisimpleAbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (A : AbelianRealization F L) (e e' : Module.End ℚ_[2] (Space (2 * A.dimension)))
    (U : Set (SquareClass F)) (hA : A ∈ 𝒜 F L) (hc : ∀ x y : A.Endomorphisms, x * y = y * x)
    (he : IsPrimitiveIdempotent A e) (hU : PositiveLowerDensity U) (h : IsWeilAdjoint A e e')
    (hne : e' ≠ e) :
    Vanishes U fun a => min (componentRank A e a) (componentRank A e' a) :=
  (B0204.R0557 𝒜 hE F L A e U hA hc he hU).2.2 e' h hne

end P0075Components
