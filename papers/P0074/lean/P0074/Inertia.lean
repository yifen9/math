module

public import P0074.Small

public section

namespace P0074

open B0193 B0193.Statements NumberField

theorem projection_finite_inertia (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D]
    [TopologicalSpace D] (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D)
    (cq : Continuous q) (sq : Function.Surjective q) : ∃ w ∈ finiteInertia K Ω, q w ≠ 1 := by
  let e : Multiplicative (PadicInt p) →* Multiplicative (Fin 1 → PadicInt p) :=
    { toFun := fun x => Multiplicative.ofAdd (fun _ => Multiplicative.toAdd x)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let π := e.comp ((MonoidHom.fst _ _).comp q)
  have cπ : Continuous π := by
    have hc : Continuous fun x : Multiplicative (PadicInt p) × D =>
        (fun _ : Fin 1 => Multiplicative.toAdd x.1 : Fin 1 → PadicInt p) :=
      continuous_pi fun _ => continuous_toAdd.comp continuous_fst
    exact (continuous_ofAdd.comp hc).comp cq
  have sπ : Function.Surjective π := by
    intro y
    obtain ⟨g, hg⟩ := sq (Multiplicative.ofAdd (Multiplicative.toAdd y 0), 1)
    refine ⟨g, ?_⟩
    change Multiplicative.ofAdd (fun _ => Multiplicative.toAdd (q g).1) = y
    rw [hg]
    change (fun _ : Fin 1 => Multiplicative.toAdd y 0) = Multiplicative.toAdd y
    funext i
    rw [Subsingleton.elim i 0]
  obtain ⟨w, hw, hn⟩ := lattice_inertia p 1 K Ω π cπ sπ one_pos
  refine ⟨w, hw, fun h => hn ?_⟩
  change e (q w).1 = 1
  rw [h]
  exact map_one e

theorem thm_small_kernels : ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q →
    ∀ n : ℕ, axisRamification q n →
    let Y := unramifiedModule K Ω p q.ker
    let E := axisField q n
    let L := axisField q (n + 1)
    let J := fun i => layerKernel p q.ker (axisSubgroup q i)
    ∃ (h : E ≤ L) (_ : FiniteDimensional K E) (_ : FiniteDimensional K L),
      letI : NumberField E := NumberField.of_module_finite K E
      letI : NumberField L := NumberField.of_module_finite K L
      letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      ∃! f : PrimaryClasses p L →* PrimaryClasses p E,
        let t := quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
        IsPrimaryNorm f ∧ Function.Surjective f ∧ (t < (p - 1) * p ^ n ↔
          (NumberField.classNumber L).factorization p -
            (NumberField.classNumber E).factorization p < (p - 1) * p ^ n) ∧
        (t < (p - 1) * p ^ n →
          Nonempty ((J n ⧸ multiples p ℤ (J n)) ≃+ Additive f.ker) ∧
          (NumberField.classNumber E).factorization p + t =
            (NumberField.classNumber L).factorization p ∧
          (∀ [Module (PadicInt p) Y] [ContinuousSMul (PadicInt p) Y],
            Module.Finite (PadicInt p) Y ∧ Module.finrank (PadicInt p) Y ≤ t) ∧
          ∃ dim : ∀ i, FiniteDimensional K (axisField q i),
            let A := axisClassOrder q dim
            ∀ i ≥ n, (∀ y, y ∈ J (i + 1) ↔ ∃ x ∈ J i, p • x = y) ∧
              ElementaryAxisNorm q i t ∧ A (i + 2) * A i ≤ A (i + 1) * A (i + 1)) := by
  intro p _ K Ω _ _ _ _ _ D _ _ _ _ q cq sq n hr
  exact thm_small_norm_kernels p K Ω D q cq sq (projection_finite_inertia p K Ω D q cq sq) n hr

theorem thm_trace_orders : ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q →
    ∀ n, axisRamification q n → ∀ (τ : Ω ≃ₐ[K] Ω) (r : ℕ),
    ∃ h : ∀ i, FiniteDimensional K (axisField q i) ∧ IsGalois K (axisField q i),
      let Y := traceCokernel p r q.ker (MulAut.conj τ).toMonoidHom
      let B := axisClassCokernel q h τ r
      (Finite Y ↔ ∃ k ≥ n, Nat.card (B k) = Nat.card (B (k + 1))) ∧
      (∀ k ≥ n, Nat.card (B k) = Nat.card (B (k + 1)) →
        ∀ j ≥ k, Nat.card (B j) = Nat.card Y) ∧
      (Infinite Y → ∀ k ≥ n, p * Nat.card (B k) ≤ Nat.card (B (k + 1))) := by
  intro p _ K Ω _ _ _ _ _ D _ _ _ _ q cq sq n hr
  exact thm_class_trace_orders p K Ω D q cq sq (projection_finite_inertia p K Ω D q cq sq) n hr

end P0074
