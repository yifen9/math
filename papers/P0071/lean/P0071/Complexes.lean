module

public import P0071.Theorems
public import B0192.Complex.FundamentalGroup
public import Mathlib.Tactic.LinearCombination

public section

namespace P0071

open B0192

universe u

theorem cor_unpowered_coherence (X Y : PolygonalComplex.{u}) [Finite X.D] [Finite Y.D]
    (hX : X.IsReducible) (hX' : X.HasNoProperPowers) (hY : Y.IsReducible)
    (hY' : Y.HasNoProperPowers) (x : X.V) (y : Y.V)
    (w : Monoid.Coprod (X.FundamentalGroup x) (Y.FundamentalGroup y))
    (hl : ∀ a, ¬ IsConj w (Monoid.Coprod.inl a)) (hr : ∀ b, ¬ IsConj w (Monoid.Coprod.inr b))
    (hp : ∀ (z : Monoid.Coprod (X.FundamentalGroup x) (Y.FundamentalGroup y)) (n : ℕ),
      2 ≤ n → w ≠ z ^ n)
    (H : Subgroup (Monoid.Coprod (X.FundamentalGroup x) (Y.FundamentalGroup y) ⧸
      Subgroup.normalClosure {w}))
    (k : Type u) [Field k] : IsCoherent (MonoidAlgebra k H) := by
  have h := thm_reducible_complexes.2.2 X Y hX hX' hY hY' x y w hl hr hp 1 one_pos
    ⟨Unit, inferInstance, inferInstance, 1, fun _ => ⟨1, Subsingleton.elim _ _⟩,
      orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)⟩
  have key : ∀ (N : Subgroup (Monoid.Coprod (X.FundamentalGroup x) (Y.FundamentalGroup y)))
      [N.Normal], N = Subgroup.normalClosure {w} →
      (∀ (L : Subgroup (Monoid.Coprod (X.FundamentalGroup x) (Y.FundamentalGroup y) ⧸ N))
        (k : Type u) [Field k], IsCoherent (MonoidAlgebra k L)) →
      IsCoherent (MonoidAlgebra k H) := by
    intro N _ hN hc
    subst hN
    exact hc H k
  exact key _ (by rw [pow_one]) h

theorem cor_flat_exact (X : PolygonalComplex.{u}) [Finite X.D] (h : X.IsReducible)
    (hn : X.HasNoProperPowers) (x : X.V) (H : Subgroup (X.FundamentalGroup x))
    (k : Type u) [Field k] (D : Type u) [DivisionRing D] (φ : MonoidAlgebra k H →+* D)
    (hi : Function.Injective φ) (he : Subfield.closure (Set.range φ) = ⊤)
    (hl : ∀ (L : Subgroup H) (n : ℕ) (g : Fin n → H),
      (∀ i j, g i * (g j)⁻¹ ∈ L → i = j) →
      LinearIndependent
        (Subfield.closure (Set.range fun t : L × k => φ (MonoidAlgebra.single t.1.val t.2)))
        (fun i => φ (MonoidAlgebra.single (g i) 1))) :
    ∀ (T I J L : Type u) (d : (T →₀ MonoidAlgebra k H) →ₗ[MonoidAlgebra k H]
        (I →₀ MonoidAlgebra k H))
      (g : (I →₀ MonoidAlgebra k H) →ₗ[MonoidAlgebra k H] (J →₀ MonoidAlgebra k H))
      (f : (J →₀ MonoidAlgebra k H) →ₗ[MonoidAlgebra k H] (L →₀ MonoidAlgebra k H)),
      d.range = g.ker → g.range = f.ker →
        (freeScalarExtension φ d).range = (freeScalarExtension φ g).ker :=
  (flatDimension_iff_exact φ).1 ((thm_reducible_complexes.2.1 X h hn x H k).2.2 D φ hi he hl)

theorem cor_flat_exact_of_injective (X : PolygonalComplex.{u}) [Finite X.D]
    (h : X.IsReducible) (hn : X.HasNoProperPowers) {H : Type u} [Group H]
    (j : H →* X.Presentation Set.univ) (hj : Function.Injective j) (k : Type u) [Field k] :
    (∃ (D : Type u) (_ : DivisionRing D) (φ : MonoidAlgebra k H →+* D),
      Function.Injective φ ∧ Subfield.closure (Set.range φ) = ⊤ ∧
      (∀ (L : Subgroup H) (n : ℕ) (g : Fin n → H),
        (∀ i l, g i * (g l)⁻¹ ∈ L → i = l) →
        LinearIndependent
          (Subfield.closure (Set.range fun t : L × k => φ (MonoidAlgebra.single t.1.val t.2)))
          (fun i => φ (MonoidAlgebra.single (g i) 1))) ∧ HasRightFlatDimensionLEOne φ) ∧
    ∀ (D : Type u) [DivisionRing D] (φ : MonoidAlgebra k H →+* D),
      Function.Injective φ → Subfield.closure (Set.range φ) = ⊤ →
      (∀ (L : Subgroup H) (n : ℕ) (g : Fin n → H),
        (∀ i l, g i * (g l)⁻¹ ∈ L → i = l) →
        LinearIndependent
          (Subfield.closure (Set.range fun t : L × k => φ (MonoidAlgebra.single t.1.val t.2)))
          (fun i => φ (MonoidAlgebra.single (g i) 1))) →
      ∀ (T I J L : Type u) (d : (T →₀ MonoidAlgebra k H) →ₗ[MonoidAlgebra k H]
          (I →₀ MonoidAlgebra k H))
        (g : (I →₀ MonoidAlgebra k H) →ₗ[MonoidAlgebra k H] (J →₀ MonoidAlgebra k H))
        (f : (J →₀ MonoidAlgebra k H) →ₗ[MonoidAlgebra k H] (L →₀ MonoidAlgebra k H)),
        d.range = g.ker → g.range = f.ker →
          (freeScalarExtension φ d).range = (freeScalarExtension φ g).ker :=
  ⟨X.exists_linnell_flatDimension h hn k j hj, fun _ _ φ hi he hl =>
    (flatDimension_iff_exact φ).1 (X.flatDimension_of_linnell h hn j hj φ hi he hl)⟩

theorem cor_path_quotient (X : PolygonalComplex.{u}) (S : Set X.D) (x : X.V) :
    (∀ (y : X.V) (p q : X.Path x y),
      X.Homotopic S p q ↔ X.projection S p.word = X.projection S q.word) ∧
    ∃ e : X.loops S x ≃* X.PathClass S x x,
      ∀ p : X.Path x x, e ⟨X.projection S p.word, p, rfl⟩ = PolygonalComplex.PathClass.mk S p :=
  ⟨fun _ p q => PolygonalComplex.PathClass.homotopic_iff_projection_eq S p q,
    PolygonalComplex.PathClass.exists_equiv_loops X S x⟩

theorem cor_flat_dimension_customary {R D : Type u} [Ring R] [DivisionRing D] (φ : R →+* D) :
    HasRightFlatDimensionLEOne φ ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M] (T I J L : Type u)
        (d : (T →₀ R) →ₗ[R] (I →₀ R)) (g : (I →₀ R) →ₗ[R] (J →₀ R))
        (f : (J →₀ R) →ₗ[R] (L →₀ R)) (π : (L →₀ R) →ₗ[R] M),
        d.range = g.ker → g.range = f.ker → f.range = π.ker → Function.Surjective π →
          (freeScalarExtension φ d).range = (freeScalarExtension φ g).ker := by
  constructor
  · intro h M _ _ T I J L d g f π hd hg _ _
    exact (flatDimension_iff_exact φ).1 h T I J L d g f hd hg
  · intro h
    refine (flatDimension_iff_exact φ).2 fun T I J L d g f hd hg => ?_
    exact h ((L →₀ R) ⧸ LinearMap.range f) T I J L d g f (LinearMap.range f).mkQ hd hg
      (Submodule.ker_mkQ _).symm (Submodule.mkQ_surjective _)

theorem cor_commutator_derivative (k : Type u) [Field k]
    (q : FreeGroup (Fin 2) →* Multiplicative (Fin 2 → ℤ))
    (hq0 : q (FreeGroup.of 0) = Multiplicative.ofAdd (Pi.single 0 1))
    (hq1 : q (FreeGroup.of 1) = Multiplicative.ofAdd (Pi.single 1 1)) :
    (∃ d : FreeGroup (Fin 2) → MonoidAlgebra k (Multiplicative (Fin 2 → ℤ)), d 1 = 0 ∧
      d (FreeGroup.of 0) = 0 ∧
      d (FreeGroup.of 1) = 1 - MonoidAlgebra.of k _ (q (FreeGroup.of 1)) ∧
      ∀ a b, d (a * b) = d a + MonoidAlgebra.of k _ (q a) • d b) ∧
    (∀ d : FreeGroup (Fin 2) → MonoidAlgebra k (Multiplicative (Fin 2 → ℤ)), d 1 = 0 →
      d (FreeGroup.of 0) = 0 →
      d (FreeGroup.of 1) = 1 - MonoidAlgebra.of k _ (q (FreeGroup.of 1)) →
      (∀ a b, d (a * b) = d a + MonoidAlgebra.of k _ (q a) • d b) →
      d (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) =
        MonoidAlgebra.of k _ (q (FreeGroup.of 0)) -
          MonoidAlgebra.of k _ (q (FreeGroup.of 0) * q (FreeGroup.of 1)) +
          MonoidAlgebra.of k _ (q (FreeGroup.of 1)) - 1) ∧
    q (FreeGroup.of 0) ≠ 1 ∧ q (FreeGroup.of 1) ≠ 1 ∧
      q (FreeGroup.of 0) * q (FreeGroup.of 1) ≠ 1 ∧ q (FreeGroup.of 0) ≠ q (FreeGroup.of 1) ∧
      q (FreeGroup.of 0) ≠ q (FreeGroup.of 0) * q (FreeGroup.of 1) ∧
      q (FreeGroup.of 1) ≠ q (FreeGroup.of 0) * q (FreeGroup.of 1) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨d, h1, ho, hd⟩ := exists_fox_derivative (k := k)
      (M := MonoidAlgebra k (Multiplicative (Fin 2 → ℤ))) q
      ![0, 1 - MonoidAlgebra.of k _ (q (FreeGroup.of 1))]
    exact ⟨d, h1, (ho 0).trans rfl, (ho 1).trans rfl, hd⟩
  · intro d h1 ha hb hd
    have hi : ∀ g, d g⁻¹ = -(MonoidAlgebra.of k _ (q g⁻¹) • d g) := fox_derivative_inv h1 hd
    have hA : MonoidAlgebra.of k (Multiplicative (Fin 2 → ℤ)) (q (FreeGroup.of 0)) *
        MonoidAlgebra.of k _ (q (FreeGroup.of 0))⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have hB : MonoidAlgebra.of k (Multiplicative (Fin 2 → ℤ)) (q (FreeGroup.of 1)) *
        MonoidAlgebra.of k _ (q (FreeGroup.of 1))⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    rw [hd, hd, hd, hi, hi, ha, hb]
    simp only [zero_add, smul_eq_mul, map_mul, map_inv]
    linear_combination
      (-(1 - MonoidAlgebra.of k _ (q (FreeGroup.of 1))) *
        MonoidAlgebra.of k _ (q (FreeGroup.of 1)) *
        MonoidAlgebra.of k _ (q (FreeGroup.of 1))⁻¹) * hA +
      (-(1 - MonoidAlgebra.of k _ (q (FreeGroup.of 1)))) * hB
  · rw [hq0, hq1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      have h0 := congrFun (congrArg Multiplicative.toAdd h) 0 <;>
      have h1 := congrFun (congrArg Multiplicative.toAdd h) 1 <;>
      simp at h0 h1

@[expose] def bouquet : PolygonalComplex.{u} where
  V := PUnit
  E := ULift (Fin 2)
  D := PEmpty
  source _ := PUnit.unit
  target _ := PUnit.unit
  start d := d.elim
  boundary d := d.elim

theorem bouquet_mem_loops (w : FreeGroup (bouquet.{u}).E) :
    (bouquet.{u}).projection Set.univ w ∈ (bouquet.{u}).loops Set.univ PUnit.unit := by
  induction w with
  | one =>
    rw [map_one]
    exact one_mem _
  | of e =>
    exact (show ∃ p : (bouquet.{u}).Path PUnit.unit PUnit.unit,
        (bouquet.{u}).projection Set.univ p.word =
          (bouquet.{u}).projection Set.univ (FreeGroup.of e) from
      ⟨EdgePath.edge e, rfl⟩)
  | inv_of e h =>
    rw [map_inv]
    exact inv_mem h
  | mul x y hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

@[expose] noncomputable def bouquetMap :
    FreeGroup (bouquet.{u}).E →* (bouquet.{u}).FundamentalGroup PUnit.unit :=
  ((bouquet.{u}).projection Set.univ).codRestrict _ bouquet_mem_loops

@[expose] noncomputable def bouquetBoundary (k : Type u) [Field k] :
    ((bouquet.{u}).E →₀ MonoidAlgebra k ((bouquet.{u}).FundamentalGroup PUnit.unit)) →ₗ[
      MonoidAlgebra k ((bouquet.{u}).FundamentalGroup PUnit.unit)]
      (PUnit.{u + 1} →₀ MonoidAlgebra k ((bouquet.{u}).FundamentalGroup PUnit.unit)) :=
  Finsupp.linearCombination _ fun e =>
    Finsupp.single PUnit.unit (MonoidAlgebra.of k _ (bouquetMap (FreeGroup.of e)) - 1)

theorem bouquet_image_empty :
    ((fun d => ((bouquet.{u}).boundary d).word) '' Set.univ) = ∅ :=
  Set.image_eq_empty.2 (Set.univ_eq_empty_iff.2
    (show IsEmpty (bouquet.{u}).D from (inferInstance : IsEmpty PEmpty)))

theorem bouquetMap_ker : MonoidHom.ker bouquetMap.{u} = ⊥ := by
  rw [bouquetMap, MonoidHom.ker_codRestrict]
  refine (QuotientGroup.ker_mk' ..).trans ?_
  change Subgroup.normalClosure _ = ⊥
  rw [bouquet_image_empty, Subgroup.normalClosure_empty]

theorem bouquetMap_bijective : Function.Bijective bouquetMap.{u} := by
  refine ⟨(MonoidHom.ker_eq_bot_iff _).1 bouquetMap_ker, ?_⟩
  rintro ⟨g, p, rfl⟩
  exact ⟨p.word, rfl⟩

theorem bouquetBoundary_injective (k : Type u) [Field k] :
    Function.Injective (bouquetBoundary.{u} k) := by
  let v : Module.Basis (bouquet.{u}).E
      (MonoidAlgebra k ((bouquet.{u}).FundamentalGroup PUnit.unit))
      ((bouquet.{u}).E →₀ MonoidAlgebra k ((bouquet.{u}).FundamentalGroup PUnit.unit)) :=
    Finsupp.basisSingleOne
  let δ : ((bouquet.{u}).E →₀ MonoidAlgebra k ((bouquet.{u}).FundamentalGroup PUnit.unit)) →ₗ[
      MonoidAlgebra k ((bouquet.{u}).FundamentalGroup PUnit.unit)]
      MonoidAlgebra k ((bouquet.{u}).FundamentalGroup PUnit.unit) :=
    Finsupp.linearCombination _ fun e =>
      MonoidAlgebra.of k _ (bouquetMap (FreeGroup.of e)) - 1
  have hv : ∀ i, δ (v i) = MonoidAlgebra.of k _ (bouquetMap (FreeGroup.of i)) - 1 := fun i => by
    simp [δ, v, Finsupp.linearCombination_single]
  obtain ⟨d, h1, ho, hd⟩ := exists_fox_derivative (k := k) bouquetMap v
  have hker := ker_boundary_eq_span bouquetMap v δ hv d h1 ho hd
    (r := (fun d => ((bouquet.{u}).boundary d).word) '' Set.univ) bouquetMap_bijective.2
    (by rw [bouquetMap, MonoidHom.ker_codRestrict]; exact QuotientGroup.ker_mk' ..)
  rw [bouquet_image_empty, Set.image_empty, Submodule.span_empty] at hker
  have hδ : ∀ x, bouquetBoundary k x = Finsupp.single PUnit.unit (δ x) := by
    intro x
    refine Finsupp.induction_linear x ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [map_add, map_add, hx, hy, Finsupp.single_add]
    · intro e r
      simp only [bouquetBoundary, δ, Finsupp.linearCombination_single, Finsupp.smul_single]
  intro x y hxy
  apply LinearMap.ker_eq_bot.1 hker
  rw [hδ, hδ] at hxy
  exact Finsupp.single_injective _ hxy

theorem cor_flat_dimension_exactly_one (k : Type u) [Field k] :
    Function.Bijective bouquetMap.{u} ∧ Function.Injective (bouquetBoundary.{u} k) ∧
    (∃ (D : Type u) (_ : DivisionRing D)
      (φ : MonoidAlgebra k ((bouquet.{u}).FundamentalGroup PUnit.unit) →+* D),
      Function.Injective φ ∧ Subfield.closure (Set.range φ) = ⊤ ∧
      (∀ (L : Subgroup ((bouquet.{u}).FundamentalGroup PUnit.unit)) (n : ℕ)
        (g : Fin n → (bouquet.{u}).FundamentalGroup PUnit.unit),
        (∀ i l, g i * (g l)⁻¹ ∈ L → i = l) →
        LinearIndependent
          (Subfield.closure (Set.range fun t : L × k => φ (MonoidAlgebra.single t.1.val t.2)))
          (fun i => φ (MonoidAlgebra.single (g i) 1))) ∧ HasRightFlatDimensionLEOne φ) ∧
    ∀ (D : Type u) [DivisionRing D]
      (φ : MonoidAlgebra k ((bouquet.{u}).FundamentalGroup PUnit.unit) →+* D),
      Function.Injective φ → Subfield.closure (Set.range φ) = ⊤ →
      (∀ (L : Subgroup ((bouquet.{u}).FundamentalGroup PUnit.unit)) (n : ℕ)
        (g : Fin n → (bouquet.{u}).FundamentalGroup PUnit.unit),
        (∀ i l, g i * (g l)⁻¹ ∈ L → i = l) →
        LinearIndependent
          (Subfield.closure (Set.range fun t : L × k => φ (MonoidAlgebra.single t.1.val t.2)))
          (fun i => φ (MonoidAlgebra.single (g i) 1))) →
      HasRightFlatDimensionLEOne φ ∧
        ¬ Function.Injective (freeScalarExtension φ (bouquetBoundary k)) := by
  have hred : (bouquet.{u}).IsReducible := fun _ ⟨d, _⟩ => PEmpty.elim d
  have hnp : (bouquet.{u}).HasNoProperPowers := fun d => PEmpty.elim d
  have : Finite (bouquet.{u}).D := (inferInstance : Finite PEmpty.{u + 1})
  have hj := ((bouquet.{u}).loops Set.univ PUnit.unit).subtype_injective
  refine ⟨bouquetMap_bijective, bouquetBoundary_injective k,
    (cor_flat_exact_of_injective bouquet hred hnp _ hj k).1, fun D _ φ hi he hl => ⟨?_, ?_⟩⟩
  · exact PolygonalComplex.flatDimension_of_linnell bouquet hred hnp _ hj φ hi he hl
  intro hinj
  have hval : ∀ (e : (bouquet.{u}).E) (c : D),
      freeScalarExtension φ (bouquetBoundary k) (Finsupp.single e c) =
        Finsupp.single PUnit.unit
          (c * φ (MonoidAlgebra.of k _ (bouquetMap (FreeGroup.of e)) - 1)) := by
    intro e c
    simp only [freeScalarExtension, bouquetBoundary, Finsupp.linearCombination_single, one_smul,
      Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul]
  have hne : ∀ e : (bouquet.{u}).E,
      φ (MonoidAlgebra.of k _ (bouquetMap (FreeGroup.of e)) - 1) ≠ 0 := by
    intro e h
    have h1 : MonoidAlgebra.of k _ (bouquetMap (FreeGroup.of e)) - 1 = 0 :=
      hi (h.trans (map_zero φ).symm)
    have h2 : MonoidAlgebra.of k _ (bouquetMap (FreeGroup.of e)) =
        MonoidAlgebra.of k _ 1 := by
      rw [map_one]
      exact sub_eq_zero.1 h1
    exact FreeGroup.of_ne_one e (bouquetMap_bijective.1
      ((MonoidAlgebra.of_injective h2).trans (map_one bouquetMap).symm))
  let a : (bouquet.{u}).E := ⟨0⟩
  let b : (bouquet.{u}).E := ⟨1⟩
  have hab : a ≠ b := fun h => absurd (show (0 : Fin 2) = 1 from congrArg ULift.down h) (by decide)
  have hx : freeScalarExtension φ (bouquetBoundary k)
      (Finsupp.single a (-(φ (MonoidAlgebra.of k _ (bouquetMap (FreeGroup.of b)) - 1) *
        (φ (MonoidAlgebra.of k _ (bouquetMap (FreeGroup.of a)) - 1))⁻¹)) +
        Finsupp.single b 1) = 0 := by
    rw [map_add, hval, hval, ← Finsupp.single_add, neg_mul, mul_assoc,
      inv_mul_cancel₀ (hne a), mul_one, one_mul, neg_add_cancel, Finsupp.single_zero]
  have h0 := congrArg (fun f => f b) (hinj (hx.trans (map_zero _).symm))
  simp [hab] at h0

end P0071
