module

public import P0074.Uniform
public import B0193.Arithmetic.AxisFixedField
public import B0193.Arithmetic.FiniteLayerClasses
public import B0193.Arithmetic.RationalLattices
public import B0193.Arithmetic.GaussianLattices
public import B0193.Arithmetic.EisensteinLattices
public import B0193.Arithmetic.UniquePrimeLayers

public section

namespace P0074

open B0193 B0193.Statements NumberField
open scoped Pointwise

def IntegralTest {p d : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)) (m : ℕ)
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × Multiplicative (ZMod (p ^ (m + 1))))
    (n : ℕ) : Prop :=
  let G := Ω ≃ₐ[K] Ω
  let D := Multiplicative (ZMod (p ^ (m + 1)))
  letI : TopologicalSpace D := ⊥
  Continuous q ∧ Function.Surjective q ∧ π.ker ≤ q.ker ∧
    (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (P.inertia G).map π ≠ ⊥ →
      (axisHom p D n).range ≤ (P.inertia G).map q) ∧
    ∃ τ : G, q τ = (1, .ofAdd ((p : ZMod (p ^ (m + 1))) ^ m)) ∧
      (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (p : integralClosure ℤ Ω) ∈ P →
        (P.inertia G ⊓ q.ker).map π = ⊥ ∨ q τ ∈ (MulAction.stabilizer G P).map q) ∧
      ∃ h : ∀ i, FiniteDimensional K (axisField q i) ∧ IsGalois K (axisField q i),
        let B := axisClassCokernel q h τ p
        ∃ k, Nat.card (B (n + k)) = Nat.card (B (n + k + 1))

def TowerTests {p d : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)) : Prop :=
  let G := Ω ≃ₐ[K] Ω
  (∀ useRank : Bool, HasGrowthGap π useRank) ∧ (∃ m q n, IntegralTest π m q n) ∧
  ∀ (m n : ℕ) (q : G →* Multiplicative (PadicInt p) × Multiplicative (ZMod (p ^ (m + 1)))),
    let D := Multiplicative (ZMod (p ^ (m + 1)))
    letI : TopologicalSpace D := ⊥
    Continuous q → Function.Surjective q → π.ker ≤ q.ker →
    (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (P.inertia G).map π ≠ ⊥ →
      (axisHom p D n).range ≤ (P.inertia G).map q) →
    (∀ (ι : Type) [Fintype ι] (P : ι → Ideal (integralClosure ℤ Ω)),
      (∀ i, (P i).IsMaximal ∧ (p : integralClosure ℤ Ω) ∈ P i) →
      ∑ i, ((MulAction.stabilizer G (P i)).map q).index *
        (Module.finrank (PadicInt p) (latticeImage π ((P i).inertia G)) - 1) =
          Fintype.card ι * (d + 1)) ∧
    (let E := axisField q n
     let L := axisField q (n + 1)
     ∃ (h : E ≤ L) (_ : FiniteDimensional K E) (_ : FiniteDimensional K L),
      letI : NumberField E := NumberField.of_module_finite K E
      letI : NumberField L := NumberField.of_module_finite K L
      letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      (classNumber E).factorization p = 0 ∧ (classNumber L).factorization p = 0 ∧
      (∃ f : PrimaryClasses p L →* PrimaryClasses p E, IsPrimaryNorm f) ∧
      ∀ f : PrimaryClasses p L →* PrimaryClasses p E, IsPrimaryNorm f →
        quotientRank p (⊥ : Submodule ℤ (Additive f.ker)) = 0) ∧
    ∀ τ : G, q τ = (1, .ofAdd ((p : ZMod (p ^ (m + 1))) ^ m)) →
      (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (p : integralClosure ℤ Ω) ∈ P →
        q τ ∈ (MulAction.stabilizer G P).map q) ∧
      ∃ h : ∀ i, FiniteDimensional K (axisField q i) ∧ IsGalois K (axisField q i),
        Nat.card (axisClassCokernel q h τ p n) = Nat.card (axisClassCokernel q h τ p (n + 1))

theorem pow_le_one_eq_zero (p t : ℕ) [hp : Fact p.Prime] (h : p ^ t ≤ 1) : t = 0 := by
  by_contra ht
  have h1 : p ^ 1 ≤ p ^ t := Nat.pow_le_pow_right hp.out.pos (by omega)
  rw [pow_one] at h1
  have := hp.out.two_le
  omega

theorem layer_classes_trivial {p : ℕ} [hp : Fact p.Prime] {K Ω : Type} [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω] (E : IntermediateField K Ω)
    [FiniteDimensional K E] (hX : Subsingleton (unramifiedModule K Ω p E.fixingSubgroup)) :
    letI : NumberField E := NumberField.of_module_finite K E
    (classNumber E).factorization p = 0 ∧ Subsingleton (PrimaryClasses p E) := by
  let : NumberField E := NumberField.of_module_finite K E
  obtain ⟨⟨e⟩, hc, -⟩ := finite_layer_classes p K Ω E
  have c1 : Nat.card (unramifiedModule K Ω p E.fixingSubgroup) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hX, ⟨0⟩⟩
  refine ⟨pow_le_one_eq_zero p _ (le_of_eq ((hc.symm.trans c1))), ⟨fun a b => ?_⟩⟩
  exact Additive.ofMul.injective (e.symm.injective (Subsingleton.elim _ _))

theorem towers_tests {p d : ℕ} [hp : Fact p.Prime] {K Ω : Type} [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)) (cπ : Continuous π)
    (sπ : Function.Surjective π)
    (hX : ∀ J : Subgroup (Ω ≃ₐ[K] Ω), π.ker ≤ J → Subsingleton (unramifiedModule K Ω p J))
    (hI : ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal], (p : integralClosure ℤ Ω) ∈ P →
      (P.inertia (Ω ≃ₐ[K] Ω)).map π = ⊤) :
    TowerTests π := by
  unfold TowerTests
  have hsupp : ∀ (R : Type) [CommRing R] (inst : Module R (unramifiedModule K Ω p π.ker)),
      @Module.support R (unramifiedModule K Ω p π.ker) _ _ inst = ∅ := fun R _ inst => by
    let := inst
    exact Module.support_eq_empty_iff.mpr (hX π.ker le_rfl)
  have gaps : ∀ useRank : Bool, HasGrowthGap π useRank := by
    obtain ⟨_, _, -, -, -, -, fg, crit⟩ := thm_numerical_criterion p d K Ω π cπ sπ
    intro useRank
    refine (crit useRank).mp ?_
    unfold PseudoNull
    exact ⟨fg, fun P hP => by rw [hsupp _ _] at hP; simp at hP⟩
  have tests : ∃ m q n, IntegralTest π m q n := by
    obtain ⟨_, _, -, -, -, -, fg, hW, -⟩ := thm_integral_criterion p d K Ω π cπ sπ
    obtain ⟨m, q, n, hT⟩ := hW.mp (by
      unfold PseudoNull
      exact ⟨fg, fun P hP => by rw [hsupp _ _] at hP; simp at hP⟩)
    exact ⟨m, q, n, hT⟩
  refine ⟨gaps, tests, ?_⟩
  intro m n q D cq sq hk hi
  let : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let G := Ω ≃ₐ[K] Ω
  have hqI : ∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (p : integralClosure ℤ Ω) ∈ P →
      (P.inertia G).map q = ⊤ := by
    intro P hP hp'
    have hπ := @hI P hP hp'
    refine eq_top_iff.mpr fun y _ => ?_
    obtain ⟨g, rfl⟩ := sq y
    have hg : π g ∈ (P.inertia G).map π := by
      rw [hπ]
      exact Subgroup.mem_top _
    obtain ⟨i, hi, he⟩ := hg
    refine ⟨i, hi, ?_⟩
    have hker : i⁻¹ * g ∈ q.ker :=
      hk (by rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel])
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hker
    exact hker
  have hstab : ∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal →
      (p : integralClosure ℤ Ω) ∈ P → (MulAction.stabilizer G P).map q = ⊤ := by
    intro P hP hp'
    rw [eq_top_iff, ← hqI P hP hp']
    exact Subgroup.map_mono (Ideal.inertia_le_stabilizer P)
  have hfin : ∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (p : integralClosure ℤ Ω) ∈ P →
      Module.finrank (PadicInt p) (latticeImage π (P.inertia G)) = d + 2 := by
    intro P hP hp'
    have hπ := @hI P hP hp'
    have hl : latticeImage π (P.inertia G) = ⊤ := by
      refine eq_top_iff.mpr fun v _ => Submodule.subset_span ?_
      have hv : Multiplicative.ofAdd v ∈ (P.inertia G).map π := by
        rw [hπ]
        exact Subgroup.mem_top _
      obtain ⟨g, hg, he⟩ := hv
      exact ⟨g, hg, show Multiplicative.toAdd (π g) = v by rw [he]; rfl⟩
    rw [hl, finrank_top, Module.finrank_fin_fun]
  have hsub : ∀ i, π.ker ≤ axisSubgroup q i := fun i g hg => by
    show q g ∈ (axisHom p D i).range
    rw [MonoidHom.mem_ker.mp (hk hg)]
    exact Subgroup.one_mem _
  have fd : ∀ i, FiniteDimensional K (axisField q i) :=
    fun i => (axis_fixed_field p K Ω D q cq i).2.1
  have gal : ∀ i, IsGalois K (axisField q i) := fun i => (axis_fixed_field p K Ω D q cq i).2.2
  have triv : ∀ i, (letI := fd i
      letI : NumberField (axisField q i) := NumberField.of_module_finite K _
      (classNumber (axisField q i)).factorization p = 0 ∧
        Subsingleton (PrimaryClasses p (axisField q i))) := fun i => by
    let := fd i
    have hf : (axisField q i).fixingSubgroup = axisSubgroup q i :=
      (axis_fixed_field p K Ω D q cq i).1
    exact layer_classes_trivial (axisField q i) (by rw [hf]; exact hX _ (hsub i))
  have hEL : axisField q n ≤ axisField q (n + 1) := by
    intro x hx
    refine (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ => ?_
    exact (IntermediateField.mem_fixedField_iff _ _).mp hx σ
      (axis_range_mono D (Nat.le_succ n) hσ)
  refine ⟨fun ι _ P hP => ?_, ⟨hEL, fd n, fd (n + 1), ?_⟩, fun τ _ => ⟨fun P hP hp' => ?_, ?_⟩⟩
  · have e : ∀ i, ((MulAction.stabilizer G (P i)).map q).index *
        (Module.finrank (PadicInt p) (latticeImage π ((P i).inertia G)) - 1) = d + 1 := by
      intro i
      rw [hstab (P i) (hP i).1 (hP i).2, Subgroup.index_top, one_mul,
        hfin (P i) (hP i).1 (hP i).2]
      rfl
    exact (Finset.sum_congr rfl fun i _ => e i).trans (by simp)
  · let : NumberField (axisField q n) := NumberField.of_module_finite K _
    let : NumberField (axisField q (n + 1)) := NumberField.of_module_finite K _
    let : Algebra (axisField q n) (axisField q (n + 1)) :=
      (IntermediateField.inclusion hEL).toRingHom.toAlgebra
    refine ⟨(triv n).1, (triv (n + 1)).1, (primary_class_norm p _ _).1.exists, fun f _ => ?_⟩
    have : Subsingleton (Additive f.ker) := ⟨fun a b => Additive.toMul.injective
      (Subtype.ext (@Subsingleton.elim _ (triv (n + 1)).2 _ _))⟩
    have c := (rank_le_card p (Additive f.ker)).1
    rw [Nat.card_eq_one_iff_unique.mpr ⟨this, ⟨0⟩⟩] at c
    exact pow_le_one_eq_zero p _ c
  · rw [hstab P hP hp']
    exact Subgroup.mem_top _
  · refine ⟨fun i => ⟨fd i, gal i⟩, ?_⟩
    have cb : ∀ i, Nat.card (axisClassCokernel q (fun i => ⟨fd i, gal i⟩) τ p i) = 1 := by
      intro i
      let := fd i
      let := gal i
      let : NumberField (axisField q i) := NumberField.of_module_finite K _
      have hs := (triv i).2
      have : Subsingleton (classTraceCokernel p p (τ.restrictNormal (axisField q i))) := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
        exact congrArg _ (Additive.toMul.injective (@Subsingleton.elim _ hs _ _))
      exact Nat.card_eq_one_iff_unique.mpr ⟨this, ⟨0⟩⟩
    rw [cb, cb]

theorem cor_rational_towers : ∀ (p d : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω]
    [IsAlgClosure ℚ Ω] (π : (Ω ≃ₐ[ℚ] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π → TowerTests π := by
  intro p d _ Ω _ _ _ π cπ sπ
  obtain ⟨hX, hI⟩ := rational_lattices p (d + 2) Ω π cπ sπ
  exact towers_tests π cπ sπ hX hI

theorem cor_gaussian_towers : ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω] [IsCyclotomicExtension {4} ℚ K],
    p = 2 ∨ p % 4 = 3 →
    ∀ (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π → TowerTests π := by
  intro p d _ K Ω _ _ _ _ _ _ hp π cπ sπ
  obtain ⟨hX, hI⟩ := gaussian_lattices p (d + 2) K Ω hp π cπ sπ
  exact towers_tests π cπ sπ hX hI

theorem cor_eisenstein_towers : ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω] [IsCyclotomicExtension {3} ℚ K],
    p = 3 ∨ p % 3 = 2 →
    ∀ (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π → TowerTests π := by
  intro p d _ K Ω _ _ _ _ _ _ hp π cπ sπ
  obtain ⟨hX, hI⟩ := eisenstein_lattices p (d + 2) K Ω hp π cπ sπ
  exact towers_tests π cπ sπ hX hI

theorem cor_unique_prime_towers : ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω],
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 →
    abelianProPKernel p (ordinaryRelations K Ω) = ⊤ →
    ∀ (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π → TowerTests π := by
  intro p d _ K Ω _ _ _ _ _ h1 h2 π cπ sπ
  obtain ⟨hX, hI⟩ := unique_prime_layers p (d + 2) K Ω h1 h2 π cπ sπ
  exact towers_tests π cπ sπ hX hI

end P0074
