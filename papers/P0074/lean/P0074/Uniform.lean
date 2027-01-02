module

public import P0074.Small
public import B0193.Arithmetic.PlaneCoordinates
public import B0193.Arithmetic.PlaneReduction
public import B0193.Arithmetic.UnramifiedModule
public import B0193.Arithmetic.UnramifiedFiniteGeneration

public section

namespace P0074

open B0193 B0193.Statements NumberField
open scoped Pointwise MvPowerSeries.WithPiTopology

theorem cor_same_tuple : ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    ∀ (m n : ℕ) [TopologicalSpace (Multiplicative (ZMod (p ^ (m + 1))))]
      [DiscreteTopology (Multiplicative (ZMod (p ^ (m + 1))))]
      (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × Multiplicative (ZMod (p ^ (m + 1)))),
    Continuous q → Function.Surjective q → π.ker ≤ q.ker →
    (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (P.inertia (Ω ≃ₐ[K] Ω)).map π ≠ ⊥ →
      (axisHom p (Multiplicative (ZMod (p ^ (m + 1)))) n).range ≤
        (P.inertia (Ω ≃ₐ[K] Ω)).map q) →
    let Y := unramifiedModule K Ω p q.ker
    let E := axisField q n
    let L := axisField q (n + 1)
    let J := fun i => layerKernel p q.ker (axisSubgroup q i)
    ∃ (h : E ≤ L) (_ : FiniteDimensional K E) (_ : FiniteDimensional K L),
      letI : NumberField E := NumberField.of_module_finite K E
      letI : NumberField L := NumberField.of_module_finite K L
      letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      ∀ f : PrimaryClasses p L →* PrimaryClasses p E, IsPrimaryNorm f →
        let t := quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
        let g := (classNumber L).factorization p - (classNumber E).factorization p
        Function.Surjective f ∧ (t < (p - 1) * p ^ n ↔ g < (p - 1) * p ^ n) ∧
        (t < (p - 1) * p ^ n → g = t) ∧
        (∀ c w : ℕ, (t < (p - 1) * p ^ n ∧ t + c + w < p ^ (m + 1) + (d + 1)) ↔
          (g < (p - 1) * p ^ n ∧ g + c + w < p ^ (m + 1) + (d + 1))) ∧
        (t < (p - 1) * p ^ n →
          Nonempty ((J n ⧸ multiples p ℤ (J n)) ≃+ Additive f.ker) ∧
          (classNumber E).factorization p + t = (classNumber L).factorization p ∧
          (∀ [Module (PadicInt p) Y] [ContinuousSMul (PadicInt p) Y],
            Module.Finite (PadicInt p) Y ∧ Module.finrank (PadicInt p) Y ≤ t) ∧
          ∃ dim : ∀ i, FiniteDimensional K (axisField q i),
            let A := axisClassOrder q dim
            ∀ i ≥ n, (∀ y, y ∈ J (i + 1) ↔ ∃ x ∈ J i, p • x = y) ∧
              ElementaryAxisNorm q i t ∧ A (i + 2) * A i ≤ A (i + 1) * A (i + 1)) := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ m n _ _ q cq sq hk hi Y E L J
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hw := finite_inertia_image π q n (lattice_inertia p (d + 2) K Ω π cπ sπ (by omega)) hi
  have hr := axisRamification_of_admissible π q n hk hi
  obtain ⟨h, f1, f2, hex⟩ :=
    thm_small_norm_kernels p K Ω (Multiplicative (ZMod (p ^ (m + 1)))) q cq sq hw n hr
  refine ⟨h, f1, f2, ?_⟩
  intro f hf t g
  let : NumberField E := NumberField.of_module_finite K E
  let : NumberField L := NumberField.of_module_finite K L
  let : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  obtain ⟨f0, ⟨hp0, hs0, hiff, himp⟩, -⟩ := hex
  have e : f = f0 := primary_norm_unique hf hp0
  subst e
  have : g = (classNumber L).factorization p - (classNumber E).factorization p := rfl
  have hiff' : t < (p - 1) * p ^ n ↔ g < (p - 1) * p ^ n := hiff
  have hstep : t < (p - 1) * p ^ n →
      (classNumber E).factorization p + t = (classNumber L).factorization p :=
    fun ht => (himp ht).2.1
  have hgt : t < (p - 1) * p ^ n → g = t := fun ht => by
    have := hstep ht
    omega
  refine ⟨hs0, hiff', hgt, fun c w => ⟨?_, ?_⟩, fun ht => ?_⟩
  · rintro ⟨h1, h2⟩
    have := hgt h1
    exact ⟨hiff'.mp h1, by omega⟩
  · rintro ⟨h1, h2⟩
    have := hgt (hiff'.mpr h1)
    exact ⟨hiff'.mpr h1, by omega⟩
  · obtain ⟨a1, a2, a3, a4⟩ := himp ht
    exact ⟨a1, a2, a3, a4⟩

theorem region_threshold (p : ℕ) [hp : Fact p.Prime] (B b c W : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + 1 + b, ∀ w t : ℕ, w ≤ W → t ≤ B →
      t < (p - 1) * p ^ n ∧ t + c + w < p ^ (m + 1) := by
  refine ⟨B + c + W, fun m hm n hn w t hw ht => ?_⟩
  have h1 : m + 1 < p ^ (m + 1) := Nat.lt_pow_self hp.out.one_lt
  have h2 : p ^ (m + 1) ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos (by omega)
  have h3 : p ^ n ≤ (p - 1) * p ^ n :=
    Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hp.out.one_lt)
  exact ⟨lt_of_lt_of_le (lt_of_le_of_lt (by omega : t ≤ m + 1) h1) (h2.trans h3),
    lt_of_le_of_lt (by omega : t + c + w ≤ m + 1) h1⟩

theorem cor_region : ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    let V := Fin (d + 2) → PadicInt p
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let R := Series p (d + 2)
    let Region := ∃ (v : Module.Basis (Fin (d + 2)) (PadicInt p) V) (b m₀ : ℕ)
      (ι : Type) (_ : Fintype ι) (P : ι → Ideal (integralClosure ℤ Ω)),
      (∀ i, ∃ z : V, v i = (Pi.single i 1 : V) + (p : PadicInt p) • z) ∧
      (∀ i, (P i).IsMaximal ∧ (p : integralClosure ℤ Ω) ∈ P i ∧
        ((P i).inertia G).map π ≠ ⊥) ∧
      (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal → (p : integralClosure ℤ Ω) ∈ Q →
        (Q.inertia G).map π ≠ ⊥ → ∃ i, ∃ g : G, Q = g • P i) ∧
      ∀ m ≥ m₀, ∀ n ≥ m + 1 + b,
        let D := Multiplicative (ZMod (p ^ (m + 1)))
        letI : TopologicalSpace D := ⊥
        let q := (planeReduction p (m + 1)).comp (planeCoordinates π v)
        Continuous q ∧ Function.Surjective q ∧ π.ker ≤ q.ker ∧
        (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (P.inertia G).map π ≠ ⊥ →
          (axisHom p D n).range ≤ (P.inertia G).map q) ∧
        let E := axisField q n
        let L := axisField q (n + 1)
        let w := ∑ i, ((MulAction.stabilizer G (P i)).map q).index *
          (Module.finrank (PadicInt p) (latticeImage π ((P i).inertia G)) - 1)
        ∃ (h : E ≤ L) (_ : FiniteDimensional K E) (_ : FiniteDimensional K L),
          letI : NumberField E := NumberField.of_module_finite K E
          letI : NumberField L := NumberField.of_module_finite K L
          letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
          ∃ f : PrimaryClasses p L →* PrimaryClasses p E, IsPrimaryNorm f ∧
            ∀ useRank : Bool,
              let r := if useRank then quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
                else (classNumber L).factorization p - (classNumber E).factorization p
              r < (p - 1) * p ^ n ∧ r + (d + 1).choose 2 + w < p ^ (m + 1) + (d + 1)
    ∃ ν : Module (PadicInt p) X, letI := ν
      ∃ μ : Module R X, letI := μ
        ContinuousSMul (PadicInt p) X ∧ ContinuousSMul R X ∧
        (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
        (∀ (i : Fin (d + 2)) (g : G), π g = .ofAdd (Pi.single i 1) →
          ∀ x : π.ker, ((1 : R) + MvPowerSeries.X i) • j x = j (MulAut.conjNormal g x)) ∧
        Module.Finite R X ∧ (PseudoNull R X ↔ Region) := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ G V X j R Region
  obtain ⟨ν, μ, cν, cμ, ha, hi, fg, crit⟩ := thm_numerical_criterion p d K Ω π cπ sπ
  obtain ⟨ν', μ', cν', cμ', ha', hi', fg', upper⟩ := thm_uniform_class_growth p d K Ω π cπ sπ
  let : T2Space (Multiplicative V) := inferInstanceAs (T2Space V)
  have hc : IsClosed (π.ker : Set G) :=
    (isClosed_singleton (x := (1 : Multiplicative V))).preimage cπ
  obtain ⟨_, _, _, _, _, uniq⟩ := unramified_module p K Ω π.ker hc
  obtain ⟨ν₀, c₀, _, _, unique⟩ := unramified_finite_generation p (d + 2) K Ω π cπ sπ
  have hv : ν' = ν := (uniq ν' cν').trans (uniq ν cν).symm
  subst ν'
  have hv : ν₀ = ν := (uniq ν₀ c₀).trans (uniq ν cν).symm
  subst ν₀
  have hm : μ' = μ := (unique μ' ⟨cμ', ha', hi', fg'⟩).trans
    (unique μ ⟨cμ, ha, hi, fg⟩).symm
  subst μ'
  let : Module (PadicInt p) X := ν
  let : Module R X := μ
  refine ⟨ν, μ, cν, cμ, ha, hi, fg, ⟨fun hx => ?_, fun hreg => ?_⟩⟩
  · obtain ⟨v, b, B, hvb, pos⟩ := upper hx
    obtain ⟨-, -, -, -, -, -, -, ι, fi, P, hP, cover, -⟩ := (crit true).mp hx
    let Q := planeCoordinates π v
    let H := fun i => MulAction.stabilizer G (P i)
    let r := fun i => Module.finrank (PadicInt p) (latticeImage π ((P i).inertia G))
    let W := ∑ i, ((H i).map Q).index * (r i - 1)
    obtain ⟨m₀, hm₀⟩ := region_threshold p B b ((d + 1).choose 2) W
    refine ⟨v, b, m₀, ι, fi, P, hvb, hP, cover, fun m hm n hn => ?_⟩
    intro D q
    let : TopologicalSpace D := ⊥
    have : DiscreteTopology D := ⟨rfl⟩
    obtain ⟨cQ, _, coord⟩ := plane_coordinates p d G π cπ sπ v
    have cq : Continuous q := (plane_reduction p (m + 1)).1.comp cQ
    have sq : Function.Surjective q := (coord (m + 1)).1
    have hk : π.ker ≤ q.ker := by
      intro g hg
      unfold q
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      have ez : planeCoordinates π v g = 1 := by
        simp [planeCoordinates, MonoidHom.mem_ker.mp hg]
      rw [ez, map_one]
    obtain ⟨idx, _, hpairs⟩ := pos (m + 1)
    obtain ⟨hI, ⟨h, fe, fl, f, ⟨hf, _, _, hb, eq⟩, _⟩, _⟩ := hpairs n hn
    refine ⟨cq, sq, hk, hI, h, fe, fl, f, hf, fun useRank => ?_⟩
    let w := ∑ i, ((H i).map q).index * (r i - 1)
    have hw : w ≤ W := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hr : 2 ≤ r i
      · obtain ⟨hpos, dvd⟩ := idx (P i) (hP i).1 hr
        exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hpos dvd)
      · rw [show r i - 1 = 0 by omega, mul_zero, mul_zero]
    obtain ⟨h₁, h₂⟩ := hm₀ m hm n hn w _ hw hb
    dsimp only
    rw [← eq, Nat.add_sub_cancel_left, ite_self]
    exact ⟨h₁, h₂.trans_le (Nat.le_add_right _ _)⟩
  · obtain ⟨v, b, m₀, ι, fi, P, -, hP, cover, all⟩ := hreg
    obtain ⟨cq, sq, hk, hI, h, fe, fl, f, hf, hr⟩ := all m₀ le_rfl (m₀ + 1 + b) le_rfl
    exact (crit true).mpr ⟨m₀, m₀ + 1 + b, (planeReduction p (m₀ + 1)).comp (planeCoordinates π v),
      cq, sq, hk, hI, ι, fi, P, hP, cover, h, fe, fl, f, hf, hr true⟩

end P0074
