module

public import P0066.Theorems
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

namespace P0066

open B0182 B0182.Statements Finset MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal

theorem card_filter_cons (k : ℕ) (b : Bool) (ω : Fin k → Bool) :
    #{i | (Fin.cons b ω : Fin (k + 1) → Bool) i} = b.toNat + #{i | ω i} := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  cases b <;> rfl

theorem prod_iterate_conj (k : ℕ) (z : ℂ) :
    ∏ ω : Fin (k + 1) → Bool, (starRingEnd ℂ)^[#{i | ω i}] z = (‖z‖ : ℂ) ^ (2 * 2 ^ k) := by
  rw [← Fintype.prod_equiv
    (Fin.consEquiv fun _ : Fin (k + 1) => Bool : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool))
    (fun x => (starRingEnd ℂ)^[#{i | (Fin.cons x.1 x.2 : Fin (k + 1) → Bool) i}] z)
    (fun ω => (starRingEnd ℂ)^[#{i | ω i}] z) (fun _ => rfl)]
  rw [Fintype.prod_prod_type, Fintype.prod_bool, ← Finset.prod_mul_distrib]
  refine (Finset.prod_congr (g := fun _ => (‖z‖ : ℂ) ^ 2) rfl fun ω _ => ?_).trans ?_
  · change (starRingEnd ℂ)^[#{i | (Fin.cons true ω : Fin (k + 1) → Bool) i}] z *
        (starRingEnd ℂ)^[#{i | (Fin.cons false ω : Fin (k + 1) → Bool) i}] z = (‖z‖ : ℂ) ^ 2
    rw [card_filter_cons, card_filter_cons, Bool.toNat_true, Bool.toNat_false, zero_add,
      Function.iterate_add_apply, Function.iterate_one, mul_comm, Complex.mul_conj',
      iterate_conj_norm]
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, ← pow_mul]

theorem cor_order_of_no_finite_subgroup (Γ : Type*) [AddCommGroup Γ]
    (hΓ : ∀ H : AddSubgroup Γ, Finite H → H = ⊥) {X : Type*} [MeasurableSpace X]
    [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : Measure X) [IsProbabilityMeasure μ]
    [VAddInvariantMeasure Γ X μ] (k : ℕ) : IsOfOrderAtMost Γ μ k := by
  intro f hf h0
  have : Subsingleton {H : AddSubgroup Γ // Finite H} :=
    ⟨fun H K => Subtype.ext ((hΓ H.1 H.2).trans (hΓ K.1 K.2).symm)⟩
  have hbot : Finite (⊥ : AddSubgroup Γ) := inferInstance
  have hz : ∀ (h : Fin (k + 1) → (⊥ : AddSubgroup Γ)) (ω : Fin (k + 1) → Bool),
      (∑ i, if ω i then (h i : Γ) else 0) = 0 := fun h ω =>
    Finset.sum_eq_zero fun i _ => by rw [AddSubgroup.mem_bot.1 (h i).2, ite_self]
  have hint : Integrable (fun x => ‖f x‖ ^ (2 * 2 ^ k)) μ :=
    (hf.mono_exponent (p := ((2 * 2 ^ k : ℕ) : ℝ≥0∞)) le_top).integrable_norm_pow'
  have hval : ghkPow (Γ := Γ) μ (k + 1) f = ∫ x, ‖f x‖ ^ (2 * 2 ^ k) ∂μ := by
    unfold ghkPow
    rw [ciInf_subsingleton ⟨⊥, hbot⟩]
    simp only [cubeAverage, hz, zero_vadd, prod_iterate_conj, Fintype.expect_const]
    rw [show (∫ x, (‖f x‖ : ℂ) ^ (2 * 2 ^ k) ∂μ) = ((∫ x, ‖f x‖ ^ (2 * 2 ^ k) ∂μ : ℝ) : ℂ) by
      rw [← integral_complex_ofReal]
      simp only [Complex.ofReal_pow], Complex.ofReal_re]
  rw [hval] at h0
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => pow_nonneg (norm_nonneg _) _) hint).1 h0
  filter_upwards [hae] with x hx
  have hx' : ‖f x‖ ^ (2 * 2 ^ k) = 0 := hx
  exact norm_eq_zero.1 ((pow_eq_zero_iff (by positivity)).1 hx')

theorem isPolynomial_zsmul {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
    {μ : Measure X} {k : ℕ} {P : X → UnitAddCircle} (hP : IsPolynomial Γ μ k P) (n : ℤ) :
    IsPolynomial Γ μ k fun x => n • P x := by
  induction n using Int.induction_on with
  | zero => simpa using isPolynomial_zero (Γ := Γ) (μ := μ) k
  | succ n ih =>
    have h := isPolynomial_add ih hP
    have e : (fun x => ((n : ℤ) + 1) • P x) = fun x => (n : ℤ) • P x + P x :=
      funext fun x => by rw [add_zsmul, one_zsmul]
    rw [e]
    exact h
  | pred n ih =>
    have h := isPolynomial_add ih (isPolynomial_neg hP)
    have e : (fun x => (-(n : ℤ) - 1) • P x) = fun x => (-(n : ℤ)) • P x + -P x :=
      funext fun x => by rw [sub_zsmul, one_zsmul]
    rw [e]
    exact h

theorem exists_approx_indicator_preimage {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X]
    [AddAction Γ X] {μ : Measure X} [IsProbabilityMeasure μ] {k : ℕ} {P : X → UnitAddCircle}
    (hP : IsPolynomial Γ μ k P) {S : Set UnitAddCircle} (hS : MeasurableSet S) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (R : Fin n → X → UnitAddCircle), (∀ i, IsPolynomial Γ μ k (R i)) ∧
      eLpNorm (fun x => (P ⁻¹' S).indicator (fun _ => (1 : ℂ)) x -
        ∑ i, c i * (AddCircle.toCircle (R i x) : ℂ)) 2 μ < ENNReal.ofReal ε := by
  set ν := μ.map P with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hP.1.aemeasurable).2 inferInstance
  have hind : MemLp (S.indicator fun _ => (1 : ℂ)) 2 ν :=
    memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top ν S))
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨g, hg, -⟩ := hind.exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_pos.2 hε3).ne'
  have hG : g.toContinuousMap ∈
      closure ((Submodule.span ℂ (Set.range (@fourier 1))) : Set C(UnitAddCircle, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    simp
  obtain ⟨q, hq, hGq⟩ := Metric.mem_closure_iff.1 hG (ε / 3) hε3
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hq
  let e := c.support.equivFin
  have hQ : ∀ y, q y = ∑ j, c (e.symm j) * (AddCircle.toCircle (((e.symm j : ℤ)) • y) : ℂ) := by
    intro y
    rw [← hc, Finsupp.sum, ContinuousMap.sum_apply, ← Finset.sum_coe_sort c.support]
    refine (Equiv.sum_comp e.symm (fun i : c.support =>
      (c i • fourier (i : ℤ)) y)).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousMap.smul_apply, fourier_apply, smul_eq_mul]
  refine ⟨c.support.card, fun j => c (e.symm j), fun j x => ((e.symm j : ℤ)) • P x,
    fun j => isPolynomial_zsmul hP _, ?_⟩
  have hcomp : (fun x => (P ⁻¹' S).indicator (fun _ => (1 : ℂ)) x -
      ∑ j, c (e.symm j) * (AddCircle.toCircle (((e.symm j : ℤ)) • P x) : ℂ)) =
      (S.indicator (fun _ => (1 : ℂ)) - ⇑q) ∘ P := by
    funext x
    simp only [Function.comp_apply, Pi.sub_apply, hQ]
    rfl
  have hm1 : AEStronglyMeasurable (S.indicator fun _ => (1 : ℂ)) ν :=
    (measurable_const.indicator hS).aestronglyMeasurable
  rw [hcomp, ← eLpNorm_map_measure (hm1.sub q.continuous.aestronglyMeasurable)
    hP.1.aemeasurable, ← hν]
  have hsplit : S.indicator (fun _ => (1 : ℂ)) - ⇑q =
      (S.indicator (fun _ => (1 : ℂ)) - ⇑g) + (⇑g - ⇑q) := by
    funext y
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have h2 : eLpNorm (⇑g - ⇑q) 2 ν ≤ ENNReal.ofReal (ε / 3) := by
    refine (eLpNorm_le_of_ae_bound (g.continuous.aestronglyMeasurable.sub
      q.continuous.aestronglyMeasurable) (C := ε / 3) (ae_of_all _ fun y => ?_)).trans ?_
    · have := ContinuousMap.dist_apply_le_dist (f := g.toContinuousMap) (g := q) y
      rw [dist_eq_norm] at this
      exact this.trans hGq.le
    · rw [measure_univ, ENNReal.one_rpow, one_mul]
  rw [hsplit]
  refine (eLpNorm_add_le (by norm_num)).trans_lt ?_
  refine (add_le_add hg h2).trans_lt ?_
  rw [← ENNReal.ofReal_add hε3.le hε3.le, ENNReal.ofReal_lt_ofReal_iff hε]
  linarith

theorem abramov_iff_generate {Γ X : Type*} [AddCommGroup Γ] [mX : MeasurableSpace X]
    [AddAction Γ X] {μ : Measure X} (hsys : IsCountablyGeneratedSystem Γ μ) (k : ℕ) :
    IsAbramov Γ μ k ↔ ∀ B : Set X, MeasurableSet B → ∃ B' : Set X,
      MeasurableSet[MeasurableSpace.generateFrom {s | ∃ P : X → UnitAddCircle,
        IsPolynomial Γ μ k P ∧ ∃ S : Set UnitAddCircle, MeasurableSet S ∧ s = P ⁻¹' S}] B' ∧
        B =ᵐ[μ] B' := by
  have := hsys.countablyGenerated
  have := hsys.isProbabilityMeasure
  set G : Set (Set X) := {s | ∃ P : X → UnitAddCircle,
    IsPolynomial Γ μ k P ∧ ∃ S : Set UnitAddCircle, MeasurableSet S ∧ s = P ⁻¹' S} with hGdef
  constructor
  · intro hab B hB
    have hle : MeasurableSpace.generateFrom G ≤ mX :=
      MeasurableSpace.generateFrom_le fun s ⟨P, hP, S, hS, e⟩ => e ▸ hP.1 hS
    have hPm : ∀ P : X → UnitAddCircle, IsPolynomial Γ μ k P →
        Measurable[MeasurableSpace.generateFrom G] P := fun P hP S hS =>
      MeasurableSpace.measurableSet_generateFrom ⟨P, hP, S, hS, rfl⟩
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    have hf : MemLp (B.indicator fun _ => (1 : ℂ)) 2 μ :=
      memLp_indicator_const 2 hB.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top μ B))
    have hcl := isClosed_aestronglyMeasurable (F := ℂ) (p := 2) (μ := μ) hle
    have hmem : hf.toLp _ ∈ closure {f : Lp ℂ 2 μ |
        AEStronglyMeasurable[MeasurableSpace.generateFrom G] f μ} := by
      refine Metric.mem_closure_iff.2 fun δ hδ => ?_
      obtain ⟨n, c, P, hP, hlt⟩ := hab _ hf δ hδ
      have hmeas : ∀ i, Measurable fun x => c i * (AddCircle.toCircle (P i x) : ℂ) :=
        fun i => measurable_const.mul (measurable_toCircle_comp (hP i).1)
      have ha : MemLp (fun x => ∑ i, c i * (AddCircle.toCircle (P i x) : ℂ)) 2 μ :=
        memLp_two_of_bound (Finset.measurable_sum _ fun i _ => hmeas i)
          (C := ∑ i, ‖c i‖) fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
            rw [norm_mul, Circle.norm_coe, mul_one])
      refine ⟨ha.toLp _, ?_, ?_⟩
      · have hm : Measurable[MeasurableSpace.generateFrom G]
            fun x => ∑ i, c i * (AddCircle.toCircle (P i x) : ℂ) := by
          let : MeasurableSpace X := MeasurableSpace.generateFrom G
          exact Finset.measurable_sum _ fun i _ =>
            measurable_const.mul (measurable_toCircle_comp (hPm _ (hP i)))
        exact hm.stronglyMeasurable.aestronglyMeasurable.congr ha.coeFn_toLp.symm
      · rw [Lp.dist_edist, Lp.edist_toLp_toLp]
        exact ENNReal.toReal_lt_of_lt_ofReal hlt
    obtain ⟨h, hh, hfh⟩ := hcl.closure_subset hmem
    have hfh' := hf.coeFn_toLp.symm.trans hfh
    refine ⟨h ⁻¹' {1}, hh.measurable (measurableSet_singleton 1), ?_⟩
    filter_upwards [hfh'] with x hx
    show x ∈ B ↔ h x ∈ ({1} : Set ℂ)
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB] at hx
      simp [hxB, ← hx]
    · rw [Set.indicator_of_notMem hxB] at hx
      simp [hxB, ← hx]
  · intro hgen
    refine isAbramov_of_forall_integral_mul_conj_eq_zero fun u hu C hC horth => ?_
    refine ae_eq_zero_of_generateFrom (P := {R | IsPolynomial Γ μ k R}) (G := G)
      (fun R hR => hR.1) (isPolynomial_zero k) (fun Q hQ R hR => ?_) hu hC horth
      (fun A hA => ?_) (fun A hA ε hε => ?_) hgen
    · have e : Q - R = fun x => Q x + -R x := funext fun x => sub_eq_add_neg _ _
      show IsPolynomial Γ μ k (Q - R)
      rw [e]
      exact isPolynomial_add hQ (isPolynomial_neg hR)
    · obtain ⟨P, hP, S, hS, rfl⟩ := hA
      exact hP.1 hS
    · obtain ⟨P, hP, S, hS, rfl⟩ := hA
      exact exists_approx_indicator_preimage hP hS hε

end P0066
