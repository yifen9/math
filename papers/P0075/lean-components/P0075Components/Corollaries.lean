module

public import P0075Components.Theorems
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import B0198.Ranks.MinimalRank

public section

namespace P0075Components

open B0198.Arithmetic B0198.Twists B0204 NumberField Filter Topology

theorem vanishes_add {F : Type} [Field F] [NumberField F] {U : Set (SquareClass F)}
    {r s : SquareClass F → ℕ} (hr : Vanishes U r) (hs : Vanishes U s) :
    Vanishes U fun a => r a + s a := by
  have := vanishes_sum (U := U) (Finset.univ : Finset Bool) (fun b => if b then r else s)
    (fun b _ => by cases b <;> simp [hr, hs])
  simpa [Fintype.sum_bool] using this

theorem isTotallyRealField_of_finrank_eq_one {D : Type} [DivisionRing D] [Algebra ℚ D]
    (h : Module.finrank ℚ D = 1) : IsTotallyRealField D := by
  have hx : ∀ x : D, ∃ q : ℚ, algebraMap ℚ D q = x := fun x => by
    obtain ⟨q, hq⟩ := (finrank_eq_one_iff_of_ne_zero' (1 : D) one_ne_zero).mp h x
    exact ⟨q, by rw [Algebra.algebraMap_eq_smul_one, hq]⟩
  refine ⟨fun x y => ?_, fun f x => ?_⟩
  · obtain ⟨q, rfl⟩ := hx x
    exact Algebra.commutes q y
  · obtain ⟨q, rfl⟩ := hx x
    have hq : f (algebraMap ℚ D q) = (q : ℂ) := eq_ratCast (f.comp (algebraMap ℚ D)) q
    rw [hq, Complex.ratCast_im]

theorem cor_degree_one_selmer (𝒜 : RealizationClass) (hE : SemisimpleAbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (k : ℕ) (A : Fin k → AbelianRealization F L) (U : Set (SquareClass F))
    (hA : ∀ i, A i ∈ 𝒜 F L) (hU : PositiveLowerDensity U) :
    Vanishes U fun a => ∑ i,
      if Module.finrank ℚ (A i).Endomorphisms = 1 then (A i).selmerCorank a - 1 else 0 := by
  refine vanishes_sum Finset.univ (fun i a =>
    if Module.finrank ℚ (A i).Endomorphisms = 1 then (A i).selmerCorank a - 1 else 0)
    fun i _ => ?_
  by_cases h : Module.finrank ℚ (A i).Endomorphisms = 1
  · have := cor_excess_total 𝒜 hE F L 1 (fun _ => A i) U (fun _ => hA i)
      (fun _ => isTotallyRealField_of_finrank_eq_one h) hU
    simpa [h] using this
  · simpa [h] using vanishes_zero U

theorem cor_excess_varying (𝒜 : RealizationClass) (hE : SemisimpleAbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (k : ℕ) (A : Fin k → AbelianRealization F L)
    (e : SquareClass F → ∀ i, Module.End ℚ_[2] (Space (2 * (A i).dimension)))
    (U : Set (SquareClass F)) (hA : ∀ i, A i ∈ 𝒜 F L)
    (hT : ∀ i, IsTotallyRealField (A i).Endomorphisms)
    (he : ∀ a i, IsCommutantIdempotent (A i) (e a i)) (hU : PositiveLowerDensity U) :
    Vanishes U fun a =>
      ∑ i, (componentRank (A i) (e a i) a - componentDegree (A i) (e a i)) := by
  choose r hr hle using fun i =>
    exists_excess_bound (A i) B0198.Moment.generatingClasses hE (hA i) (hT i)
  exact vanishes_of_le (fun a => Finset.sum_le_sum fun i _ => hle i a (e a i) (he a i))
    (vanishes_sum _ _ fun i _ => vanishes_of_density hU (hr i))

theorem rpow_le_pow_ceil (r : ℕ) {t : ℝ} (ht : 0 < t) : (r : ℝ) ^ t ≤ (r : ℝ) ^ ⌈t⌉₊ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.cast_zero, Real.zero_rpow ht.ne']
    positivity
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) (Nat.le_ceil t)

theorem real_moments_vanish {F : Type} [Field F] [NumberField F] {U : Set (SquareClass F)}
    {r : SquareClass F → ℕ} (h : Vanishes U r) (t : ℝ) (ht : 0 < t) :
    Tendsto (average U fun a => (r a : ℝ) ^ t) atTop (𝓝 0) :=
  tendsto_average_of_le (g := fun a => (r a : ℝ) ^ ⌈t⌉₊)
    (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) t) (fun a => rpow_le_pow_ceil (r a) ht)
    (h ⌈t⌉₊ (Nat.ceil_pos.2 ht))

theorem primitive_mem_range {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (A : AbelianRealization F L) (hA : Equivariance A) (hF : Faltings A)
    (hc : ∀ x y : A.Endomorphisms, x * y = y * x) {J : Type} [Fintype J]
    (ε : J → Module.End ℚ_[2] (Space (2 * A.dimension))) (hmem : ∀ j, ε j ∈ endSpan A)
    (hid : ∀ j, ε j * ε j = ε j) (hsum : ∑ j, ε j = 1)
    (hfield : ∀ j, ∀ f ∈ endSpan A, ε j * f ≠ 0 → ∃ g ∈ endSpan A, g * f * ε j = ε j)
    {e : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : IsPrimitiveIdempotent A e) :
    e ∈ Set.range ε := by
  have heR := mem_endSpan_of_commute A hF e (commute_apply A he.1.2)
  obtain ⟨j, hj⟩ : ∃ j, e * ε j ≠ 0 := by
    by_contra h
    apply he.2.1
    rw [← mul_one e, ← hsum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by_contra fun hj => h ⟨j, hj⟩
  have h1 : e * ε j = ε j :=
    (mul_eq_zero_or_eq A hc ε hmem hid hfield heR he.1.1 j).resolve_left hj
  have h3 : ε j * e = ε j := by rw [mul_comm_endSpan A hc (hmem j) heR, h1]
  rcases he.2.2 (ε j) (isCommutantIdempotent_of_mem A hA (hmem j) (hid j)) with h2 | h2
  · exact ⟨j, h3.symm.trans h2⟩
  · rw [h1] at hj
    exact absurd (h3.symm.trans h2) hj

theorem finsum_le_of_subset_range {J V : Type} [Fintype J] (ε : J → V) {S : Set V}
    (hS : S ⊆ Set.range ε) (g : V → ℕ) : ∑ᶠ p ∈ S, g p ≤ ∑ j, g (ε j) := by
  classical
  let s : Finset J := Finset.univ.filter fun j => ε j ∈ S
  have h1 : S ∩ Function.support g ⊆ ↑(s.image ε) := fun x hx => by
    obtain ⟨j, rfl⟩ := hS hx.1
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem ε (by simp [s, hx.1]))
  have h2 : ↑(s.image ε) ⊆ S := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact (Finset.mem_filter.mp hj).2
  rw [finsum_mem_eq_sum_of_subset g h1 h2]
  exact (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ s))

theorem cor_primitive_excess (𝒜 : RealizationClass) (hE : SemisimpleAbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (k : ℕ) (A : Fin k → AbelianRealization F L) (U : Set (SquareClass F))
    (hA : ∀ i, A i ∈ 𝒜 F L) (hT : ∀ i, IsTotallyRealField (A i).Endomorphisms)
    (hU : PositiveLowerDensity U) :
    Vanishes U fun a => ∑ i, ∑ᶠ p ∈ {p | IsPrimitiveIdempotent (A i) p},
      (componentRank (A i) p a - componentDegree (A i) p) := by
  have key : ∀ i, ∃ R : SquareClass F → ℕ, Vanishes Set.univ R ∧ ∀ a,
      ∑ᶠ p ∈ {p | IsPrimitiveIdempotent (A i) p},
        (componentRank (A i) p a - componentDegree (A i) p) ≤ R a := fun i => by
    have hAi := hE.equivariance F L (A i) (hA i)
    have hF := hE.faltings F L (A i) (hA i)
    have hP := hE.polarisation F L (A i) (hA i)
    have hrs := rosati_eq_self (A i) hP hF (hE.rosatiPositive F L (A i) (hA i)) (hT i)
    obtain ⟨J, _, ε, hmem, hid, -, hsum, hfield⟩ := exists_decomposition (A i) hAi hF (hT i).1
    refine ⟨fun a => ∑ j, (componentRank (A i) (ε j) a - componentDegree (A i) (ε j)),
      vanishes_sum _ _ fun j _ => vanishes_component (A i) B0198.Moment.generatingClasses hE
        (hA i) (hT i).1 (isCommutantIdempotent_of_mem (A i) hAi (hmem j) (hid j))
        (weil_endSpan (A i) hP hrs (hmem j)) (hfield j), fun a => ?_⟩
    exact finsum_le_of_subset_range ε
      (fun p hp => primitive_mem_range (A i) hAi hF (hT i).1 ε hmem hid hsum hfield hp)
      (fun p => componentRank (A i) p a - componentDegree (A i) p)
  choose R hR hle using key
  exact vanishes_of_le (fun a => Finset.sum_le_sum fun i _ => hle i a)
    (vanishes_sum _ _ fun i _ => vanishes_of_density hU (hR i))

open scoped Classical in
theorem cor_adjoint_density_one (𝒜 : RealizationClass) (hE : SemisimpleAbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    {ι : Type} [Fintype ι] (A : ι → AbelianRealization F L)
    (e : ∀ i, Module.End ℚ_[2] (Space (2 * (A i).dimension))) (U : Set (SquareClass F))
    (hA : ∀ i, A i ∈ 𝒜 F L) (hc : ∀ i, ∀ x y : (A i).Endomorphisms, x * y = y * x)
    (he : ∀ i, IsPrimitiveIdempotent (A i) (e i)) (hU : PositiveLowerDensity U) :
    Tendsto (mass U fun a => ∀ i,
      (IsWeilAdjoint (A i) (e i) (e i) →
        componentRank (A i) (e i) a ≤ componentDegree (A i) (e i)) ∧
      (IsWeilAdjoint (A i) (e i) (e i) →
        (∃ u, ¬ IsWeilAdjoint (A i) (e i * (A i).endAction u) (e i * (A i).endAction u)) →
        componentRank (A i) (e i) a = 0) ∧
      (∀ e', IsWeilAdjoint (A i) (e i) e' → e' ≠ e i →
        min (componentRank (A i) (e i) a) (componentRank (A i) e' a) = 0)) atTop (𝓝 1) := by
  let P1 : ι → Prop := fun i => IsWeilAdjoint (A i) (e i) (e i)
  let P2 : ι → Prop := fun i => P1 i ∧
    ∃ u, ¬ IsWeilAdjoint (A i) (e i * (A i).endAction u) (e i * (A i).endAction u)
  let P3 : ι → Prop := fun i => ∃ e', IsWeilAdjoint (A i) (e i) e' ∧ e' ≠ e i
  let r1 : ι → SquareClass F → ℕ := fun i a =>
    if P1 i then componentRank (A i) (e i) a - componentDegree (A i) (e i) else 0
  let r2 : ι → SquareClass F → ℕ := fun i a => if P2 i then componentRank (A i) (e i) a else 0
  let r3 : ι → SquareClass F → ℕ := fun i a => if h : P3 i then
    min (componentRank (A i) (e i) a) (componentRank (A i) h.choose a) else 0
  have v1 : ∀ i, Vanishes U (r1 i) := fun i => by
    by_cases h : P1 i
    · simpa [r1, h] using (B0204.R0557 𝒜 hE F L (A i) (e i) U (hA i) (hc i) (he i) hU).1 h
    · simpa [r1, h] using vanishes_zero U
  have v2 : ∀ i, Vanishes U (r2 i) := fun i => by
    by_cases h : P2 i
    · simpa [r2, h] using
        (B0204.R0557 𝒜 hE F L (A i) (e i) U (hA i) (hc i) (he i) hU).2.1 h.1 h.2
    · simpa [r2, h] using vanishes_zero U
  have v3 : ∀ i, Vanishes U (r3 i) := fun i => by
    by_cases h : P3 i
    · simpa [r3, h] using (B0204.R0557 𝒜 hE F L (A i) (e i) U (hA i) (hc i) (he i) hU).2.2
        h.choose h.choose_spec.1 h.choose_spec.2
    · simpa [r3, h] using vanishes_zero U
  have hV : Vanishes U fun a => ∑ i, (r1 i a + r2 i a + r3 i a) :=
    vanishes_sum _ _ fun i _ => vanishes_add (vanishes_add (v1 i) (v2 i)) (v3 i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_mass_zero_of_vanishes hU hV)
    tendsto_const_nhds (fun X => mass_mono (fun a ha i => ?_) X) (fun X => mass_le_one U _ X)
  have h0 : r1 i a + r2 i a + r3 i a = 0 := Finset.sum_eq_zero_iff.mp ha i (Finset.mem_univ i)
  have h1 : r1 i a = 0 := by omega
  have h2 : r2 i a = 0 := by omega
  have h3 : r3 i a = 0 := by omega
  refine ⟨fun hs => ?_, fun hs hu => ?_, fun e' he' hne => ?_⟩
  · have : componentRank (A i) (e i) a - componentDegree (A i) (e i) = 0 := by
      simpa [r1, P1, hs] using h1
    omega
  · simpa [r2, P2, P1, hs, hu] using h2
  · have hP3 : P3 i := ⟨e', he', hne⟩
    have hq : hP3.choose = e' := weilAdjoint_unique (A i) (hE.polarisation F L (A i) (hA i))
      hP3.choose_spec.1 he'
    have : min (componentRank (A i) (e i) a) (componentRank (A i) hP3.choose a) = 0 := by
      simpa [r3, hP3] using h3
    rwa [hq] at this

theorem cor_nonreal_components (𝒜 : RealizationClass) (hE : SemisimpleAbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (A : AbelianRealization F L) (e : Module.End ℚ_[2] (Space (2 * A.dimension)))
    (U : Set (SquareClass F)) (hA : A ∈ 𝒜 F L) (hc : ∀ x y : A.Endomorphisms, x * y = y * x)
    (hT : ¬ IsTotallyRealField A.Endomorphisms) (he : IsPrimitiveIdempotent A e)
    (hU : PositiveLowerDensity U) (hs : IsWeilAdjoint A e e) :
    Vanishes U (componentRank A e) := by
  have hP := hE.polarisation F L A hA
  have hF := hE.faltings F L A hA
  obtain ⟨v, hv⟩ : ∃ v, A.rosati v ≠ v := by
    by_contra h
    push Not at h
    exact hT (isTotallyRealField_of_rosati A hE hA h)
  refine cor_skew_component 𝒜 hE F L A e U hA hc he hU hs ⟨v, fun h => he.2.1 ?_⟩
  have heR := mem_endSpan_of_commute A hF e (commute_apply A he.1.2)
  have hadj : IsWeilAdjoint A (e * A.endAction v) (A.endAction (A.rosati v) * e) :=
    weilAdjoint_mul A hs fun x y => hP.2.2.2.2 v x y
  have h1 : e * A.endAction v = e * A.endAction (A.rosati v) := by
    rw [weilAdjoint_unique A hP h hadj]
    exact mul_comm_endSpan A hc (endAction_mem A _) heR
  have hw : v - A.rosati v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  calc e = e * A.endAction ((v - A.rosati v) * (v - A.rosati v)⁻¹) := by
        rw [mul_inv_cancel₀ hw, map_one, mul_one]
    _ = e * A.endAction (v - A.rosati v) * A.endAction (v - A.rosati v)⁻¹ := by
        rw [map_mul, mul_assoc]
    _ = 0 := by rw [map_sub, mul_sub, h1, sub_self, zero_mul]

open scoped Classical in
theorem cor_adjoint_aggregate (𝒜 : RealizationClass) (hE : SemisimpleAbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    {ι : Type} [Fintype ι] (A : ι → AbelianRealization F L)
    (e : ∀ i, Module.End ℚ_[2] (Space (2 * (A i).dimension))) (U : Set (SquareClass F))
    (hA : ∀ i, A i ∈ 𝒜 F L) (hc : ∀ i, ∀ x y : (A i).Endomorphisms, x * y = y * x)
    (he : ∀ i, IsPrimitiveIdempotent (A i) (e i)) (hU : PositiveLowerDensity U) :
    Vanishes U fun a => ∑ i,
      ((if IsWeilAdjoint (A i) (e i) (e i) then
          componentRank (A i) (e i) a - componentDegree (A i) (e i) else 0) +
        (if IsWeilAdjoint (A i) (e i) (e i) ∧
            ∃ u, ¬ IsWeilAdjoint (A i) (e i * (A i).endAction u) (e i * (A i).endAction u) then
          componentRank (A i) (e i) a else 0) +
        (if h : ∃ e', IsWeilAdjoint (A i) (e i) e' ∧ e' ≠ e i then
          min (componentRank (A i) (e i) a) (componentRank (A i) h.choose a) else 0)) := by
  refine vanishes_sum _ _ fun i _ => vanishes_add (vanishes_add ?_ ?_) ?_
  · by_cases h : IsWeilAdjoint (A i) (e i) (e i)
    · simpa [h] using (B0204.R0557 𝒜 hE F L (A i) (e i) U (hA i) (hc i) (he i) hU).1 h
    · simpa [h] using vanishes_zero U
  · by_cases h : IsWeilAdjoint (A i) (e i) (e i) ∧
        ∃ u, ¬ IsWeilAdjoint (A i) (e i * (A i).endAction u) (e i * (A i).endAction u)
    · simpa [h] using
        (B0204.R0557 𝒜 hE F L (A i) (e i) U (hA i) (hc i) (he i) hU).2.1 h.1 h.2
    · simpa [h] using vanishes_zero U
  · by_cases h : ∃ e', IsWeilAdjoint (A i) (e i) e' ∧ e' ≠ e i
    · simpa [h] using (B0204.R0557 𝒜 hE F L (A i) (e i) U (hA i) (hc i) (he i) hU).2.2
        h.choose h.choose_spec.1 h.choose_spec.2
    · simpa [h] using vanishes_zero U

end P0075Components
