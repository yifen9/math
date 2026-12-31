module

public import P0065Elementary.Theorems
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.Algebra.Exact.Basic

@[expose] public section

noncomputable section

namespace P0065Elementary

open B0176 B0183 B0188 Filter Topology IsLocalRing Matrix

universe v u w z

theorem lem_exponentCount_zero (e : Multiset ℕ) : exponentCount e 0 = 0 :=
  Multiset.card_eq_zero.mpr (Multiset.filter_eq_nil.mpr fun _ _ h => Nat.not_lt_zero _ h)

theorem lem_exponentCount_one (e : Multiset ℕ) : exponentCount e 1 = e.count 0 := by
  have h := exponentCount_succ e 0
  rw [lem_exponentCount_zero] at h
  simp only [zero_add] at h
  exact h

section Endpoints

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem cor_count_zero_eq (s : R) (hres : ResidualRankLimit G R s) {a c : ℕ}
    (A : Mat (completedGroupAlgebra G R) a c) (e : Multiset ℕ)
    (he : Tendsto (normalizedCongruenceRank s A 1) atBot (𝓝 (exponentCount e 1 : ℝ))) :
    e.count 0 = innerRank (A.map (mapCoefficients G (residue R))) := by
  have := openNormal_nonempty G
  have e1 := tendsto_nhds_unique he (hres A)
  rw [lem_exponentCount_one] at e1
  exact_mod_cast e1

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem cor_card_eq_of_limits {q : ℕ} (hq : 0 < q) {a c : ℕ}
    (X : Mat (LocalizedGroupAlgebra G R) a c) (e : Multiset ℕ) (x : ℝ)
    (h1 : QuotientRankLimit X ((e.card : ℝ) / q)) (h2 : QuotientRankLimit X x) :
    (e.card : ℝ) = q * x := by
  have := openNormal_nonempty G
  have h := tendsto_nhds_unique h1 h2
  rw [div_eq_iff (Nat.cast_pos.mpr hq).ne'] at h
  rw [h, mul_comm]

theorem cor_compact_elementary_endpoints (hch : Nonempty (SeparatingChain G))
    (hk : HasIntegralApproximation G (ResidueField R)) (s : R) (hs : Irreducible s)
    {a c : ℕ} (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ e : Multiset ℕ, QuotientRankLimit (A.map (toLocalization G R)) e.card ∧
      (∀ h, Tendsto (normalizedCongruenceRank s A h) atBot (𝓝 (exponentCount e h : ℝ))) ∧
      e.count 0 = innerRank (A.map (mapCoefficients G (residue R))) := by
  obtain ⟨hE, hres⟩ := ((thm_compact_transfer.{v, u, 0} G hch).2.2 R hk).2.2 s hs
  obtain ⟨e, ⟨hl, hh, -⟩, -⟩ := hE A
  simp only [Nat.cast_one, div_one] at hl hh
  exact ⟨e, hl, hh, cor_count_zero_eq s hres A e (hh 1)⟩

end Endpoints

theorem cor_elementary_endpoints (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharP (ResidueField R) p] (s : R) (hs : Irreducible s)
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (hg : IsProPGroup p G) (hc : CountableFreeOrExtension.{v, w} p G) {a c : ℕ}
    (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ e : Multiset ℕ, QuotientRankLimit (A.map (toLocalization G R)) e.card ∧
      (∀ h, Tendsto (normalizedCongruenceRank s A h) atBot (𝓝 (exponentCount e h : ℝ))) ∧
      e.count 0 = innerRank (A.map (mapCoefficients G (residue R))) := by
  obtain ⟨hE, hres⟩ := (thm_elementary_divisor_approximation.{v, u, w} p R s hs G).1 hg hc
  obtain ⟨e, ⟨hl, hh, -⟩, -⟩ := hE A
  simp only [Nat.cast_one, div_one] at hl hh
  exact ⟨e, hl, hh, cor_count_zero_eq s hres A e (hh 1)⟩

theorem cor_elementary_card_innerRank (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] (s : R) (hs : Irreducible s) (G : Type v) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hg : IsProPGroup p G) (X : Type w) [Countable X] (b : FreeProPBasis p G X) {a c : ℕ}
    (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ e : Multiset ℕ, QuotientRankLimit (A.map (toLocalization G R)) e.card ∧
      (∀ h, Tendsto (normalizedCongruenceRank s A h) atBot (𝓝 (exponentCount e h : ℝ))) ∧
      e.count 0 = innerRank (A.map (mapCoefficients G (residue R))) ∧ e.card = innerRank A := by
  have hC := thm_elementary_divisor_approximation.{v, u, w} p R s hs G
  obtain ⟨e, hl, hh, h0⟩ := cor_elementary_endpoints p R s hs G hg
    (Or.inl ⟨X, inferInstance, ⟨b⟩⟩) A
  refine ⟨e, hl, hh, h0, ?_⟩
  have h := cor_card_eq_of_limits Nat.zero_lt_one _ e _
    (by simpa only [Nat.cast_one, div_one] using hl) (hC.2.1 hg X b A)
  rw [Nat.cast_one, one_mul] at h
  exact_mod_cast h

theorem cor_exponents_of_lengths {q : ℕ} (hq : 0 < q) {e f : Multiset ℕ}
    (h : ∀ n, (truncatedLength e n : ℝ) / q = (truncatedLength f n : ℝ) / q) : e = f := by
  have hl (n : ℕ) : truncatedLength e n = truncatedLength f n := by
    have := h n
    rw [div_left_inj₀ (Nat.cast_pos.mpr hq).ne'] at this
    exact_mod_cast this
  have hc (n : ℕ) : exponentCount e n = exponentCount f n := by
    cases n with
    | zero => rw [lem_exponentCount_zero, lem_exponentCount_zero]
    | succ n =>
      have h1 := truncatedLength_succ e n
      have h2 := truncatedLength_succ f n
      have h3 := hl n
      have h4 := hl (n + 1)
      omega
  apply Multiset.ext.mpr
  intro i
  have h1 := exponentCount_succ e i
  have h2 := exponentCount_succ f i
  have h3 := hc i
  have h4 := hc (i + 1)
  omega

theorem lem_finrank_le {k : Type*} [Field k] {ι : Type*} [Fintype ι] (L : Submodule k (ι → k)) :
    Module.finrank k L ≤ Fintype.card ι :=
  (Submodule.finrank_le L).trans (Module.finrank_fintype_fun_eq_card k).le

section Solutions

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]

omit [IsDomain R] in
theorem cor_solution_dimension_limit (s : R) {a c : ℕ}
    (A : Mat (completedGroupAlgebra G R) a c) (h : ℕ) (t : ℝ)
    (hlim : Tendsto (normalizedCongruenceRank s A h) atBot (𝓝 t)) :
    Tendsto (fun U : OpenNormalSubgroup G =>
      let _ := finite_groupQuotient U
      let _ := Fintype.ofFinite (GroupQuotient U)
      (Module.finrank (ResidueField R) (Submodule.span (ResidueField R)
        {z | ∃ x, residue R ∘ x = z ∧ ∃ y, integralQuotientMatrix A U *ᵥ x = s ^ h • y}) : ℝ) /
        U.toSubgroup.index) atBot (𝓝 (c - t)) := by
  refine (tendsto_const_nhds.sub hlim).congr' (Eventually.of_forall fun U => ?_)
  let _ := finite_groupQuotient U
  let _ := Fintype.ofFinite (GroupQuotient U)
  simp only [normalizedCongruenceRank, integralQuotientMatrix]
  have hi : (U.toSubgroup.index : ℝ) = Fintype.card (GroupQuotient U) := by
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  have hpos : (Fintype.card (GroupQuotient U) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  rw [Nat.cast_sub (lem_finrank_le _), hi, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    sub_div, mul_div_assoc, div_self hpos, mul_one, sub_sub_cancel]
  rfl

end Solutions

section Cokernels

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem lem_quotient_length {s : R} (hs : Irreducible s) {ι : Type*} [Fintype ι] (h : ℕ) :
    Module.length R ((ι → R) ⧸
      LinearMap.range (s ^ h • (LinearMap.id : (ι → R) →ₗ[R] (ι → R)))) =
      ((Fintype.card ι * h : ℕ) : ℕ∞) := by
  classical
  have hr : LinearMap.range (s ^ h • (LinearMap.id : (ι → R) →ₗ[R] (ι → R))) =
      Submodule.pi Set.univ (fun _ : ι => (maximalIdeal R ^ h : Ideal R)) := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.mem_pi, Set.mem_univ, true_implies, hs.maximalIdeal_eq,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, rfl⟩ i
      exact ⟨y i, by simp [mul_comm]⟩
    · intro hx
      choose y hy using hx
      exact ⟨y, funext fun i => by simp [← hy i, mul_comm]⟩
  rw [hr, (Submodule.quotientPi (fun _ : ι => (maximalIdeal R ^ h : Ideal R))).length_eq,
    Module.length_pi_of_fintype]
  simp only [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]

theorem lem_cokernel_length {s : R} (hs : Irreducible s) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (M : Matrix ι κ R) (h : ℕ) :
    (((Module.length R (((ι → R) ⧸
      LinearMap.range (s ^ h • (LinearMap.id : (ι → R) →ₗ[R] (ι → R)))) ⧸
        LinearMap.range (reducedMatrixMap s M h))).toNat : ℕ) : ℝ) =
      (Fintype.card ι * h : ℕ) - ((reducedImageLength s M h).toNat : ℝ) := by
  have hl := Module.length_eq_add_of_exact (LinearMap.range (reducedMatrixMap s M h)).subtype
    (LinearMap.range (reducedMatrixMap s M h)).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [lem_quotient_length hs h] at hl
  have hfin := hl ▸ ENat.natCast_ne_top (Fintype.card ι * h)
  obtain ⟨h1, h2⟩ := WithTop.add_ne_top.mp hfin
  have ht := congrArg ENat.toNat hl
  rw [ENat.toNat_add h1 h2, ENat.toNat_natCast] at ht
  unfold reducedImageLength
  rw [ht, Nat.cast_add]
  ring

end Cokernels

section Weights

theorem lem_sum_split (f : ℕ → ℝ) (N : ℕ) (E : Multiset ℕ) :
    (E.map f).sum = ∑ i ∈ Finset.range N, (E.count i : ℝ) * f i +
      ((E.filter (N ≤ ·)).map f).sum := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons j E ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.filter_cons]
    by_cases hj : N ≤ j
    · have hz : ∀ i ∈ Finset.range N, ((j ::ₘ E).count i : ℝ) * f i = (E.count i : ℝ) * f i := by
        intro i hi
        rw [Multiset.count_cons_of_ne (by rw [Finset.mem_range] at hi; omega)]
      rw [Finset.sum_congr rfl hz]
      simp only [hj, ↓reduceIte, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
        Multiset.sum_singleton]
      ring
    · have hjN : j ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      simp only [hj, ↓reduceIte, zero_add]
      have hs : ∑ i ∈ Finset.range N, ((j ::ₘ E).count i : ℝ) * f i =
          ∑ i ∈ Finset.range N, (E.count i : ℝ) * f i + f j := by
        rw [← Finset.add_sum_erase _ _ hjN, ← Finset.add_sum_erase _ _ hjN,
          Multiset.count_cons_self]
        have he : ∀ i ∈ (Finset.range N).erase j,
            ((j ::ₘ E).count i : ℝ) * f i = (E.count i : ℝ) * f i := by
          intro i hi
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hi)]
        rw [Finset.sum_congr rfl he]
        push_cast
        ring
      rw [hs]
      ring

theorem lem_abs_sum_le (f : ℕ → ℝ) (B : ℝ) (hf : ∀ i, |f i| ≤ B) (E : Multiset ℕ) :
    |(E.map f).sum| ≤ B * E.card := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons j E ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    calc |f j + (E.map f).sum| ≤ |f j| + |(E.map f).sum| := abs_add_le _ _
      _ ≤ B + B * E.card := add_le_add (hf j) ih
      _ = B * (E.card + 1) := by ring

end Weights

theorem cor_weights_limit {α : Type*} (l : Filter α) (E : α → Multiset ℕ) (n : α → ℝ)
    (hn : ∀ x, 0 ≤ n x) (e : Multiset ℕ) (q : ℝ)
    (hc : ∀ h, Tendsto (fun x => ((E x).count h : ℝ) / n x) l (𝓝 ((e.count h : ℝ) / q)))
    (ht : ∀ h, Tendsto (fun x => (exponentTail (E x) h : ℝ) / n x) l
      (𝓝 ((exponentTail e h : ℝ) / q)))
    (f : ℕ → ℝ) (B : ℝ) (hf : ∀ i, |f i| ≤ B) :
    Tendsto (fun x => ((E x).map f).sum / n x) l (𝓝 ((e.map f).sum / q)) := by
  have hfe : e.filter (e.sup + 1 ≤ ·) = 0 :=
    Multiset.filter_eq_nil.mpr fun i hi h => by have := Multiset.le_sup hi; omega
  have hN : exponentTail e (e.sup + 1) = 0 := by
    unfold exponentTail
    rw [hfe, Multiset.card_zero]
  have h1 : Tendsto (fun x => ∑ i ∈ Finset.range (e.sup + 1), ((E x).count i : ℝ) / n x * f i) l
      (𝓝 (∑ i ∈ Finset.range (e.sup + 1), (e.count i : ℝ) / q * f i)) :=
    tendsto_finsetSum _ fun i _ => (hc i).mul_const (f i)
  have h2 : Tendsto (fun x => (((E x).filter (e.sup + 1 ≤ ·)).map f).sum / n x) l (𝓝 0) := by
    have hb : Tendsto (fun x => B * ((exponentTail (E x) (e.sup + 1) : ℝ) / n x)) l (𝓝 0) := by
      have := (ht (e.sup + 1)).const_mul B
      rwa [hN, Nat.cast_zero, zero_div, mul_zero] at this
    refine squeeze_zero_norm (fun x => ?_) hb
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hn x), mul_div_assoc']
    exact div_le_div_of_nonneg_right (lem_abs_sum_le f B hf _) (hn x)
  have hsum : (e.map f).sum / q =
      ∑ i ∈ Finset.range (e.sup + 1), (e.count i : ℝ) / q * f i + 0 := by
    rw [lem_sum_split f (e.sup + 1) e, hfe, Multiset.map_zero, Multiset.sum_zero, add_zero,
      add_zero, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (div_mul_eq_mul_div _ _ _).symm
  rw [hsum]
  refine (h1.add h2).congr' (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [lem_sum_split f (e.sup + 1) (E x), add_div, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _

theorem cor_multiplicity_l1 {α : Type*} (l : Filter α) (E : α → Multiset ℕ) (n : α → ℝ)
    (hn : ∀ x, 0 ≤ n x) (e : Multiset ℕ) (q : ℝ)
    (hc : ∀ h, Tendsto (fun x => ((E x).count h : ℝ) / n x) l (𝓝 ((e.count h : ℝ) / q)))
    (ht : ∀ h, Tendsto (fun x => (exponentTail (E x) h : ℝ) / n x) l
      (𝓝 ((exponentTail e h : ℝ) / q))) :
    Tendsto (fun x => ∑ i ∈ (E x + e).toFinset,
      |((E x).count i : ℝ) / n x - (e.count i : ℝ) / q|) l (𝓝 0) := by
  have hfe : e.filter (e.sup + 1 ≤ ·) = 0 :=
    Multiset.filter_eq_nil.mpr fun i hi h => by have := Multiset.le_sup hi; omega
  have hN : exponentTail e (e.sup + 1) = 0 := by
    unfold exponentTail
    rw [hfe, Multiset.card_zero]
  have hb1 : Tendsto (fun x => ∑ i ∈ Finset.range (e.sup + 1),
      |((E x).count i : ℝ) / n x - (e.count i : ℝ) / q|) l (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range (e.sup + 1)) fun i _ =>
      (continuous_abs.tendsto _).comp ((hc i).sub_const ((e.count i : ℝ) / q))
    simpa using this
  have hb2 := ht (e.sup + 1)
  rw [hN, Nat.cast_zero, zero_div] at hb2
  have hb := hb1.add hb2
  rw [add_zero] at hb
  refine squeeze_zero (fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun x => ?_) hb
  rw [← Finset.sum_filter_add_sum_filter_not (E x + e).toFinset (· < e.sup + 1)]
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro _ _ _
      exact abs_nonneg _
  have hterm : ∀ i ∈ (E x + e).toFinset.filter (fun i => ¬ i < e.sup + 1),
      |((E x).count i : ℝ) / n x - (e.count i : ℝ) / q| =
        ((((E x).filter (e.sup + 1 ≤ ·)).count i : ℕ) : ℝ) / n x := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have h0 : e.count i = 0 :=
      Multiset.count_eq_zero.mpr fun hm => by have := Multiset.le_sup hm; omega
    rw [h0, Nat.cast_zero, zero_div, sub_zero,
      Multiset.count_filter_of_pos (p := (e.sup + 1 ≤ ·)) (show e.sup + 1 ≤ i by omega),
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (hn x))]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (hn x)
  have hcard := Multiset.sum_count_eq_card
    (s := (E x + e).toFinset.filter (fun i => ¬ i < e.sup + 1))
    (m := (E x).filter (e.sup + 1 ≤ ·)) (fun i hi => by
      have hm := Multiset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hm.1)),
        by omega⟩)
  unfold exponentTail
  exact_mod_cast hcard.le

section Elementary

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem cor_elementary_weights {q : ℕ} (s : R) (hE : ElementaryLimits G R q s) {a c : ℕ}
    (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ e : Multiset ℕ, QuotientRankLimit (A.map (toLocalization G R)) ((e.card : ℝ) / q) ∧
      ∃ E : OpenNormalSubgroup G → Multiset ℕ,
        (∀ U, let _ := finite_groupQuotient U
              let _ := Fintype.ofFinite (GroupQuotient U)
              HasElementaryExponents s (integralQuotientMatrix A U) (E U)) ∧
        (∀ (f : ℕ → ℝ) (B : ℝ), (∀ i, |f i| ≤ B) →
          Tendsto (fun U => ((E U).map f).sum / U.toSubgroup.index) atBot
            (𝓝 ((e.map f).sum / q))) ∧
        Tendsto (fun U => ∑ i ∈ (E U + e).toFinset,
          |((E U).count i : ℝ) / U.toSubgroup.index - (e.count i : ℝ) / q|) atBot (𝓝 0) := by
  obtain ⟨e, ⟨hl, -, E, hE', -, hc, ht⟩, -⟩ := hE A
  exact ⟨e, hl, E, hE', fun f B hf => cor_weights_limit atBot E (fun U => U.toSubgroup.index)
    (fun _ => Nat.cast_nonneg _) e q hc ht f B hf,
    cor_multiplicity_l1 atBot E (fun U => U.toSubgroup.index) (fun _ => Nat.cast_nonneg _) e q
      hc ht⟩

theorem cor_elementary_cokernels {q : ℕ} (s : R) (hs : Irreducible s)
    (hE : ElementaryLimits G R q s) {a c : ℕ} (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ e : Multiset ℕ, QuotientRankLimit (A.map (toLocalization G R)) ((e.card : ℝ) / q) ∧
      (∀ h, Tendsto (fun U : OpenNormalSubgroup G =>
        let _ := finite_groupQuotient U
        let _ := Fintype.ofFinite (GroupQuotient U)
        ((Module.length R (((Fin a × GroupQuotient U → R) ⧸
          LinearMap.range (s ^ h • (LinearMap.id :
            (Fin a × GroupQuotient U → R) →ₗ[R] (Fin a × GroupQuotient U → R)))) ⧸
          LinearMap.range (reducedMatrixMap s (integralQuotientMatrix A U) h))).toNat : ℝ) /
          U.toSubgroup.index) atBot (𝓝 (a * h - (truncatedLength e h : ℝ) / q))) ∧
      (∀ h, Tendsto (fun U : OpenNormalSubgroup G =>
        let _ := finite_groupQuotient U
        let _ := Fintype.ofFinite (GroupQuotient U)
        (Module.finrank (ResidueField R) (Submodule.span (ResidueField R)
          {z | ∃ x, residue R ∘ x = z ∧ ∃ y, integralQuotientMatrix A U *ᵥ x = s ^ h • y}) : ℝ) /
          U.toSubgroup.index) atBot (𝓝 (c - (exponentCount e h : ℝ) / q))) ∧
      ∀ f : Multiset ℕ, (∀ h, (truncatedLength f h : ℝ) / q = (truncatedLength e h : ℝ) / q) →
        0 < q → f = e := by
  obtain ⟨e, ⟨hl, hh, E, hE', hi, -, -⟩, -⟩ := hE A
  refine ⟨e, hl, fun h => ?_, fun h => cor_solution_dimension_limit s A h _ (hh h),
    fun f hf hq => cor_exponents_of_lengths hq hf⟩
  refine (tendsto_const_nhds.sub (hi h)).congr' (Eventually.of_forall fun U => ?_)
  let _ := finite_groupQuotient U
  let _ := Fintype.ofFinite (GroupQuotient U)
  simp only [quotientImageLength]
  have hx : (U.toSubgroup.index : ℝ) = Fintype.card (GroupQuotient U) := by
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  have hpos : (Fintype.card (GroupQuotient U) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  rw [lem_cokernel_length hs, hx, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_mul, sub_div, mul_right_comm, mul_div_assoc, div_self hpos, mul_one]

end Elementary

end P0065Elementary
