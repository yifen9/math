module

public import P0068.Theorems

@[expose] public section

noncomputable section

namespace P0068

open B0189 B0189.Statements B0189.Incidence Matrix
open scoped ComplexOrder Kronecker

def OrderedHaemersSeparation (p q : ℕ) (Q : Graph → Graph → Prop) : Prop :=
  ∃ G H : Graph, G.n = p ∧ H.n = q ∧ HasFourOutcomeMeasurement G H ∧
    Q G H ∧
    EntanglementAssisted G H ∧ ¬ QuantumCohomomorphism G H ∧
    5 < fittingRate G Set.univ ∧ fittingRate G Set.univ ≤ fractionalHaemersBound ℂ G ∧
    fractionalHaemersBound ℂ H = 5 ∧ haemersBound H = 5 ∧
    independenceNumber ClassicalCohomomorphism H = 5 ∧
    ∀ l j : ℕ, IdempotentCohomomorphism (strongPower G l)
      (strongProduct (strongPower H l) (edgeless j)) →
      (fractionalHaemersBound ℂ G / 5) ^ l ≤ (j : ℝ)

def OrderedIndependenceSeparation (p q : ℕ) : Prop :=
  ∃ L : Graph, L.n = q ∧ HasFourOutcomeMeasurement (edgeless (p + 1)) L ∧
    independenceNumber MaximallyEntangled L = p + 1 ∧
    independenceNumber EntanglementAssisted L = p + 1 ∧
    independenceNumber QuantumCohomomorphism L = p ∧
    independenceNumber CommutingQuantumCohomomorphism L = p ∧
    fractionalHaemersBound ℂ L = ((p + 1 : ℕ) : ℝ) ∧ (p : ℝ) ≤ tracialPackingNumber L ∧
    tracialPackingNumber L < ((p + 1 : ℕ) : ℝ) ∧
    ∃ G H : Graph, G.n = p + 1 ∧ H.n = q ∧ HasFourOutcomeMeasurement G H ∧
      haemersBound H = 5 ∧ 5 < relativeCapacity ClassicalCohomomorphism haemersBound G ∧
      tracialPackingNumber L ≤ (p : ℝ) + 5 / relativeCapacity ClassicalCohomomorphism haemersBound G

theorem haemersSeparationWith_iff (Q : Graph → Graph → Prop) :
    HaemersSeparationWith Q ↔ OrderedHaemersSeparation 9630 27494 Q := Iff.rfl

theorem orderedHaemers_of_degeneration {G H : Graph} {p q : ℕ} (hG : G.n = p) (hH : H.n = q)
    (hGH : HasFourOutcomeMeasurement G H)
    (hh : haemersBound H ≤ 5) (ha : ClassicalCohomomorphism (edgeless 5) H)
    {n m k : ℕ} (hn : 0 < n) (hm : 5 * n < m) (hd : IsFittingPencilDegeneration G n m k) :
    OrderedHaemersSeparation p q
      fun G _ => 5 < relativeCapacity ClassicalCohomomorphism haemersBound G := by
  have hr : 5 < relativeCapacity ClassicalCohomomorphism haemersBound G := by
    refine lt_of_lt_of_le ?_ (auxiliaryGraphs G n m k hn (by omega) hd).1
    rw [lt_div_iff₀ (by positivity : 0 < (n : ℝ))]
    exact_mod_cast hm
  have hb : 5 < fittingRate G Set.univ := by
    have hbd : BddAbove (FittingPencil.ratios G) :=
      ⟨_, FittingPencil.upper_bound (FittingPencil.order_mem G)⟩
    refine lt_of_lt_of_le ?_ (le_csSup hbd
      (Or.inr ⟨n, m, k, hn, by omega, Set.mem_univ _, hd, rfl⟩))
    rw [lt_div_iff₀ (by positivity : 0 < (n : ℝ))]
    exact_mod_cast hm
  have hf := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  have hG' := hr.trans_le (relativeCapacity_le_spectralPoint hf hf
    fractionalHaemersBound_le_haemersBound G)
  have hl := hf.2.2.2 _ _ ha
  rw [fractionalHaemersBound_edgeless, Nat.cast_ofNat] at hl
  have hu := fractionalHaemersBound_le_haemersBound H
  have he := (hu.trans hh).antisymm hl
  have hα : independenceNumber ClassicalCohomomorphism H = 5 := by
    have hle := (independenceNumber_le_spectralPoint hf hf H).trans he.le
    exact Nat.le_antisymm (by exact_mod_cast hle) (classicalCode_le_independenceNumber ha)
  have hm6 : MaximallyEntangledInDimension 6 G H := by
    obtain ⟨P, _, hP, _⟩ := hGH
    exact ⟨by decide, P, hP⟩
  have hs := entanglementAssisted_of_maximallyEntangled ⟨6, hm6⟩
  have hgap := he.le.trans_lt hG'
  refine ⟨G, H, hG, hH, hGH, hr, hs, not_quantum_of_lt hgap, hb,
    fittingRate_le_fractional Set.univ G, he, hh.antisymm (hl.trans hu), hα, fun l j hq => ?_⟩
  simpa only [he] using power_le_of_idempotent (by rw [he]; norm_num) hq

theorem orderedIndependence_of_relativeCapacity {G H : Graph} {p q : ℕ} (hG : G.n = p + 1)
    (hH : H.n = q) {f : Fin H.n → Fin G.n} (h : HasLabelledMeasurement G H f)
    (hh : haemersBound H = 5)
    (hr : haemersBound H < relativeCapacity ClassicalCohomomorphism haemersBound G) :
    OrderedIndependenceSeparation p q := by
  let L := labelGraph G H f
  have he : HasFourOutcomeMeasurement (edgeless G.n) L := (code_on_labelGraph h).2
  have hc : ClassicalCohomomorphism L (edgeless G.n) :=
    ⟨f, fun i j hij h => hij (Or.inl h)⟩
  have ht := tracialPackingNumber_lt_of_relativeCapacity (G := G) (H := H) f hr
  change tracialPackingNumber L < G.n at ht
  rw [hG] at he hc ht
  have hv := independenceNumbers_of_packing he hc ht
  have hf := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  have hle := hf.2.2.2 _ _ hc
  rw [fractionalHaemersBound_edgeless] at hle
  have hlo : ((p + 1 : ℕ) : ℝ) ≤ fractionalHaemersBound ℂ L := by
    obtain ⟨P, x, hP, hx, _⟩ := he
    exact singleMeasurementBound L (p + 1) 6 (by decide) P hP (Or.inr ⟨x, hx⟩)
  have hl := commutingQuantumIndependenceNumber_le_tracialPackingNumber L
  rw [hv.2.2.2] at hl
  have hb := tracialPackingNumber_le_of_relativeCapacity (G := G) (H := H) f
    ((haemersBound_nonneg H).trans_lt hr)
  rw [hG, hh] at hb
  have hp : ((p + 1 : ℕ) : ℝ) - 1 = p := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [hp] at hb
  exact ⟨L, hH, he, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hle.antisymm hlo, hl, ht,
    G, H, hG, hH, (code_on_labelGraph h).1, hh, hh.ge.trans_lt hr, hb⟩

theorem ordered_of_labelledMeasurement {G H : Graph} {p q : ℕ} (hG : G.n = p + 1)
    (hH : H.n = q) {f : Fin H.n → Fin G.n} (h : HasLabelledMeasurement G H f)
    (hh : haemersBound H ≤ 5) (ha : ClassicalCohomomorphism (edgeless 5) H)
    {n m k : ℕ} (hn : 0 < n) (hm : 5 * n < m) (hd : IsFittingPencilDegeneration G n m k) :
    OrderedHaemersSeparation (p + 1) q
        (fun G _ => 5 < relativeCapacity ClassicalCohomomorphism haemersBound G) ∧
      OrderedIndependenceSeparation p q := by
  have hf := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  have hl := hf.2.2.2 _ _ ha
  rw [fractionalHaemersBound_edgeless, Nat.cast_ofNat] at hl
  have heq := hh.antisymm (hl.trans (fractionalHaemersBound_le_haemersBound H))
  refine ⟨orderedHaemers_of_degeneration hG hH (code_on_labelGraph h).1 hh ha hn hm hd,
    orderedIndependence_of_relativeCapacity hG hH h heq ?_⟩
  refine lt_of_le_of_lt hh (lt_of_lt_of_le ?_ (auxiliaryGraphs G n m k hn (by omega) hd).1)
  rw [lt_div_iff₀ (by positivity : 0 < (n : ℝ))]
  exact_mod_cast hm

theorem ordered_of_pairings {G : Graph} {N p q : ℕ} (hG : G.n = p + 1) (hN : N = q)
    (X Y : Fin N → Fin 5 → ℂ) (hxy : ∀ i, X i ⬝ᵥ Y i ≠ 0)
    (a : Fin 5 → Fin N) (ha : ∀ i j, i ≠ j → X (a i) ⬝ᵥ Y (a j) = 0)
    (f : Fin N → Fin G.n) (E : Fin N → Matrix (Fin 6) (Fin 6) ℂ)
    (hp : ∀ i, (E i).PosSemidef)
    (hs : ∀ v, ∑ i, (if f i = v then E i else 0) = 1)
    (ho : ∀ i j, ¬ G.rel (f i) (f j) → E i * E j ≠ 0 →
      X i ⬝ᵥ Y j = 0 ∧ X j ⬝ᵥ Y i = 0)
    (x : Fin G.n) (hx : ∀ i, f i ≠ x → IsIdempotentElem (E i))
    (e : Fin 4 ↪ Fin N) (he : ∀ i, (f i = x ∧ E i ≠ 0) ↔ i ∈ Set.range e)
    (hq : ∀ i, E (e i) * E (e i) = (3 / 4 : ℂ) • E (e i))
    {n m k : ℕ} (hn : 0 < n) (hm : 5 * n < m) (hd : IsFittingPencilDegeneration G n m k) :
    OrderedHaemersSeparation (p + 1) q
        (fun G _ => 5 < relativeCapacity ClassicalCohomomorphism haemersBound G) ∧
      OrderedIndependenceSeparation p q := by
  have ht := labelledMeasurement_pairingGraph (G := G) (X := X) (Y := Y) f E hp hs ho x hx e he hq
  have hh : haemersBound (pairingGraph X Y) ≤ 5 := by
    simpa using haemersBound_pairingGraph X Y hxy
  exact ordered_of_labelledMeasurement hG hN ht hh (classical_pairingGraph hxy a ha) hn hm hd

theorem ordered_of_configuration {ι J : Type} {D : ι → ι → Prop} {c : PlaneConfiguration D}
    {G : Graph} (a : PlaneConfiguration.Configuration c J)
    (u : ι → Fin G.n) (hu : ∀ i j, D i j → ¬ G.rel (u i) (u j))
    {N p q : ℕ} (hG : G.n = p + 1) (hN : N = q)
    (X Y : Fin N → Fin 5 → ℂ) (hxy : ∀ i, X i ⬝ᵥ Y i ≠ 0)
    (b : Fin 5 → Fin N) (hb : ∀ i j, i ≠ j → X (b i) ⬝ᵥ Y (b j) = 0)
    (f : Fin N → Fin G.n) (E : Fin N → Matrix (Fin 6) (Fin 6) ℂ)
    (hp : ∀ i, (E i).PosSemidef)
    (hs : ∀ v, ∑ i, (if f i = v then E i else 0) = 1)
    (ho : ∀ i j, ¬ G.rel (f i) (f j) → E i * E j ≠ 0 →
      X i ⬝ᵥ Y j = 0 ∧ X j ⬝ᵥ Y i = 0)
    (x : Fin G.n) (hx : ∀ i, f i ≠ x → IsIdempotentElem (E i))
    (e : Fin 4 ↪ Fin N) (he : ∀ i, (f i = x ∧ E i ≠ 0) ↔ i ∈ Set.range e)
    (hq : ∀ i, E (e i) * E (e i) = (3 / 4 : ℂ) • E (e i)) :
    OrderedHaemersSeparation (p + 1) q
        (fun G _ => 5 < relativeCapacity ClassicalCohomomorphism haemersBound G) ∧
      OrderedIndependenceSeparation p q := by
  obtain ⟨_, _, _, hn, hm, hd⟩ := a.degeneration u hu
  exact ordered_of_pairings hG hN X Y hxy b hb f E hp hs ho x hx e he hq hn hm hd

section Table

open scoped Classical

theorem ordered_of_table {I L : Type} [Fintype I] [Fintype L] (t : MeasurementTable I L)
    {ι J : Type} {D : ι → ι → Prop} {c : PlaneConfiguration D}
    (a : PlaneConfiguration.Configuration c J) (u : ι → I)
    (hu : ∀ i j, D i j → t.Disjoint (u i) (u j))
    {p q : ℕ} (hi : Fintype.card I = p + 1) (hl : Fintype.card L = q) :
    OrderedHaemersSeparation (p + 1) q
        (fun G _ => 5 < relativeCapacity ClassicalCohomomorphism haemersBound G) ∧
      OrderedIndependenceSeparation p q := by
  let f := Fintype.equivFin I
  let g := Fintype.equivFin L
  have hrel (i j : I) : t.graph.rel (f i) (f j) ↔ t.Confusable i j := by
    change t.Confusable (f.symm (f i)) (f.symm (f j)) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hv (i j) (h : D i j) : ¬ t.graph.rel (f (u i)) (f (u j)) :=
    fun e => (hrel _ _).mp e (Or.inl (hu _ _ h))
  refine ordered_of_configuration a (G := t.graph) (f ∘ u) hv hi hl (t.X ∘ g.symm)
    (t.Y ∘ g.symm) (fun i => t.diagonal _) (g ∘ t.axis) ?_ (fun i => f (t.row (g.symm i)))
    (t.effect ∘ g.symm) (fun _ => t.positive _) ?_ ?_ (f t.exceptional) ?_
    (t.outcome.trans g.toEmbedding) ?_ ?_
  · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using t.off
  · intro v
    obtain ⟨w, rfl⟩ := f.surjective v
    change (∑ i, if f (t.row (g.symm i)) = f w then (t.effect ∘ g.symm) i else 0) = 1
    rw [← g.sum_comp]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, f.injective.eq_iff] using t.total w
  · intro i j h
    exact t.compatible _ _ (fun e => h ((hrel _ _).mpr e))
  · intro i h
    exact t.projective _ (fun e => h (congrArg f e))
  · intro i
    obtain ⟨j, rfl⟩ := g.surjective i
    change (f (t.row (g.symm (g j))) = f t.exceptional ∧ (t.effect ∘ g.symm) (g j) ≠ 0) ↔ _
    simp only [Function.comp_apply, Equiv.symm_apply_apply, f.injective.eq_iff, t.support,
      Set.mem_range, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, g.injective.eq_iff]
  · intro i
    simpa only [Function.comp_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply] using t.square i

theorem ordered_of_le {I L : Type} [Fintype I] [Fintype L] (t : MeasurementTable I L)
    {ι J : Type} {D : ι → ι → Prop} {c : PlaneConfiguration D}
    (a : PlaneConfiguration.Configuration c J) (u : ι → I)
    (hu : ∀ i j, D i j → t.Disjoint (u i) (u j)) {p q : ℕ} (hi : Fintype.card I ≤ p + 1)
    (hl : Fintype.card L + (p + 1) ≤ Fintype.card I + q) :
    OrderedHaemersSeparation (p + 1) q
        (fun G _ => 5 < relativeCapacity ClassicalCohomomorphism haemersBound G) ∧
      OrderedIndependenceSeparation p q := by
  let r := p + 1 - Fintype.card I
  let s := q - (Fintype.card L + r)
  apply ordered_of_table (t.pad r s) a (Sum.inl ∘ u) (fun i j h => t.pad_disjoint r s (hu i j h))
  · simp only [Fintype.card_sum, Fintype.card_fin, r]
    omega
  · simp only [Fintype.card_sum, Fintype.card_fin, s, r]
    omega

theorem ordered_of_family {I : Type} [Fintype I] {t : I → MeasurementRow}
    (a : MeasurementRow.Family t) {ι J : Type} {D : ι → ι → Prop} {c : PlaneConfiguration D}
    (b : PlaneConfiguration.Configuration c J) (u : ι → I)
    (hu : ∀ i j, D i j → (t (u i)).Disjoint (t (u j))) {p q : ℕ}
    (hi : Fintype.card I ≤ p + 1) (hl : (∑ v, ((t v).n - 1)) + (p + 1) ≤ q) :
    OrderedHaemersSeparation (p + 1) q
        (fun G _ => 5 < relativeCapacity ClassicalCohomomorphism haemersBound G) ∧
      OrderedIndependenceSeparation p q := by
  apply ordered_of_le a.table b u (fun i j h => a.disjoint (hu i j h)) hi
  have h : Fintype.card (MeasurementRow.Label t) = (∑ v, ((t v).n - 1)) + Fintype.card I := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ = ∑ v, ((t v).n - 1 + 1) :=
        Finset.sum_congr rfl fun v _ => (Nat.sub_add_cancel (t v).pos).symm
      _ = _ := by simp [Finset.sum_add_distrib]
  omega

theorem ordered_of_finite_rows (s : Finset MeasurementRow)
    (x : MeasurementRow) (hx : x ∈ s) (h4 : x.FourOutcomes)
    (hp : ∀ v ∈ s, v ≠ x → v.Projective)
    (axis : Fin 5 → MeasurementRow) (ha : ∀ i, axis i ∈ s) (idx : ∀ i, Fin (axis i).n)
    (ho : ∀ i j, i ≠ j → (axis i).X (idx i) ⬝ᵥ (axis j).Y (idx j) = 0)
    {ι J : Type} {D : ι → ι → Prop} {c : PlaneConfiguration D}
    (b : PlaneConfiguration.Configuration c J) (u : ι → MeasurementRow) (hu : ∀ i, u i ∈ s)
    (hd : ∀ i j, D i j → (u i).Disjoint (u j)) {p q : ℕ} (hi : s.card ≤ p + 1)
    (hl : MeasurementRow.excess s + (p + 1) ≤ q) :
    OrderedHaemersSeparation (p + 1) q
        (fun G _ => 5 < relativeCapacity ClassicalCohomomorphism haemersBound G) ∧
      OrderedIndependenceSeparation p q := by
  let t : s → MeasurementRow := Subtype.val
  let a : MeasurementRow.Family t := {
    axis := fun i => ⟨⟨axis i, ha i⟩, idx i⟩
    off := ho
    exceptional := ⟨x, hx⟩
    projective := fun v h => hp _ v.property (fun e => h (Subtype.ext e))
    four := h4 }
  refine ordered_of_family a b (fun i => ⟨u i, hu i⟩) hd (by simpa using hi) ?_
  change (∑ v ∈ s.attach, (v.val.n - 1)) + (p + 1) ≤ q
  rw [Finset.sum_attach s (fun v => v.n - 1)]
  exact hl

theorem ordered_of_rows (s : Finset MeasurementRow) {p q : ℕ} (hr : s.card ≤ p + 1)
    (he : MeasurementRow.excess s + (p + 1) ≤ q)
    (x : MeasurementRow) (hx : x ∈ s) (h4 : x.FourOutcomes)
    (hp : ∀ v ∈ s, v ≠ x → v.Projective) (ha : ∀ i, MeasurementRow.axis i ∈ s)
    {c : PlaneConfiguration (fun a b : s => MeasurementRow.Disjoint a.val b.val)}
    {J : Type} (b : PlaneConfiguration.Configuration c J) :
    OrderedHaemersSeparation (p + 1) q
        (fun G _ => 5 < relativeCapacity ClassicalCohomomorphism haemersBound G) ∧
      OrderedIndependenceSeparation p q :=
  ordered_of_finite_rows s x hx h4 hp MeasurementRow.axis ha (fun _ => ⟨0, Nat.zero_lt_one⟩)
    MeasurementRow.axis_off b Subtype.val (fun v => v.property) (fun _ _ h => h) hr he

theorem ordered_separation :
    OrderedHaemersSeparation 7487 23028
        (fun G _ => 5 < relativeCapacity ClassicalCohomomorphism haemersBound G) ∧
      OrderedIndependenceSeparation 7486 23028 := by
  obtain ⟨s, h, hb, he, hp, ⟨c⟩⟩ := MeasurementRow.ProjectionFamily.configuration
  have hr : s.card ≤ 7486 + 1 := hb.rows
  have hx : MeasurementRow.excess s + (7486 + 1) ≤ 23028 := by
    have := hb.extra
    omega
  exact ordered_of_rows s hr hx MeasurementRow.exceptional he MeasurementRow.exceptional_four hp
    (fun i => h (MeasurementRow.axes_subset (MeasurementRow.mem_axes i))) c

end Table

theorem cor_smallerOrders_strictInclusion :
    OrderedHaemersSeparation 7487 23028 fun G H => ¬ CommutingQuantumCohomomorphism G H ∧
      independenceNumber IdempotentCohomomorphism H = 5 ∧ fittingRate H Set.univ = 5 := by
  obtain ⟨G, H, hg, hh, hp, hr, he, hq, hb, hu, hf, ht, ha, hc⟩ := ordered_separation.1
  refine ⟨G, H, hg, hh, hp, ⟨?_, ?_⟩, he, hq, hb, hu, hf, ht, ha, hc⟩
  · rintro ⟨A, _, τ, P, ⟨hs, hi, ho⟩, hsa⟩
    have h : HasPartialResolution G H 1 := by
      refine ⟨A, inferInstance, τ, P, ⟨fun i y => ⟨?_, hsa i y⟩, ?_, ho⟩, fun i => ?_⟩
      · change P i y * P i y = P i y
        simpa using hi i y y
      · intro i y z hyz
        simpa [hyz] using hi i y z
      · rw [← Complex.re_sum, ← map_sum, hs, τ.map_one, Complex.one_re]
    have hle := h.bound one_pos
    rw [one_mul, ht] at hle
    exact hr.not_ge hle
  · have hl := independenceNumber_le_of_bounds
      (classical_le_quantum.trans quantum_le_idempotent) le_rfl H
    rw [ha] at hl
    have hle := idempotent_le_fittingRate Set.univ_nonempty H
    have htop := (fittingRate_le_fractional Set.univ H).trans hf.le
    have heq : independenceNumber IdempotentCohomomorphism H = 5 :=
      Nat.le_antisymm (by exact_mod_cast hle.trans htop) hl
    rw [heq, Nat.cast_ofNat] at hle
    exact ⟨heq, htop.antisymm hle⟩

theorem cor_smallerOrders_oneShot : OrderedIndependenceSeparation 7486 23028 :=
  ordered_separation.2

end P0068

end
