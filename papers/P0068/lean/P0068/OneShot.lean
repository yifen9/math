module

public import P0068.Capacity
public import P0068.Relative
public import P0068.SmallerOrders

@[expose] public section

noncomputable section

namespace P0068

open B0189 B0189.Statements B0189.Incidence Matrix
open scoped ComplexOrder Kronecker

attribute [local instance] matrixAlgebra

def LabelledData (p q : ℕ) : Prop :=
  ∃ (G H : Graph) (f : Fin H.n → Fin G.n), G.n = p + 1 ∧ H.n = q ∧
    HasLabelledMeasurement G H f ∧ haemersBound H ≤ 5 ∧ ClassicalCohomomorphism (edgeless 5) H ∧
    (∃ U V : Fin H.n → Fin 5 → ℂ, (∀ y, U y ⬝ᵥ V y = 1) ∧
      ∀ y z, ¬ H.rel y z → U y ⬝ᵥ V z = 0) ∧
    ∃ n m k : ℕ, 0 < n ∧ 5 * n < m ∧ IsFittingPencilDegeneration G n m k

theorem labelled_of_pairings {G : Graph} {N p q : ℕ} (hG : G.n = p + 1) (hN : N = q)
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
    LabelledData p q := by
  have ht := labelledMeasurement_pairingGraph (G := G) (X := X) (Y := Y) f E hp hs ho x hx e he hq
  have hh : haemersBound (pairingGraph X Y) ≤ 5 := by
    simpa using haemersBound_pairingGraph X Y hxy
  refine ⟨G, pairingGraph X Y, f, hG, hN, ht, hh, classical_pairingGraph hxy a ha,
    ⟨fun i => (X i ⬝ᵥ Y i)⁻¹ • X i, Y, fun i => ?_, fun i j h => ?_⟩, n, m, k, hn, hm, hd⟩
  · rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ (hxy i)]
  · have hz : X i ⬝ᵥ Y j = 0 := Classical.byContradiction fun hn => h (Or.inr (Or.inl hn))
    rw [smul_dotProduct, smul_eq_mul, hz, mul_zero]

theorem labelled_of_configuration {ι J : Type} {D : ι → ι → Prop} {c : PlaneConfiguration D}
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
    LabelledData p q := by
  obtain ⟨_, _, _, hn, hm, hd⟩ := a.degeneration u hu
  exact labelled_of_pairings hG hN X Y hxy b hb f E hp hs ho x hx e he hq hn hm hd

section Table

open scoped Classical

theorem labelled_of_table {I L : Type} [Fintype I] [Fintype L] (t : MeasurementTable I L)
    {ι J : Type} {D : ι → ι → Prop} {c : PlaneConfiguration D}
    (a : PlaneConfiguration.Configuration c J) (u : ι → I)
    (hu : ∀ i j, D i j → t.Disjoint (u i) (u j))
    {p q : ℕ} (hi : Fintype.card I = p + 1) (hl : Fintype.card L = q) :
    LabelledData p q := by
  let f := Fintype.equivFin I
  let g := Fintype.equivFin L
  have hrel (i j : I) : t.graph.rel (f i) (f j) ↔ t.Confusable i j := by
    change t.Confusable (f.symm (f i)) (f.symm (f j)) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hv (i j) (h : D i j) : ¬ t.graph.rel (f (u i)) (f (u j)) :=
    fun e => (hrel _ _).mp e (Or.inl (hu _ _ h))
  refine labelled_of_configuration a (G := t.graph) (f ∘ u) hv hi hl (t.X ∘ g.symm)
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

theorem labelled_of_le {I L : Type} [Fintype I] [Fintype L] (t : MeasurementTable I L)
    {ι J : Type} {D : ι → ι → Prop} {c : PlaneConfiguration D}
    (a : PlaneConfiguration.Configuration c J) (u : ι → I)
    (hu : ∀ i j, D i j → t.Disjoint (u i) (u j)) {p q : ℕ} (hi : Fintype.card I ≤ p + 1)
    (hl : Fintype.card L + (p + 1) ≤ Fintype.card I + q) :
    LabelledData p q := by
  let r := p + 1 - Fintype.card I
  let s := q - (Fintype.card L + r)
  apply labelled_of_table (t.pad r s) a (Sum.inl ∘ u) (fun i j h => t.pad_disjoint r s (hu i j h))
  · simp only [Fintype.card_sum, Fintype.card_fin, r]
    omega
  · simp only [Fintype.card_sum, Fintype.card_fin, s, r]
    omega

theorem labelled_of_family {I : Type} [Fintype I] {t : I → MeasurementRow}
    (a : MeasurementRow.Family t) {ι J : Type} {D : ι → ι → Prop} {c : PlaneConfiguration D}
    (b : PlaneConfiguration.Configuration c J) (u : ι → I)
    (hu : ∀ i j, D i j → (t (u i)).Disjoint (t (u j))) {p q : ℕ}
    (hi : Fintype.card I ≤ p + 1) (hl : (∑ v, ((t v).n - 1)) + (p + 1) ≤ q) :
    LabelledData p q := by
  apply labelled_of_le a.table b u (fun i j h => a.disjoint (hu i j h)) hi
  have h : Fintype.card (MeasurementRow.Label t) = (∑ v, ((t v).n - 1)) + Fintype.card I := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ = ∑ v, ((t v).n - 1 + 1) :=
        Finset.sum_congr rfl fun v _ => (Nat.sub_add_cancel (t v).pos).symm
      _ = _ := by simp [Finset.sum_add_distrib]
  omega

theorem labelled_of_finite_rows (s : Finset MeasurementRow)
    (x : MeasurementRow) (hx : x ∈ s) (h4 : x.FourOutcomes)
    (hp : ∀ v ∈ s, v ≠ x → v.Projective)
    (axis : Fin 5 → MeasurementRow) (ha : ∀ i, axis i ∈ s) (idx : ∀ i, Fin (axis i).n)
    (ho : ∀ i j, i ≠ j → (axis i).X (idx i) ⬝ᵥ (axis j).Y (idx j) = 0)
    {ι J : Type} {D : ι → ι → Prop} {c : PlaneConfiguration D}
    (b : PlaneConfiguration.Configuration c J) (u : ι → MeasurementRow) (hu : ∀ i, u i ∈ s)
    (hd : ∀ i j, D i j → (u i).Disjoint (u j)) {p q : ℕ} (hi : s.card ≤ p + 1)
    (hl : MeasurementRow.excess s + (p + 1) ≤ q) :
    LabelledData p q := by
  let t : s → MeasurementRow := Subtype.val
  let a : MeasurementRow.Family t := {
    axis := fun i => ⟨⟨axis i, ha i⟩, idx i⟩
    off := ho
    exceptional := ⟨x, hx⟩
    projective := fun v h => hp _ v.property (fun e => h (Subtype.ext e))
    four := h4 }
  refine labelled_of_family a b (fun i => ⟨u i, hu i⟩) hd (by simpa using hi) ?_
  change (∑ v ∈ s.attach, (v.val.n - 1)) + (p + 1) ≤ q
  rw [Finset.sum_attach s (fun v => v.n - 1)]
  exact hl

theorem labelled_of_rows (s : Finset MeasurementRow) {p q : ℕ} (hr : s.card ≤ p + 1)
    (he : MeasurementRow.excess s + (p + 1) ≤ q)
    (x : MeasurementRow) (hx : x ∈ s) (h4 : x.FourOutcomes)
    (hp : ∀ v ∈ s, v ≠ x → v.Projective) (ha : ∀ i, MeasurementRow.axis i ∈ s)
    {c : PlaneConfiguration (fun a b : s => MeasurementRow.Disjoint a.val b.val)}
    {J : Type} (b : PlaneConfiguration.Configuration c J) :
    LabelledData p q :=
  labelled_of_finite_rows s x hx h4 hp MeasurementRow.axis ha (fun _ => ⟨0, Nat.zero_lt_one⟩)
    MeasurementRow.axis_off b Subtype.val (fun v => v.property) (fun _ _ h => h) hr he

theorem labelled_separation : LabelledData 7486 23028 ∧ LabelledData 9629 27494 := by
  obtain ⟨s, h, hb, he, hp, ⟨c⟩⟩ := MeasurementRow.ProjectionFamily.configuration
  have hr := hb.rows
  have hx := hb.extra
  exact ⟨labelled_of_rows s (by omega) (by omega) MeasurementRow.exceptional he
      MeasurementRow.exceptional_four hp
      (fun i => h (MeasurementRow.axes_subset (MeasurementRow.mem_axes i))) c,
    labelled_of_rows s (by omega) (by omega) MeasurementRow.exceptional he
      MeasurementRow.exceptional_four hp
      (fun i => h (MeasurementRow.axes_subset (MeasurementRow.mem_axes i))) c⟩

end Table

def OneShotWitness (p q : ℕ) (L : Graph) : Prop :=
  L.n = q ∧ HasFourOutcomeMeasurement (edgeless (p + 1)) L ∧
    independenceNumber MaximallyEntangled L = p + 1 ∧
    independenceNumber EntanglementAssisted L = p + 1 ∧
    independenceNumber QuantumCohomomorphism L = p ∧
    independenceNumber CommutingQuantumCohomomorphism L = p ∧
    fractionalHaemersBound ℂ L = ((p + 1 : ℕ) : ℝ) ∧ (p : ℝ) ≤ tracialPackingNumber L ∧
    tracialPackingNumber L < ((p + 1 : ℕ) : ℝ) ∧
    ∃ G H : Graph, G.n = p + 1 ∧ H.n = q ∧ HasFourOutcomeMeasurement G H ∧
      haemersBound H = 5 ∧ 5 < relativeCapacity ClassicalCohomomorphism haemersBound G ∧
      tracialPackingNumber L ≤ (p : ℝ) + 5 / relativeCapacity ClassicalCohomomorphism haemersBound G

theorem orderedIndependence_iff (p q : ℕ) :
    OrderedIndependenceSeparation p q ↔ ∃ L, OneShotWitness p q L := Iff.rfl

theorem labelGraph_classical (G H : Graph) (f : Fin H.n → Fin G.n) :
    ClassicalCohomomorphism (labelGraph G H f) (edgeless G.n) :=
  ⟨f, fun _ _ hij h => hij (Or.inl h)⟩

theorem labelGraph_haemersBound_le (G H : Graph) (f : Fin H.n → Fin G.n) :
    haemersBound (labelGraph G H f) ≤ G.n := by
  have h1 : ∀ y : Fin H.n,
      ∑ i, (if f y = i then (1 : ℂ) else 0) * (if f y = i then 1 else 0) = 1 := by
    intro y
    rw [Finset.sum_eq_single (f y)]
    · simp
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have ho : ∀ y z : Fin H.n, ¬ (labelGraph G H f).rel y z →
      ∑ i, (if f y = i then (1 : ℂ) else 0) * (if f z = i then 1 else 0) = 0 := by
    intro y z hyz
    have hne : f y ≠ f z := fun h => hyz (Or.inl h)
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hy : f y = i
    · rw [ite_eq_right (show ¬ f z = i from fun hz => hne (hy.trans hz.symm)), mul_zero]
    · rw [ite_eq_right hy, zero_mul]
  have h := haemersBound_le_of_matrices (G := labelGraph G H f)
    (fun y i => if f y = i then (1 : ℂ) else 0) (fun y i => if f y = i then (1 : ℂ) else 0) h1 ho
  simpa using h

theorem labelGraph_values {G H : Graph} {f : Fin H.n → Fin G.n} {p : ℕ} (hG : G.n = p + 1)
    (h : HasLabelledMeasurement G H f) :
    shannonCapacity MaximallyEntangled (labelGraph G H f) = ((p + 1 : ℕ) : ℝ) ∧
      shannonCapacity EntanglementAssisted (labelGraph G H f) = ((p + 1 : ℕ) : ℝ) ∧
      complementProjectiveRank (labelGraph G H f) = ((p + 1 : ℕ) : ℝ) ∧
      haemersBound (labelGraph G H f) = ((p + 1 : ℕ) : ℝ) ∧
      fractionalHaemersBound ℂ (labelGraph G H f) = ((p + 1 : ℕ) : ℝ) := by
  let L := labelGraph G H f
  have he : HasFourOutcomeMeasurement (edgeless G.n) L := (code_on_labelGraph h).2
  have hc : ClassicalCohomomorphism L (edgeless G.n) := labelGraph_classical G H f
  have hhu : haemersBound L ≤ ((p + 1 : ℕ) : ℝ) :=
    (labelGraph_haemersBound_le G H f).trans_eq (by rw [hG])
  rw [hG] at he hc
  have hm6 : MaximallyEntangledInDimension 6 (edgeless (p + 1)) L := by
    obtain ⟨P, _, hP, _⟩ := he
    exact ⟨by decide, P, hP⟩
  have hME := le_maximallyEntangledCapacity hm6
  have hMS := maximallyEntangledCapacity_le L
  have hs := complementProjectiveRankSpectrum.1
  have hcs := entanglementAssisted_classical_spectrum
  have hSX := shannonCapacity_le_spectralPoint hs hcs L
  have hXN : complementProjectiveRank L ≤ ((p + 1 : ℕ) : ℝ) := by
    have hx := hs.2.2.2 _ _
      (entanglementAssisted_of_quantum (quantumCohomomorphism_of_classical hc))
    rwa [spectralPoint_edgeless hcs] at hx
  have hf := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  have hfu := hf.2.2.2 _ _ hc
  rw [fractionalHaemersBound_edgeless] at hfu
  have hfl : ((p + 1 : ℕ) : ℝ) ≤ fractionalHaemersBound ℂ L := by
    obtain ⟨P, x, hP, hx, _⟩ := he
    exact singleMeasurementBound L (p + 1) 6 (by decide) P hP (Or.inr ⟨x, hx⟩)
  have hhl := fractionalHaemersBound_le_haemersBound L
  exact ⟨le_antisymm (hMS.trans (hSX.trans hXN)) hME, le_antisymm (hSX.trans hXN) (hME.trans hMS),
    le_antisymm hXN (hME.trans (hMS.trans hSX)), le_antisymm hhu (hfl.trans hhl),
    le_antisymm hfu hfl⟩

theorem witness_of_labelled {G H : Graph} {p q : ℕ} (hG : G.n = p + 1)
    (hH : H.n = q) {f : Fin H.n → Fin G.n} (h : HasLabelledMeasurement G H f)
    (hh : haemersBound H = 5)
    (hr : haemersBound H < relativeCapacity ClassicalCohomomorphism haemersBound G) :
    OneShotWitness p q (labelGraph G H f) := by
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
  exact ⟨hH, he, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hle.antisymm hlo, hl, ht,
    G, H, hG, hH, (code_on_labelGraph h).1, hh, hh.ge.trans_lt hr, hb⟩

theorem exists_heavy_outcome {n : ℕ} {A : Type} [CStarAlgebra A] (τ : TracialState A)
    (Q : Fin n → A) (e : Fin 4 ↪ Fin n) (hz : ∀ y, y ∉ Set.range e → Q y = 0)
    (hs : ∑ y, Q y = 1) : ∃ k, 1 / 4 ≤ (τ.toLinearMap (Q (e k))).re := by
  have hr : ∑ y, (τ.toLinearMap (Q y)).re = 1 := by
    rw [← Complex.re_sum, ← map_sum, hs, τ.map_one, Complex.one_re]
  have hre : ∑ k, (τ.toLinearMap (Q (e k))).re = 1 := by
    calc ∑ k, (τ.toLinearMap (Q (e k))).re
        = ∑ y ∈ Finset.univ.map e, (τ.toLinearMap (Q y)).re :=
          (Finset.sum_map Finset.univ e (fun y => (τ.toLinearMap (Q y)).re)).symm
      _ = ∑ y, (τ.toLinearMap (Q y)).re := by
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
          have hy' : y ∉ Set.range e := fun ⟨k, hk⟩ =>
            hy (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, hk⟩)
          rw [hz y hy', map_zero, Complex.zero_re]
      _ = 1 := hr
  by_contra hn
  push Not at hn
  have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hn k
  rw [hre] at hlt
  norm_num at hlt

theorem labelGraph_packing {G H : Graph} {f : Fin H.n → Fin G.n} {p : ℕ} (hG : G.n = p + 1)
    (h : HasLabelledMeasurement G H f) :
    (p : ℝ) + 1 / 3 ≤ tracialPackingNumber (labelGraph G H f) := by
  obtain ⟨P, x, ⟨hp, hs, ho⟩, hf, hproj, e, he, hq⟩ := h
  let φ := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin 6) (A := ℂ)
  let τ := matrixTracialState scalarState 6 (by decide)
  obtain ⟨k, hk⟩ := exists_heavy_outcome τ (fun y => φ (P x y)) e
    (fun y hy => by
      by_cases hn : P x y = 0
      · rw [hn, map_zero]
      · exact absurd ((he y).mp hn) hy)
    (by rw [← map_sum, hs x, map_one])
  let a : Fin G.n → Fin H.n → ℂ := fun i y =>
    if i = x then (if y = e k then ((4 / 3 : ℝ) : ℂ) else 0) else 1
  have hidem : ∀ i y, IsIdempotentElem (a i y • P i y) := by
    intro i y
    by_cases hi : i = x
    · by_cases hy : y = e k
      · rw [show a i y = ((4 / 3 : ℝ) : ℂ) from by simp [a, hi, hy]]
        show (((4 / 3 : ℝ) : ℂ) • P i y) * (((4 / 3 : ℝ) : ℂ) • P i y) =
          ((4 / 3 : ℝ) : ℂ) • P i y
        rw [hi, hy, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hq k, smul_smul]
        congr 1
        push_cast
        norm_num
      · rw [show a i y = 0 from by simp [a, hi, hy], zero_smul]
        exact IsIdempotentElem.zero
    · rw [show a i y = 1 from by simp [a, hi], one_smul]
      exact hproj i hi y
  have hsa : ∀ i y, IsSelfAdjoint (a i y • P i y) := by
    intro i y
    have ha : IsSelfAdjoint (a i y) := by
      show star (a i y) = a i y
      simp only [a]
      split_ifs
      · exact Complex.conj_ofReal _
      · exact star_zero _
      · exact star_one _
    exact ha.smul (show IsSelfAdjoint (P i y) from (hp i y).1)
  let Q : Fin H.n → CStarMatrix (Fin 6) (Fin 6) ℂ := fun y => φ (a (f y) y • P (f y) y)
  have hprod : ∀ y z : Fin H.n, y ≠ z → (labelGraph G H f).rel y z →
      (a (f y) y • P (f y) y) * (a (f z) z • P (f z) z) = 0 := by
    intro y z hyz hl
    rcases hl with heq | ⟨hg, hh⟩
    · rw [← heq, Matrix.smul_mul, Matrix.mul_smul]
      by_cases hfx : f y = x
      · by_cases hy : y = e k
        · have h0 : a (f y) z = 0 := by
            simp [a, hfx, show z ≠ e k from fun h => hyz (hy.trans h.symm)]
          rw [h0, zero_smul, smul_zero]
        · have h0 : a (f y) y = 0 := by simp [a, hfx, hy]
          rw [h0, zero_smul]
      · rw [projection_measurement_mul (P (f y)) (hs _) (hp _) (hproj _ hfx) y z, ite_eq_right hyz,
          smul_zero, smul_zero]
    · rw [Matrix.smul_mul, Matrix.mul_smul, ho _ _ _ _ hg hh, smul_zero, smul_zero]
  have hmem : ∑ y, (τ.toLinearMap (Q y)).re ∈ tracialPackingValues (labelGraph G H f) := by
    refine ⟨CStarMatrix (Fin 6) (Fin 6) ℂ, inferInstance, τ, Q, fun y => ⟨?_, ?_⟩,
      fun y z hyz hl => ?_, rfl⟩
    · show φ _ * φ _ = φ _
      rw [← map_mul, (hidem (f y) y).eq]
    · exact (hsa (f y) y).map φ
    · show φ _ * φ _ = 0
      rw [← map_mul, hprod y z hyz hl, map_zero]
  have hsum : ∑ y, a (f y) y • P (f y) y = ∑ i, ∑ y, a i y • P i y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (f y)]
    · intro i _ hi
      by_cases hP : P i y = 0
      · rw [hP, smul_zero]
      · exact absurd (hf i y hP).symm hi
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  have hrow : ∀ i, ∑ y, a i y • P i y =
      if i = x then ((4 / 3 : ℝ) : ℂ) • P x (e k) else 1 := by
    intro i
    by_cases hi : i = x
    · rw [ite_eq_left hi, hi, Finset.sum_eq_single (e k)]
      · simp [a]
      · intro y _ hy
        simp [a, hy]
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    · rw [ite_eq_right hi]
      simp only [a, ite_eq_right hi, one_smul]
      exact hs i
  have hterm : ∀ i,
      (τ.toLinearMap (φ (if i = x then ((4 / 3 : ℝ) : ℂ) • P x (e k) else 1))).re =
      1 + (if i = x then 4 / 3 * (τ.toLinearMap (φ (P x (e k)))).re - 1 else 0) := by
    intro i
    by_cases hi : i = x
    · rw [ite_eq_left hi, ite_eq_left hi, map_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
      ring
    · rw [ite_eq_right hi, ite_eq_right hi, map_one, τ.map_one, Complex.one_re, add_zero]
  have hval : ∑ y, (τ.toLinearMap (Q y)).re =
      p + 4 / 3 * (τ.toLinearMap (φ (P x (e k)))).re := by
    rw [← Complex.re_sum, ← map_sum]
    change (τ.toLinearMap (∑ y, φ (a (f y) y • P (f y) y))).re = _
    rw [← map_sum, hsum, map_sum, map_sum, Complex.re_sum]
    simp only [hrow]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.mem_univ, ↓reduceIte,
      nsmul_eq_mul, mul_one, hG]
    push_cast
    ring
  have hle := le_csSup (tracialPackingValues_bddAbove (labelGraph G H f)) hmem
  calc (p : ℝ) + 1 / 3 ≤ p + 4 / 3 * (τ.toLinearMap (φ (P x (e k)))).re := by linarith
    _ = ∑ y, (τ.toLinearMap (Q y)).re := hval.symm
    _ ≤ tracialPackingNumber (labelGraph G H f) := hle

end P0068

end
