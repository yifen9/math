module

public import P0068.Fractional
public import P0068.OneShot

@[expose] public section

noncomputable section

namespace P0068

open B0189 B0189.Statements B0189.Incidence Matrix
open scoped ComplexOrder Kronecker

theorem orderedHaemers_of_degeneration_with {G H : Graph} {p q : ℕ} (hG : G.n = p)
    (hH : H.n = q) (hGH : HasFourOutcomeMeasurement G H)
    (hh : haemersBound H ≤ 5) (ha : ClassicalCohomomorphism (edgeless 5) H)
    {n m k : ℕ} (hn : 0 < n) (hm : 5 * n < m) (hd : IsFittingPencilDegeneration G n m k)
    (T : Graph → Graph → Prop) (hT : T G H) :
    OrderedHaemersSeparation p q
      fun G H => 5 < relativeCapacity ClassicalCohomomorphism haemersBound G ∧ T G H := by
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
  refine ⟨G, H, hG, hH, hGH, ⟨hr, hT⟩, hs, not_quantum_of_lt hgap, hb,
    fittingRate_le_fractional Set.univ G, he, hh.antisymm (hl.trans hu), hα, fun l j hq => ?_⟩
  simpa only [he] using power_le_of_idempotent (by rw [he]; norm_num) hq

theorem ordered_values {p q : ℕ} {Q : Graph → Graph → Prop}
    (hQ : ∀ G H, Q G H → 5 < relativeCapacity ClassicalCohomomorphism haemersBound G)
    (h : OrderedHaemersSeparation p q Q) :
    OrderedHaemersSeparation p q fun G H => Q G H ∧ ¬ CommutingQuantumCohomomorphism G H ∧
      independenceNumber IdempotentCohomomorphism H = 5 ∧ fittingRate H Set.univ = 5 ∧
      relativeCapacity ClassicalCohomomorphism haemersBound H = 5 ∧
      ∀ E : Set ℕ, E.Nonempty → fittingRate H E = 5 := by
  obtain ⟨G, H, hg, hh, hp, hq0, he, hq, hb, hu, hf, ht, ha, hc⟩ := h
  have hr := hQ G H hq0
  have hnq : ¬ CommutingQuantumCohomomorphism G H := by
    rintro ⟨A, _, τ, P, ⟨hs, hi, ho⟩, hsa⟩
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
  have hl := independenceNumber_le_of_bounds
    (classical_le_quantum.trans quantum_le_idempotent) le_rfl H
  rw [ha] at hl
  have hle := idempotent_le_fittingRate Set.univ_nonempty H
  have htop := (fittingRate_le_fractional Set.univ H).trans hf.le
  have heq : independenceNumber IdempotentCohomomorphism H = 5 :=
    Nat.le_antisymm (by exact_mod_cast hle.trans htop) hl
  have hcH : relativeCapacity ClassicalCohomomorphism haemersBound H ≤ 5 :=
    (relativeCapacity_le_fractional H).trans hf.le
  have hlow : ∀ E : Set ℕ, E.Nonempty → (5 : ℝ) ≤ fittingRate H E := fun E hE => by
    simpa [heq] using idempotent_le_fittingRate hE H
  have hup : ∀ E : Set ℕ, fittingRate H E ≤ 5 := fun E => (conversionRate_le E H).trans hcH
  refine ⟨G, H, hg, hh, hp, ⟨hq0, hnq, heq, le_antisymm (hup _) (hlow _ Set.univ_nonempty),
    le_antisymm hcH ((hlow Set.univ Set.univ_nonempty).trans (conversionRate_le Set.univ H)),
    fun E hE => le_antisymm (hup E) (hlow E hE)⟩, he, hq, hb, hu, hf, ht, ha, hc⟩

theorem cor_smallerOrders_values :
    OrderedHaemersSeparation 7487 23028 fun G H =>
      5 < relativeCapacity ClassicalCohomomorphism haemersBound G ∧
      ¬ CommutingQuantumCohomomorphism G H ∧
      independenceNumber IdempotentCohomomorphism H = 5 ∧ fittingRate H Set.univ = 5 ∧
      relativeCapacity ClassicalCohomomorphism haemersBound H = 5 ∧
      ∀ E : Set ℕ, E.Nonempty → fittingRate H E = 5 :=
  ordered_values (fun _ _ h => h) ordered_separation.1

theorem labelled_haemers {p q : ℕ} (h : LabelledData p q) :
    OrderedHaemersSeparation (p + 1) q fun G _ =>
      5 < relativeCapacity ClassicalCohomomorphism haemersBound G ∧
        fractionalHaemersBound ℂ G ≤ 17 / 3 := by
  obtain ⟨G, H, f, hG, hH, hl, hh, ha, ⟨U, V, h1, h0⟩, n, m, k, hn, hm, hd⟩ := h
  exact orderedHaemers_of_degeneration_with hG hH (code_on_labelGraph hl).1 hh ha hn hm hd
    (fun G _ => fractionalHaemersBound ℂ G ≤ 17 / 3) (fractional_le_of_labelled hl U V h1 h0)

def SpectrumValues (G H : Graph) : Prop :=
  (5 < relativeCapacity ClassicalCohomomorphism haemersBound G ∧
    fractionalHaemersBound ℂ G ≤ 17 / 3) ∧
  ¬ CommutingQuantumCohomomorphism G H ∧
  independenceNumber IdempotentCohomomorphism H = 5 ∧ fittingRate H Set.univ = 5 ∧
  relativeCapacity ClassicalCohomomorphism haemersBound H = 5 ∧
  ∀ E : Set ℕ, E.Nonempty → fittingRate H E = 5

theorem cor_spectrumValues :
    OrderedHaemersSeparation 7487 23028 SpectrumValues ∧
      OrderedHaemersSeparation 9630 27494 SpectrumValues :=
  ⟨ordered_values (Q := fun G _ => 5 < relativeCapacity ClassicalCohomomorphism haemersBound G ∧
      fractionalHaemersBound ℂ G ≤ 17 / 3) (fun _ _ h => h.1)
      (labelled_haemers labelled_separation.1),
    ordered_values (Q := fun G _ => 5 < relativeCapacity ClassicalCohomomorphism haemersBound G ∧
      fractionalHaemersBound ℂ G ≤ 17 / 3) (fun _ _ h => h.1)
      (labelled_haemers labelled_separation.2)⟩

theorem labelled_oneShot {p q : ℕ} (h : LabelledData p q) :
    ∃ L : Graph, OneShotWitness p q L ∧
      shannonCapacity MaximallyEntangled L = ((p + 1 : ℕ) : ℝ) ∧
      shannonCapacity EntanglementAssisted L = ((p + 1 : ℕ) : ℝ) ∧
      complementProjectiveRank L = ((p + 1 : ℕ) : ℝ) ∧
      haemersBound L = ((p + 1 : ℕ) : ℝ) ∧
      fractionalHaemersBound ℂ L = ((p + 1 : ℕ) : ℝ) ∧
      (p : ℝ) + 1 / 3 ≤ tracialPackingNumber L := by
  obtain ⟨G, H, f, hG, hH, hl, hh, ha, -, n, m, k, hn, hm, hd⟩ := h
  have hf := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  have hl5 := hf.2.2.2 _ _ ha
  rw [fractionalHaemersBound_edgeless, Nat.cast_ofNat] at hl5
  have heq := hh.antisymm (hl5.trans (fractionalHaemersBound_le_haemersBound H))
  have hr : haemersBound H < relativeCapacity ClassicalCohomomorphism haemersBound G := by
    refine lt_of_le_of_lt hh (lt_of_lt_of_le ?_ (auxiliaryGraphs G n m k hn (by omega) hd).1)
    rw [lt_div_iff₀ (by positivity : 0 < (n : ℝ))]
    exact_mod_cast hm
  obtain ⟨v1, v2, v3, v4, v5⟩ := labelGraph_values hG hl
  exact ⟨labelGraph G H f, witness_of_labelled hG hH hl heq hr, v1, v2, v3, v4, v5,
    labelGraph_packing hG hl⟩

def OneShotValues (p q : ℕ) (L : Graph) : Prop :=
  OneShotWitness p q L ∧
    shannonCapacity MaximallyEntangled L = ((p + 1 : ℕ) : ℝ) ∧
    shannonCapacity EntanglementAssisted L = ((p + 1 : ℕ) : ℝ) ∧
    complementProjectiveRank L = ((p + 1 : ℕ) : ℝ) ∧
    haemersBound L = ((p + 1 : ℕ) : ℝ) ∧
    fractionalHaemersBound ℂ L = ((p + 1 : ℕ) : ℝ) ∧
    (p : ℝ) + 1 / 3 ≤ tracialPackingNumber L

theorem cor_oneShotValues :
    (∃ L : Graph, OneShotValues 7486 23028 L) ∧ ∃ L : Graph, OneShotValues 9629 27494 L :=
  ⟨labelled_oneShot labelled_separation.1, labelled_oneShot labelled_separation.2⟩

end P0068

end
