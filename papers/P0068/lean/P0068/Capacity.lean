module

public import P0068.Theorems

@[expose] public section

noncomputable section

namespace P0068

open B0189 B0189.Statements

theorem bddAbove_capacityValues_entanglementAssisted (G : Graph) :
    BddAbove (capacityValues EntanglementAssisted G) := by
  have hs := complementProjectiveRankSpectrum.1
  have hc := entanglementAssisted_classical_spectrum
  refine ⟨complementProjectiveRank G, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  have hle := independenceNumber_le_spectralPoint hs hc (strongPower G n)
  rw [spectralPoint_strongPower hs] at hle
  exact (Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast (spectralPoint_nonneg hc G) hn.ne')

theorem capacityValues_maximallyEntangled_le (G : Graph) {x : ℝ}
    (hx : x ∈ capacityValues MaximallyEntangled G) :
    ∃ y ∈ capacityValues EntanglementAssisted G, x ≤ y := by
  obtain ⟨n, hn, rfl⟩ := hx
  refine ⟨_, ⟨n, hn, rfl⟩, Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)⟩
  exact_mod_cast maximallyEntangledIndependenceNumber_le _

theorem bddAbove_capacityValues_maximallyEntangled (G : Graph) :
    BddAbove (capacityValues MaximallyEntangled G) := by
  obtain ⟨b, hb⟩ := bddAbove_capacityValues_entanglementAssisted G
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := capacityValues_maximallyEntangled_le G hx
  exact hxy.trans (hb hy)

theorem maximallyEntangledCapacity_le (G : Graph) :
    shannonCapacity MaximallyEntangled G ≤ shannonCapacity EntanglementAssisted G := by
  show sSup (capacityValues MaximallyEntangled G) ≤ sSup (capacityValues EntanglementAssisted G)
  refine csSup_le (capacityValues_nonempty MaximallyEntangled G) fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := capacityValues_maximallyEntangled_le G hx
  exact hxy.trans (le_csSup (bddAbove_capacityValues_entanglementAssisted G) hy)

theorem le_maximallyEntangledCapacity {Z : Graph} {d s : ℕ}
    (h : MaximallyEntangledInDimension d (edgeless s) Z) :
    (s : ℝ) ≤ shannonCapacity MaximallyEntangled Z := by
  have h1 : MaximallyEntangledInDimension (d ^ 1) (edgeless (s ^ 1)) (strongPower Z 1) :=
    (h.power 1).comp_classical (classicalCohomomorphism_edgeless_power s 1)
  have hs := le_maximallyEntangledIndependenceNumber h1
  rw [pow_one] at hs
  have hm := le_csSup (bddAbove_capacityValues_maximallyEntangled Z)
    (show _ ∈ capacityValues MaximallyEntangled Z from ⟨1, one_pos, rfl⟩)
  simp only [Nat.cast_one, inv_one, Real.rpow_one] at hm
  exact le_trans (by exact_mod_cast hs) hm

theorem cor_capacityIdentity_fails :
    ∃ Z : Graph, 0 < Z.n ∧
      shannonCapacity QuantumCohomomorphism Z < shannonCapacity EntanglementAssisted Z ∧
      shannonCapacity CommutingQuantumCohomomorphism Z <
        (independenceNumber MaximallyEntangled Z : ℝ) := by
  obtain ⟨Z, _, s, hz, -, -, hq, hqc, hf, hh, hs, hme, hea, -⟩ := thm_capacityGap.2.1
  have h1 : shannonCapacity CommutingQuantumCohomomorphism Z < s :=
    hqc.trans_lt (hf.trans_lt hh)
  have h2 : (s : ℝ) ≤ independenceNumber MaximallyEntangled Z := by exact_mod_cast hs
  have h3 : (independenceNumber MaximallyEntangled Z : ℝ) ≤
      independenceNumber EntanglementAssisted Z := by exact_mod_cast hme
  exact ⟨Z, hz, hq.trans_lt (h1.trans_le (h2.trans (h3.trans hea))), h1.trans_le h2⟩

theorem cor_intermediateCapacity :
    ∃ Z : Graph, 0 < Z.n ∧
      shannonCapacity QuantumCohomomorphism Z ≤ shannonCapacity CommutingQuantumCohomomorphism Z ∧
      shannonCapacity CommutingQuantumCohomomorphism Z < shannonCapacity MaximallyEntangled Z ∧
      shannonCapacity MaximallyEntangled Z ≤ shannonCapacity EntanglementAssisted Z := by
  obtain ⟨Z, _, s, hz, -, hc, hq, hqc, hf, hh, -⟩ := thm_capacityGap.2.1
  exact ⟨Z, hz, hq, (hqc.trans_lt (hf.trans_lt hh)).trans_le (le_maximallyEntangledCapacity hc),
    maximallyEntangledCapacity_le Z⟩

theorem cor_unboundedRatios :
    ∃ Z : Graph, 0 < Z.n ∧ ∀ B : ℝ, ∃ l : ℕ, 0 < l ∧
      B < (independenceNumber MaximallyEntangled (strongPower Z l) : ℝ) /
        haemersBound (strongPower Z l) ∧
      B < shannonCapacity EntanglementAssisted (strongPower Z l) /
        shannonCapacity CommutingQuantumCohomomorphism (strongPower Z l) := by
  obtain ⟨Z, _, s, hz, -, -, -, -, -, hh, -, -, -, hl⟩ := thm_capacityGap.2.1
  have hr : 1 < (s : ℝ) / haemersBound Z := by
    rw [one_lt_div (one_pos.trans_le (one_le_haemersBound hz))]
    exact hh
  refine ⟨Z, hz, fun B => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hr
  have hn' : B < ((s : ℝ) / haemersBound Z) ^ (n + 1) :=
    hn.trans_le (pow_le_pow_right₀ hr.le n.le_succ)
  exact ⟨n + 1, n.succ_pos, hn'.trans_le (hl (n + 1)).1, hn'.trans_le (hl (n + 1)).2⟩

theorem cor_capacityWitness :
    ∃ (Z : Graph) (k s : ℕ), 0 < Z.n ∧ 0 < k ∧
      MaximallyEntangledInDimension (6 ^ k) (edgeless s) Z ∧
      shannonCapacity QuantumCohomomorphism Z ≤ shannonCapacity CommutingQuantumCohomomorphism Z ∧
      shannonCapacity CommutingQuantumCohomomorphism Z ≤ fractionalHaemersBound ℂ Z ∧
      fractionalHaemersBound ℂ Z ≤ haemersBound Z ∧ haemersBound Z < (s : ℝ) ∧
      (s : ℝ) ≤ shannonCapacity MaximallyEntangled Z ∧
      shannonCapacity MaximallyEntangled Z ≤ shannonCapacity EntanglementAssisted Z ∧
      s ≤ independenceNumber MaximallyEntangled Z ∧
      (∀ B : ℝ, ∃ l : ℕ, 0 < l ∧
        B < (independenceNumber MaximallyEntangled (strongPower Z l) : ℝ) /
          haemersBound (strongPower Z l) ∧
        B < shannonCapacity EntanglementAssisted (strongPower Z l) /
          shannonCapacity CommutingQuantumCohomomorphism (strongPower Z l)) := by
  obtain ⟨Z, k, s, hz, hk, hc, hq, hqc, hf, hh, hs, -, -, hl⟩ := thm_capacityGap.2.1
  have hr : 1 < (s : ℝ) / haemersBound Z := by
    rw [one_lt_div (one_pos.trans_le (one_le_haemersBound hz))]
    exact hh
  refine ⟨Z, k, s, hz, hk, hc, hq, hqc, hf, hh, le_maximallyEntangledCapacity hc,
    maximallyEntangledCapacity_le Z, hs, fun B => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hr
  have hn' : B < ((s : ℝ) / haemersBound Z) ^ (n + 1) :=
    hn.trans_le (pow_le_pow_right₀ hr.le n.le_succ)
  exact ⟨n + 1, n.succ_pos, hn'.trans_le (hl (n + 1)).1, hn'.trans_le (hl (n + 1)).2⟩

theorem cor_twoNonprojectiveRows (G : Graph) (m d : ℕ) (hd : 0 < d)
    (P : Fin (edgeless m).n → Fin G.n → Matrix (Fin d) (Fin d) ℂ)
    (hP : IsMeasurementFamily (edgeless m) G P) (hm : fractionalHaemersBound ℂ G < m) :
    ∃ v w, v ≠ w ∧ (∃ y, ¬ IsIdempotentElem (P v y)) ∧ ∃ z, ¬ IsIdempotentElem (P w z) := by
  by_contra hc
  refine (not_le.mpr hm) (singleMeasurementBound G m d hd P hP ?_)
  by_cases h0 : m = 0
  · exact Or.inl h0
  right
  by_cases hex : ∃ v y, ¬ IsIdempotentElem (P v y)
  · obtain ⟨v, hv⟩ := hex
    refine ⟨v, fun w hw y => ?_⟩
    by_contra hy
    exact hc ⟨v, w, hw.symm, hv, y, hy⟩
  · simp only [not_exists, not_not] at hex
    exact ⟨⟨0, Nat.pos_of_ne_zero h0⟩, fun w _ y => hex w y⟩

theorem cor_capacityCodeRows :
    ∃ (Z : Graph) (k s : ℕ), 0 < Z.n ∧ 0 < k ∧ haemersBound Z < (s : ℝ) ∧
      MaximallyEntangledInDimension (6 ^ k) (edgeless s) Z ∧
      ∀ P : Fin (edgeless s).n → Fin Z.n → Matrix (Fin (6 ^ k)) (Fin (6 ^ k)) ℂ,
        IsMeasurementFamily (edgeless s) Z P →
        ∃ v w, v ≠ w ∧ (∃ y, ¬ IsIdempotentElem (P v y)) ∧ ∃ z, ¬ IsIdempotentElem (P w z) := by
  obtain ⟨Z, k, s, hz, hk, hc, -, -, hf, hh, -⟩ := thm_capacityGap.2.1
  exact ⟨Z, k, s, hz, hk, hh, hc, fun P hP =>
    cor_twoNonprojectiveRows Z s (6 ^ k) (by positivity) P hP (hf.trans_lt hh)⟩

end P0068

end
