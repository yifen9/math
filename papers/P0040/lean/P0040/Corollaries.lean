module

public import P0040.Families

@[expose] public section

namespace P0040

open B0122 B0122.Statements Matrix Filter

theorem phase_eq_one_of_pos {z : ℂ} (h1 : z.im = 0) (h2 : 0 < z.re) : phase z = 1 := by
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h1])
  unfold phase
  rw [hz, Complex.norm_real, Real.norm_of_nonneg h2.le]
  exact div_self (Complex.ofReal_ne_zero.mpr h2.ne')

theorem norm_one_sub_neg_one : ‖(1 : ℂ) - (-1)‖ = 2 := by
  rw [sub_neg_eq_add, one_add_one_eq_two, ← Complex.ofReal_ofNat, Complex.norm_real]
  norm_num

theorem two_rpow_neg_eq_pow (c : ℝ) (L : ℕ) :
    (2 : ℝ) ^ (-(c * L / 10)) = ((2 : ℝ) ^ (-(c / 10))) ^ L := by
  rw [← two_rpow_neg_mul_eq]
  congr 1
  ring

theorem tendsto_phase_singleton {k : ℕ} {η a b : ℝ} (ha : η ≤ a) (hb : η ≤ b) {u : ℂ}
    {Ψ : ∀ Λ : Finset Site, Configuration k Λ → ℂ}
    (hconv : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ici η ×ˢ Set.Ici η → ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ x ∈ K,
        renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) x.1 x.2 ≠ 0 ∧
        ‖phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) x.1 x.2) - u‖ ≤ ε) :
    Tendsto (fun L : ℕ => phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
      (upperRightQuarter L) a b)) atTop (nhds u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsub : ({(a, b)} : Set (ℝ × ℝ)) ⊆ Set.Ici η ×ˢ Set.Ici η := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨ha, hb⟩
  obtain ⟨L₀, hL₀⟩ := hconv {(a, b)} isCompact_singleton hsub (ε / 2) (half_pos hε)
  refine ⟨L₀, fun L hL => ?_⟩
  have h : ‖phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
      (upperRightQuarter L) a b) - u‖ ≤ ε / 2 := (hL₀ L hL (a, b) (Set.mem_singleton _)).2
  rw [dist_eq_norm]
  linarith

theorem cor_phase_not_invariant {η : ℝ} (hη : 0 < η) {a b : ℝ} (ha : η ≤ a) (hb : η ≤ b)
    {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration (qubitsPerSite η) Λ → ℂ,
      SamePhase (qubitsPerSite η) (Set.range fun L : ℕ => box (L + 1)) Ref Ψ ∧
      (∀ L : ℕ, 1 ≤ L → phase (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
        (upperRightQuarter L) a b) = 1) ∧
      Tendsto (fun L : ℕ => phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
        (upperRightQuarter L) a b)) atTop (nhds u) := by
  obtain ⟨Ref, Ψ, hsame, hRef, hconv, -⟩ :=
    thm_phase_approximation η hη (fun _ => u) continuousOn_const (fun _ _ => hu)
  refine ⟨Ref, Ψ, hsame, fun L hL => ?_, tendsto_phase_singleton ha hb hconv⟩
  obtain ⟨h1, h2⟩ := hRef L hL a b (hη.trans_le ha) (hη.trans_le hb)
  exact phase_eq_one_of_pos h1 h2

theorem cor_common_reference {η : ℝ} (hη : 0 < η) :
    ∃ Ref : ∀ Λ : Finset Site, Configuration (qubitsPerSite η) Λ → ℂ,
      ∀ f : ℝ × ℝ → ℂ, ContinuousOn f (Set.Ici η ×ˢ Set.Ici η) →
        (∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) →
        ∃ Ψ : ∀ Λ : Finset Site, Configuration (qubitsPerSite η) Λ → ℂ,
          PhaseFamilies (qubitsPerSite η) η f Ref Ψ := by
  rw [qubitsPerSite_eq_blockCount]
  refine ⟨boxFamily fun L => referenceVector L (blockCount η), fun f hf hf1 => ?_⟩
  obtain ⟨L₀, s, σ, -, -, -, h⟩ := explicit_families_qubitsPerSite hη hf hf1
  exact ⟨_, h⟩

theorem cor_distance_to_reference {η : ℝ} (hη : 0 < η) {f : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f (Set.Ici η ×ˢ Set.Ici η))
    (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) :
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration (qubitsPerSite η) Λ → ℂ,
      PhaseFamilies (qubitsPerSite η) η f Ref Ψ ∧
      ∀ L : ℕ, ∑ c, ‖Ψ (box L) c - Ref (box L) c‖ ^ 2 ≤
        2 * L * (2 : ℝ) ^ (-(kappa η * L / 10)) := by
  rw [qubitsPerSite_eq_blockCount]
  obtain ⟨L₀, s, σ, -, hL₀, hs, h⟩ := explicit_families_qubitsPerSite hη hf hf1
  refine ⟨_, _, h, fun L => ?_⟩
  simp only [boxFamily_box]
  rw [phaseVector, two_rpow_neg_eq_pow]
  split_ifs with hL
  · have h2 := branchTotal_le_pow (kappa_pos hη).le (card_gridFamily_le η L)
    have h1 := sum_norm_sq_superposedVector_sub_le (σ := σ) (one_le_blockCount η)
      (card_gridFamily_le η L) ((h2.trans (hL₀ L hL)).trans (by norm_num)) (hs L)
    linarith
  · have h0 : ∀ c, ‖referenceVector L (blockCount η) c - referenceVector L (blockCount η) c‖ ^ 2
        = 0 := fun c => by rw [sub_self, norm_zero]; norm_num
    rw [Finset.sum_eq_zero fun c _ => h0 c]
    positivity

theorem cor_phase_discontinuity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ k : ℕ, ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration k Λ → ℂ,
      SamePhase k (Set.range fun L : ℕ => box (L + 1)) Ref Ψ ∧
      Tendsto (fun L : ℕ => ∑ c, ‖Ψ (box L) c - Ref (box L) c‖ ^ 2) atTop (nhds 0) ∧
      (∀ L : ℕ, 1 ≤ L → phase (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
        (upperRightQuarter L) a b) = 1) ∧
      Tendsto (fun L : ℕ => phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
        (upperRightQuarter L) a b)) atTop (nhds (-1)) := by
  set η := min a b
  have hη : 0 < η := lt_min ha hb
  have hu : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖(fun _ : ℝ × ℝ => (-1 : ℂ)) x‖ = 1 := fun _ _ => by
    rw [norm_neg, norm_one]
  obtain ⟨Ref, Ψ, ⟨hsame, hRef, hconv, -⟩, hdist⟩ :=
    cor_distance_to_reference hη continuousOn_const hu
  refine ⟨qubitsPerSite η, Ref, Ψ, hsame, ?_, fun L hL => ?_,
    tendsto_phase_singleton (min_le_left a b) (min_le_right a b) hconv⟩
  · have hr0 : 0 < (2 : ℝ) ^ (-(kappa η / 10)) := Real.rpow_pos_of_pos (by norm_num) _
    have hr1 : (2 : ℝ) ^ (-(kappa η / 10)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [kappa_pos hη])
    have hlim : Tendsto (fun L : ℕ => 2 * ((L : ℝ) ^ 1 * ((2 : ℝ) ^ (-(kappa η / 10))) ^ L))
        atTop (nhds 0) := by
      have := (tendsto_pow_mul_pow_zero 1 hr0.le hr1).const_mul 2
      rwa [mul_zero] at this
    refine squeeze_zero (fun L => Finset.sum_nonneg fun c _ => by positivity) (fun L => ?_) hlim
    have := hdist L
    rw [two_rpow_neg_eq_pow] at this
    rw [pow_one]
    linarith
  · obtain ⟨h1, h2⟩ := hRef L hL a b ha hb
    exact phase_eq_one_of_pos h1 h2

theorem cor_phase_discontinuity_eps {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration k Λ → ℂ,
      SamePhase k (Set.range fun L : ℕ => box (L + 1)) Ref Ψ ∧ ∃ L : ℕ, 1 ≤ L ∧
        Real.sqrt (∑ c, ‖Ψ (box L) c - Ref (box L) c‖ ^ 2) ≤ ε ∧
        2 - ε ≤ ‖phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) a b) -
          phase (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) a b)‖ := by
  obtain ⟨k, Ref, Ψ, hsame, hdist, hRef, hconv⟩ := cor_phase_discontinuity ha hb
  have e1 := hdist.eventually (Iic_mem_nhds (pow_pos hε 2))
  have e2 := (Metric.tendsto_nhds.mp hconv) ε hε
  obtain ⟨L, hL1, hd, hp⟩ := ((eventually_ge_atTop 1).and (e1.and e2)).exists
  refine ⟨k, Ref, Ψ, hsame, L, hL1, ?_, ?_⟩
  · have h := Real.sqrt_le_sqrt (Set.mem_Iic.mp hd)
    rwa [Real.sqrt_sq hε.le] at h
  · rw [hRef L hL1, norm_sub_rev]
    have hp' : ‖phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
        (upperRightQuarter L) a b) - (-1)‖ < ε := by
      rw [← dist_eq_norm]
      exact hp
    have htri := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ)
      (phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
        (upperRightQuarter L) a b)) (-1)
    rw [norm_one_sub_neg_one] at htri
    linarith

theorem cor_added_site_flip {η : ℝ} (hη : 0 < η) :
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration (qubitsPerSite η) Λ → ℂ,
      SamePhase (qubitsPerSite η) (Set.range fun L : ℕ => box (L + 1)) Ref Ψ ∧
      (∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, 0 < a → 0 < b →
        phase (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
          (lowerRightQuarter L) (upperRightQuarter L) a b) = 1) ∧
      ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ici η ×ˢ Set.Ici η → ∀ ε : ℝ, 0 < ε →
        ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ x ∈ K,
          ‖phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
              (upperRightQuarter L) x.1 x.2) - (-1)‖ ≤ ε ∧
          |‖phase (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
              (lowerRightQuarter L) (upperRightQuarter L) x.1 x.2) -
            phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
              (upperRightQuarter L) x.1 x.2)‖ - 2| ≤ ε := by
  have hu : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖(fun _ : ℝ × ℝ => (-1 : ℂ)) x‖ = 1 := fun _ _ => by
    rw [norm_neg, norm_one]
  obtain ⟨Ref, Ψ, hsame, -, hconv, hedge⟩ :=
    thm_phase_approximation η hη (fun _ => (-1 : ℂ)) continuousOn_const hu
  have hedge' : ∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, 0 < a → 0 < b →
      phase (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
        (lowerRightQuarter L) (upperRightQuarter L) a b) = 1 := fun L hL a b ha hb =>
    phase_eq_one_of_pos (hedge L hL a b ha hb).1 (hedge L hL a b ha hb).2
  refine ⟨Ref, Ψ, hsame, hedge', fun K hK hKsub ε hε => ?_⟩
  obtain ⟨L₀, hL₀⟩ := hconv K hK hKsub ε hε
  refine ⟨max L₀ 1, fun L hL x hx => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨hne, hclose⟩ := hL₀ L (le_trans (le_max_left _ _) hL) x hx
  have hx1 := hKsub hx
  refine ⟨hclose, ?_⟩
  rw [hedge' L hL1 x.1 x.2 (hη.trans_le hx1.1) (hη.trans_le hx1.2)]
  have hn : ‖phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
      (upperRightQuarter L) x.1 x.2)‖ = 1 := norm_phase_of_ne_zero hne
  have hup := norm_sub_le (1 : ℂ) (phase (renyiOverlap (Ψ (box L)) (leftHalf L)
    (lowerRightQuarter L) (upperRightQuarter L) x.1 x.2))
  have htri := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ)
    (phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
      (upperRightQuarter L) x.1 x.2)) (-1)
  rw [norm_one_sub_neg_one] at htri
  rw [norm_one, hn] at hup
  rw [abs_le]
  constructor <;> linarith

end P0040
