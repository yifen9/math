module

public import P0040.Theorems

@[expose] public section

namespace P0040

open B0122 B0122.Statements Matrix
open scoped Matrix.Norms.L2Operator

noncomputable def kappa (η : ℝ) : ℝ := 2 * η / (1 + 2 * η)

noncomputable def blockCount (η : ℝ) : ℕ :=
  ⌊Real.pi / Real.sqrt (3 / 4 * (swapRatio η ^ 2) ^ 2 /
    (1 - swapRatio η ^ 2 + (swapRatio η ^ 2) ^ 2))⌋₊ + 1

abbrev PhaseFamilies (k : ℕ) (η : ℝ) (f : ℝ × ℝ → ℂ)
    (Ref Ψ : ∀ Λ : Finset Site, Configuration k Λ → ℂ) : Prop :=
  SamePhase k (Set.range fun L : ℕ => box (L + 1)) Ref Ψ ∧
    (∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, 0 < a → 0 < b →
      (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
          (upperRightQuarter L) a b).im = 0 ∧
      0 < (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
          (upperRightQuarter L) a b).re) ∧
    (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ici η ×ˢ Set.Ici η → ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ x ∈ K,
        renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) x.1 x.2 ≠ 0 ∧
        ‖phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) x.1 x.2) - f x‖ ≤ ε) ∧
    (∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, 0 < a → 0 < b →
      (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
          (lowerRightQuarter L) (upperRightQuarter L) a b).im = 0 ∧
      0 < (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
          (lowerRightQuarter L) (upperRightQuarter L) a b).re)

theorem qubitsPerSite_eq_blockCount (η : ℝ) : qubitsPerSite η = 2 * blockCount η :=
  qubitsPerSite_eq η

theorem kappa_pos {η : ℝ} (hη : 0 < η) : 0 < kappa η := by
  unfold kappa
  positivity

theorem kappa_lt_one {η : ℝ} (hη : 0 < η) : kappa η < 1 := by
  unfold kappa
  rw [div_lt_one (by linarith)]
  linarith

theorem kappa_le {η a b : ℝ} (hη : 0 < η) (ha : η ≤ a) (hb : η ≤ b) :
    kappa η ≤ (a + b) / (1 + a + b) :=
  projective_sum_ge hη ha hb

theorem blockCount_spec {η : ℝ} (hη : 0 < η) (a b : ℝ) (ha : η ≤ a) (hb : η ≤ b) :
    Real.pi < blockCount η * Complex.arg (cubeRootOverlap a b) := by
  set θ₀ := Real.sqrt (3 / 4 * (swapRatio η ^ 2) ^ 2 /
    (1 - swapRatio η ^ 2 + (swapRatio η ^ 2) ^ 2))
  have hθ₀ : 0 < θ₀ := by
    have h1 : 0 < swapRatio η ^ 2 := pow_pos (swapRatio_pos hη) 2
    have h2 : 0 < 1 - swapRatio η ^ 2 + (swapRatio η ^ 2) ^ 2 := by nlinarith
    exact Real.sqrt_pos.mpr (by positivity)
  have h1 := arg_cubeRootOverlap_ge hη ha hb
  have h2 : Real.pi / θ₀ < (blockCount η : ℝ) := by
    rw [blockCount]
    push_cast
    exact Nat.lt_floor_add_one _
  have h3 : Real.pi < blockCount η * θ₀ := by rwa [div_lt_iff₀ hθ₀] at h2
  have h4 : (blockCount η : ℝ) * θ₀ ≤ blockCount η * Complex.arg (cubeRootOverlap a b) :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  linarith

theorem one_le_blockCount (η : ℝ) : 1 ≤ blockCount η := Nat.le_add_left 1 _

theorem explicit_families {η : ℝ} (hη : 0 < η) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : ∀ a b : ℝ, η ≤ a → η ≤ b → Real.pi < N * Complex.arg (cubeRootOverlap a b))
    {f : ℝ × ℝ → ℂ} (hf : ContinuousOn f (Set.Ici η ×ˢ Set.Ici η))
    (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) :
    ∃ (L₀ : ℕ) (s : ℝ × ℝ → ℝ) (σ : ℝ × ℝ → Bool), 1 ≤ L₀ ∧
      (∀ L, L₀ ≤ L → (L : ℝ) * ((2 : ℝ) ^ (-(kappa η / 10))) ^ L ≤ 1 / 4096) ∧
      (∀ L, ∀ g ∈ gridFamily η L, s g ∈ Set.Icc (0 : ℝ) 1) ∧
      PhaseFamilies (2 * N) η f (boxFamily fun L => referenceVector L N)
        (boxFamily (phaseVector N L₀ (kappa η) η s σ)) := by
  set κ : ℝ := kappa η
  have hκ0 : 0 < κ := kappa_pos hη
  have hκ1 : κ < 1 := kappa_lt_one hη
  set r : ℝ := (2 : ℝ) ^ (-(κ / 10))
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨s, σ, hsσ⟩ := exists_marker_choice hη hN f hf1
  obtain ⟨L₁, hL₁⟩ := eventually_pow_mul_pow_le 1 hr0.le hr1 (by norm_num : (0 : ℝ) < 1 / 4096)
  set L₀ := max L₁ 1
  have hL₀ : ∀ L, L₀ ≤ L → (L : ℝ) * r ^ L ≤ 1 / 4096 := fun L hL => by
    have := hL₁ L (le_trans (le_max_left _ _) hL)
    rwa [pow_one] at this
  have hL₀1 : 1 ≤ L₀ := le_max_right _ _
  have hgrid : ∀ L, ∀ g ∈ gridFamily η L, g ∈ Set.Ici η ×ˢ Set.Ici η := fun L g hg =>
    ⟨(mem_gridPoints_ge hg).1, (mem_gridPoints_ge hg).2⟩
  have hs : ∀ L, ∀ g ∈ gridFamily η L, s g ∈ Set.Icc (0 : ℝ) 1 := fun L g hg =>
    (hsσ g (hgrid L g hg)).1
  have hG0 : ∀ L, ∀ g ∈ gridFamily η L, 0 ≤ g.1 ∧ 0 ≤ g.2 := fun L g hg =>
    ⟨hη.le.trans (mem_gridPoints_ge hg).1, hη.le.trans (mem_gridPoints_ge hg).2⟩
  have hQ : ∀ L, L₀ ≤ L → branchTotal κ L (gridFamily η L) ≤ 1 / 4096 := fun L hL =>
    (branchTotal_le_pow hκ0.le (card_gridFamily_le η L)).trans (hL₀ L hL)
  have hθ := rotationAngle_bounds (η := η) hκ0.le hL₀
  have hA := isRotationFamily_phaseGenerator (N := N) (L₀ := L₀) (κ := κ) (σ := σ) hN1 hs
  have hRef := uniformlyA1Admissible_reference N
  have hpres := isA1Preserving_boxInteraction (phaseGenerator N L₀ κ η s σ)
    (rotationAngle L₀ κ η) hr0 hr1 hA hθ
  have hfinal : ∀ U : ∀ Λ : Finset Site,
      ℝ → Matrix (Configuration (2 * N) Λ) (Configuration (2 * N) Λ) ℂ,
      (∀ Λ, IsPropagator (restrictedGenerator (boxInteraction (phaseGenerator N L₀ κ η s σ))
        Λ Λ) (U Λ)) → ∀ Λ ∈ Set.range fun L : ℕ => box (L + 1),
      U Λ 1 *ᵥ boxFamily (fun L => referenceVector L N) Λ =
        boxFamily (phaseVector N L₀ κ η s σ) Λ := by
    rintro U hU Λ ⟨L, rfl⟩
    simp only [boxFamily_box]
    exact propagator_mulVec_referenceVector hN1 hs
      (fun L hL => (hQ L hL).trans (by norm_num)) (L + 1) (hU _)
  refine ⟨L₀, s, σ, hL₀1, hL₀, hs, ?_, ?_, ?_, ?_⟩
  · choose U hU using exists_isPropagator_boxInteraction hA
    have h1 := (hpres _ _ hRef (fun Λ => Λ) (fun Λ => Finset.Subset.refl Λ) U hU 1
      ⟨zero_le_one, le_rfl⟩).1
    have hΨ := uniformlyA1Admissible_congr
      (ψ := fun Λ => U Λ 1 *ᵥ boxFamily (fun L => referenceVector L N) Λ) (hfinal U hU) h1
    refine ⟨hRef, hΨ, boxInteraction (phaseGenerator N L₀ κ η s σ),
      isQuasiLocal_of_isRotationFamily hA (fun L => (hθ L).1)
        (rotationAngle_decay hr0 hr1 fun L => ⟨(hθ L).1, (hθ L).2.1⟩),
      hpres, fun Λ => ⟨U Λ, hU Λ⟩, fun U' hU' Λ hΛ => ?_⟩
    rw [hfinal U' hU' Λ hΛ]
  · intro L hL a b _ _
    rw [boxFamily_box]
    exact renyiOverlap_referenceVector hN1 hL a b
  · intro K hK hKsub ε hε
    obtain ⟨L₂, hL₂⟩ := phase_branchSum_marker hη hκ0 hκ1
      (fun x h1 h2 => projective_sum_ge hη h1 h2) (gridFamily η)
      (fun L g hg => mem_gridPoints_ge hg) (fun L => card_gridPoints_scale_le η L)
      (gridPoints_dense hη) N s σ hs f hf hf1 (fun L g hg => (hsσ g (hgrid L g hg)).2)
      K hK hKsub ε hε
    refine ⟨max L₂ L₀, fun L hL x hx => ?_⟩
    have hLL₀ : L₀ ≤ L := le_trans (le_max_right _ _) hL
    have hL1 : 1 ≤ L := le_trans hL₀1 hLL₀
    have hx1 := hKsub hx
    rw [boxFamily_box, phaseVector, ite_eq_left hLL₀, renyiOverlap_superposedVector hN1 hL1
      (card_gridFamily_le η L) ((hQ L hLL₀).trans (by norm_num)) hκ0.le hκ1.le (hG0 L) (hs L)
      (hη.trans_le hx1.1) (hη.trans_le hx1.2), Prod.mk.eta]
    exact hL₂ L (le_trans (le_max_left _ _) hL) x hx
  · intro L hL a b ha hb
    rw [boxFamily_box, phaseVector]
    split_ifs with hLL₀
    · exact renyiOverlap_superposedVector_edge hN1 hL (card_gridFamily_le η L)
        (lt_of_le_of_lt (hQ L hLL₀) (by norm_num)) hκ0.le hκ1.le (hG0 L) (hs L) ha hb
    · exact renyiOverlap_referenceVector_edge hN1 hL a b

theorem explicit_families_qubitsPerSite {η : ℝ} (hη : 0 < η)
    {f : ℝ × ℝ → ℂ} (hf : ContinuousOn f (Set.Ici η ×ˢ Set.Ici η))
    (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) :
    ∃ (L₀ : ℕ) (s : ℝ × ℝ → ℝ) (σ : ℝ × ℝ → Bool), 1 ≤ L₀ ∧
      (∀ L, L₀ ≤ L → (L : ℝ) * ((2 : ℝ) ^ (-(kappa η / 10))) ^ L ≤ 1 / 4096) ∧
      (∀ L, ∀ g ∈ gridFamily η L, s g ∈ Set.Icc (0 : ℝ) 1) ∧
      PhaseFamilies (2 * blockCount η) η f (boxFamily fun L => referenceVector L (blockCount η))
        (boxFamily (phaseVector (blockCount η) L₀ (kappa η) η s σ)) :=
  explicit_families hη (one_le_blockCount η) (blockCount_spec hη) hf hf1

end P0040
