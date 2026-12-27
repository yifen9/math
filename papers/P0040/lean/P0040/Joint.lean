module

public import P0040.Corollaries
public import P0040.Overlap
public import P0040.Admissibility
public import P0040.Concentration

@[expose] public section

namespace P0040

open B0122 B0122.Statements Matrix

noncomputable def admissibilityConstantOf (k : ℕ) (η : ℝ) : ℝ :=
  8 * ((k : ℝ) * 10000 + 5) * ⨆ L : ℕ, (L : ℝ) ^ 3 * ((2 : ℝ) ^ (-(kappa η / 80))) ^ L

theorem admissibilityConstant_eq (η : ℝ) :
    admissibilityConstant η = admissibilityConstantOf (qubitsPerSite η) η := rfl

theorem distance_family {η : ℝ} (hη : 0 < η) {N L₀ : ℕ} (hN1 : 1 ≤ N) {s : ℝ × ℝ → ℝ}
    {σ : ℝ × ℝ → Bool}
    (hL₀ : ∀ L, L₀ ≤ L → (L : ℝ) * ((2 : ℝ) ^ (-(kappa η / 10))) ^ L ≤ 1 / 4096)
    (hs : ∀ L, ∀ g ∈ gridFamily η L, s g ∈ Set.Icc (0 : ℝ) 1) (L : ℕ) :
    ∑ c, ‖boxFamily (phaseVector N L₀ (kappa η) η s σ) (box L) c -
        boxFamily (fun L => referenceVector L N) (box L) c‖ ^ 2 ≤
      2 * L * (2 : ℝ) ^ (-(kappa η * L / 10)) := by
  simp only [boxFamily_box]
  rw [phaseVector, two_rpow_neg_eq_pow]
  split_ifs with hL
  · have h2 := branchTotal_le_pow (kappa_pos hη).le (card_gridFamily_le η L)
    have h1 := sum_norm_sq_superposedVector_sub_le (σ := σ) hN1
      (card_gridFamily_le η L) ((h2.trans (hL₀ L hL)).trans (by norm_num)) (hs L)
    linarith
  · have h0 : ∀ c, ‖referenceVector L N c - referenceVector L N c‖ ^ 2 = 0 := fun c => by
      rw [sub_self, norm_zero]
      norm_num
    rw [Finset.sum_eq_zero fun c _ => h0 c]
    positivity

theorem overlap_family {η : ℝ} (hη : 0 < η) {N L₀ : ℕ} (hN1 : 1 ≤ N) {s : ℝ × ℝ → ℝ}
    {σ : ℝ × ℝ → Bool}
    (hL₀ : ∀ L, L₀ ≤ L → (L : ℝ) * ((2 : ℝ) ^ (-(kappa η / 10))) ^ L ≤ 1 / 4096)
    (hs : ∀ L, ∀ g ∈ gridFamily η L, s g ∈ Set.Icc (0 : ℝ) 1) (L : ℕ) (hL : 1 ≤ L)
    (a b : ℝ) (ha : η ≤ a) (hb : η ≤ b) :
    ‖renyiOverlap (boxFamily (phaseVector N L₀ (kappa η) η s σ) (box L)) (leftHalf L)
        (lowerRightQuarter L) (upperRightQuarter L) a b‖ ≤
      (1 + L) * (2 : ℝ) ^ (-(kappa η * L * (1 + a + b) / 10)) := by
  have ha0 : 0 < a := hη.trans_le ha
  have hb0 : 0 < b := hη.trans_le hb
  have hk := kappa_mul_le hη ha hb
  rw [boxFamily_box, phaseVector]
  split_ifs with hLL
  · have hQ : branchTotal (kappa η) L (gridFamily η L) ≤ 1 :=
      ((branchTotal_le_pow (kappa_pos hη).le (card_gridFamily_le η L)).trans
        (hL₀ L hLL)).trans (by norm_num)
    have hG0 : ∀ g ∈ gridFamily η L, 0 ≤ g.1 ∧ 0 ≤ g.2 := fun g hg =>
      ⟨hη.le.trans (mem_gridPoints_ge hg).1, hη.le.trans (mem_gridPoints_ge hg).2⟩
    rw [renyiOverlap_superposedVector hN1 hL (card_gridFamily_le η L) hQ
      (kappa_pos hη).le (kappa_lt_one hη).le hG0 (hs L) ha0 hb0]
    exact norm_branchSum_le (x := (a, b)) (kappa_pos hη).le (card_gridFamily_le η L) hQ
      (fun g hg => norm_markedOverlap_pow_le ha0.le hb0.le (hs L g hg).1 (hs L g hg).2 _ _)
      ha0.le hb0.le hk
  · rw [renyiOverlap_eq_replicaOverlap, replicaOverlap_referenceVector hN1 hL,
      Complex.norm_real, half_rpow_mul_pow,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le]
    have h1 := two_rpow_le_of_kappa L ha0.le hb0.le hk
    have h2 : 0 ≤ (2 : ℝ) ^ (-(kappa η * L * (1 + a + b) / 10)) :=
      (Real.rpow_pos_of_pos (by norm_num) _).le
    have h3 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith

theorem admissibility_family {η : ℝ} (hη : 0 < η) {N L₀ : ℕ} (hN1 : 1 ≤ N) {s : ℝ × ℝ → ℝ}
    {σ : ℝ × ℝ → Bool}
    (hL₀ : ∀ L, L₀ ≤ L → (L : ℝ) * ((2 : ℝ) ^ (-(kappa η / 10))) ^ L ≤ 1 / 4096)
    (hs : ∀ L, ∀ g ∈ gridFamily η L, s g ∈ Set.Icc (0 : ℝ) 1) (L : ℕ) (B C D : Finset Site)
    (hC : C ⊆ box L) (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) (ℓ : ℝ)
    (hℓ : 0 ≤ ℓ) (hdist : ∀ x ∈ C, ∀ y ∈ box L \ (B ∪ C ∪ D), ℓ ≤ latticeDist x y) :
    0 ≤ a1Defect (boxFamily (fun L => referenceVector L N) (box L)) B C D ∧
      a1Defect (boxFamily (fun L => referenceVector L N) (box L)) B C D ≤
        4 * Real.exp 2 * C.card * Real.exp (-ℓ) ∧
      0 ≤ a1Defect (boxFamily (phaseVector N L₀ (kappa η) η s σ) (box L)) B C D ∧
      a1Defect (boxFamily (phaseVector N L₀ (kappa η) η s σ) (box L)) B C D ≤
        (4 * Real.exp 2 * C.card + admissibilityConstantOf (2 * N) η) *
          Real.exp (-admissibilityRate η * ℓ) := by
  have hrate1 := admissibilityRate_le_one hη
  simp only [boxFamily_box]
  have hq0 : 0 < (2 : ℝ) ^ (-(kappa η / 80)) := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : (2 : ℝ) ^ (-(kappa η / 80)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [kappa_pos hη])
  have hq8 : ((2 : ℝ) ^ (-(kappa η / 80))) ^ 8 = (2 : ℝ) ^ (-(kappa η / 10)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hrate : -(-Real.log ((2 : ℝ) ^ (-(kappa η / 80))) / 200) = -admissibilityRate η := by
    rw [Real.log_rpow (by norm_num), admissibilityRate]
    ring
  have hC0 : 0 ≤ admissibilityConstantOf (2 * N) η := by
    unfold admissibilityConstantOf
    exact mul_nonneg (by positivity)
      (le_ciSup_of_le (tendsto_pow_mul_pow_zero 3 hq0.le hq1).bddAbove_range 0 (by norm_num))
  have hR0 := a1Defect_nonneg (referenceVector L N) hBC hBD hCD
  have hR := a1Defect_referenceVector_le_exp (L := L) (N := N) hBC hBD hCD
    zero_le_one hℓ hdist
  rw [mul_one, neg_one_mul] at hR
  have hE : Real.exp (-ℓ) ≤ Real.exp (-admissibilityRate η * ℓ) :=
    Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hrate1 hℓ])
  have hRE : 4 * Real.exp 2 * C.card * Real.exp (-ℓ) ≤
      4 * Real.exp 2 * C.card * Real.exp (-admissibilityRate η * ℓ) :=
    mul_le_mul_of_nonneg_left hE (by positivity)
  have hE0 := (Real.exp_pos (-admissibilityRate η * ℓ)).le
  refine ⟨hR0, hR, ?_⟩
  rw [phaseVector]
  split_ifs with hLL
  · have hQ0 := branchTotal_nonneg (kappa η) L (gridFamily η L)
    have hQ1 : branchTotal (kappa η) L (gridFamily η L) ≤ 1 / 4096 :=
      (branchTotal_le_pow (kappa_pos hη).le (card_gridFamily_le η L)).trans (hL₀ L hLL)
    have hΨ1 := star_superposedVector_dotProduct (σ := σ) hN1
      (card_gridFamily_le η L) (hQ1.trans (by norm_num)) (hs L)
    have hR1 : star (referenceVector L N) ⬝ᵥ referenceVector L N = 1 :=
      star_dotProduct_referenceVector
    set t := Real.sqrt (2 * branchTotal (kappa η) L (gridFamily η L))
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = 2 * branchTotal (kappa η) L (gridFamily η L) := Real.sq_sqrt (by linarith)
    have hsum : ∑ c, ‖referenceVector L N c -
        superposedVector L N (kappa η) (gridFamily η L) s σ c‖ ^ 2 ≤ t ^ 2 := by
      rw [ht2]
      have h1 := sum_norm_sq_superposedVector_sub_le (σ := σ) hN1
        (card_gridFamily_le η L) (hQ1.trans (by norm_num)) (hs L)
      have e : ∑ c, ‖referenceVector L N c -
          superposedVector L N (kappa η) (gridFamily η L) s σ c‖ ^ 2 =
          ∑ c, ‖superposedVector L N (kappa η) (gridFamily η L) s σ c -
            referenceVector L N c‖ ^ 2 :=
        Finset.sum_congr rfl fun c _ => by rw [norm_sub_rev]
      rw [e]
      exact h1
    have htL : t ^ 2 ≤ 4 * L * (((2 : ℝ) ^ (-(kappa η / 80))) ^ 8) ^ L := by
      rw [ht2, hq8]
      have hQr := branchTotal_le_pow (kappa_pos hη).le (card_gridFamily_le η L)
      have : 0 ≤ (L : ℝ) * ((2 : ℝ) ^ (-(kappa η / 10))) ^ L := by positivity
      linarith
    have ht1 : 2 * t ≤ Real.exp (-1) := by
      have h1 : t ≤ 1 / 32 := by
        have := Real.sqrt_le_sqrt (show 2 * branchTotal (kappa η) L (gridFamily η L) ≤
          (1 / 32) ^ 2 by linarith)
        rwa [Real.sqrt_sq (by norm_num)] at this
      linarith [exp_neg_one_ge]
    have hpert := defect_perturbation_explicit (2 * N) hq0 hq1 L _ _ hR1 hΨ1 t ht0
      hsum htL ht1 B C D hC hBC hBD hCD ℓ hdist
    rw [hrate] at hpert
    unfold admissibilityConstantOf
    exact ⟨a1Defect_nonneg _ hBC hBD hCD, by linarith⟩
  · exact ⟨hR0, by linarith [mul_nonneg hC0 hE0]⟩

theorem cor_distance_to_reference_general {η : ℝ} (hη : 0 < η) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : ∀ a b : ℝ, η ≤ a → η ≤ b → Real.pi < N * Complex.arg (cubeRootOverlap a b))
    {f : ℝ × ℝ → ℂ} (hf : ContinuousOn f (Set.Ici η ×ˢ Set.Ici η))
    (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) :
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration (2 * N) Λ → ℂ,
      PhaseFamilies (2 * N) η f Ref Ψ ∧
      ∀ L : ℕ, ∑ c, ‖Ψ (box L) c - Ref (box L) c‖ ^ 2 ≤
        2 * L * (2 : ℝ) ^ (-(kappa η * L / 10)) := by
  obtain ⟨L₀, s, σ, -, hL₀, hs, h⟩ := explicit_families hη hN1 hN hf hf1
  exact ⟨_, _, h, distance_family hη hN1 hL₀ hs⟩

theorem cor_overlap_small_general {η : ℝ} (hη : 0 < η) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : ∀ a b : ℝ, η ≤ a → η ≤ b → Real.pi < N * Complex.arg (cubeRootOverlap a b))
    {f : ℝ × ℝ → ℂ} (hf : ContinuousOn f (Set.Ici η ×ˢ Set.Ici η))
    (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) :
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration (2 * N) Λ → ℂ,
      PhaseFamilies (2 * N) η f Ref Ψ ∧
      ∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, η ≤ a → η ≤ b →
        ‖renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L) (upperRightQuarter L) a b‖ ≤
          (1 + L) * (2 : ℝ) ^ (-(kappa η * L * (1 + a + b) / 10)) := by
  obtain ⟨L₀, s, σ, -, hL₀, hs, h⟩ := explicit_families hη hN1 hN hf hf1
  exact ⟨_, _, h, overlap_family hη hN1 hL₀ hs⟩

theorem cor_admissibility_rate_general {η : ℝ} (hη : 0 < η) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : ∀ a b : ℝ, η ≤ a → η ≤ b → Real.pi < N * Complex.arg (cubeRootOverlap a b))
    {f : ℝ × ℝ → ℂ} (hf : ContinuousOn f (Set.Ici η ×ˢ Set.Ici η))
    (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) :
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration (2 * N) Λ → ℂ,
      PhaseFamilies (2 * N) η f Ref Ψ ∧
      ∀ L : ℕ, ∀ B C D : Finset Site, C ⊆ box L → Disjoint B C → Disjoint B D →
        Disjoint C D → ∀ ℓ : ℝ, 0 ≤ ℓ →
        (∀ x ∈ C, ∀ y ∈ box L \ (B ∪ C ∪ D), ℓ ≤ latticeDist x y) →
        0 ≤ a1Defect (Ref (box L)) B C D ∧
        a1Defect (Ref (box L)) B C D ≤ 4 * Real.exp 2 * C.card * Real.exp (-ℓ) ∧
        0 ≤ a1Defect (Ψ (box L)) B C D ∧
        a1Defect (Ψ (box L)) B C D ≤
          (4 * Real.exp 2 * C.card + admissibilityConstantOf (2 * N) η) *
            Real.exp (-admissibilityRate η * ℓ) := by
  obtain ⟨L₀, s, σ, -, hL₀, hs, h⟩ := explicit_families hη hN1 hN hf hf1
  exact ⟨_, _, h, admissibility_family hη hN1 hL₀ hs⟩

theorem cor_joint_families {η : ℝ} (hη : 0 < η) :
    ∃ Ref : ∀ Λ : Finset Site, Configuration (qubitsPerSite η) Λ → ℂ,
      ∀ f : ℝ × ℝ → ℂ, ContinuousOn f (Set.Ici η ×ˢ Set.Ici η) →
        (∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) →
        ∃ Ψ : ∀ Λ : Finset Site, Configuration (qubitsPerSite η) Λ → ℂ,
          PhaseFamilies (qubitsPerSite η) η f Ref Ψ ∧
          (∀ L : ℕ, ∑ c, ‖Ψ (box L) c - Ref (box L) c‖ ^ 2 ≤
            2 * L * (2 : ℝ) ^ (-(kappa η * L / 10))) ∧
          (∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, η ≤ a → η ≤ b →
            ‖renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
                (upperRightQuarter L) a b‖ ≤
              (1 + L) * (2 : ℝ) ^ (-(kappa η * L * (1 + a + b) / 10))) ∧
          ∀ L : ℕ, ∀ B C D : Finset Site, C ⊆ box L → Disjoint B C → Disjoint B D →
            Disjoint C D → ∀ ℓ : ℝ, 0 ≤ ℓ →
            (∀ x ∈ C, ∀ y ∈ box L \ (B ∪ C ∪ D), ℓ ≤ latticeDist x y) →
            0 ≤ a1Defect (Ref (box L)) B C D ∧
            a1Defect (Ref (box L)) B C D ≤ 4 * Real.exp 2 * C.card * Real.exp (-ℓ) ∧
            0 ≤ a1Defect (Ψ (box L)) B C D ∧
            a1Defect (Ψ (box L)) B C D ≤
              (4 * Real.exp 2 * C.card + admissibilityConstant η) *
                Real.exp (-admissibilityRate η * ℓ) := by
  have hconst : admissibilityConstant η = admissibilityConstantOf (2 * blockCount η) η := by
    rw [admissibilityConstant_eq, qubitsPerSite_eq_blockCount]
  rw [hconst, qubitsPerSite_eq_blockCount]
  refine ⟨boxFamily fun L => referenceVector L (blockCount η), fun f hf hf1 => ?_⟩
  obtain ⟨L₀, s, σ, -, hL₀, hs, h⟩ := explicit_families_qubitsPerSite hη hf hf1
  exact ⟨_, h, distance_family hη (one_le_blockCount η) hL₀ hs,
    overlap_family hη (one_le_blockCount η) hL₀ hs,
    admissibility_family hη (one_le_blockCount η) hL₀ hs⟩

theorem norm_branchSum_le_profile {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) {L : ℕ}
    {G : Finset (ℝ × ℝ)} (hG : G.card ≤ L) (hG0 : ∀ g ∈ G, 0 ≤ g.1 ∧ 0 ≤ g.2)
    (hQ : branchTotal κ L G ≤ 1) {W : ℝ × ℝ → ℝ × ℝ → ℂ} {x : ℝ × ℝ}
    (hW : ∀ g ∈ G, ‖W g x‖ ≤ 1) (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2)
    (hκx : κ ≤ (x.1 + x.2) / (1 + x.1 + x.2)) :
    ‖branchSum κ L G W x‖ ≤ (1 + L * (2 : ℝ) ^ (x.1 + x.2)) * (2 : ℝ) ^ (-(L * (1 + x.1 + x.2) *
      exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)))) := by
  have hd : 0 < 1 + x.1 + x.2 := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hQ0 := branchTotal_nonneg κ L G
  have hE0 : 0 ≤ (2 : ℝ) ^ (-(L * (1 + x.1 + x.2) *
      exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)))) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have hP0 : 0 ≤ (2 : ℝ) ^ (x.1 + x.2) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have href : |referenceCoefficient κ L G x| ≤ (2 : ℝ) ^ (-(L * (1 + x.1 + x.2) *
      exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)))) := by
    refine (referenceCoefficient_le hκ0 hκ1 L G hx1 hx2 hκx hQ0 hQ).trans
      (two_rpow_le_two_rpow ?_)
    have : 0 ≤ (L : ℝ) * (1 + x.1 + x.2) * (7 * κ / 10) :=
      mul_nonneg (mul_nonneg hL0 hd.le) (by linarith)
    nlinarith
  have hbr : ∀ g ∈ G, ‖(branchCoefficient κ L g x : ℂ) * W g x‖ ≤
      (2 : ℝ) ^ (x.1 + x.2) * (2 : ℝ) ^ (-(L * (1 + x.1 + x.2) *
        exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)))) := by
    intro g hg
    have hb0 : 0 ≤ branchCoefficient κ L g x := by
      rw [branchCoefficient_eq]
      exact (Real.rpow_pos_of_pos (by norm_num) _).le
    have hb : branchCoefficient κ L g x ≤ (2 : ℝ) ^ (x.1 + x.2) * (2 : ℝ) ^ (-(L *
        (1 + x.1 + x.2) * exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)))) := by
      have hex := (exponent_le hκ0 L (hG0 g hg).1 (hG0 g hg).2 hx1 hx2).2
      have hD : 0 ≤ (L : ℝ) * (1 + x.1 + x.2) *
          (κ * ((x.1 / (1 + x.1 + x.2) - g.1 / (1 + g.1 + g.2)) ^ 2 +
            (x.2 / (1 + x.1 + x.2) - g.2 / (1 + g.1 + g.2)) ^ 2) / 20) :=
        mul_nonneg (mul_nonneg hL0 hd.le)
          (div_nonneg (mul_nonneg hκ0 (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num))
      have h := two_rpow_le_two_rpow (x := -(L * (1 + x.1 + x.2) * weightExponent κ g +
          (x.1 * ⌊L * leftBondFraction κ g⌋₊ + x.2 * ⌊L * rightBondFraction κ g⌋₊)))
        (y := (x.1 + x.2) + -(L * (1 + x.1 + x.2) *
          exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)))) (by nlinarith)
      rw [Real.rpow_add (by norm_num)] at h
      rw [branchCoefficient_eq]
      exact h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0]
    calc branchCoefficient κ L g x * ‖W g x‖ ≤ branchCoefficient κ L g x * 1 :=
          mul_le_mul_of_nonneg_left (hW g hg) hb0
      _ ≤ _ := by rw [mul_one]; exact hb
  have hsum : ‖∑ g ∈ G, (branchCoefficient κ L g x : ℂ) * W g x‖ ≤
      L * ((2 : ℝ) ^ (x.1 + x.2) * (2 : ℝ) ^ (-(L * (1 + x.1 + x.2) *
        exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2))))) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ hbr).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (mul_nonneg hP0 hE0)
  unfold branchSum
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  nlinarith

theorem overlap_family_profile {η : ℝ} (hη : 0 < η) {N L₀ : ℕ} (hN1 : 1 ≤ N)
    {s : ℝ × ℝ → ℝ} {σ : ℝ × ℝ → Bool}
    (hL₀ : ∀ L, L₀ ≤ L → (L : ℝ) * ((2 : ℝ) ^ (-(kappa η / 10))) ^ L ≤ 1 / 4096)
    (hs : ∀ L, ∀ g ∈ gridFamily η L, s g ∈ Set.Icc (0 : ℝ) 1) (L : ℕ) (hL : 1 ≤ L)
    (a b : ℝ) (ha : η ≤ a) (hb : η ≤ b) :
    ‖renyiOverlap (boxFamily (phaseVector N L₀ (kappa η) η s σ) (box L)) (leftHalf L)
        (lowerRightQuarter L) (upperRightQuarter L) a b‖ ≤
      (1 + L * (2 : ℝ) ^ (a + b)) * (2 : ℝ) ^ (-(L * (1 + a + b) *
        exponentProfile (kappa η) (a / (1 + a + b)) (b / (1 + a + b)))) := by
  have ha0 : 0 < a := hη.trans_le ha
  have hb0 : 0 < b := hη.trans_le hb
  have hκx := kappa_le hη ha hb
  have hd : 0 < 1 + a + b := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [boxFamily_box, phaseVector]
  split_ifs with hLL
  · have hQ : branchTotal (kappa η) L (gridFamily η L) ≤ 1 :=
      ((branchTotal_le_pow (kappa_pos hη).le (card_gridFamily_le η L)).trans
        (hL₀ L hLL)).trans (by norm_num)
    have hG0 : ∀ g ∈ gridFamily η L, 0 ≤ g.1 ∧ 0 ≤ g.2 := fun g hg =>
      ⟨hη.le.trans (mem_gridPoints_ge hg).1, hη.le.trans (mem_gridPoints_ge hg).2⟩
    rw [renyiOverlap_superposedVector hN1 hL (card_gridFamily_le η L) hQ
      (kappa_pos hη).le (kappa_lt_one hη).le hG0 (hs L) ha0 hb0]
    exact norm_branchSum_le_profile (x := (a, b)) (kappa_pos hη).le (kappa_lt_one hη).le
      (card_gridFamily_le η L) hG0 hQ
      (fun g hg => norm_markedOverlap_pow_le ha0.le hb0.le (hs L g hg).1 (hs L g hg).2 _ _)
      ha0.le hb0.le hκx
  · rw [renyiOverlap_eq_replicaOverlap, replicaOverlap_referenceVector hN1 hL,
      Complex.norm_real, half_rpow_mul_pow,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le]
    have hp1 : 0 ≤ a / (1 + a + b) := div_nonneg ha0.le hd.le
    have hp2 : 0 ≤ b / (1 + a + b) := div_nonneg hb0.le hd.le
    have hk : kappa η ≤ a / (1 + a + b) + b / (1 + a + b) := by rwa [← add_div]
    have hgap := reference_gap (kappa_pos hη).le (kappa_lt_one hη).le hp1 hp2 hk
    have hF : exponentProfile (kappa η) (a / (1 + a + b)) (b / (1 + a + b)) ≤
        a / (1 + a + b) + b / (1 + a + b) := by
      linarith [hgap.1, hgap.2, kappa_pos hη]
    have hσ : (1 + a + b) * (a / (1 + a + b) + b / (1 + a + b)) = a + b := by
      rw [← add_div, mul_div_assoc', mul_comm, mul_div_assoc, div_self hd.ne', mul_one]
    have h5 := mul_le_mul_of_nonneg_left hF (mul_nonneg hL0 hd.le)
    have hσL : (L : ℝ) * (1 + a + b) * (a / (1 + a + b) + b / (1 + a + b)) = (a + b) * L := by
      rw [mul_assoc, hσ, mul_comm]
    have h1 : (2 : ℝ) ^ (-((a + b) * L)) ≤ (2 : ℝ) ^ (-(L * (1 + a + b) *
        exponentProfile (kappa η) (a / (1 + a + b)) (b / (1 + a + b)))) :=
      two_rpow_le_two_rpow (by linarith)
    have hE0 : 0 ≤ (2 : ℝ) ^ (-(L * (1 + a + b) *
        exponentProfile (kappa η) (a / (1 + a + b)) (b / (1 + a + b)))) :=
      (Real.rpow_pos_of_pos (by norm_num) _).le
    have hP0 : 0 ≤ (L : ℝ) * (2 : ℝ) ^ (a + b) :=
      mul_nonneg hL0 (Real.rpow_pos_of_pos (by norm_num) _).le
    nlinarith

theorem cor_overlap_profile {η : ℝ} (hη : 0 < η) {f : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f (Set.Ici η ×ˢ Set.Ici η))
    (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) :
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration (qubitsPerSite η) Λ → ℂ,
      PhaseFamilies (qubitsPerSite η) η f Ref Ψ ∧
      ∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, η ≤ a → η ≤ b →
        ‖renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L) (upperRightQuarter L) a b‖ ≤
          (1 + L * (2 : ℝ) ^ (a + b)) * (2 : ℝ) ^ (-(L * (1 + a + b) *
            exponentProfile (kappa η) (a / (1 + a + b)) (b / (1 + a + b)))) := by
  rw [qubitsPerSite_eq_blockCount]
  obtain ⟨L₀, s, σ, -, hL₀, hs, h⟩ := explicit_families_qubitsPerSite hη hf hf1
  exact ⟨_, _, h, overlap_family_profile hη (one_le_blockCount η) hL₀ hs⟩

end P0040
