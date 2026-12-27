module

public import P0040.Families

@[expose] public section

namespace P0040

open B0122 B0122.Statements Matrix

noncomputable def admissibilityRate (η : ℝ) : ℝ := kappa η * Real.log 2 / 16000

noncomputable def admissibilityConstant (η : ℝ) : ℝ :=
  8 * (qubitsPerSite η * 10000 + 5) * ⨆ L : ℕ, (L : ℝ) ^ 3 * ((2 : ℝ) ^ (-(kappa η / 80))) ^ L

theorem defect_perturbation_explicit (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ)
    (ψ φ : Configuration k (box L) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1)
    (t : ℝ) (ht0 : 0 ≤ t) (hsum : ∑ c, ‖ψ c - φ c‖ ^ 2 ≤ t ^ 2)
    (htL : t ^ 2 ≤ 4 * L * (q ^ 8) ^ L) (ht1 : 2 * t ≤ Real.exp (-1))
    (B C D : Finset Site) (hC : C ⊆ box L) (hBC : Disjoint B C) (hBD : Disjoint B D)
    (hCD : Disjoint C D) (ℓ : ℝ)
    (hdist : ∀ x ∈ C, ∀ y ∈ box L \ (B ∪ C ∪ D), ℓ ≤ latticeDist x y) :
    a1Defect φ B C D ≤ a1Defect ψ B C D + 8 * (k * 10000 + 5) *
      (⨆ L : ℕ, (L : ℝ) ^ 3 * q ^ L) * Real.exp (-(-Real.log q / 200) * ℓ) := by
  have hq2 : 0 < q ^ 2 := pow_pos hq0 2
  have hbdd : BddAbove (Set.range fun L : ℕ => (L : ℝ) ^ 3 * q ^ L) :=
    (tendsto_pow_mul_pow_zero 3 hq0.le hq1).bddAbove_range
  have hC₀ : ∀ L : ℕ, (L : ℝ) ^ 3 * (q ^ 2) ^ L ≤ (⨆ L : ℕ, (L : ℝ) ^ 3 * q ^ L) * q ^ L :=
    fun L => by
      rw [← pow_mul, two_mul, pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_ciSup hbdd L) (pow_nonneg hq0.le L)
  have hC₀0 : 0 ≤ ⨆ L : ℕ, (L : ℝ) ^ 3 * q ^ L := le_ciSup_of_le hbdd 0 (by norm_num)
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have hpos : 0 ≤ 8 * (k * 10000 + 5) * (⨆ L : ℕ, (L : ℝ) ^ 3 * q ^ L) *
      Real.exp (-(-Real.log q / 200) * ℓ) :=
    mul_nonneg (mul_nonneg (by positivity) hC₀0) (Real.exp_pos _).le
  by_cases hCe : C = ∅
  · subst hCe
    rw [a1Defect_eq_zero_of_empty]
    have := a1Defect_nonneg ψ hBC hBD hCD
    linarith
  by_cases hEe : box L \ (B ∪ C ∪ D) = ∅
  · rw [a1Defect_eq_zero_of_cover φ hBC hBD hCD hEe]
    have := a1Defect_nonneg ψ hBC hBD hCD
    linarith
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hCe
  obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hEe
  have hLℓ : ℓ ≤ 200 * L := by
    have h1 := hdist x hx y hy
    have h2 := one_add_latticeDist_le (hC hx) (Finset.mem_sdiff.mp hy).1
    linarith
  have hs : 2 * Real.sqrt (∑ c, ‖ψ c - φ c‖ ^ 2) ≤ 2 * t := by
    have := Real.sqrt_le_sqrt hsum
    rw [Real.sqrt_sq ht0] at this
    linarith
  have hdiff := abs_le.mp (abs_a1Defect_sub_le hψ hφ B C D hs ht1)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast one_le_of_mem_box (hC hx)
  have he1 : Real.exp (-1) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    norm_num
  have hEB := entropyBound_le (k := k) (box L).card (by linarith : 0 ≤ 2 * t) (by linarith)
  rw [card_box] at hEB
  have hsq : Real.sqrt (2 * t) ≤ 2 * L * (q ^ 2) ^ L := by
    refine sqrt_le_of_sq_le_pow (by linarith) hLr (pow_nonneg hq2.le L) ?_
    have : ((q ^ 2) ^ L) ^ 4 = (q ^ 8) ^ L := by ring
    rw [this]
    nlinarith
  have hbound : 4 * entropyBound k (box L).card (2 * t) ≤
      8 * (k * 10000 + 5) * ((L : ℝ) ^ 3 * (q ^ 2) ^ L) := by
    have hρL : 0 ≤ (q ^ 2) ^ L := pow_nonneg hq2.le L
    calc 4 * entropyBound k (box L).card (2 * t)
        ≤ 4 * (((k : ℝ) * (10000 * (L : ℝ) ^ 2) + 5) * Real.sqrt (2 * t)) := by linarith
      _ ≤ 4 * (((k : ℝ) * (10000 * (L : ℝ) ^ 2) + 5) * (2 * L * (q ^ 2) ^ L)) := by gcongr
      _ ≤ 8 * (k * 10000 + 5) * ((L : ℝ) ^ 3 * (q ^ 2) ^ L) := by
        have : ((k : ℝ) * (10000 * (L : ℝ) ^ 2) + 5) * L ≤ (k * 10000 + 5) * (L : ℝ) ^ 3 := by
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hL3 : (L : ℝ) ≤ (L : ℝ) ^ 3 := le_self_pow₀ hLr (by norm_num)
          nlinarith
        have h5 := mul_le_mul_of_nonneg_right this hρL
        nlinarith
  have hexp : q ^ L ≤ Real.exp (-(-Real.log q / 200) * ℓ) := by
    rw [← Real.exp_log (pow_pos hq0 L), Real.log_pow, Real.exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hLℓ) (neg_nonneg.mpr hlog.le)]
  have h8 : (0 : ℝ) ≤ 8 * (k * 10000 + 5) := by positivity
  have hfin : 4 * entropyBound k (box L).card (2 * t) ≤ 8 * (k * 10000 + 5) *
      (⨆ L : ℕ, (L : ℝ) ^ 3 * q ^ L) * Real.exp (-(-Real.log q / 200) * ℓ) := by
    calc 4 * entropyBound k (box L).card (2 * t)
        ≤ 8 * (k * 10000 + 5) * ((L : ℝ) ^ 3 * (q ^ 2) ^ L) := hbound
      _ ≤ 8 * (k * 10000 + 5) * ((⨆ L : ℕ, (L : ℝ) ^ 3 * q ^ L) * q ^ L) :=
          mul_le_mul_of_nonneg_left (hC₀ L) h8
      _ ≤ 8 * (k * 10000 + 5) * ((⨆ L : ℕ, (L : ℝ) ^ 3 * q ^ L) *
          Real.exp (-(-Real.log q / 200) * ℓ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hC₀0) h8
      _ = _ := by ring
  linarith [hdiff.1]

theorem admissibilityRate_pos {η : ℝ} (hη : 0 < η) : 0 < admissibilityRate η := by
  have h1 := kappa_pos hη
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold admissibilityRate
  positivity

theorem admissibilityRate_le_one {η : ℝ} (hη : 0 < η) : admissibilityRate η ≤ 1 := by
  have h1 := kappa_lt_one hη
  have h0 := (kappa_pos hη).le
  have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h3 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  unfold admissibilityRate
  rw [div_le_one (by norm_num)]
  nlinarith

theorem cor_admissibility_rate {η : ℝ} (hη : 0 < η) {f : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f (Set.Ici η ×ˢ Set.Ici η))
    (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) :
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration (qubitsPerSite η) Λ → ℂ,
      PhaseFamilies (qubitsPerSite η) η f Ref Ψ ∧
      ∀ L : ℕ, ∀ B C D : Finset Site, C ⊆ box L → Disjoint B C → Disjoint B D →
        Disjoint C D → ∀ ℓ : ℝ, 0 ≤ ℓ →
        (∀ x ∈ C, ∀ y ∈ box L \ (B ∪ C ∪ D), ℓ ≤ latticeDist x y) →
        0 ≤ a1Defect (Ref (box L)) B C D ∧
        a1Defect (Ref (box L)) B C D ≤ 4 * Real.exp 2 * C.card * Real.exp (-ℓ) ∧
        0 ≤ a1Defect (Ψ (box L)) B C D ∧
        a1Defect (Ψ (box L)) B C D ≤
          (4 * Real.exp 2 * C.card + admissibilityConstant η) *
            Real.exp (-admissibilityRate η * ℓ) := by
  have hrate1 := admissibilityRate_le_one hη
  rw [qubitsPerSite_eq_blockCount]
  obtain ⟨L₀, s, σ, -, hL₀, hs, h⟩ := explicit_families_qubitsPerSite hη hf hf1
  refine ⟨_, _, h, fun L B C D hC hBC hBD hCD ℓ hℓ hdist => ?_⟩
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
  have hconst : admissibilityConstant η = 8 * (((2 * blockCount η : ℕ) : ℝ) * 10000 + 5) *
      ⨆ L : ℕ, (L : ℝ) ^ 3 * ((2 : ℝ) ^ (-(kappa η / 80))) ^ L := by
    rw [admissibilityConstant, qubitsPerSite_eq_blockCount]
  have hC0 : 0 ≤ admissibilityConstant η := by
    rw [hconst]
    exact mul_nonneg (by positivity)
      (le_ciSup_of_le (tendsto_pow_mul_pow_zero 3 hq0.le hq1).bddAbove_range 0 (by norm_num))
  have hR0 := a1Defect_nonneg (referenceVector L (blockCount η)) hBC hBD hCD
  have hR := a1Defect_referenceVector_le_exp (L := L) (N := blockCount η) hBC hBD hCD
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
    have hΨ1 := star_superposedVector_dotProduct (σ := σ) (one_le_blockCount η)
      (card_gridFamily_le η L) (hQ1.trans (by norm_num)) (hs L)
    have hR1 : star (referenceVector L (blockCount η)) ⬝ᵥ referenceVector L (blockCount η) = 1 :=
      star_dotProduct_referenceVector
    set t := Real.sqrt (2 * branchTotal (kappa η) L (gridFamily η L))
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = 2 * branchTotal (kappa η) L (gridFamily η L) := Real.sq_sqrt (by linarith)
    have hsum : ∑ c, ‖referenceVector L (blockCount η) c -
        superposedVector L (blockCount η) (kappa η) (gridFamily η L) s σ c‖ ^ 2 ≤ t ^ 2 := by
      rw [ht2]
      have h1 := sum_norm_sq_superposedVector_sub_le (σ := σ) (one_le_blockCount η)
        (card_gridFamily_le η L) (hQ1.trans (by norm_num)) (hs L)
      have e : ∑ c, ‖referenceVector L (blockCount η) c -
          superposedVector L (blockCount η) (kappa η) (gridFamily η L) s σ c‖ ^ 2 =
          ∑ c, ‖superposedVector L (blockCount η) (kappa η) (gridFamily η L) s σ c -
            referenceVector L (blockCount η) c‖ ^ 2 :=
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
    have hpert := defect_perturbation_explicit (2 * blockCount η) hq0 hq1 L _ _ hR1 hΨ1 t ht0
      hsum htL ht1 B C D hC hBC hBD hCD ℓ hdist
    rw [hrate] at hpert
    rw [hconst]
    exact ⟨a1Defect_nonneg _ hBC hBD hCD, by linarith⟩
  · exact ⟨hR0, by linarith [mul_nonneg hC0 hE0]⟩

end P0040
