module

public import P0075.Corollaries

public section

namespace P0075

open B0198 B0198.Arithmetic B0198.Twists NumberField Filter Topology

open scoped Classical in
theorem cor_generating_lists (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] {ι : Type} (s : Finset ι) (n : ι → ℕ)
    (ρ : ∀ i, Representation ℚ_[2] Gal(L/F) (Space (n i))) (S : ι → Finset (PrimeIdeal F))
    (C : ∀ i, LocalConditions L (ρ i)) (β : ∀ i, LinearMap.BilinForm ℚ_[2] (Space (n i)))
    (hcont : ∀ i ∈ s, Continuous (fun p : Gal(L/F) × Space (n i) => ρ i p.1 p.2))
    (hdy : ∀ i ∈ s, ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S i)
    (hss : ∀ i ∈ s, Semisimple (ρ i)) (hun : ∀ i ∈ s, UnramifiedOutside L (ρ i) (S i))
    (hnf : ∀ i ∈ s, NoFrobeniusSigns L (ρ i) (S i)) (hst : ∀ i ∈ s, Stable L (ρ i) (C i))
    (hne : ∀ i ∈ s, β i ≠ 0) (hsym : ∀ i ∈ s, ∀ x y, β i x y = β i y x)
    (hcyc : ∀ i ∈ s, IsCyclotomic L (ρ i) (β i))
    (hiso : ∀ i ∈ s, Isotropic L (ρ i) (S i) (C i) (β i))
    (U : Set (SquareClass F)) (hU : PositiveLowerDensity U) :
    (∀ h : ℕ, Tendsto (average U fun a => ∑ i ∈ s,
      if IsGenerating L (ρ i) (S i) (C i) a then
        (1 + (selmerRank L (ρ i) (S i) (C i) a : ℝ)) ^ h else 0) atTop (𝓝 0)) ∧
    Tendsto (mass U fun a => ∃ i ∈ s, IsGenerating L (ρ i) (S i) (C i) a) atTop (𝓝 0) := by
  have hi : ∀ i ∈ s, ∀ h : ℕ, Tendsto (average U fun a =>
      if IsGenerating L (ρ i) (S i) (C i) a then
        (1 + (selmerRank L (ρ i) (S i) (C i) a : ℝ)) ^ h else 0) atTop (𝓝 0) :=
    fun i hi h => tendsto_average_of_density hU (fun a => by split_ifs <;> positivity)
      ((thm_generating_classes F L (n i) (ρ i) (S i) (C i) (β i) (hcont i hi) (hdy i hi)
        (hss i hi) (hun i hi) (hnf i hi) (hst i hi) (hne i hi) (hsym i hi) (hcyc i hi)
        (hiso i hi)).2 h)
  have hsum : ∀ h : ℕ, Tendsto (average U fun a => ∑ i ∈ s,
      if IsGenerating L (ρ i) (S i) (C i) a then
        (1 + (selmerRank L (ρ i) (S i) (C i) a : ℝ)) ^ h else 0) atTop (𝓝 0) := by
    intro h
    rw [funext (average_sum U s _)]
    simpa using tendsto_finsetSum s fun i hi' => hi i hi' h
  refine ⟨hsum, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsum 0)
    (mass_nonneg U _) fun X => average_mono (fun a => ?_) X⟩
  show B0198.Sums.indicator (∃ i ∈ s, IsGenerating L (ρ i) (S i) (C i) a) ≤ ∑ i ∈ s,
    if IsGenerating L (ρ i) (S i) (C i) a then (1 + (selmerRank L (ρ i) (S i) (C i) a : ℝ)) ^ 0
      else 0
  by_cases hex : ∃ i ∈ s, IsGenerating L (ρ i) (S i) (C i) a
  · rw [indicator_of_true hex]
    obtain ⟨j, hj, hg⟩ := hex
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i =>
      if IsGenerating L (ρ i) (S i) (C i) a then
        (1 + (selmerRank L (ρ i) (S i) (C i) a : ℝ)) ^ 0 else 0)
      (fun i _ => by split_ifs <;> positivity) hj)
    simp [hg]
  · rw [indicator_of_false hex]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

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

open scoped Classical in
theorem cor_real_moments_generating (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (n : ℕ) (ρ : Representation ℚ_[2] Gal(L/F) (Space n))
    (S : Finset (PrimeIdeal F)) (C : LocalConditions L ρ) (β : LinearMap.BilinForm ℚ_[2] (Space n))
    (hcont : Continuous (fun p : Gal(L/F) × Space n => ρ p.1 p.2))
    (hdy : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S)
    (hss : Semisimple ρ) (hun : UnramifiedOutside L ρ S) (hnf : NoFrobeniusSigns L ρ S)
    (hst : Stable L ρ C) (hne : β ≠ 0) (hsym : ∀ x y, β x y = β y x)
    (hcyc : IsCyclotomic L ρ β) (hiso : Isotropic L ρ S C β)
    (U : Set (SquareClass F)) (hU : PositiveLowerDensity U) (t : ℝ) :
    Tendsto (average U fun a => if IsGenerating L ρ S C a then
      (1 + (selmerRank L ρ S C a : ℝ)) ^ t else 0) atTop (𝓝 0) := by
  have hG := (thm_generating_classes F L n ρ S C β hcont hdy hss hun hnf hst hne hsym hcyc
    hiso).2 ⌈t⌉₊
  refine tendsto_average_of_le (fun a => ?_) (fun a => ?_)
    (tendsto_average_of_density hU (fun a => by split_ifs <;> positivity) hG)
  · split_ifs
    · exact Real.rpow_nonneg (by positivity) t
    · exact le_rfl
  · split_ifs
    · rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil t)
    · exact le_rfl

open scoped Classical in
theorem cor_real_moments_minimal_rank (𝒜 : RealizationClass)
    (hA : SemisimpleAbelianHypotheses 𝒜) (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (k : ℕ) (A : Fin k → AbelianRealization F L)
    (U : Set (SquareClass F)) (hmem : ∀ i, A i ∈ 𝒜 F L) (hU : PositiveLowerDensity U)
    (t : ℝ) (ht : 0 < t) :
    Tendsto (average U fun a =>
      ((∑ i, ((A i).rankOver a - (A i).minimalRank) : ℕ) : ℝ) ^ t) atTop (𝓝 0) ∧
    Tendsto (average U fun a => ((∑ i,
      if Module.finrank ℚ (A i).Endomorphisms = 1 then (A i).selmerCorank a - 1 else 0 : ℕ) :
        ℝ) ^ t) atTop (𝓝 0) := by
  obtain ⟨h1, -, h2⟩ := thm_minimal_rank 𝒜 hA F L k A U hmem hU
  exact ⟨real_moments_vanish h1 t ht, real_moments_vanish h2 t ht⟩

theorem cor_real_moments_elliptic (𝒜 : RealizationClass) (hR : RealizationHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (E : WeierstrassCurve F) [E.IsElliptic] (U : Set (SquareClass F))
    (hU : PositiveLowerDensity U) (t : ℝ) (ht : 0 < t) :
    (ComplexMultiplication E →
      Tendsto (average U fun a => (rank (quadraticTwist E a) : ℝ) ^ t) atTop (𝓝 0) ∧
      (ComplexMultiplicationFieldAtTwo E → ∀ A ∈ 𝒜 F L, Realizes A E →
        Tendsto (average U fun a => (A.selmerCorank a : ℝ) ^ t) atTop (𝓝 0))) ∧
    (SemisimpleRealizationHypotheses 𝒜 →
      Tendsto (average U fun a => ((rank (quadraticTwist E a) - 1 : ℕ) : ℝ) ^ t) atTop
        (𝓝 0) ∧
      (¬ ComplexMultiplication E → ∀ A ∈ 𝒜 F L, Realizes A E →
        Tendsto (average U fun a => ((A.selmerCorank a - 1 : ℕ) : ℝ) ^ t) atTop (𝓝 0))) := by
  have h := thm_elliptic_minimal_rank 𝒜 hR F L E U hU
  refine ⟨fun hcm => ⟨real_moments_vanish (h.1 hcm).1 t ht, fun h2 A hA hAE =>
    real_moments_vanish ((h.1 hcm).2 h2 A hA hAE) t ht⟩, fun hS => ⟨real_moments_vanish
    (h.2 hS).1 t ht, fun hncm A hA hAE => real_moments_vanish ((h.2 hS).2 hncm A hA hAE) t ht⟩⟩

end P0075
