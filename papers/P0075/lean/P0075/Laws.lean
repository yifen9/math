module

public import P0075.Moments

public section

namespace P0075

open B0198 B0198.Arithmetic B0198.Twists NumberField Filter Topology

theorem cor_algebraic_law (𝒜 : RealizationClass) (w : RootNumbers)
    (hS : SemisimpleRealizationHypotheses 𝒜) (hprod : RootProduct w) (hgood : RootGood w)
    (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic]
    (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (hcov : Covers E S)
    (hΩ : Ω.Nonempty)
    (hpar : ∀ a, (-1 : ℤ) ^ rank (quadraticTwist E a) = w.global F (quadraticTwist E a)) :
    let U := localFamily S Ω
    let ρ := localProbability S Ω fun ξ => signAt w E S ξ = -1
    let r := fun a => rank (quadraticTwist E a)
    Tendsto (mass U fun a => 2 * (r a : ℤ) = 1 - (w.global F (quadraticTwist E a) : ℤ)) atTop
      (𝓝 1) ∧
    Tendsto (mass U fun a => w.global F (quadraticTwist E a) = -1) atTop (𝓝 ρ) ∧
    (∀ h : ℕ, 0 < h → Tendsto (moment U r h) atTop (𝓝 ρ)) ∧
    Tendsto (mass U fun a => r a = 0) atTop (𝓝 (1 - ρ)) ∧
    Tendsto (mass U fun a => r a = 1) atTop (𝓝 ρ) ∧
    Tendsto (mass U fun a => 2 ≤ r a) atTop (𝓝 0) := by
  intro U ρ r
  have hU : PositiveLowerDensity U := (localFamilyMass F S Ω hΩ).1
  have hvan : Vanishes U fun a => r a - 1 :=
    vanishes_of_density hU (vanishes_rank_sub_one thm_generating_classes hS E)
  have h2 : Tendsto (mass U fun a => 2 ≤ r a) atTop (𝓝 0) := by
    rw [mass_congr (P := fun a => 2 ≤ r a) (Q := fun a => r a - 1 ≠ 0) fun a => by omega]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hvan 1 one_pos)
      (mass_nonneg U _) (mass_le_moment _)
  have hw : Tendsto (mass U fun a => w.global F (quadraticTwist E a) = -1) atTop (𝓝 ρ) := by
    rw [mass_congr (P := fun a => w.global F (quadraticTwist E a) = -1)
      (Q := fun a => signAt w E S (localize S a) = -1) fun a => by
        rw [global_eq_signAt w hprod hgood E S hcov a]]
    exact (localFamilyMass F S Ω hΩ).2 _
  have h1 : Tendsto (mass U fun a => r a = 1) atTop (𝓝 ρ) := by
    refine tendsto_mass_of_le_add (fun a ha => ?_) (fun a ha => ?_) hw h2
    · by_cases h : r a ≤ 1
      · exact Or.inl ((rank_one_iff (hpar a) h).mp ha)
      · exact Or.inr (by omega)
    · by_cases h : r a ≤ 1
      · exact Or.inl ((rank_one_iff (hpar a) h).mpr ha)
      · exact Or.inr (by omega)
  have hmom : ∀ h : ℕ, 0 < h → Tendsto (moment U r h) atTop (𝓝 ρ) := by
    intro h hh
    have hup : Tendsto (fun X => mass U (fun a => r a = 1) X +
        2 ^ h * moment U (fun a => r a - 1) h X) atTop (𝓝 ρ) := by
      simpa using h1.add ((hvan h hh).const_mul (2 ^ h))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 hup (fun X => ?_) (fun X => ?_)
    · exact average_mono (fun a => indicator_le_pow (r a) h) X
    · change average U _ X ≤ average U _ X + 2 ^ h * average U _ X
      rw [← average_const_mul, ← average_add]
      exact average_mono (fun a => pow_le_indicator_add (r a) h hh) X
  have h0 : Tendsto (mass U fun a => r a = 0) atTop (𝓝 (1 - ρ)) := by
    have : ∀ᶠ X in atTop, 1 - (mass U (fun a => r a = 1) X + mass U (fun a => 2 ≤ r a) X) =
        mass U (fun a => r a = 0) X := by
      filter_upwards [eventually_card_pos hU] with X hX
      rw [mass_compl (fun a => r a = 0) X hX,
        ← mass_or (Q := fun a => r a = 1) (R := fun a => 2 ≤ r a) (fun a => by omega),
        congrFun (mass_congr (P := fun a => ¬r a = 0)
          (Q := fun a => r a = 1 ∨ 2 ≤ r a) fun a => by omega) X]
    refine Tendsto.congr' this ?_
    simpa using (h1.add h2).const_sub 1
  refine ⟨?_, hw, hmom, h0, h1, h2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h2.const_sub 1)
    tendsto_const_nhds ?_ (Eventually.of_forall fun X => mass_le_one _ _ _)
  filter_upwards [eventually_card_pos hU] with X hX
  have hc := mass_compl (fun a => 2 ≤ r a) X hX
  have hm := mass_mono (U := U) (P := fun a => ¬2 ≤ r a)
    (Q := fun a => 2 * (r a : ℤ) = 1 - (w.global F (quadraticTwist E a) : ℤ))
    (fun a ha => two_mul_rank_eq (hpar a) (by omega)) X
  linarith

theorem analyticRank_eq_rank (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) {F : Type} [Field F] [NumberField F] (E : WeierstrassCurve F)
    [E.IsElliptic] (a : SquareClass F) :
    analyticRank (quadraticTwist E a) = rank (quadraticTwist E a) := by
  have := isElliptic_quadraticTwist E a
  have hc := hE.centralOrder F (quadraticTwist E a)
  exact hc.2 _ (Classical.epsilon_spec hc.1)

theorem cor_real_moments_goldfeld (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F)
    [E.IsElliptic] (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (hcov : Covers E S)
    (hΩ : Ω.Nonempty) (t : ℝ) (ht : 0 < t) :
    Tendsto (average (localFamily S Ω) fun a => (rank (quadraticTwist E a) : ℝ) ^ t) atTop
      (𝓝 (localProbability S Ω fun ξ => signAt w E S ξ = -1)) ∧
    Tendsto (average (localFamily S Ω) fun a =>
      ((analyticRank (quadraticTwist E a)).toNat : ℝ) ^ t) atTop
      (𝓝 (localProbability S Ω fun ξ => signAt w E S ξ = -1)) := by
  obtain ⟨-, -, -, -, -, h1, -⟩ := thm_goldfeld_conjecture 𝒜 w hE F E S Ω hcov hΩ
  have hU := (cor_local_mass F S Ω hΩ).1
  have hvan : Vanishes (localFamily S Ω) fun a => rank (quadraticTwist E a) - 1 :=
    vanishes_of_density hU
      (vanishes_rank_sub_one thm_generating_classes hE.toSemisimpleRealizationHypotheses E)
  have hk : 0 < ⌈t⌉₊ := Nat.ceil_pos.2 ht
  have hr : Tendsto (average (localFamily S Ω) fun a => (rank (quadraticTwist E a) : ℝ) ^ t)
      atTop (𝓝 (localProbability S Ω fun ξ => signAt w E S ξ = -1)) := by
    have hup : Tendsto (fun X => mass (localFamily S Ω) (fun a => rank (quadraticTwist E a) = 1) X
        + 2 ^ ⌈t⌉₊ * moment (localFamily S Ω) (fun a => rank (quadraticTwist E a) - 1) ⌈t⌉₊ X)
        atTop (𝓝 (localProbability S Ω fun ξ => signAt w E S ξ = -1)) := by
      simpa using h1.add ((hvan ⌈t⌉₊ hk).const_mul (2 ^ ⌈t⌉₊))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 hup (fun X => ?_) (fun X => ?_)
    · refine average_mono (fun a => ?_) X
      rcases Classical.em (rank (quadraticTwist E a) = 1) with h | h
      · rw [indicator_of_true h, h, Nat.cast_one, Real.one_rpow]
      · rw [indicator_of_false h]
        exact Real.rpow_nonneg (Nat.cast_nonneg _) t
    · change average _ _ X ≤ average _ _ X + 2 ^ ⌈t⌉₊ * average _ _ X
      rw [← average_const_mul, ← average_add]
      exact average_mono (fun a => (rpow_le_pow_ceil _ ht).trans
        (pow_le_indicator_add _ ⌈t⌉₊ hk)) X
  refine ⟨hr, ?_⟩
  have heq : (fun a => (((analyticRank (quadraticTwist E a)).toNat : ℕ) : ℝ) ^ t) =
      fun a => (rank (quadraticTwist E a) : ℝ) ^ t :=
    funext fun a => by rw [analyticRank_eq_rank 𝒜 w hE E a, ENat.toNat_natCast]
  rw [heq]
  exact hr

theorem tendsto_mass_exists {F : Type} [Field F] [NumberField F] {U : Set (SquareClass F)}
    {k : ℕ} (P : Fin k → SquareClass F → Prop)
    (h : ∀ i, Tendsto (mass U (P i)) atTop (𝓝 0)) :
    Tendsto (mass U fun a => ∃ i, P i a) atTop (𝓝 0) := by
  have hsum : Tendsto (fun X => ∑ i, mass U (P i) X) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => h i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (mass_nonneg U _) fun X => ?_
  calc mass U (fun a => ∃ i, P i a) X
      ≤ average U (fun a => ∑ i, B0198.Sums.indicator (P i a)) X :=
        average_mono (fun a => ?_) X
    _ = ∑ i, mass U (P i) X := average_sum U Finset.univ _ X
  show B0198.Sums.indicator (∃ i, P i a) ≤ ∑ i, B0198.Sums.indicator (P i a)
  by_cases hex : ∃ i, P i a
  · rw [indicator_of_true hex]
    obtain ⟨j, hj⟩ := hex
    calc (1 : ℝ) = B0198.Sums.indicator (P j a) := (indicator_of_true hj).symm
      _ ≤ ∑ i, B0198.Sums.indicator (P i a) :=
        Finset.single_le_sum (f := fun i => B0198.Sums.indicator (P i a))
          (fun i _ => indicator_nonneg _) (Finset.mem_univ j)
  · rw [indicator_of_false hex]
    exact Finset.sum_nonneg fun i _ => indicator_nonneg _

open scoped Classical in
theorem cor_joint_law (𝒜 : RealizationClass) (w : RootNumbers) (hE : ExternalTheorems 𝒜 w)
    (F : Type) [Field F] [NumberField F] {k : ℕ} (E : Fin k → WeierstrassCurve F)
    [∀ i, (E i).IsElliptic] (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S))
    (hcov : ∀ i, Covers (E i) S) (hΩ : Ω.Nonempty) (Q : Set (Fin k → ℕ)) :
    let ρ := localProbability S Ω fun ξ =>
      (fun i => if signAt w (E i) S ξ = -1 then 1 else 0) ∈ Q
    Tendsto (mass (localFamily S Ω) fun a => (fun i => rank (quadraticTwist (E i) a)) ∈ Q)
      atTop (𝓝 ρ) ∧
    Tendsto (mass (localFamily S Ω) fun a =>
      (fun i => (analyticRank (quadraticTwist (E i) a)).toNat) ∈ Q) atTop (𝓝 ρ) := by
  intro ρ
  have hbad : Tendsto (mass (localFamily S Ω) fun a =>
      ∃ i, 2 ≤ rank (quadraticTwist (E i) a)) atTop (𝓝 0) :=
    tendsto_mass_exists _ fun i =>
      (thm_goldfeld_conjecture 𝒜 w hE F (E i) S Ω (hcov i) hΩ).2.2.2.2.2.2
  have hsig := (localFamilyMass F S Ω hΩ).2 fun ξ =>
    (fun i => if signAt w (E i) S ξ = -1 then 1 else 0) ∈ Q
  have hvec : ∀ a, (¬ ∃ i, 2 ≤ rank (quadraticTwist (E i) a)) →
      (fun i => rank (quadraticTwist (E i) a)) =
        fun i => if signAt w (E i) S (localize S a) = -1 then 1 else 0 := by
    intro a ha
    funext i
    have hle : rank (quadraticTwist (E i) a) ≤ 1 := by
      by_contra hc
      exact ha ⟨i, by omega⟩
    have hp : (-1 : ℤ) ^ rank (quadraticTwist (E i) a) =
        signAt w (E i) S (localize S a) := by
      have := isElliptic_quadraticTwist (E i) a
      rw [← global_eq_signAt w hE.rootProduct hE.rootGood (E i) S (hcov i) a]
      exact rank_parity w hE.shaFinite hE.pointParity _
    split_ifs with hs
    · exact (rank_one_iff hp hle).mpr hs
    · have := (rank_one_iff hp hle).not.mpr hs
      omega
  have hr : Tendsto (mass (localFamily S Ω) fun a =>
      (fun i => rank (quadraticTwist (E i) a)) ∈ Q) atTop (𝓝 ρ) := by
    refine tendsto_mass_of_le_add (fun a ha => ?_) (fun a ha => ?_) hsig hbad
    · by_cases hb : ∃ i, 2 ≤ rank (quadraticTwist (E i) a)
      · exact Or.inr hb
      · exact Or.inl (Eq.mp (congrArg (· ∈ Q) (hvec a hb)) ha)
    · by_cases hb : ∃ i, 2 ≤ rank (quadraticTwist (E i) a)
      · exact Or.inr hb
      · exact Or.inl (Eq.mpr (congrArg (· ∈ Q) (hvec a hb)) ha)
  refine ⟨hr, ?_⟩
  have heq : (fun a => (fun i => (analyticRank (quadraticTwist (E i) a)).toNat) ∈ Q) =
      fun a => (fun i => rank (quadraticTwist (E i) a)) ∈ Q :=
    funext fun a => by simp only [analyticRank_eq_rank 𝒜 w hE, ENat.toNat_natCast]
  rw [heq]
  exact hr

end P0075
