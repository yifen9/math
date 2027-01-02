module

public import P0075Discriminant.Theorems
public import B0198.Densities.Limits
public import B0198.Ranks.Elliptic
public import B0198.Ranks.Goldfeld
public import B0198.Signs.GlobalSign
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section

namespace P0075Discriminant

open B0198.Arithmetic B0198.Twists B0200 NumberField Filter Topology

theorem tendsto_average_transfer (F : Type) [Field F] [NumberField F]
    (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (hΩ : Ω.Nonempty)
    {f : SquareClass F → ℝ} {L : ℝ}
    (h : Tendsto (average (localFamily S Ω) f) atTop (𝓝 L)) :
    Tendsto (averageBy (fun a : SquareClass F => relativeDiscriminantNorm a)
      (localFamily S Ω \ {1}) f) atTop (𝓝 L) ∧
    Tendsto (averageBy (fun a : SquareClass F => (discr (quadraticExtension a)).natAbs)
      (localFamily S Ω \ {1}) f) atTop (𝓝 L) := by
  have h' : Tendsto (averageBy (fun a : SquareClass F => relativeDiscriminantNorm a)
      (localFamily S Ω) f) atTop (𝓝 L) := h.congr fun X =>
    ((cor_norm_samples F (localFamily S Ω) f (fun _ => True) (fun _ => 0) 0 X).2.1).symm
  have h1 := tendsto_averageBy_localFamily_diff F S Ω hΩ h'
  have hV : ∀ a ∈ localFamily S Ω \ {1}, a ≠ 1 := fun _ ha => ha.2
  exact ⟨h1, tendsto_averageBy_discr hV h1⟩

theorem rpow_le_pow_ceil (r : ℕ) {t : ℝ} (ht : 0 < t) : (r : ℝ) ^ t ≤ (r : ℝ) ^ ⌈t⌉₊ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.cast_zero, Real.zero_rpow ht.ne']
    positivity
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) (Nat.le_ceil t)

theorem cor_real_moments_goldfeld (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F)
    [E.IsElliptic] (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (hcov : Covers E S)
    (hΩ : Ω.Nonempty) (t : ℝ) (ht : 0 < t) :
    Tendsto (average (localFamily S Ω) fun a => (rank (quadraticTwist E a) : ℝ) ^ t) atTop
      (𝓝 (localProbability S Ω fun ξ => signAt w E S ξ = -1)) ∧
    Tendsto (average (localFamily S Ω) fun a =>
      ((analyticRank (quadraticTwist E a)).toNat : ℝ) ^ t) atTop
      (𝓝 (localProbability S Ω fun ξ => signAt w E S ξ = -1)) := by
  obtain ⟨-, -, -, -, -, h1, -⟩ := B0198.goldfeld_conjecture 𝒜 w hE F E S Ω hcov hΩ
  have hU := (localFamilyMass F S Ω hΩ).1
  have hvan : Vanishes (localFamily S Ω) fun a => rank (quadraticTwist E a) - 1 :=
    vanishes_of_density hU
      (vanishes_rank_sub_one B0198.generating_classes hE.toSemisimpleRealizationHypotheses E)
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

theorem cor_real_moments_discriminant (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F)
    [E.IsElliptic] (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (hcov : Covers E S)
    (hΩ : Ω.Nonempty) (t : ℝ) (ht : 0 < t) :
    let ρ := localProbability S Ω fun ξ => signAt w E S ξ = -1
    let U := localFamily S Ω \ {1}
    let N := fun a : SquareClass F => relativeDiscriminantNorm a
    let H := fun a : SquareClass F => (discr (quadraticExtension a)).natAbs
    Tendsto (averageBy N U fun a => (rank (quadraticTwist E a) : ℝ) ^ t) atTop (𝓝 ρ) ∧
    Tendsto (averageBy N U fun a => ((analyticRank (quadraticTwist E a)).toNat : ℝ) ^ t) atTop
      (𝓝 ρ) ∧
    Tendsto (averageBy H U fun a => (rank (quadraticTwist E a) : ℝ) ^ t) atTop (𝓝 ρ) ∧
    Tendsto (averageBy H U fun a => ((analyticRank (quadraticTwist E a)).toNat : ℝ) ^ t) atTop
      (𝓝 ρ) := by
  intro ρ U N H
  obtain ⟨h1, h2⟩ := cor_real_moments_goldfeld 𝒜 w hE F E S Ω hcov hΩ t ht
  have T1 := tendsto_average_transfer F S Ω hΩ h1
  have T2 := tendsto_average_transfer F S Ω hΩ h2
  exact ⟨T1.1, T2.1, T1.2, T2.2⟩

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
      (B0198.goldfeld_conjecture 𝒜 w hE F (E i) S Ω (hcov i) hΩ).2.2.2.2.2.2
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

open scoped Classical in
theorem cor_joint_law_discriminant (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (F : Type) [Field F] [NumberField F] {k : ℕ}
    (E : Fin k → WeierstrassCurve F) [∀ i, (E i).IsElliptic] (S : Finset (PrimeIdeal F))
    (Ω : Set (LocalClasses S)) (hcov : ∀ i, Covers (E i) S) (hΩ : Ω.Nonempty)
    (Q : Set (Fin k → ℕ)) :
    let ρ := localProbability S Ω fun ξ =>
      (fun i => if signAt w (E i) S ξ = -1 then 1 else 0) ∈ Q
    let U := localFamily S Ω \ {1}
    let N := fun a : SquareClass F => relativeDiscriminantNorm a
    let H := fun a : SquareClass F => (discr (quadraticExtension a)).natAbs
    Tendsto (massBy N U fun a => (fun i => rank (quadraticTwist (E i) a)) ∈ Q) atTop (𝓝 ρ) ∧
    Tendsto (massBy N U fun a => (fun i => (analyticRank (quadraticTwist (E i) a)).toNat) ∈ Q)
      atTop (𝓝 ρ) ∧
    Tendsto (massBy H U fun a => (fun i => rank (quadraticTwist (E i) a)) ∈ Q) atTop (𝓝 ρ) ∧
    Tendsto (massBy H U fun a => (fun i => (analyticRank (quadraticTwist (E i) a)).toNat) ∈ Q)
      atTop (𝓝 ρ) := by
  intro ρ U N H
  obtain ⟨h1, h2⟩ := cor_joint_law 𝒜 w hE F E S Ω hcov hΩ Q
  have T1 := tendsto_average_transfer F S Ω hΩ (f := fun a =>
    B0198.Sums.indicator ((fun i => rank (quadraticTwist (E i) a)) ∈ Q)) h1
  have T2 := tendsto_average_transfer F S Ω hΩ (f := fun a =>
    B0198.Sums.indicator ((fun i => (analyticRank (quadraticTwist (E i) a)).toNat) ∈ Q)) h2
  exact ⟨T1.1, T2.1, T1.2, T2.2⟩

theorem local_average {F : Type} [Field F] [NumberField F] (S : Finset (PrimeIdeal F))
    (Ω : Set (LocalClasses S)) (hΩ : Ω.Nonempty) (g : LocalClasses S → ℝ) :
    Tendsto (average (localFamily S Ω) fun a => g (localize S a)) atTop
      (𝓝 ((∑ᶠ ξ ∈ Ω, localWeight S ξ * g ξ) / ∑ᶠ ξ ∈ Ω, localWeight S ξ)) := by
  classical
  have : Finite (LocalClasses S) := ((localMass F).2 S).1
  have := Fintype.ofFinite (LocalClasses S)
  have hsplit : (average (localFamily S Ω) fun a => g (localize S a)) =
      fun X => ∑ ξ, g ξ * mass (localFamily S Ω) (fun a => localize S a = ξ) X := by
    funext X
    calc average (localFamily S Ω) (fun a => g (localize S a)) X
        = average (localFamily S Ω)
            (fun a => ∑ ξ, g ξ * B0198.Sums.indicator (localize S a = ξ)) X := by
          refine congrArg (fun f => average (localFamily S Ω) f X) (funext fun a => ?_)
          rw [Finset.sum_eq_single (localize S a)
            (fun b _ hb => by rw [indicator_of_false (Ne.symm hb), mul_zero])
            (fun h => absurd (Finset.mem_univ _) h), indicator_of_true rfl, mul_one]
      _ = ∑ ξ, average (localFamily S Ω)
            (fun a => g ξ * B0198.Sums.indicator (localize S a = ξ)) X :=
          average_sum _ _ _ X
      _ = ∑ ξ, g ξ * mass (localFamily S Ω) (fun a => localize S a = ξ) X := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [average_const_mul]
          rfl
  have hlim : Tendsto (fun X => ∑ ξ, g ξ * mass (localFamily S Ω) (fun a => localize S a = ξ) X)
      atTop (𝓝 (∑ ξ, g ξ * localProbability S Ω (· = ξ))) :=
    tendsto_finsetSum _ fun ξ _ => ((localFamilyMass F S Ω hΩ).2 (· = ξ)).const_mul (g ξ)
  have heq : ∑ ξ, g ξ * localProbability S Ω (· = ξ) =
      (∑ᶠ ξ ∈ Ω, localWeight S ξ * g ξ) / ∑ᶠ ξ ∈ Ω, localWeight S ξ := by
    unfold localProbability
    simp only [finsum_eq_sum_of_fintype, finsum_eq_if]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.sum_eq_single ξ (fun b _ hb => by simp [hb])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hξ : ξ ∈ Ω
    · rw [ite_eq_left (show ξ ∈ Ω ∩ {x | x = ξ} by simp [hξ]), ite_eq_left hξ]
      ring
    · rw [ite_eq_right (show ξ ∉ Ω ∩ {x | x = ξ} by simp [hξ]), ite_eq_right hξ]
      ring
  rw [hsplit, ← heq]
  exact hlim

theorem prod_pow_sub_le {k : ℕ} (m h : Fin k → ℕ) :
    |∏ i, (m i : ℝ) ^ h i - ∏ i, ((1 - (-1 : ℝ) ^ m i) / 2) ^ h i| ≤
      ((2 : ℝ) ^ (∑ i, h i) + 1) * (k : ℝ) ^ (∑ i, h i) *
        ∑ i, ((m i - 1 : ℕ) : ℝ) ^ (∑ i, h i + 1) := by
  set H := ∑ i, h i
  have hq : ∀ n : ℕ, (1 - (-1 : ℝ) ^ n) / 2 = if Even n then 0 else 1 := by
    intro n
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow, ite_eq_left he]
      ring
    · rw [ho.neg_one_pow, ite_eq_right (Nat.not_even_iff_odd.2 ho)]
      ring
  have hq0 : ∀ n : ℕ, 0 ≤ (1 - (-1 : ℝ) ^ n) / 2 := fun n => by
    rw [hq]
    split_ifs <;> norm_num
  have hq1 : ∀ n : ℕ, (1 - (-1 : ℝ) ^ n) / 2 ≤ 1 := fun n => by
    rw [hq]
    split_ifs <;> norm_num
  have hs0 : 0 ≤ ∑ i, ((m i - 1 : ℕ) : ℝ) ^ (H + 1) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hC0 : 0 ≤ ((2 : ℝ) ^ H + 1) * (k : ℝ) ^ H := by positivity
  by_cases hall : ∀ i, m i ≤ 1
  · have heq : ∀ i, (m i : ℝ) = (1 - (-1 : ℝ) ^ m i) / 2 := by
      intro i
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hall i) with h0 | h1
      · rw [h0]
        norm_num
      · rw [h1]
        norm_num
    have hprod : ∏ i, (m i : ℝ) ^ h i = ∏ i, ((1 - (-1 : ℝ) ^ m i) / 2) ^ h i :=
      Finset.prod_congr rfl fun i _ => by rw [heq i]
    rw [hprod, sub_self, abs_zero]
    exact mul_nonneg hC0 hs0
  obtain ⟨j, hj⟩ := not_forall.1 hall
  have hsum : ∀ i, ((m i - 1 : ℕ) : ℝ) ≤ ∑ l, ((m l - 1 : ℕ) : ℝ) := fun i =>
    Finset.single_le_sum (f := fun l => ((m l - 1 : ℕ) : ℝ)) (fun l _ => by positivity)
      (Finset.mem_univ i)
  set T := ∑ l, ((m l - 1 : ℕ) : ℝ)
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ ((m j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m j - 1)
    exact this.trans (hsum j)
  have hmle : ∀ i, (m i : ℝ) ≤ 1 + T := by
    intro i
    have h1 : (m i : ℝ) ≤ 1 + ((m i - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m i ≤ 1 + (m i - 1))
    linarith [hsum i]
  have ha : ∏ i, (m i : ℝ) ^ h i ≤ (2 : ℝ) ^ H * T ^ (H + 1) := by
    calc ∏ i, (m i : ℝ) ^ h i ≤ ∏ i, (1 + T) ^ h i :=
          Finset.prod_le_prod₀ (fun i _ => by positivity)
            (fun i _ => pow_le_pow_left₀ (by positivity) (hmle i) _)
      _ = (1 + T) ^ H := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ (2 * T) ^ H := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = 2 ^ H * T ^ H := mul_pow _ _ _
      _ ≤ 2 ^ H * T ^ (H + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (Nat.le_succ H)) (by positivity)
  have hb0 : 0 ≤ ∏ i, ((1 - (-1 : ℝ) ^ m i) / 2) ^ h i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (hq0 _) _
  have hb1 : ∏ i, ((1 - (-1 : ℝ) ^ m i) / 2) ^ h i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (hq0 _) _) fun i _ => pow_le_one₀ (hq0 _) (hq1 _)
  have hTp : 1 ≤ T ^ (H + 1) := one_le_pow₀ hT1
  have hjen : T ^ (H + 1) ≤ (k : ℝ) ^ H * ∑ i, ((m i - 1 : ℕ) : ℝ) ^ (H + 1) := by
    have := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun l => ((m l - 1 : ℕ) : ℝ))
      (fun l _ => by positivity) H
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have ha0 : 0 ≤ ∏ i, (m i : ℝ) ^ h i := Finset.prod_nonneg fun i _ => by positivity
  have h2 : (2 : ℝ) ^ H * T ^ (H + 1) ≤
      (2 : ℝ) ^ H * ((k : ℝ) ^ H * ∑ i, ((m i - 1 : ℕ) : ℝ) ^ (H + 1)) :=
    mul_le_mul_of_nonneg_left hjen (by positivity)
  have hC : ((2 : ℝ) ^ H + 1) * (k : ℝ) ^ H * ∑ i, ((m i - 1 : ℕ) : ℝ) ^ (H + 1) =
      (2 : ℝ) ^ H * ((k : ℝ) ^ H * ∑ i, ((m i - 1 : ℕ) : ℝ) ^ (H + 1)) +
        (k : ℝ) ^ H * ∑ i, ((m i - 1 : ℕ) : ℝ) ^ (H + 1) := by ring
  rw [hC, abs_le]
  constructor <;> linarith

theorem cor_mixed_moments (𝒜 : RealizationClass) (w : RootNumbers) (hE : ExternalTheorems 𝒜 w)
    (F : Type) [Field F] [NumberField F] {k : ℕ} (E : Fin k → WeierstrassCurve F)
    [∀ i, (E i).IsElliptic] (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S))
    (hcov : ∀ i, Covers (E i) S) (hΩ : Ω.Nonempty) (h : Fin k → ℕ) :
    Tendsto (average (localFamily S Ω) fun a =>
      ∏ i, (rank (quadraticTwist (E i) a) : ℝ) ^ h i) atTop
      (𝓝 ((∑ᶠ ξ ∈ Ω, localWeight S ξ *
        ∏ i, ((1 - ((signAt w (E i) S ξ : ℤ) : ℝ)) / 2) ^ h i) /
          ∑ᶠ ξ ∈ Ω, localWeight S ξ)) := by
  have hU := (localFamilyMass F S Ω hΩ).1
  have hvan : ∀ i, Vanishes (localFamily S Ω) fun a => rank (quadraticTwist (E i) a) - 1 :=
    fun i => vanishes_of_density hU
      (vanishes_rank_sub_one B0198.generating_classes hE.toSemisimpleRealizationHypotheses (E i))
  have hsig : ∀ i a, ((signAt w (E i) S (localize S a) : ℤ) : ℝ) =
      (-1 : ℝ) ^ rank (quadraticTwist (E i) a) := by
    intro i a
    have := isElliptic_quadraticTwist (E i) a
    rw [← global_eq_signAt w hE.rootProduct hE.rootGood (E i) S (hcov i) a,
      ← rank_parity w hE.shaFinite hE.pointParity (quadraticTwist (E i) a)]
    simp
  have hg := local_average S Ω hΩ
    (fun ξ => ∏ i, ((1 - ((signAt w (E i) S ξ : ℤ) : ℝ)) / 2) ^ h i)
  have he : Tendsto (average (localFamily S Ω) fun a =>
      ∑ i, ((rank (quadraticTwist (E i) a) - 1 : ℕ) : ℝ) ^ (∑ i, h i + 1)) atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ =>
      hvan i (∑ i, h i + 1) (Nat.succ_pos _)
    simp only [Finset.sum_const_zero] at this
    refine this.congr fun X => ?_
    simp only [moment]
    rw [average_sum]
  have hpt : ∀ a, |∏ i, (rank (quadraticTwist (E i) a) : ℝ) ^ h i -
      ∏ i, ((1 - ((signAt w (E i) S (localize S a) : ℤ) : ℝ)) / 2) ^ h i| ≤
      ((2 : ℝ) ^ (∑ i, h i) + 1) * (k : ℝ) ^ (∑ i, h i) *
        ∑ i, ((rank (quadraticTwist (E i) a) - 1 : ℕ) : ℝ) ^ (∑ i, h i + 1) := by
    intro a
    simp only [hsig]
    exact prod_pow_sub_le (fun i => rank (quadraticTwist (E i) a)) h
  set B : ℝ := ((2 : ℝ) ^ (∑ i, h i) + 1) * (k : ℝ) ^ (∑ i, h i)
  have hlow := hg.add (he.const_mul (-B))
  have hup := hg.add (he.const_mul B)
  rw [mul_zero, add_zero] at hlow hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun X => ?_) (fun X => ?_)
  · rw [← average_const_mul, ← average_add]
    refine average_mono (fun a => ?_) X
    have := abs_le.1 (hpt a)
    rw [neg_mul]
    linarith
  · rw [← average_const_mul, ← average_add]
    refine average_mono (fun a => ?_) X
    have := abs_le.1 (hpt a)
    linarith

theorem cor_mixed_moments_discriminant (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (F : Type) [Field F] [NumberField F] {k : ℕ}
    (E : Fin k → WeierstrassCurve F) [∀ i, (E i).IsElliptic] (S : Finset (PrimeIdeal F))
    (Ω : Set (LocalClasses S)) (hcov : ∀ i, Covers (E i) S) (hΩ : Ω.Nonempty) (h : Fin k → ℕ) :
    let L := (∑ᶠ ξ ∈ Ω, localWeight S ξ *
      ∏ i, ((1 - ((signAt w (E i) S ξ : ℤ) : ℝ)) / 2) ^ h i) / ∑ᶠ ξ ∈ Ω, localWeight S ξ
    let U := localFamily S Ω \ {1}
    let N := fun a : SquareClass F => relativeDiscriminantNorm a
    let H := fun a : SquareClass F => (discr (quadraticExtension a)).natAbs
    Tendsto (averageBy N U fun a => ∏ i, (rank (quadraticTwist (E i) a) : ℝ) ^ h i) atTop
      (𝓝 L) ∧
    Tendsto (averageBy H U fun a => ∏ i, (rank (quadraticTwist (E i) a) : ℝ) ^ h i) atTop
      (𝓝 L) := by
  intro L U N H
  have T := tendsto_average_transfer F S Ω hΩ (cor_mixed_moments 𝒜 w hE F E S Ω hcov hΩ h)
  exact ⟨T.1, T.2⟩

end P0075Discriminant
