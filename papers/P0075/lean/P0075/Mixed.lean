module

public import P0075.Laws

public section

namespace P0075

open B0198 B0198.Arithmetic B0198.Twists NumberField Filter Topology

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

open scoped Classical in
theorem sum_weights_eq {ι : Type} [Fintype ι] (Ω : Set ι) (w f : ι → ℝ) :
    ∑ᶠ ξ ∈ Ω, w ξ * f ξ = ∑ ξ, (if ξ ∈ Ω then w ξ else 0) * f ξ := by
  rw [finsum_mem_def, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Set.indicator_apply]
  split_ifs <;> simp

open scoped Classical in
theorem sum_weights_one {ι : Type} [Fintype ι] (Ω : Set ι) (w : ι → ℝ) :
    ∑ᶠ ξ ∈ Ω, w ξ = ∑ ξ, (if ξ ∈ Ω then w ξ else 0) := by
  rw [finsum_mem_def, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun ξ _ => Set.indicator_apply _ _ _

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

theorem prod_pow_sub_le_sharp {k : ℕ} (m h : Fin k → ℕ) :
    |∏ i, (m i : ℝ) ^ h i - ∏ i, ((1 - (-1 : ℝ) ^ m i) / 2) ^ h i| ≤
      ((2 : ℝ) ^ (∑ i, h i) + 1) * ∑ i, ((m i - 1 : ℕ) : ℝ) ^ (∑ i, h i + 1) := by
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
    exact mul_nonneg (by positivity) hs0
  obtain ⟨j, hj⟩ := not_forall.1 hall
  obtain ⟨n, -, hn⟩ := Finset.exists_max_image Finset.univ (fun l => m l - 1)
    ⟨j, Finset.mem_univ j⟩
  have hM1 : (1 : ℝ) ≤ ((m n - 1 : ℕ) : ℝ) := by
    have : m j - 1 ≤ m n - 1 := hn j (Finset.mem_univ j)
    exact_mod_cast (by omega : 1 ≤ m n - 1)
  have hmle : ∀ i, (m i : ℝ) ≤ 2 * ((m n - 1 : ℕ) : ℝ) := by
    intro i
    have : m i - 1 ≤ m n - 1 := hn i (Finset.mem_univ i)
    have h1 : (m i : ℝ) ≤ 1 + ((m n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m i ≤ 1 + (m n - 1))
    linarith
  set M : ℝ := ((m n - 1 : ℕ) : ℝ)
  have hMs : M ^ (H + 1) ≤ ∑ i, ((m i - 1 : ℕ) : ℝ) ^ (H + 1) :=
    Finset.single_le_sum (f := fun l => ((m l - 1 : ℕ) : ℝ) ^ (H + 1))
      (fun l _ => by positivity) (Finset.mem_univ n)
  have ha : ∏ i, (m i : ℝ) ^ h i ≤ (2 : ℝ) ^ H * M ^ (H + 1) := by
    calc ∏ i, (m i : ℝ) ^ h i ≤ ∏ i, (2 * M) ^ h i :=
          Finset.prod_le_prod₀ (fun i _ => by positivity)
            (fun i _ => pow_le_pow_left₀ (by positivity) (hmle i) _)
      _ = (2 * M) ^ H := Finset.prod_pow_eq_pow_sum _ _ _
      _ = 2 ^ H * M ^ H := mul_pow _ _ _
      _ ≤ 2 ^ H * M ^ (H + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (Nat.le_succ H)) (by positivity)
  have hb0 : 0 ≤ ∏ i, ((1 - (-1 : ℝ) ^ m i) / 2) ^ h i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (hq0 _) _
  have hb1 : ∏ i, ((1 - (-1 : ℝ) ^ m i) / 2) ^ h i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (hq0 _) _) fun i _ => pow_le_one₀ (hq0 _) (hq1 _)
  have hMp : 1 ≤ M ^ (H + 1) := one_le_pow₀ hM1
  have ha0 : 0 ≤ ∏ i, (m i : ℝ) ^ h i := Finset.prod_nonneg fun i _ => by positivity
  have h2 : (2 : ℝ) ^ H * M ^ (H + 1) ≤ (2 : ℝ) ^ H * ∑ i, ((m i - 1 : ℕ) : ℝ) ^ (H + 1) :=
    mul_le_mul_of_nonneg_left hMs (by positivity)
  rw [add_mul, one_mul, abs_le]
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
      (vanishes_rank_sub_one thm_generating_classes hE.toSemisimpleRealizationHypotheses (E i))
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

theorem covariance_identity {ι : Type} [Fintype ι] (c x y : ι → ℝ) :
    (∑ ξ, c ξ * ((1 - x ξ) / 2 * ((1 - y ξ) / 2))) / (∑ ξ, c ξ) -
      (∑ ξ, c ξ * ((1 - x ξ) / 2)) / (∑ ξ, c ξ) *
        ((∑ ξ, c ξ * ((1 - y ξ) / 2)) / ∑ ξ, c ξ) =
    1 / 4 * ((∑ ξ, c ξ * (x ξ * y ξ)) / (∑ ξ, c ξ) -
      (∑ ξ, c ξ * x ξ) / (∑ ξ, c ξ) * ((∑ ξ, c ξ * y ξ) / ∑ ξ, c ξ)) := by
  have e1 : ∑ ξ, c ξ * ((1 - x ξ) / 2 * ((1 - y ξ) / 2)) =
      (∑ ξ, c ξ - ∑ ξ, c ξ * x ξ - ∑ ξ, c ξ * y ξ + ∑ ξ, c ξ * (x ξ * y ξ)) / 4 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  have e2 : ∀ z : ι → ℝ, ∑ ξ, c ξ * ((1 - z ξ) / 2) = (∑ ξ, c ξ - ∑ ξ, c ξ * z ξ) / 2 := by
    intro z
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  rw [e1, e2 x, e2 y]
  generalize ∑ ξ, c ξ * (x ξ * y ξ) = P
  generalize ∑ ξ, c ξ * x ξ = X
  generalize ∑ ξ, c ξ * y ξ = Y
  generalize ∑ ξ, c ξ = Z
  rcases eq_or_ne Z 0 with hZ | hZ
  · simp [hZ]
  · field_simp
    ring

theorem cor_rank_covariance (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (F : Type) [Field F] [NumberField F] {k : ℕ}
    (E : Fin k → WeierstrassCurve F) [∀ i, (E i).IsElliptic] (S : Finset (PrimeIdeal F))
    (Ω : Set (LocalClasses S)) (hcov : ∀ i, Covers (E i) S) (hΩ : Ω.Nonempty) (i j : Fin k) :
    Tendsto (fun X =>
      average (localFamily S Ω) (fun a => (rank (quadraticTwist (E i) a) : ℝ) *
        rank (quadraticTwist (E j) a)) X -
      average (localFamily S Ω) (fun a => (rank (quadraticTwist (E i) a) : ℝ)) X *
        average (localFamily S Ω) (fun a => (rank (quadraticTwist (E j) a) : ℝ)) X) atTop
      (𝓝 (1 / 4 * ((∑ᶠ ξ ∈ Ω, localWeight S ξ * (((signAt w (E i) S ξ : ℤ) : ℝ) *
          ((signAt w (E j) S ξ : ℤ) : ℝ))) / (∑ᶠ ξ ∈ Ω, localWeight S ξ) -
        (∑ᶠ ξ ∈ Ω, localWeight S ξ * ((signAt w (E i) S ξ : ℤ) : ℝ)) /
          (∑ᶠ ξ ∈ Ω, localWeight S ξ) *
        ((∑ᶠ ξ ∈ Ω, localWeight S ξ * ((signAt w (E j) S ξ : ℤ) : ℝ)) /
          ∑ᶠ ξ ∈ Ω, localWeight S ξ)))) := by
  have : Finite (LocalClasses S) := ((localMass F).2 S).1
  have := Fintype.ofFinite (LocalClasses S)
  have hone : ∀ (x : Fin k → ℝ) (l : Fin k), ∏ n, x n ^ (Pi.single l 1 : Fin k → ℕ) n = x l := by
    intro x l
    rw [Fintype.prod_eq_single l fun n hn => by rw [Pi.single_eq_of_ne hn, pow_zero],
      Pi.single_eq_same, pow_one]
  have htwo : ∀ x : Fin k → ℝ,
      ∏ n, x n ^ ((Pi.single i 1 + Pi.single j 1 : Fin k → ℕ) n) = x i * x j := by
    intro x
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, hone]
  have h1 := cor_mixed_moments 𝒜 w hE F E S Ω hcov hΩ (Pi.single i 1 + Pi.single j 1)
  have hi := cor_mixed_moments 𝒜 w hE F E S Ω hcov hΩ (Pi.single i 1)
  have hj := cor_mixed_moments 𝒜 w hE F E S Ω hcov hΩ (Pi.single j 1)
  simp only [htwo] at h1
  simp only [hone] at hi hj
  have hlim := h1.sub (hi.mul hj)
  simp only [sum_weights_eq] at hlim ⊢
  simp only [sum_weights_one] at hlim ⊢
  rw [covariance_identity] at hlim
  exact hlim

end P0075
