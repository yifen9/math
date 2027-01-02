module

public import B0200
public import B0198.Densities.Averages
public import B0198.Densities.LocalFamilies
public import B0198.Moment.Arith.Final
public import B0198.Ranks.Parity
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace P0075Discriminant

open B0198.Arithmetic B0198.Twists B0200 NumberField Filter Topology

theorem thm_discriminant_order : B0200.Statements.QuadraticDiscriminantOrder := B0200.R0547

theorem thm_quadratic_twist_ranks : B0200.Statements.QuadraticTwistRanks := B0200.R0548

theorem samples_of_eq {F : Type} [Field F] [NumberField F] {N : SquareClass F → ℕ}
    (hN : N = discriminantNorm) (U : Set (SquareClass F)) (f : SquareClass F → ℝ)
    (P : SquareClass F → Prop) (r : SquareClass F → ℕ) (h X : ℕ) :
    sampleBy N U X = sample U X ∧ averageBy N U f X = average U f X ∧
      massBy N U P X = mass U P X ∧ momentBy N U r h X = moment U r h X := by
  subst hN
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem cor_norm_samples (F : Type) [Field F] [NumberField F] (U : Set (SquareClass F))
    (f : SquareClass F → ℝ) (P : SquareClass F → Prop) (r : SquareClass F → ℕ) (h X : ℕ) :
    sampleBy (fun a : SquareClass F => relativeDiscriminantNorm a) U X = sample U X ∧
      averageBy (fun a : SquareClass F => relativeDiscriminantNorm a) U f X = average U f X ∧
      massBy (fun a : SquareClass F => relativeDiscriminantNorm a) U P X = mass U P X ∧
      momentBy (fun a : SquareClass F => relativeDiscriminantNorm a) U r h X =
        moment U r h X :=
  samples_of_eq (relativeDiscriminantNorm_fun F) U f P r h X

theorem cor_exponent_parity (F : Type) [Field F] [NumberField F] (x : Fˣ) (p : PrimeIdeal F) :
    ∃ e : ℕ, p.maxPowDividing (relativeDiscriminant F (quadraticExtension
        (QuotientGroup.mk x : SquareClass F))) = p.asIdeal ^ e ∧
      (e : ℤ) % 2 = ord p x % 2 ∧
      e ≤ 2 * (ord p (Units.mk0 2 (by simp))).toNat + (ord p x % 2).toNat := by
  refine ⟨_, (relativeDiscriminant_quadraticExtension _).2.1 p, ?_, discriminantExponent_le p x⟩
  have hp := orderExponent_parity p (localUnit p x)
    (discriminantExponent_mem p (QuotientGroup.mk (localUnit p x)))
  rw [localOrd_localUnit] at hp
  rw [localClass_mk]
  exact hp

theorem card_sample_eq {F : Type} [Field F] [NumberField F] (V : Set (SquareClass F)) (X : ℕ) :
    Nat.card (sample V X) = (sampleSet V X).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a =>
    (mem_sampleSet (U := V) (X := X) (a := a)).symm)

theorem tendsto_card_localFamily (F : Type) [Field F] [NumberField F]
    (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (hΩ : Ω.Nonempty) :
    Tendsto (fun X => (Nat.card (sampleBy (fun a : SquareClass F => relativeDiscriminantNorm a)
      (localFamily S Ω) X) : ℝ)) atTop atTop := by
  obtain ⟨c, hc, hU⟩ := (localFamilyMass F S Ω hΩ).1
  obtain ⟨d, hd, hN⟩ := B0198.Moment.Arith.sampleDensity F
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (mul_pos hc hd))
  filter_upwards [hU, hN] with X hX hX'
  rw [(cor_norm_samples F (localFamily S Ω) 0 (fun _ => True) (fun _ => 0) 0 X).1,
    card_sample_eq]
  rw [mass_univ_eq] at hX
  rw [card_sample_eq] at hX'
  have hA : (0 : ℝ) < (sampleSet (Set.univ : Set (SquareClass F)) X).card := by
    rcases (show (0 : ℝ) ≤ (sampleSet (Set.univ : Set (SquareClass F)) X).card from
      Nat.cast_nonneg _).lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hX
      linarith
  rw [le_div_iff₀ hA] at hX
  calc c * d * (X : ℝ) = c * (d * X) := by ring
    _ ≤ c * (sampleSet (Set.univ : Set (SquareClass F)) X).card :=
      mul_le_mul_of_nonneg_left hX' hc.le
    _ ≤ (sampleSet (localFamily S Ω) X).card := hX

theorem tendsto_averageBy_localFamily_diff (F : Type) [Field F] [NumberField F]
    (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (hΩ : Ω.Nonempty)
    {f : SquareClass F → ℝ} {L : ℝ}
    (h : Tendsto (averageBy (fun a : SquareClass F => relativeDiscriminantNorm a)
      (localFamily S Ω) f) atTop (𝓝 L)) :
    Tendsto (averageBy (fun a : SquareClass F => relativeDiscriminantNorm a)
      (localFamily S Ω \ {1}) f) atTop (𝓝 L) := by
  by_cases h1 : (1 : SquareClass F) ∈ localFamily S Ω
  · refine tendsto_averageBy_diff_singleton h1 (fun X => ?_)
      (tendsto_card_localFamily F S Ω hΩ) h
    rw [(cor_norm_samples F (localFamily S Ω) 0 (fun _ => True) (fun _ => 0) 0 X).1]
    exact sample_finite _ X
  · rwa [Set.sdiff_singleton_eq_self h1]

theorem sampleBy_discr {F : Type} [Field F] [NumberField F] {V : Set (SquareClass F)}
    (hV : ∀ a ∈ V, a ≠ 1) (X : ℕ) :
    sampleBy (fun a : SquareClass F => (discr (quadraticExtension a)).natAbs) V X =
      sampleBy (fun a : SquareClass F => relativeDiscriminantNorm a) V
        (X / (discr F).natAbs ^ 2) := by
  have hpos : 0 < (discr F).natAbs ^ 2 := pow_pos (Int.natAbs_pos.2 (discr_ne_zero F)) 2
  ext a
  simp only [sampleBy, Set.mem_ofPred_eq]
  refine and_congr_right fun ha => ?_
  obtain ⟨h1, -, h3, h4⟩ := relativeDiscriminant_quadraticExtension a
  rw [h1] at h4
  simp only [hV a ha, ↓reduceIte] at h4
  rw [h4, h3, Nat.le_div_iff_mul_le hpos, Nat.mul_comm]

theorem tendsto_averageBy_discr {F : Type} [Field F] [NumberField F] {V : Set (SquareClass F)}
    (hV : ∀ a ∈ V, a ≠ 1) {f : SquareClass F → ℝ} {L : ℝ}
    (h : Tendsto (averageBy (fun a : SquareClass F => relativeDiscriminantNorm a) V f) atTop
      (𝓝 L)) :
    Tendsto (averageBy (fun a : SquareClass F => (discr (quadraticExtension a)).natAbs) V f)
      atTop (𝓝 L) := by
  have hpos : 0 < (discr F).natAbs ^ 2 := pow_pos (Int.natAbs_pos.2 (discr_ne_zero F)) 2
  refine (h.comp (Nat.tendsto_div_const_atTop hpos.ne')).congr fun X => ?_
  rw [Function.comp_apply]
  unfold averageBy
  rw [sampleBy_discr hV X]

theorem thm_rank_law (𝒜 : RealizationClass) (w : RootNumbers) (hE : ExternalTheorems 𝒜 w)
    (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic]
    (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (hS : Covers E S) (hΩ : Ω.Nonempty) :
    let N := fun a : SquareClass F => relativeDiscriminantNorm a
    let U := localFamily S Ω
    let ρ := localProbability S Ω fun ξ => signAt w E S ξ = -1
    let r := fun a => rank (quadraticTwist E a)
    (∀ a, (∃ Λ, IsHasseWeilLFunction (quadraticTwist E a) Λ) ∧
      ∀ Λ Λ', IsHasseWeilLFunction (quadraticTwist E a) Λ →
        IsHasseWeilLFunction (quadraticTwist E a) Λ' → analyticOrderAt Λ 1 = analyticOrderAt Λ' 1) ∧
    Tendsto (massBy N U fun a => (r a : ℕ∞) = analyticRank (quadraticTwist E a) ∧
      2 * (r a : ℤ) = 1 - (w.global F (quadraticTwist E a) : ℤ)) atTop (𝓝 1) ∧
    Tendsto (massBy N U fun a => w.global F (quadraticTwist E a) = -1) atTop (𝓝 ρ) ∧
    (∀ h : ℕ, 0 < h → Tendsto (momentBy N U r h) atTop (𝓝 ρ) ∧
      Tendsto (momentBy N U (fun a => (analyticRank (quadraticTwist E a)).toNat) h) atTop
        (𝓝 ρ)) ∧
    Tendsto (massBy N U fun a => r a = 0) atTop (𝓝 (1 - ρ)) ∧
    Tendsto (massBy N U fun a => r a = 1) atTop (𝓝 ρ) ∧
    Tendsto (massBy N U fun a => 2 ≤ r a) atTop (𝓝 0) ∧
    (RealPlaceTheorems w → (∃ v : InfinitePlace F, v.IsReal ∧ FreeAt Ω v) → ρ = 1 / 2) := by
  intro N U ρ r
  obtain ⟨h0, -⟩ := B0198.goldfeld_conjecture 𝒜 w hE F E S Ω hS hΩ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (B0200.R0548 𝒜 w hE).1 F E S Ω hS hΩ
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem cor_goldfeld_rational (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (hR : RealPlaceTheorems w) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] :
    let N := fun a : SquareClass ℚ => (discr (quadraticExtension a)).natAbs
    let U := {a : SquareClass ℚ | a ≠ 1}
    let r := fun a => rank (quadraticTwist E a)
    Tendsto (massBy N U fun a => (r a : ℕ∞) = analyticRank (quadraticTwist E a) ∧
      2 * (r a : ℤ) = 1 - (w.global ℚ (quadraticTwist E a) : ℤ)) atTop (𝓝 1) ∧
    Tendsto (massBy N U fun a => w.global ℚ (quadraticTwist E a) = -1) atTop (𝓝 (1 / 2)) ∧
    (∀ h : ℕ, 0 < h → Tendsto (momentBy N U r h) atTop (𝓝 (1 / 2)) ∧
      Tendsto (momentBy N U (fun a => (analyticRank (quadraticTwist E a)).toNat) h) atTop
        (𝓝 (1 / 2))) ∧
    Tendsto (massBy N U fun a => r a = 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (massBy N U fun a => r a = 1) atTop (𝓝 (1 / 2)) ∧
    Tendsto (massBy N U fun a => 2 ≤ r a) atTop (𝓝 0) :=
  (B0200.R0548 𝒜 w hE).2 hR E

theorem analyticRank_eq_rank (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) {F : Type} [Field F] [NumberField F] (E : WeierstrassCurve F)
    [E.IsElliptic] (a : SquareClass F) :
    analyticRank (quadraticTwist E a) = rank (quadraticTwist E a) := by
  have := isElliptic_quadraticTwist E a
  have hc := hE.centralOrder F (quadraticTwist E a)
  exact hc.2 _ (Classical.epsilon_spec hc.1)

theorem cor_rank_law_deleted (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F)
    [E.IsElliptic] (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (hS : Covers E S)
    (hΩ : Ω.Nonempty) :
    let N := fun a : SquareClass F => relativeDiscriminantNorm a
    let U := localFamily S Ω \ {1}
    let ρ := localProbability S Ω fun ξ => signAt w E S ξ = -1
    let r := fun a => rank (quadraticTwist E a)
    Tendsto (massBy N U fun a => (r a : ℕ∞) = analyticRank (quadraticTwist E a) ∧
      2 * (r a : ℤ) = 1 - (w.global F (quadraticTwist E a) : ℤ)) atTop (𝓝 1) ∧
    Tendsto (massBy N U fun a => w.global F (quadraticTwist E a) = -1) atTop (𝓝 ρ) ∧
    (∀ h : ℕ, 0 < h → Tendsto (momentBy N U r h) atTop (𝓝 ρ) ∧
      Tendsto (momentBy N U (fun a => (analyticRank (quadraticTwist E a)).toNat) h) atTop
        (𝓝 ρ)) ∧
    Tendsto (massBy N U fun a => r a = 0) atTop (𝓝 (1 - ρ)) ∧
    Tendsto (massBy N U fun a => r a = 1) atTop (𝓝 ρ) ∧
    Tendsto (massBy N U fun a => 2 ≤ r a) atTop (𝓝 0) := by
  intro N U ρ r
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rank_densities 𝒜 w hE F E S Ω hS hΩ
  have R := fun (f : SquareClass F → ℝ) (L : ℝ) h =>
    tendsto_averageBy_localFamily_diff F S Ω hΩ (f := f) (L := L) h
  exact ⟨R _ _ h1, R _ _ h2, fun h hh => ⟨R _ _ (h3 h hh).1, R _ _ (h3 h hh).2⟩, R _ _ h4,
    R _ _ h5, R _ _ h6⟩

theorem cor_rank_law_absolute (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F)
    [E.IsElliptic] (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (hS : Covers E S)
    (hΩ : Ω.Nonempty) :
    let H := fun a : SquareClass F => (discr (quadraticExtension a)).natAbs
    let U := localFamily S Ω \ {1}
    let ρ := localProbability S Ω fun ξ => signAt w E S ξ = -1
    let r := fun a => rank (quadraticTwist E a)
    Tendsto (massBy H U fun a => (r a : ℕ∞) = analyticRank (quadraticTwist E a) ∧
      2 * (r a : ℤ) = 1 - (w.global F (quadraticTwist E a) : ℤ)) atTop (𝓝 1) ∧
    Tendsto (massBy H U fun a => w.global F (quadraticTwist E a) = -1) atTop (𝓝 ρ) ∧
    (∀ h : ℕ, 0 < h → Tendsto (momentBy H U r h) atTop (𝓝 ρ) ∧
      Tendsto (momentBy H U (fun a => (analyticRank (quadraticTwist E a)).toNat) h) atTop
        (𝓝 ρ)) ∧
    Tendsto (massBy H U fun a => r a = 0) atTop (𝓝 (1 - ρ)) ∧
    Tendsto (massBy H U fun a => r a = 1) atTop (𝓝 ρ) ∧
    Tendsto (massBy H U fun a => 2 ≤ r a) atTop (𝓝 0) := by
  intro H U ρ r
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cor_rank_law_deleted 𝒜 w hE F E S Ω hS hΩ
  have hV : ∀ a ∈ localFamily S Ω \ {1}, a ≠ 1 := fun _ ha => ha.2
  have R := fun (f : SquareClass F → ℝ) (L : ℝ) h =>
    tendsto_averageBy_discr hV (f := f) (L := L) h
  exact ⟨R _ _ h1, R _ _ h2, fun h hh => ⟨R _ _ (h3 h hh).1, R _ _ (h3 h hh).2⟩, R _ _ h4,
    R _ _ h5, R _ _ h6⟩

theorem cor_analytic_frequencies (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F)
    [E.IsElliptic] (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (hS : Covers E S)
    (hΩ : Ω.Nonempty) :
    let N := fun a : SquareClass F => relativeDiscriminantNorm a
    let U := localFamily S Ω
    let ρ := localProbability S Ω fun ξ => signAt w E S ξ = -1
    Tendsto (massBy N U fun a => analyticRank (quadraticTwist E a) = 0) atTop (𝓝 (1 - ρ)) ∧
    Tendsto (massBy N U fun a => analyticRank (quadraticTwist E a) = 1) atTop (𝓝 ρ) ∧
    Tendsto (massBy N U fun a => 2 ≤ analyticRank (quadraticTwist E a)) atTop (𝓝 0) := by
  intro N U ρ
  obtain ⟨-, -, -, h4, h5, h6⟩ := rank_densities 𝒜 w hE F E S Ω hS hΩ
  simp only [analyticRank_eq_rank 𝒜 w hE E, Nat.cast_eq_zero, Nat.cast_eq_one,
    Nat.ofNat_le_cast]
  exact ⟨h4, h5, h6⟩

theorem cor_analytic_frequencies_rat (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (hR : RealPlaceTheorems w) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] :
    let H := fun a : SquareClass ℚ => (discr (quadraticExtension a)).natAbs
    let U := {a : SquareClass ℚ | a ≠ 1}
    Tendsto (massBy H U fun a => analyticRank (quadraticTwist E a) = 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (massBy H U fun a => analyticRank (quadraticTwist E a) = 1) atTop (𝓝 (1 / 2)) ∧
    Tendsto (massBy H U fun a => 2 ≤ analyticRank (quadraticTwist E a)) atTop (𝓝 0) := by
  intro H U
  obtain ⟨-, -, -, h4, h5, h6⟩ := cor_goldfeld_rational 𝒜 w hE hR E
  simp only [analyticRank_eq_rank 𝒜 w hE E, Nat.cast_eq_zero, Nat.cast_eq_one,
    Nat.ofNat_le_cast]
  exact ⟨h4, h5, h6⟩

theorem cor_goldfeld_first_moment (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (hR : RealPlaceTheorems w) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] :
    (∀ a, analyticRank (quadraticTwist E a) = rank (quadraticTwist E a)) ∧
    Tendsto (fun X =>
      (∑ᶠ a ∈ sampleBy (fun a : SquareClass ℚ => (discr (quadraticExtension a)).natAbs)
          {a : SquareClass ℚ | a ≠ 1} X, ((analyticRank (quadraticTwist E a)).toNat : ℝ)) /
        ((Nat.card (sampleBy (fun a : SquareClass ℚ => (discr (quadraticExtension a)).natAbs)
          {a : SquareClass ℚ | a ≠ 1} X) : ℝ) / 2)) atTop (𝓝 1) := by
  refine ⟨analyticRank_eq_rank 𝒜 w hE E, ?_⟩
  obtain ⟨-, -, h3, -⟩ := cor_goldfeld_rational 𝒜 w hE hR E
  have hm := ((h3 1 one_pos).2).const_mul 2
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hm
  refine hm.congr fun X => ?_
  simp only [momentBy, averageBy, pow_one]
  ring

end P0075Discriminant
