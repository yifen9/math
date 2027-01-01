module

public import P0075.Laws

@[expose] public section

noncomputable section

namespace P0075

open B0198 B0198.Arithmetic B0198.Twists NumberField Filter Topology

theorem quadraticNorm_neg_one_iff {R : Type} [Field R] (e : R ≃+* ℝ) (x : R) :
    quadraticNorm x (-1) ↔ 0 < e x := by
  constructor
  · rintro ⟨u, v, h⟩
    have h' := congrArg e h
    simp only [map_neg, map_one, map_sub, map_mul, map_pow] at h'
    by_contra hc
    nlinarith [sq_nonneg (e u), mul_nonneg (neg_nonneg.2 (le_of_not_gt hc)) (sq_nonneg (e v))]
  · intro hpos
    refine ⟨0, e.symm (Real.sqrt (e x))⁻¹, e.injective ?_⟩
    have hs : Real.sqrt (e x) ^ 2 = e x := Real.sq_sqrt hpos.le
    simp only [map_neg, map_one, map_sub, map_mul, map_pow, map_zero, RingEquiv.apply_symm_apply]
    rw [inv_pow, hs, mul_inv_cancel₀ hpos.ne']
    ring

theorem localSign_mk {R : Type} [Field R] (e : R ≃+* ℝ) (u : Rˣ) :
    localSign (QuotientGroup.mk u : SquareClass R) = if 0 < e u then 1 else -1 := by
  obtain ⟨⟨_, s, rfl⟩, hh⟩ := QuotientGroup.mk_out_eq_mul (powMonoidHom 2 : Rˣ →* Rˣ).range u
  have hs0 : e (s : R) ≠ 0 := by simp
  have hpos : (0 < e (Quotient.out (QuotientGroup.mk u : SquareClass R)).val) ↔ 0 < e u := by
    rw [hh]
    dsimp only
    simp only [powMonoidHom_apply, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
    constructor
    · intro hp
      by_contra hc
      nlinarith [mul_nonneg (neg_nonneg.2 (le_of_not_gt hc)) (sq_nonneg (e s))]
    · intro hp
      exact mul_pos hp (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs0)))
  have hq := quadraticNorm_neg_one_iff e (Quotient.out (QuotientGroup.mk u : SquareClass R)).val
  unfold localSign
  by_cases h : quadraticNorm (Quotient.out (QuotientGroup.mk u : SquareClass R)).val (-1)
  · rw [ite_eq_left h, ite_eq_left (hpos.1 (hq.1 h))]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hq.2 (hpos.2 h'))]

theorem localSign_neg_one_mul {R : Type} [Field R] (e : R ≃+* ℝ) (x : SquareClass R) :
    localSign ((QuotientGroup.mk (-1 : Rˣ) : SquareClass R) * x) = -localSign x := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_mul, localSign_mk e, localSign_mk e]
  have hu0 : e (u : R) ≠ 0 := by simp
  have hneg : e ((-1 * u : Rˣ) : R) = -e u := by simp
  rw [hneg]
  rcases lt_or_gt_of_ne hu0 with h | h
  · rw [ite_eq_left (neg_pos.2 h), ite_eq_right (not_lt.2 h.le), neg_neg]
  · rw [ite_eq_right (not_lt.2 (by linarith)), ite_eq_left h]

theorem neg_one_mul_neg_one_mul {R : Type} [Field R] (x : SquareClass R) :
    (QuotientGroup.mk (-1 : Rˣ) : SquareClass R) *
      ((QuotientGroup.mk (-1 : Rˣ) : SquareClass R) * x) = x := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← mul_assoc,
    show (-1 : Rˣ) * -1 = 1 by simp, one_mul]

variable {F : Type} [Field F] [NumberField F]

open scoped Classical

def realFlip {S : Finset (PrimeIdeal F)} (v : InfinitePlace F) (ξ : LocalClasses S) :
    LocalClasses S :=
  (ξ.1, Function.update ξ.2 v ((QuotientGroup.mk (-1 : v.Completionˣ) : SquareClass v.Completion)
    * ξ.2 v))

theorem realFlip_realFlip {S : Finset (PrimeIdeal F)} (v : InfinitePlace F)
    (ξ : LocalClasses S) : realFlip v (realFlip v ξ) = ξ := by
  simp only [realFlip, Function.update_self, Function.update_idem, neg_one_mul_neg_one_mul,
    Function.update_eq_self]

theorem signAt_realFlip (w : RootNumbers) (E : WeierstrassCurve F) (S : Finset (PrimeIdeal F))
    (v : InfinitePlace F) (hv : v.IsReal)
    (harch : ∀ ξ ξ', w.infinite F E v ξ = w.infinite F E v ξ') (ξ : LocalClasses S) :
    signAt w E S (realFlip v ξ) = -signAt w E S ξ := by
  have hrest : ∀ u ∈ Finset.univ.erase v,
      w.infinite F E u ((realFlip v ξ).2 u) * localSign ((realFlip v ξ).2 u) =
        w.infinite F E u (ξ.2 u) * localSign (ξ.2 u) := fun u hu => by
    have h : (realFlip v ξ).2 u = ξ.2 u := Function.update_of_ne (Finset.ne_of_mem_erase hu) _ _
    rw [h]
  have hself : w.infinite F E v ((realFlip v ξ).2 v) * localSign ((realFlip v ξ).2 v) =
      -(w.infinite F E v (ξ.2 v) * localSign (ξ.2 v)) := by
    have h : (realFlip v ξ).2 v =
        (QuotientGroup.mk (-1 : v.Completionˣ) : SquareClass v.Completion) * ξ.2 v :=
      Function.update_self _ _ _
    rw [h, harch ((QuotientGroup.mk (-1 : v.Completionˣ) : SquareClass v.Completion) * ξ.2 v)
      (ξ.2 v), localSign_neg_one_mul (InfinitePlace.Completion.ringEquivRealOfIsReal hv), mul_neg]
  unfold signAt
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase Finset.univ (fun u => w.infinite F E u (ξ.2 u) * localSign (ξ.2 u))
      (Finset.mem_univ v), Finset.prod_congr rfl hrest, hself]
  simp only [realFlip, neg_mul, mul_neg]

theorem localProbability_half (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S))
    (hΩ : Ω.Nonempty) (v : InfinitePlace F) (hfree : ∀ ξ ∈ Ω, realFlip v ξ ∈ Ω)
    (σ : LocalClasses S → ℤˣ) (hσ : ∀ ξ, σ (realFlip v ξ) = -σ ξ) :
    localProbability S Ω (fun ξ => σ ξ = -1) = 1 / 2 := by
  have : Finite (LocalClasses S) := finiteLocalClasses F S
  have hsplit := finsum_mem_inter_add_sdiff (f := localWeight S) {ξ | σ ξ = -1}
    (Set.toFinite Ω)
  have hne : ∀ ξ, σ ξ ≠ -1 → σ ξ = 1 := fun ξ h => (Int.units_eq_one_or (σ ξ)).resolve_right h
  have hbij : ∑ᶠ ξ ∈ Ω ∩ {ξ | σ ξ = -1}, localWeight S ξ =
      ∑ᶠ ξ ∈ Ω \ {ξ | σ ξ = -1}, localWeight S ξ := by
    refine finsum_mem_eq_of_bijOn (realFlip v) ⟨fun ξ hξ => ⟨hfree ξ hξ.1, fun h => ?_⟩,
      fun a _ b _ hab => ?_, fun η hη => ⟨realFlip v η, ⟨hfree η hη.1, ?_⟩, realFlip_realFlip v η⟩⟩
      fun ξ _ => rfl
    · have h' : σ (realFlip v ξ) = -σ ξ := hσ ξ
      rw [h, show σ ξ = -1 from hξ.2, neg_neg] at h'
      exact absurd (congrArg Units.val h') (by norm_num)
    · rw [← realFlip_realFlip v a, hab, realFlip_realFlip]
    · change σ (realFlip v η) = -1
      rw [hσ, hne η hη.2]
  have hD : 0 < ∑ᶠ ξ ∈ Ω, localWeight S ξ := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite Ω)]
    obtain ⟨ξ₀, h0⟩ := hΩ
    exact Finset.sum_pos (fun i _ => localWeight_pos S i) ⟨ξ₀, by simpa using h0⟩
  change (∑ᶠ ξ ∈ Ω ∩ {ξ | σ ξ = -1}, localWeight S ξ) / ∑ᶠ ξ ∈ Ω, localWeight S ξ = 1 / 2
  rw [← hsplit, ← hbij] at hD ⊢
  rw [div_eq_iff hD.ne']
  ring

theorem cor_sign_pairing (𝒜 : RealizationClass) (w : RootNumbers) (hE : ExternalTheorems 𝒜 w)
    (E : WeierstrassCurve F) [E.IsElliptic] (S : Finset (PrimeIdeal F))
    (Ω : Set (LocalClasses S)) (hcov : Covers E S) (hΩ : Ω.Nonempty) (v : InfinitePlace F)
    (hv : v.IsReal) (hfree : ∀ ξ ∈ Ω, realFlip v ξ ∈ Ω)
    (harch : ∀ ξ ξ', w.infinite F E v ξ = w.infinite F E v ξ') :
    let U := localFamily S Ω
    let r := fun a => rank (quadraticTwist E a)
    localProbability S Ω (fun ξ => signAt w E S ξ = -1) = 1 / 2 ∧
    Tendsto (mass U fun a => w.global F (quadraticTwist E a) = -1) atTop (𝓝 (1 / 2)) ∧
    (∀ h : ℕ, 0 < h → Tendsto (moment U r h) atTop (𝓝 (1 / 2)) ∧
      Tendsto (moment U (fun a => (analyticRank (quadraticTwist E a)).toNat) h) atTop
        (𝓝 (1 / 2))) ∧
    Tendsto (mass U fun a => r a = 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (mass U fun a => r a = 1) atTop (𝓝 (1 / 2)) := by
  intro U r
  have hρ := localProbability_half S Ω hΩ v hfree (signAt w E S)
    (signAt_realFlip w E S v hv harch)
  obtain ⟨-, -, hw, hm, h0, h1, -⟩ := thm_goldfeld_conjecture 𝒜 w hE F E S Ω hcov hΩ
  rw [hρ] at hw hm h0 h1
  refine ⟨hρ, hw, hm, ?_, h1⟩
  convert h0 using 2
  norm_num

theorem tendsto_average_ne_one (f : SquareClass F → ℝ) {c : ℝ}
    (h : Tendsto (average Set.univ f) atTop (𝓝 c)) :
    Tendsto (average {a : SquareClass F | a ≠ 1} f) atTop (𝓝 c) := by
  obtain ⟨d, hd, hN⟩ := B0198.Moment.Arith.sampleDensity F
  let N : ℕ → ℝ := fun X => ((sampleSet (Set.univ : Set (SquareClass F)) X).card : ℝ)
  have hNtop : Tendsto N atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hd)
    filter_upwards [hN] with X hX
    have hc : Nat.card (sample (Set.univ : Set (SquareClass F)) X) =
        (sampleSet (Set.univ : Set (SquareClass F)) X).card := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun a =>
        (mem_sampleSet (U := (Set.univ : Set (SquareClass F))) (X := X) (a := a)).symm)
    rw [hc] at hX
    exact hX
  have hg : Tendsto (fun X => (N X + -1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-1) hNtop)
  have hlim : Tendsto (fun X => average Set.univ f X * (1 + (N X + -1)⁻¹) -
      f 1 * (N X + -1)⁻¹) atTop (𝓝 c) := by
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hf : Tendsto (fun _ : ℕ => f 1) atTop (𝓝 (f 1)) := tendsto_const_nhds
    simpa using (h.mul (h1.add hg)).sub (hf.mul hg)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (discriminantNorm (1 : SquareClass F)),
    hNtop.eventually_ge_atTop 2] with X hX h2
  have h1 : (1 : SquareClass F) ∈ sampleSet Set.univ X := mem_sampleSet.2 ⟨Set.mem_univ _, hX⟩
  have hset : sampleSet {a : SquareClass F | a ≠ 1} X = (sampleSet Set.univ X).erase 1 := by
    ext a
    simp only [mem_sampleSet, Finset.mem_erase, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  have hcard : (((sampleSet (Set.univ : Set (SquareClass F)) X).erase 1).card : ℝ) =
      N X + -1 := by
    rw [Finset.card_erase_of_mem h1, Nat.cast_sub (Finset.card_pos.2 ⟨1, h1⟩), Nat.cast_one,
      sub_eq_add_neg]
  have hN0 : N X ≠ 0 := by linarith
  have hN1 : N X + -1 ≠ 0 := by linarith
  rw [average_eq, average_eq, hset, Finset.sum_erase_eq_sub h1, hcard]
  change (∑ a ∈ sampleSet Set.univ X, f a) / N X * (1 + (N X + -1)⁻¹) - f 1 * (N X + -1)⁻¹ =
    ((∑ a ∈ sampleSet Set.univ X, f a) - f 1) / (N X + -1)
  field_simp
  ring

theorem cor_goldfeld_rational (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (S : Finset (PrimeIdeal ℚ)) (hcov : Covers E S)
    (harch : ∀ ξ ξ', w.infinite ℚ E Rat.infinitePlace ξ = w.infinite ℚ E Rat.infinitePlace ξ') :
    Tendsto (average {a : SquareClass ℚ | a ≠ 1} fun a =>
      ((analyticRank (quadraticTwist E a)).toNat : ℝ)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (mass Set.univ fun a => rank (quadraticTwist E a) = 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (mass Set.univ fun a => rank (quadraticTwist E a) = 1) atTop (𝓝 (1 / 2)) := by
  have hΩ : (Set.univ : Set (LocalClasses S)).Nonempty := ⟨1, Set.mem_univ _⟩
  obtain ⟨-, -, hm, h0, h1⟩ := cor_sign_pairing 𝒜 w hE E S Set.univ hcov hΩ Rat.infinitePlace
    Rat.isReal_infinitePlace (fun ξ _ => Set.mem_univ _) harch
  have hfam : localFamily S (Set.univ : Set (LocalClasses S)) = Set.univ :=
    Set.eq_univ_of_forall fun a => Set.mem_univ (localize S a)
  rw [hfam] at hm h0 h1
  refine ⟨tendsto_average_ne_one _ ((hm 1 one_pos).2.congr fun X => ?_), h0, h1⟩
  change average Set.univ (fun a => (((analyticRank (quadraticTwist E a)).toNat : ℕ) : ℝ) ^ 1) X =
    average Set.univ (fun a => ((analyticRank (quadraticTwist E a)).toNat : ℝ)) X
  simp only [pow_one]

end P0075
