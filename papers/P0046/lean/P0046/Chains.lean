module

public import P0046.Theorems

@[expose] public section

namespace P0046

open B0135

section Topological

open MulAction Filter Topology

variable {G : Type*} [Group G] (H : Subgroup G) {A : Type*} {c : ℕ → Subgroup G}

theorem topEntropy_subgroupOf_le_of_normal [Finite A]
    (hn : ∀ j, (c j).Normal) (hf : ∀ j, (c j).FiniteIndex) (X : Set (H → A)) :
    topEntropy X (fun j => (c j).subgroupOf H) ≤ topEntropyOn (Γ := H) (fun j => G ⧸ c j) X := by
  apply topEntropyOn_le_topEntropyOn
  intro W δ hδ
  refine ⟨W, δ, hδ, Eventually.of_forall fun j => ?_⟩
  have := hn j
  have := hf j
  have := finite_orbits H (c j)
  have := finite_quotient_subgroupOf H (c j)
  let : Fintype (orbitRel.Quotient H (G ⧸ c j)) := Fintype.ofFinite _
  show logCard (topMicrostatesOn (H ⧸ (c j).subgroupOf H) X W δ).ncard /
      (Nat.card (H ⧸ (c j).subgroupOf H) : EReal) ≤
    logCard (topMicrostatesOn (Γ := H) (G ⧸ c j) X W δ).ncard / (Nat.card (G ⧸ c j) : EReal)
  have hpow := pow_ncard_topMicrostatesOn_le H (c j) X W δ
  set N0 := (topMicrostatesOn (H ⧸ (c j).subgroupOf H) X W δ).ncard
  set NV := (topMicrostatesOn (Γ := H) (G ⧸ c j) X W δ).ncard
  set m := Fintype.card (orbitRel.Quotient H (G ⧸ c j))
  set n := Nat.card (H ⧸ (c j).subgroupOf H)
  have hn : 0 < n := Nat.card_pos
  have hm : 0 < m := Fintype.card_pos_iff.2 ⟨Quotient.mk _ ((1 : G) : G ⧸ c j)⟩
  have hV : Nat.card (G ⧸ c j) = m * n := by
    rw [card_quotient_eq_mul H (c j), Nat.card_eq_fintype_card (α := orbitRel.Quotient H _)]
  rcases Nat.eq_zero_or_pos N0 with h0 | h0
  · rw [h0, logCard_zero_div n hn.ne']
    exact bot_le
  · have hNV : 0 < NV := lt_of_lt_of_le (pow_pos h0 m) hpow
    rw [logCard_div_eq h0.ne', logCard_div_eq hNV.ne', EReal.coe_le_coe_iff, hV]
    have hlog : (m : ℝ) * Real.log N0 ≤ Real.log NV := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast pow_pos h0 m) (by exact_mod_cast hpow)
    rw [div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast Nat.mul_pos hm hn)]
    push_cast
    have := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith

open Classical in
theorem topEntropyOn_le_topEntropy_subgroupOf_of_normal [Fintype A] [Nonempty A]
    (hn : ∀ j, (c j).Normal) (hf : ∀ j, (c j).FiniteIndex) (X : Set (H → A)) :
    topEntropyOn (Γ := H) (fun j => G ⧸ c j) X ≤ topEntropy X (fun j => (c j).subgroupOf H) := by
  apply topEntropyOn_le_topEntropyOn_of_add
  intro W δ hδ ε hε
  obtain ⟨κ, hκ0, hκδ, hκ2, hκε⟩ :=
    exists_small_parameter (Real.log (Fintype.card A)) δ ε hδ hε
  refine ⟨W, κ ^ 2, by positivity, Eventually.of_forall fun j => ?_⟩
  have := hn j
  have := hf j
  have := finite_orbits H (c j)
  have := finite_quotient_subgroupOf H (c j)
  let : Fintype (orbitRel.Quotient H (G ⧸ c j)) := Fintype.ofFinite _
  show logCard (topMicrostatesOn (Γ := H) (G ⧸ c j) X W (κ ^ 2)).ncard /
      (Nat.card (G ⧸ c j) : EReal) ≤ (ε : EReal) +
    logCard (topMicrostatesOn (H ⧸ (c j).subgroupOf H) X W δ).ncard /
      (Nat.card (H ⧸ (c j).subgroupOf H) : EReal)
  have hn : 0 < Nat.card (H ⧸ (c j).subgroupOf H) := Nat.card_pos
  have hm : 0 < Fintype.card (orbitRel.Quotient H (G ⧸ c j)) :=
    Fintype.card_pos_iff.2 ⟨Quotient.mk _ ((1 : G) : G ⧸ c j)⟩
  have hV : Nat.card (G ⧸ c j) = Fintype.card (orbitRel.Quotient H (G ⧸ c j)) *
      Nat.card (H ⧸ (c j).subgroupOf H) := by
    rw [card_quotient_eq_mul H (c j), Nat.card_eq_fintype_card (α := orbitRel.Quotient H _)]
  have hA : 0 < Fintype.card A := Fintype.card_pos
  set good := topMicrostatesOn (H ⧸ (c j).subgroupOf H) X W κ with hgood_def
  set T := {Φ : orbitRel.Quotient H (G ⧸ c j) → H ⧸ (c j).subgroupOf H → A |
    ((∑ o, (forbiddenPoints X W (Φ o)).ncard : ℕ) : ℝ) ≤ κ ^ 2 * Nat.card (G ⧸ c j)}
    with hT_def
  have hT : ∀ Ψ ∈ T, ((Finset.univ.filter fun o => Ψ o ∉ good).card : ℝ) ≤
      κ * Fintype.card (orbitRel.Quotient H (G ⧸ c j)) := by
    intro Ψ hΨ
    simp only [hT_def, Set.mem_ofPred_eq] at hΨ
    rw [hV] at hΨ
    push_cast at hΨ
    have hbad : ∀ o ∈ Finset.univ.filter (fun o => Ψ o ∉ good),
        κ * Nat.card (H ⧸ (c j).subgroupOf H) ≤ ((forbiddenPoints X W (Ψ o)).ncard : ℝ) := by
      intro o ho
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hgood_def, topMicrostatesOn,
        Set.mem_ofPred_eq, not_le] at ho
      exact ho.le
    have hsum : ((Finset.univ.filter fun o => Ψ o ∉ good).card : ℝ) *
        (κ * Nat.card (H ⧸ (c j).subgroupOf H)) ≤
        κ ^ 2 * (Fintype.card (orbitRel.Quotient H (G ⧸ c j)) *
          Nat.card (H ⧸ (c j).subgroupOf H)) := by
      calc ((Finset.univ.filter fun o => Ψ o ∉ good).card : ℝ) *
            (κ * Nat.card (H ⧸ (c j).subgroupOf H))
          = ∑ _o ∈ Finset.univ.filter (fun o => Ψ o ∉ good),
              κ * (Nat.card (H ⧸ (c j).subgroupOf H) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ o ∈ Finset.univ.filter (fun o => Ψ o ∉ good),
              ((forbiddenPoints X W (Ψ o)).ncard : ℝ) := Finset.sum_le_sum hbad
        _ ≤ ∑ o, ((forbiddenPoints X W (Ψ o)).ncard : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ _ := hΨ
    have hκn : 0 < κ * (Nat.card (H ⧸ (c j).subgroupOf H) : ℝ) := by
      have : (0 : ℝ) < Nat.card (H ⧸ (c j).subgroupOf H) := by exact_mod_cast hn
      positivity
    have h2 : ((Finset.univ.filter fun o => Ψ o ∉ good).card : ℝ) *
        (κ * Nat.card (H ⧸ (c j).subgroupOf H)) ≤
        (κ * Fintype.card (orbitRel.Quotient H (G ⧸ c j))) *
          (κ * Nat.card (H ⧸ (c j).subgroupOf H)) := by
      calc _ ≤ _ := hsum
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hκn
  have hbound := ncard_image_le_of_few_bad id good hκ0 hκ2 T hT
  simp only [Set.image_id, Set.image_id', Function.id_comp] at hbound
  have hNVT : (topMicrostatesOn (Γ := H) (G ⧸ c j) X W (κ ^ 2)).ncard = T.ncard :=
    ncard_topMicrostatesOn_eq H (c j) X W (κ ^ 2)
  rw [← hNVT, Nat.card_fun] at hbound
  have hgood : good.ncard ≤ (topMicrostatesOn (H ⧸ (c j).subgroupOf H) X W δ).ncard :=
    Set.ncard_le_ncard (topMicrostatesOn_mono X W hκδ) (Set.toFinite _)
  rw [hV]
  generalize (topMicrostatesOn (Γ := H) (G ⧸ c j) X W (κ ^ 2)).ncard = NV at hbound ⊢
  generalize (topMicrostatesOn (H ⧸ (c j).subgroupOf H) X W δ).ncard = N0 at hgood ⊢
  generalize good.ncard = g at hbound hgood
  rw [Nat.card_eq_fintype_card (α := A)] at hbound
  generalize Fintype.card (orbitRel.Quotient H (G ⧸ c j)) = m at hm hbound ⊢
  generalize Nat.card (H ⧸ (c j).subgroupOf H) = n at hn hbound ⊢
  rcases Nat.eq_zero_or_pos NV with h0 | h0
  · rw [h0, logCard_zero_div _ (Nat.mul_pos hm hn).ne']
    exact bot_le
  have hg0 : 0 < g := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · rw [hg, Nat.cast_zero, zero_pow hm.ne', mul_zero, zero_mul] at hbound
      exact absurd hbound (not_le.2 (by exact_mod_cast h0))
    · exact hg
  have hN0 : 0 < N0 := lt_of_lt_of_le hg0 hgood
  rw [logCard_div_eq h0.ne', logCard_div_eq hN0.ne', ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hH : 0 ≤ Real.binEntropy κ := Real.binEntropy_nonneg hκ0.le (by linarith)
  have hpos1 : 0 < Real.exp (m * Real.binEntropy κ) := Real.exp_pos _
  have hpos2 : (0 : ℝ) < (g : ℝ) ^ m := by
    have : (0 : ℝ) < g := by exact_mod_cast hg0
    positivity
  have hCpos : (0 : ℝ) < ((Fintype.card A ^ n : ℕ) : ℝ) := by
    have : 0 < Fintype.card A ^ n := pow_pos hA n
    exact_mod_cast this
  have hpos3 : (0 : ℝ) < ((Fintype.card A ^ n : ℕ) : ℝ) ^ (κ * m) :=
    Real.rpow_pos_of_pos hCpos _
  have hlog : Real.log NV ≤ m * Real.binEntropy κ + m * Real.log N0 +
      κ * m * (n * Real.log (Fintype.card A)) := by
    calc Real.log NV
        ≤ Real.log (Real.exp (m * Real.binEntropy κ) * (g : ℝ) ^ m *
            ((Fintype.card A ^ n : ℕ) : ℝ) ^ (κ * m)) :=
          Real.log_le_log (by exact_mod_cast h0) hbound
      _ = m * Real.binEntropy κ + m * Real.log g +
            κ * m * (n * Real.log (Fintype.card A)) := by
          rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne', Real.log_mul hpos1.ne' hpos2.ne',
            Real.log_exp, Real.log_pow, Real.log_rpow hCpos, Nat.cast_pow, Real.log_pow]
      _ ≤ m * Real.binEntropy κ + m * Real.log N0 +
            κ * m * (n * Real.log (Fintype.card A)) := by
          have hl : Real.log g ≤ Real.log N0 :=
            Real.log_le_log (by exact_mod_cast hg0) (by exact_mod_cast hgood)
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have := mul_le_mul_of_nonneg_left hl hm0
          linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm1 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ (by exact_mod_cast Nat.mul_pos hm hn)]
  have key0 := mul_le_mul_of_nonneg_left hn1 (mul_nonneg hm1.le hH)
  have key2 : (m : ℝ) * n * (Real.binEntropy κ + κ * Real.log (Fintype.card A)) ≤
      m * n * ε := mul_le_mul_of_nonneg_left hκε (by positivity)
  have hdiv : Real.log N0 / n * (m * n) = m * Real.log N0 := by
    field_simp
  push_cast
  rw [add_mul, hdiv]
  nlinarith

theorem topEntropyOn_eq_topEntropy_subgroupOf_of_normal [Fintype A] [Nonempty A]
    (hn : ∀ j, (c j).Normal) (hf : ∀ j, (c j).FiniteIndex) (X : Set (H → A)) :
    topEntropyOn (Γ := H) (fun j => G ⧸ c j) X = topEntropy X (fun j => (c j).subgroupOf H) :=
  le_antisymm (topEntropyOn_le_topEntropy_subgroupOf_of_normal H hn hf X)
    (topEntropy_subgroupOf_le_of_normal H hn hf X)

end Topological

section Measure

open MulAction Filter MeasureTheory

variable {G : Type*} [Group G] (H : Subgroup G) {A : Type*} {c : ℕ → Subgroup G}

theorem relMeasureEntropyOn_subgroupOf_le_of_normal {A' : Type*} [Finite A] [MeasurableSpace A]
    (hn : ∀ j, (c j).Normal) (hf : ∀ j, (c j).FiniteIndex) (μ : Measure (H → A)) (q : A → A') :
    relMeasureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ q ≤
      relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q := by
  apply relMeasureEntropyOn_le_relMeasureEntropyOn
  intro W ε hε
  refine ⟨W, ε, hε, Eventually.of_forall fun j => ?_⟩
  have := hn j
  have := hf j
  have := finite_orbits H (c j)
  have := finite_quotient_subgroupOf H (c j)
  let : Fintype (orbitRel.Quotient H (G ⧸ c j)) := Fintype.ofFinite _
  show logCard ((fun φ : H ⧸ (c j).subgroupOf H → A => q ∘ φ) ''
      measureMicrostatesOn (H ⧸ (c j).subgroupOf H) μ W ε).ncard /
      (Nat.card (H ⧸ (c j).subgroupOf H) : EReal) ≤
    logCard ((fun φ : G ⧸ c j → A => q ∘ φ) ''
      measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W ε).ncard / (Nat.card (G ⧸ c j) : EReal)
  rw [card_quotient_eq_mul H (c j), Nat.card_eq_fintype_card (α := orbitRel.Quotient H _)]
  have hn : 0 < Nat.card (H ⧸ (c j).subgroupOf H) := Nat.card_pos
  have hm : 0 < Fintype.card (orbitRel.Quotient H (G ⧸ c j)) :=
    Fintype.card_pos_iff.2 ⟨Quotient.mk _ ((1 : G) : G ⧸ c j)⟩
  apply logCard_div_le_of_pow_le hm hn
  have hpow := pow_ncard_le_ncard_image (fun f : H ⧸ (c j).subgroupOf H → A => q ∘ f)
    (measureMicrostatesOn (H ⧸ (c j).subgroupOf H) μ W ε)
    (orbitCurry H (c j) '' measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W ε)
    (fun Ψ hΨ => ⟨orbitUncurry H (c j) Ψ,
      orbitUncurry_mem_measureMicrostatesOn H (c j) μ W ε Ψ hΨ, orbitCurry_uncurry H (c j) Ψ⟩)
  have himg : (fun Ψ => (fun f : H ⧸ (c j).subgroupOf H → A => q ∘ f) ∘ Ψ) ''
      (orbitCurry H (c j) '' measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W ε) =
      orbitCurry H (c j) '' ((fun φ : G ⧸ c j → A => q ∘ φ) ''
        measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W ε) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [himg, Set.ncard_image_of_injective _ (orbitCurry_injective H (c j))] at hpow
  exact hpow

end Measure

section Ergodic

open MulAction Filter MeasureTheory Finset

variable {G : Type*} [Group G] {H : Subgroup G} {A : Type*} [MeasurableSpace A]

theorem relMeasureEntropyOn_le_subgroupOf_of_ergodic_of_normal [Countable G]
    [Fintype A] [Nonempty A] [MeasurableSingletonClass A] {c : ℕ → Subgroup G}
    (hn : ∀ j, (c j).Normal) (hf : ∀ j, (c j).FiniteIndex)
    (μ : Measure (H → A)) [IsProbabilityMeasure μ] (hμ : IsShiftInvariant μ)
    (herg : IsShiftErgodic μ) {A' : Type*} (q : A → A') :
    relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q ≤
      relMeasureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ q := by
  classical
  apply relMeasureEntropyOn_le_relMeasureEntropyOn_of_add
  intro W ε hε η hη
  obtain ⟨κ, hκ0, -, hκ2, hκη⟩ :=
    exists_small_parameter (Real.log (Fintype.card A)) 1 η one_pos hη
  set K : ℝ := (((Fintype.card (W → A) : ℕ)) : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  set δ₀ : ℝ := κ * ε ^ 2 / (2 * (K + 1)) with hδ₀_def
  have hδ₀ : 0 < δ₀ := by positivity
  have hdata : ∀ a : W → A, ∃ (ι : Type) (s : Finset ι) (t : ι → ℝ) (k : ι → H),
      (∀ i ∈ s, 0 ≤ t i) ∧ ∑ i ∈ s, t i = 1 ∧
      ∫ x, (∑ i ∈ s, t i * cylinderIndicator W a (shift (k i) x) -
        ∫ y, cylinderIndicator W a y ∂μ) ^ 2 ∂μ < δ₀ := fun a =>
    exists_convex_average_close μ hμ herg (measurable_cylinderIndicator W a)
      (abs_cylinderIndicator_le W a) hδ₀
  choose ι s t k ht0 ht1 hint using hdata
  set W'' : Finset H := W ∪ univ.biUnion fun a : W → A =>
    (s a).biUnion fun i => W.image fun w => (k a i)⁻¹ * w with hW''
  have hmemW : ∀ (a : W → A), ∀ i ∈ s a, ∀ w : W, (k a i)⁻¹ * (w : H) ∈ W'' := by
    intro a i hi w
    exact mem_union_right _ (mem_biUnion.2 ⟨a, mem_univ _, mem_biUnion.2 ⟨i, hi,
      mem_image_of_mem _ w.2⟩⟩)
  set M : ℝ := (((Fintype.card (W'' → A) : ℕ)) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  set ε'' : ℝ := κ * ε ^ 2 / (2 * (K + 1) * (M + 1)) with hε''_def
  have hε'' : 0 < ε'' := by positivity
  refine ⟨W'', ε'', hε'', Eventually.of_forall fun j => ?_⟩
  have := hn j
  have := hf j
  have := finite_orbits H (c j)
  have := finite_quotient_subgroupOf H (c j)
  let : Fintype (G ⧸ c j) := Fintype.ofFinite _
  let : Fintype (orbitRel.Quotient H (G ⧸ c j)) := Fintype.ofFinite _
  let : Fintype (H ⧸ (c j).subgroupOf H) := Fintype.ofFinite _
  set g : (W → A) → (H → A) → ℝ := fun a x =>
    ∑ i ∈ s a, t a i * cylinderIndicator W a (shift (k a i) x) with hg
  have hgdep : ∀ a x y, (∀ w ∈ W'', x w = y w) → g a x = g a y := by
    intro a x y hxy
    simp only [hg]
    refine sum_congr rfl fun i hi => ?_
    congr 1
    rw [cylinderIndicator_apply, cylinderIndicator_apply]
    have hiff : shift (k a i) x ∈ cylinder W a ↔ shift (k a i) y ∈ cylinder W a := by
      simp only [B0135.cylinder, Set.mem_ofPred_eq, shift]
      constructor
      · intro h w
        rw [← hxy _ (hmemW a i hi w)]
        exact h w
      · intro h w
        rw [hxy _ (hmemW a i hi w)]
        exact h w
    by_cases hx : shift (k a i) x ∈ cylinder W a
    · rw [ite_eq_left hx, ite_eq_left (hiff.1 hx)]
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hiff.2 h))]
  have hg01 : ∀ a x, 0 ≤ g a x ∧ g a x ≤ 1 := by
    intro a x
    have hind : ∀ y, 0 ≤ cylinderIndicator W a y ∧ cylinderIndicator W a y ≤ 1 := fun y => by
      rw [cylinderIndicator_apply]
      split_ifs <;> norm_num
    constructor
    · exact sum_nonneg fun i hi => mul_nonneg (ht0 a i hi) (hind _).1
    · calc g a x ≤ ∑ i ∈ s a, t a i * 1 :=
            sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hind _).2 (ht0 a i hi)
        _ = 1 := by simp [ht1 a]
  have hgbd : ∀ a x, |g a x - (μ (cylinder W a)).toReal| ≤ 1 := by
    intro a x
    have h1 := hg01 a x
    have h2 : 0 ≤ (μ (cylinder W a)).toReal := ENNReal.toReal_nonneg
    have h3 : (μ (cylinder W a)).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := cylinder W a))
      rwa [ENNReal.toReal_one] at this
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hgavg : ∀ a (φ : H ⧸ (c j).subgroupOf H → A),
      ∑ x, g a (nameOn φ x) = ∑ x, cylinderIndicator W a (nameOn φ x) := by
    intro a φ
    simp only [hg]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_shift_nameOn]
    rw [← Finset.sum_mul, ht1 a, one_mul]
  have hgint : ∀ a, ∫ x, (g a x - (μ (cylinder W a)).toReal) ^ 2 ∂μ ≤ δ₀ := by
    intro a
    have := (hint a).le
    rwa [integral_cylinderIndicator] at this
  show logCard ((fun φ : G ⧸ c j → A => q ∘ φ) ''
      measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W'' ε'').ncard /
      (Nat.card (G ⧸ c j) : EReal) ≤ (η : EReal) +
    logCard ((fun φ : H ⧸ (c j).subgroupOf H → A => q ∘ φ) ''
      measureMicrostatesOn (H ⧸ (c j).subgroupOf H) μ W ε).ncard /
      (Nat.card (H ⧸ (c j).subgroupOf H) : EReal)
  set good := measureMicrostatesOn (H ⧸ (c j).subgroupOf H) μ W ε with hgood
  set T := orbitCurry H (c j) '' measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W'' ε'' with hT_def
  have hm : 0 < Fintype.card (orbitRel.Quotient H (G ⧸ c j)) :=
    Fintype.card_pos_iff.2 ⟨Quotient.mk _ ((1 : G) : G ⧸ c j)⟩
  have hT : ∀ Ψ ∈ T, ((univ.filter fun o => Ψ o ∉ good).card : ℝ) ≤
      κ * Fintype.card (orbitRel.Quotient H (G ⧸ c j)) := by
    rintro _ ⟨ψ, hψ, rfl⟩
    have hb := card_bad_orbits_mul_sq_le (c j) μ W W'' hε g hgdep hgbd hgavg hgint hψ
    rw [← hK, ← hM] at hb
    have hε2 : 0 < ε ^ 2 := by positivity
    have ho0 : (0 : ℝ) ≤ Fintype.card (orbitRel.Quotient H (G ⧸ c j)) := Nat.cast_nonneg _
    have hsum : δ₀ + M * ε'' ≤ κ * ε ^ 2 / (K + 1) := by
      have h1 : M * ε'' ≤ κ * ε ^ 2 / (2 * (K + 1)) := by
        rw [hε''_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hκ0 hε2]
      rw [hδ₀_def]
      have : κ * ε ^ 2 / (2 * (K + 1)) + κ * ε ^ 2 / (2 * (K + 1)) = κ * ε ^ 2 / (K + 1) := by
        field_simp
        ring
      linarith
    have hKfrac : K * (κ * ε ^ 2 / (K + 1)) ≤ κ * ε ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hκ0 hε2]
    have hfinal : ((univ.filter fun o => orbitCurry H (c j) ψ o ∉ good).card : ℝ) * ε ^ 2 ≤
        κ * Fintype.card (orbitRel.Quotient H (G ⧸ c j)) * ε ^ 2 := by
      calc _ ≤ K * Fintype.card (orbitRel.Quotient H (G ⧸ c j)) * (δ₀ + M * ε'') := hb
        _ ≤ K * Fintype.card (orbitRel.Quotient H (G ⧸ c j)) * (κ * ε ^ 2 / (K + 1)) :=
            mul_le_mul_of_nonneg_left hsum (mul_nonneg hK0 ho0)
        _ = Fintype.card (orbitRel.Quotient H (G ⧸ c j)) * (K * (κ * ε ^ 2 / (K + 1))) := by
            ring
        _ ≤ Fintype.card (orbitRel.Quotient H (G ⧸ c j)) * (κ * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hKfrac ho0
        _ = κ * Fintype.card (orbitRel.Quotient H (G ⧸ c j)) * ε ^ 2 := by ring
    exact le_of_mul_le_mul_right hfinal hε2
  have hbound := ncard_image_le_of_few_bad (fun f : H ⧸ (c j).subgroupOf H → A => q ∘ f)
    good hκ0 hκ2 T hT
  have himg : (fun Ψ => (fun f : H ⧸ (c j).subgroupOf H → A => q ∘ f) ∘ Ψ) '' T =
      orbitCurry H (c j) '' ((fun φ : G ⧸ c j → A => q ∘ φ) ''
        measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W'' ε'') := by
    rw [hT_def, Set.image_image, Set.image_image]
    rfl
  rw [himg, Set.ncard_image_of_injective _ (orbitCurry_injective H (c j)), Nat.card_fun,
    Nat.card_eq_fintype_card (α := A)] at hbound
  have hV : Nat.card (G ⧸ c j) = Fintype.card (orbitRel.Quotient H (G ⧸ c j)) *
      Nat.card (H ⧸ (c j).subgroupOf H) := by
    rw [card_quotient_eq_mul H (c j), Nat.card_eq_fintype_card (α := orbitRel.Quotient H _)]
  have hn : 0 < Nat.card (H ⧸ (c j).subgroupOf H) := Nat.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  rw [hV]
  generalize ((fun φ : G ⧸ c j → A => q ∘ φ) ''
    measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W'' ε'').ncard = NV at hbound ⊢
  generalize ((fun f : H ⧸ (c j).subgroupOf H → A => q ∘ f) '' good).ncard = N0 at hbound ⊢
  generalize Fintype.card (orbitRel.Quotient H (G ⧸ c j)) = m at hm hbound ⊢
  generalize Nat.card (H ⧸ (c j).subgroupOf H) = n at hn hbound ⊢
  rcases Nat.eq_zero_or_pos NV with h0 | h0
  · rw [h0, logCard_zero_div _ (Nat.mul_pos hm hn).ne']
    exact bot_le
  have hN0 : 0 < N0 := by
    rcases Nat.eq_zero_or_pos N0 with hg | hg
    · rw [hg, Nat.cast_zero, zero_pow hm.ne', mul_zero, zero_mul] at hbound
      exact absurd hbound (not_le.2 (by exact_mod_cast h0))
    · exact hg
  rw [logCard_div_eq h0.ne', logCard_div_eq hN0.ne', ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hH : 0 ≤ Real.binEntropy κ := Real.binEntropy_nonneg hκ0.le (by linarith)
  have hpos1 : 0 < Real.exp (m * Real.binEntropy κ) := Real.exp_pos _
  have hpos2 : (0 : ℝ) < (N0 : ℝ) ^ m := by
    have : (0 : ℝ) < N0 := by exact_mod_cast hN0
    positivity
  have hCpos : (0 : ℝ) < ((Fintype.card A ^ n : ℕ) : ℝ) := by
    have : 0 < Fintype.card A ^ n := pow_pos hA n
    exact_mod_cast this
  have hpos3 : (0 : ℝ) < ((Fintype.card A ^ n : ℕ) : ℝ) ^ (κ * m) :=
    Real.rpow_pos_of_pos hCpos _
  have hlog : Real.log NV ≤ m * Real.binEntropy κ + m * Real.log N0 +
      κ * m * (n * Real.log (Fintype.card A)) := by
    calc Real.log NV
        ≤ Real.log (Real.exp (m * Real.binEntropy κ) * (N0 : ℝ) ^ m *
            ((Fintype.card A ^ n : ℕ) : ℝ) ^ (κ * m)) :=
          Real.log_le_log (by exact_mod_cast h0) hbound
      _ = m * Real.binEntropy κ + m * Real.log N0 +
            κ * m * (n * Real.log (Fintype.card A)) := by
          rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne', Real.log_mul hpos1.ne' hpos2.ne',
            Real.log_exp, Real.log_pow, Real.log_rpow hCpos, Nat.cast_pow, Real.log_pow]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm1 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ (by exact_mod_cast Nat.mul_pos hm hn)]
  have key0 := mul_le_mul_of_nonneg_left hn1 (mul_nonneg hm1.le hH)
  have key2 : (m : ℝ) * n * (Real.binEntropy κ + κ * Real.log (Fintype.card A)) ≤
      m * n * η := mul_le_mul_of_nonneg_left hκη (by positivity)
  have hdiv : Real.log N0 / n * (m * n) = m * Real.log N0 := by
    field_simp
  push_cast
  rw [add_mul, hdiv]
  nlinarith

end Ergodic

end P0046
