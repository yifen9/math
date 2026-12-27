module

public import P0046.Kerr

@[expose] public section

namespace P0046

open B0135 MeasureTheory Filter

theorem cor_kerr_le_of_measurableSpace {G : Type*} [Group G] (H : Subgroup G)
    {c : ℕ → Subgroup G} (hc : IsResidualChain c) (hH : ⨅ j, (H ⊔ c j) = H)
    (hind : H.index = 0) {Z : Type} [MeasurableSpace Z] [MulAction H Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (hμ : ∀ h : H, μ.map (h • ·) = μ) :
    partitionEntropy (Γ := H) (fun j => H ⧸ (c j).subgroupOf H) μ ≤
      partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) :=
  (partitionEntropy_subgroupOf_le H hact μ hc).trans
    (partitionEntropy_le_coinducedSpaceMeasure hact μ hμ hc hH hind)

theorem cor_kerr_ergodic_of_measurableSpace {G : Type*} [Group G] [Countable G]
    (H : Subgroup G) {c : ℕ → Subgroup G} (hc : IsResidualChain c)
    (hH : ⨅ j, (H ⊔ c j) = H) (hind : H.index = 0) {Z : Type} [MeasurableSpace Z]
    [MulAction H Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (hact : ∀ h : H, Measurable (h • · : Z → Z)) (hμ : ∀ h : H, μ.map (h • ·) = μ)
    (herg : IsActionErgodic H μ) :
    partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) =
      partitionEntropy (Γ := H) (fun j => H ⧸ (c j).subgroupOf H) μ :=
  le_antisymm
    ((partitionEntropy_coinducedSpaceMeasure_le hact μ hμ hc hH hind).trans
      (partitionEntropy_le_subgroupOf_of_ergodic H hact μ hμ herg hc))
    (cor_kerr_le_of_measurableSpace H hc hH hind μ hact hμ)

theorem coinducedShift_empty {G A : Type*} [Group G] (H : Subgroup G) :
    coinducedShift H (∅ : Set (H → A)) = ∅ :=
  Set.subset_empty_iff.1 fun _ hy => (hy 1 : False).elim

theorem topEntropyOn_empty {Γ A : Type*} [Group Γ] (V : ℕ → Type*) [∀ j, MulAction Γ (V j)]
    [∀ j, Finite (V j)] [∀ j, Nonempty (V j)] :
    topEntropyOn V (∅ : Set (Γ → A)) = ⊥ := by
  have hj : ∀ j, logCard (topMicrostates V (∅ : Set (Γ → A)) ∅ (1 / 2) j).ncard /
      (Nat.card (V j) : EReal) = ⊥ := by
    intro j
    have hpos : 0 < Nat.card (V j) := Nat.card_pos
    have hE : topMicrostates V (∅ : Set (Γ → A)) ∅ (1 / 2) j = ∅ := by
      refine Set.subset_empty_iff.1 fun φ hφ => ?_
      exfalso
      change ((forbiddenPoints (∅ : Set (Γ → A)) ∅ φ).ncard : ℝ) ≤ 1 / 2 * Nat.card (V j) at hφ
      have hF : forbiddenPoints (∅ : Set (Γ → A)) ∅ φ = Set.univ := by
        refine Set.eq_univ_of_forall fun v => ?_
        rintro ⟨x, hx, -⟩
        simp at hx
      rw [hF, Set.ncard_univ] at hφ
      have h0 : (0 : ℝ) < Nat.card (V j) := by exact_mod_cast hpos
      linarith
    rw [hE, Set.ncard_empty, logCard_zero_div _ hpos.ne']
  rw [topEntropyOn_eq]
  apply le_bot_iff.1
  refine (iInf_le _ (∅ : Finset Γ)).trans ?_
  refine (iInf_le _ (1 / 2 : ℝ)).trans ?_
  refine (iInf_le _ (by norm_num : (0 : ℝ) < 1 / 2)).trans ?_
  simp only [hj, limsup_const, le_refl]

theorem cor_empty {G A : Type*} [Group G] (H : Subgroup G) {c : ℕ → Subgroup G}
    (hn : ∀ j, (c j).Normal) (hf : ∀ j, (c j).FiniteIndex) :
    coinducedShift H (∅ : Set (H → A)) = ∅ ∧
      topEntropy (coinducedShift H (∅ : Set (H → A))) c = ⊥ ∧
      topEntropyOn (Γ := H) (fun j => G ⧸ c j) (∅ : Set (H → A)) = ⊥ ∧
      topEntropy (∅ : Set (H → A)) (fun j => (c j).subgroupOf H) = ⊥ := by
  have hfin : ∀ j, Finite (G ⧸ c j) := fun j => by
    have := hf j
    infer_instance
  have hfin' : ∀ j, Finite (H ⧸ (c j).subgroupOf H) := fun j => by
    have := hn j
    have := hf j
    exact finite_quotient_subgroupOf H (c j)
  refine ⟨coinducedShift_empty H, ?_, topEntropyOn_empty (Γ := H) (fun j => G ⧸ c j),
    topEntropyOn_empty (Γ := H) (fun j => H ⧸ (c j).subgroupOf H)⟩
  rw [coinducedShift_empty H]
  exact topEntropyOn_empty (Γ := G) (fun j => G ⧸ c j)

theorem exists_mem_closure_iff {Γ A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (X : Set (Γ → A)) (W : Finset Γ) (p : Γ → A) :
    (∃ x ∈ closure X, ∀ w ∈ W, x w = p w) ↔ ∃ x ∈ X, ∀ w ∈ W, x w = p w := by
  constructor
  · rintro ⟨x, hx, hxp⟩
    have hS : IsOpen (⋂ w ∈ W, (fun y : Γ → A => y w) ⁻¹' {p w}) :=
      isOpen_biInter_finset fun w _ =>
        (continuous_apply w).isOpen_preimage _ (isOpen_discrete _)
    have hxS : x ∈ ⋂ w ∈ W, (fun y : Γ → A => y w) ⁻¹' {p w} :=
      Set.mem_iInter₂.2 fun w hw => hxp w hw
    obtain ⟨y, hyS, hyX⟩ := mem_closure_iff.1 hx _ hS hxS
    exact ⟨y, hyX, fun w hw => Set.mem_iInter₂.1 hyS w hw⟩
  · rintro ⟨x, hx, hxp⟩
    exact ⟨x, subset_closure hx, hxp⟩

theorem topEntropyOn_closure {Γ A : Type*} [Group Γ] [TopologicalSpace A] [DiscreteTopology A]
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] (X : Set (Γ → A)) :
    topEntropyOn V (closure X) = topEntropyOn V X := by
  unfold topEntropyOn
  simp only [exists_mem_closure_iff]

theorem relMeasureEntropyOn_eq_bot_of_subsingleton {Γ A A' : Type*} [Group Γ]
    [MeasurableSpace A] (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] [∀ j, Subsingleton (V j)]
    [∀ j, Nonempty (V j)] (μ : Measure (Γ → A)) (q : A → A') (W : Finset Γ) (a : W → A)
    (ha : (μ (cylinder W a)).toReal = 1 / 2) :
    relMeasureEntropyOn V μ q = ⊥ := by
  have hE : ∀ j, {φ : V j → A | ∀ b : W → A,
      |frequencyOn φ W b - (μ (cylinder W b)).toReal| < 1 / 2} = ∅ := by
    intro j
    refine Set.subset_empty_iff.1 fun φ hφ => ?_
    exfalso
    have h1 : |frequencyOn φ W a - (μ (cylinder W a)).toReal| < 1 / 2 := hφ a
    have hcard : Nat.card (V j) = 1 := Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
    have hle : {v : V j | nameOn φ v ∈ cylinder W a}.ncard ≤ 1 := by
      rw [← hcard, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _)
    unfold frequencyOn at h1
    rw [hcard, ha] at h1
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h | h
    · rw [h] at h2
      norm_num at h2
    · rw [h] at h3
      norm_num at h3
  have hj : ∀ j, logCard ((fun φ : V j → A => q ∘ φ) '' {φ : V j → A | ∀ b : W → A,
      |frequencyOn φ W b - (μ (cylinder W b)).toReal| < 1 / 2}).ncard /
      (Nat.card (V j) : EReal) = ⊥ := by
    intro j
    rw [hE j, Set.image_empty, Set.ncard_empty, logCard_zero_div _ Nat.card_pos.ne']
  unfold relMeasureEntropyOn
  apply le_bot_iff.1
  refine (iInf_le _ W).trans ?_
  refine (iInf_le _ (1 / 2 : ℝ)).trans ?_
  refine (iInf_le _ (by norm_num : (0 : ℝ) < 1 / 2)).trans ?_
  simp only [hj, limsup_const, le_refl]

end P0046
