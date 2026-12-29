module

public import P0061.Sums
public import B0175.Entropy.KazhdanSequence
public import B0175.Entropy.FreeSequenceEntropy

@[expose] public section

namespace P0061

open B0080 B0175 MeasureTheory Lueck Filter Topology

theorem kazhdan_sequences (p : ℕ) [Fact p.Prime] :
    RealizesEntropySequences p (kazhdanGroup (Lueck.Setting.ofPrime p)) := by
  have : Countable (kazhdanGroup (Lueck.Setting.ofPrime p)) := countable_of_fg
  refine ⟨kazhdanTwist (Lueck.Setting.ofPrime p), fun L _ => ?_⟩
  obtain ⟨s, X, μ, hXc, hXs, hμ, hμX, hμs, hval⟩ := entropy_sequence_of_embedding
    (Lueck.Setting.ofPrime p) (kazhdanMap_injective _) (kazhdanTwist _)
    (kazhdanTwist_kazhdanMap _) (kazhdanMap_chain _) L
  have e := Finite.equivFin (SequenceAlphabet (Lueck.Setting.ofPrime p) s)
  refine ⟨Nat.card (SequenceAlphabet (Lueck.Setting.ofPrime p) s),
    relabel e '' X, μ.map (relabel e),
    isClosed_relabel_image e hXc, fun g x hx => shift_mem_relabel_image e hXs g hx,
    (Measure.isProbabilityMeasure_map_iff (measurable_relabel e).aemeasurable).mpr hμ,
    map_relabel_image e μ hμX, map_relabel_shift e μ hμs, fun a ha => ?_⟩
  obtain ⟨c, hc, hcp, hcb⟩ := hval a ha
  refine ⟨c, hc, hcp, fun b => ?_⟩
  rw [soficMeasureEntropy_relabel, soficTopologicalEntropy_relabel]
  exact hcb b

theorem kazhdan_full_range (p : ℕ) [Fact p.Prime] :
    HasFullHaarEntropyRange p (kazhdanGroup (Lueck.Setting.ofPrime p)) := by
  have : Countable (kazhdanGroup (Lueck.Setting.ofPrime p)) := countable_of_fg
  have hθ := kazhdanMap_injective (Lueck.Setting.ofPrime p)
  obtain ⟨μ, hμ, hμX, hinv, hval⟩ :=
    every_value_of_comap (Lueck.Setting.ofPrime p) hθ (kazhdanMap_chain _)
  exact ⟨limitSubshift _ hθ, μ, isClosed_limitSubshift _ hθ,
    fun g x hx => shift_mem_limitSubshift _ hθ g hx, hμ, hμX, hinv,
    fun g hg => essentially_free_of_embedding _ hθ hinv hg, hval⟩

theorem kazhdan_sums (p : ℕ) [Fact p.Prime] :
    RealizesHaarEntropySums p (kazhdanGroup (Lueck.Setting.ofPrime p)) := by
  have : Countable (kazhdanGroup (Lueck.Setting.ofPrime p)) := countable_of_fg
  exact haar_entropy_sums_of_comap _ (kazhdanMap_injective _) (kazhdanMap_chain _)

theorem free_sequences (p : ℕ) [Fact p.Prime] :
    RealizesEntropySequences p (FreeGroup (Fin (schreierRank (Lueck.Setting.ofPrime p)))) := by
  have : Countable (FreeGroup (Fin (schreierRank (Lueck.Setting.ofPrime p)))) := countable_of_fg
  refine ⟨freeTwist (Lueck.Setting.ofPrime p), fun L _ => ?_⟩
  obtain ⟨s, X, μ, hXc, hXs, hμ, hμX, hμs, hval⟩ := free_entropy_sequence
    (Lueck.Setting.ofPrime p) (freeSchreierMap_injective _)
    (fun s h hh => positionEmbedding_mem_range_freeSchreierMap _ s h hh)
    (inr_mem_range_freeSchreierMap _) (freeTwist _) (freeSchreierMap_freeTwist _)
    (baseProjection_freeSchreierMap_mem _) L
  have e := Finite.equivFin (FreeSequenceAlphabet (Lueck.Setting.ofPrime p) s)
  refine ⟨Nat.card (FreeSequenceAlphabet (Lueck.Setting.ofPrime p) s), relabel e '' X,
    μ.map (relabel e), isClosed_relabel_image e hXc,
    fun g x hx => shift_mem_relabel_image e hXs g hx,
    (Measure.isProbabilityMeasure_map_iff (measurable_relabel e).aemeasurable).mpr hμ,
    map_relabel_image e μ hμX, map_relabel_shift e μ hμs, fun a ha => ?_⟩
  obtain ⟨c, hc, hcp, hcb⟩ := hval a ha
  refine ⟨c, hc, hcp, fun b => ?_⟩
  rw [soficMeasureEntropy_relabel, soficTopologicalEntropy_relabel]
  exact hcb b

theorem free_full_range (p : ℕ) [Fact p.Prime] :
    HasFullHaarEntropyRange p (FreeGroup (Fin (schreierRank (Lueck.Setting.ofPrime p)))) := by
  have : Countable (FreeGroup (Fin (schreierRank (Lueck.Setting.ofPrime p)))) := countable_of_fg
  have hθ := freeSchreierMap_injective (Lueck.Setting.ofPrime p)
  have hpos := positionEmbedding_mem_range_freeSchreierMap (Lueck.Setting.ofPrime p)
  obtain ⟨μ, hμ, hμX, hinv, hfree, hval⟩ := every_value_of_free hθ hpos
    (inr_mem_range_freeSchreierMap _) (baseProjection_freeSchreierMap_mem _)
  exact ⟨freeLimitSubshift hθ hpos, μ, isClosed_freeLimitSubshift hθ hpos,
    fun g x hx => shift_mem_freeLimitSubshift hθ hpos g hx, hμ, hμX, hinv, hfree, hval⟩

theorem free_sums (p : ℕ) [Fact p.Prime] :
    RealizesHaarEntropySums p (FreeGroup (Fin (schreierRank (Lueck.Setting.ofPrime p)))) := by
  have : Countable (FreeGroup (Fin (schreierRank (Lueck.Setting.ofPrime p)))) := countable_of_fg
  exact haar_entropy_sums_of_free _ (freeSchreierMap_injective _)
    (positionEmbedding_mem_range_freeSchreierMap _) (inr_mem_range_freeSchreierMap _)
    (baseProjection_freeSchreierMap_mem _)

theorem cor_common_hosts : ∀ p : ℕ, p.Prime →
    (∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧ RealizesEntropySequences p G ∧
      HasFullHaarEntropyRange p G ∧ RealizesHaarEntropySums p G) ∧
    ∃ r : ℕ, RealizesEntropySequences p (FreeGroup (Fin r)) ∧
      HasFullHaarEntropyRange p (FreeGroup (Fin r)) ∧
      RealizesHaarEntropySums p (FreeGroup (Fin r)) := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨⟨kazhdanGroup (Lueck.Setting.ofPrime p), inferInstance, inferInstance,
    hasPropertyT_of_real (hasKazhdanPropertyT_augmentationKernel _ _),
    kazhdan_sequences p, kazhdan_full_range p, kazhdan_sums p⟩,
    schreierRank (Lueck.Setting.ofPrime p), free_sequences p, free_full_range p, free_sums p⟩

open Classical in
def RealizesPrefixCompatibleSums (p : ℕ) (G : Type) [Group G] : Prop :=
  ∃ (X : AddSubgroup (G → ℕ → ZMod p)) (μ : Measure (G → ℕ → ZMod p)) (d : ℕ) (w : ℕ → ℝ),
    IsFreeHaarSystem X μ ∧ 0 < d ∧ (∀ k, 0 < w k) ∧ Tendsto w atTop (𝓝 0) ∧ ¬ Summable w ∧
    (∀ a : ENNReal, ∃ T : Set ℕ, ∑' k, T.indicator (fun k => ENNReal.ofReal (w k)) k = a) ∧
    (∀ m : ℕ, 0 < m → ∃ Y : AddSubgroup (G → Fin (m * d) → ZMod p),
      (Y : Set (G → Fin (m * d) → ZMod p)) =
        firstCoordinates (m * d) '' (X : Set (G → ℕ → ZMod p)) ∧
      IsFreeHaarSystem Y (μ.map (firstCoordinates (m * d)))) ∧
    ∀ T : Set ℕ, ∃ c : ℕ → Subgroup G, IsResidualChain c ∧ (∀ j, ∃ e, (c j).index = p ^ e) ∧
      coordinateSoficMeasureEntropy μ c =
        ((∑' k, T.indicator (fun k => ENNReal.ofReal (w k)) k : ENNReal) : EReal) ∧
      coordinateSoficTopologicalEntropy (X : Set (G → ℕ → ZMod p)) c =
        ((∑' k, T.indicator (fun k => ENNReal.ofReal (w k)) k : ENNReal) : EReal) ∧
      ∀ m : ℕ, soficMeasureEntropy (μ.map (firstCoordinates (m * d))) c =
          ((∑ k : Fin m, if (k : ℕ) ∈ T then w k else 0 : ℝ) : EReal) ∧
        soficTopologicalEntropy (firstCoordinates (m * d) '' (X : Set (G → ℕ → ZMod p))) c =
          ((∑ k : Fin m, if (k : ℕ) ∈ T then w k else 0 : ℝ) : EReal)

theorem prefixCompatible_of_comap (S : Lueck.Setting) {Γ : Type} [Group Γ] [Countable Γ]
    {θ : ExtendedGroup S →* Γ} (hθ : Function.Injective θ)
    (hchain : ∀ R : ℕ → Subgroup (ExtendedGroup S), IsResidualChain R →
      (∀ j, HasPowerIndex S.p (R j)) → ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧
        (∀ j, HasPowerIndex S.p (c j)) ∧ (∀ j, (c j).comap θ = R j) ∧
          ⨅ j, (θ.range ⊔ c j) = θ.range) :
    RealizesPrefixCompatibleSums S.p Γ := by
  obtain ⟨μ, hμ, hμX, hinv⟩ := exists_haarMeasure (limitSubshift S hθ)
    (isClosed_limitSubshift S hθ)
  refine ⟨limitSubshift S hθ, μ, Module.finrank (ZMod S.p) S.F, levelWeight S,
    ⟨isClosed_limitSubshift S hθ, fun g x hx => shift_mem_limitSubshift S hθ g hx, hμ, hμX,
      hinv, fun g hg => essentially_free_of_embedding S hθ hinv hg⟩,
    finrank_pos S, levelWeight_pos S, tendsto_levelWeight S, not_summable_levelWeight S,
    exists_levelWeight_subseries S, fun m hm' => ?_, fun T => ?_⟩
  · set n := m * Module.finrank (ZMod S.p) S.F with hn_def
    have hm := measurable_firstCoordinates (G := Γ) (A := ZMod S.p) n
    have hcoe : ((limitSubshift S hθ).map (truncation Γ n) : Set (Γ → Fin n → ZMod S.p)) =
        firstCoordinates n '' (limitSubshift S hθ : Set (Γ → ℕ → ZMod S.p)) := by
      rw [AddSubgroup.coe_map]
      rfl
    have hn : Module.finrank (ZMod S.p) S.F ≤ n := Nat.le_mul_of_pos_left _ hm'
    refine ⟨(limitSubshift S hθ).map (truncation Γ n), hcoe, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcoe]
      exact ((isClosed_limitSubshift S hθ).isCompact.image
        (continuous_firstCoordinates n)).isClosed
    · rintro g _ ⟨x, hx, rfl⟩
      exact ⟨_, shift_mem_limitSubshift S hθ g hx, rfl⟩
    · exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    · have : IsProbabilityMeasure (μ.map (firstCoordinates n)) :=
        (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
      rw [hcoe]
      refine le_antisymm prob_le_one ?_
      rw [← hμX]
      exact (measure_mono (Set.subset_preimage_image _ _)).trans
        (Measure.le_map_apply hm.aemeasurable _)
    · rintro _ ⟨y, hy, rfl⟩
      have hadd : Measurable fun x : Γ → Fin n → ZMod S.p => x + truncation Γ n y :=
        (continuous_add_const _).measurable
      have hadd' : Measurable fun x : Γ → ℕ → ZMod S.p => x + y :=
        (continuous_add_const _).measurable
      rw [Measure.map_map hadd hm]
      have e : (fun x => x + truncation Γ n y) ∘ firstCoordinates n =
          firstCoordinates n ∘ fun x => x + y := rfl
      rw [e, ← Measure.map_map hm hadd', hinv y hy]
    · intro g hg
      have hpre : firstCoordinates n ⁻¹' {x : Γ → Fin n → ZMod S.p | ∀ h, x (g⁻¹ * h) = x h} =
          (coordinateShiftFixedPoints g (ZMod S.p) n : Set (Γ → ℕ → ZMod S.p)) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
        exact ⟨fun h h' i => congrFun (h h') i, fun h h' => funext (h h')⟩
      have hmeas : MeasurableSet {x : Γ → Fin n → ZMod S.p | ∀ h, x (g⁻¹ * h) = x h} := by
        have e : {x : Γ → Fin n → ZMod S.p | ∀ h, x (g⁻¹ * h) = x h} =
            ⋂ h, ⋂ i : Fin n, {x | x (g⁻¹ * h) i = x h i} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          exact ⟨fun hx h i => congrFun (hx h) i, fun hx h => funext (hx h)⟩
        rw [e]
        exact MeasurableSet.iInter fun h => MeasurableSet.iInter fun i =>
          measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_pi_apply _))
            ((measurable_pi_apply i).comp (measurable_pi_apply _))
      rw [Measure.map_apply hm hmeas, hpre]
      exact measure_eq_zero_of_relIndex_eq_zero hinv
        (measurableSet_coordinateShiftFixedPoints S g n)
        (relIndex_coordinateShiftFixedPoints S hθ hg hn)
  · obtain ⟨c, hc, hcp, hcR, hsup⟩ := hchain (depthChain S (subseriesDepth S T))
      (isResidualChain_depthChain S _) (hasPowerIndex_depthChain S _)
    have : ∀ j, (c j).Normal := hc.1
    have : ∀ j, (c j).FiniteIndex := hc.2.1
    have h := coordinateSoficEntropy_limitSubshift_eq S hθ T
      (fun k j => by rw [← Subgroup.comap_comap, hcR j, comap_positionEmbedding_depthChain])
      (fun k g hg => eventually_notMem_sup_of_comap S hc.2.2.1 hcR hsup _
        (fun d hd => eventually_notMem_sup_depthChain S _ _ hd) hg) hμX hinv
    rw [tsum_subseriesWeight] at h
    exact ⟨c, hc, hcp, h.1, h.2, fun m => soficEntropy_firstCoordinates_limitSubshift_eq S hθ T m
      (fun k j => by rw [← Subgroup.comap_comap, hcR j, comap_positionEmbedding_depthChain])
      (fun k g hg => eventually_notMem_sup_of_comap S hc.2.2.1 hcR hsup _
        (fun d hd => eventually_notMem_sup_depthChain S _ _ hd) hg) hμX hinv⟩

theorem prefixCompatible_of_free (S : Lueck.Setting) {Γ : Type} [Group Γ] [Countable Γ]
    {θ : Γ →* ExtendedGroup S} (hθ : Function.Injective θ)
    (hpos : ∀ s, ∀ h ∈ S.H, positionEmbedding S s h ∈ θ.range)
    (hE : ∀ e, (Monoid.Coprod.inr e : ExtendedGroup S) ∈ θ.range)
    (hH : ∀ g, baseProjection S (θ g) ∈ S.H) :
    RealizesPrefixCompatibleSums S.p Γ := by
  obtain ⟨μ, hμ, hμX, hinv⟩ := exists_haarMeasure (freeLimitSubshift hθ hpos)
    (isClosed_freeLimitSubshift hθ hpos)
  have hind : ∀ (T : Set ℕ) (k : ℕ), ENNReal.ofReal (recodedWeight S T k) =
      T.indicator (fun k => ENNReal.ofReal (Real.log S.q * solutionDensity S (levelIndex S k)))
        k := by
    intro T k
    by_cases hk : k ∈ T <;> simp [recodedWeight, hk]
  refine ⟨freeLimitSubshift hθ hpos, μ, transversalRank S,
    fun k => Real.log S.q * solutionDensity S (levelIndex S k),
    ⟨isClosed_freeLimitSubshift hθ hpos, fun g x hx => shift_mem_freeLimitSubshift hθ hpos g hx,
      hμ, hμX, hinv, fun g hg => essentially_free_freeLimitSubshift hθ hpos hE hinv hg⟩,
    transversalRank_pos S, fun k => mul_pos (log_q_pos S)
      ((div_pos one_pos (index_K_pos S _)).trans_le (inv_index_le_solutionDensity S _)),
    tendsto_log_q_mul_solutionDensity S, not_summable_log_q_mul_solutionDensity S,
    fun a => ?_, fun m hm' => ?_, fun T => ?_⟩
  · obtain ⟨T, hT⟩ := tsum_ofReal_recodedWeight S a
    exact ⟨T, by simpa only [hind] using hT⟩
  · set n := m * transversalRank S with hn_def
    have hm := measurable_firstCoordinates (G := Γ) (A := ZMod S.p) n
    have hcoe : ((freeLimitSubshift hθ hpos).map (truncation Γ n) :
        Set (Γ → Fin n → ZMod S.p)) =
          firstCoordinates n '' (freeLimitSubshift hθ hpos : Set (Γ → ℕ → ZMod S.p)) := by
      rw [AddSubgroup.coe_map]
      rfl
    have hn : transversalRank S ≤ n := Nat.le_mul_of_pos_left _ hm'
    refine ⟨(freeLimitSubshift hθ hpos).map (truncation Γ n), hcoe, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcoe]
      exact ((isClosed_freeLimitSubshift hθ hpos).isCompact.image
        (continuous_firstCoordinates n)).isClosed
    · rintro g _ ⟨x, hx, rfl⟩
      exact ⟨_, shift_mem_freeLimitSubshift hθ hpos g hx, rfl⟩
    · exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    · have : IsProbabilityMeasure (μ.map (firstCoordinates n)) :=
        (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
      rw [hcoe]
      refine le_antisymm prob_le_one ?_
      rw [← hμX]
      exact (measure_mono (Set.subset_preimage_image _ _)).trans
        (Measure.le_map_apply hm.aemeasurable _)
    · rintro _ ⟨y, hy, rfl⟩
      have hadd : Measurable fun x : Γ → Fin n → ZMod S.p => x + truncation Γ n y :=
        (continuous_add_const _).measurable
      have hadd' : Measurable fun x : Γ → ℕ → ZMod S.p => x + y :=
        (continuous_add_const _).measurable
      rw [Measure.map_map hadd hm]
      have e : (fun x => x + truncation Γ n y) ∘ firstCoordinates n =
          firstCoordinates n ∘ fun x => x + y := rfl
      rw [e, ← Measure.map_map hm hadd', hinv y hy]
    · intro g hg
      have hpre : firstCoordinates n ⁻¹' {x : Γ → Fin n → ZMod S.p | ∀ h, x (g⁻¹ * h) = x h} =
          (coordinateShiftFixedPoints g (ZMod S.p) n : Set (Γ → ℕ → ZMod S.p)) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
        exact ⟨fun h h' i => congrFun (h h') i, fun h h' => funext (h h')⟩
      have hmeas : MeasurableSet {x : Γ → Fin n → ZMod S.p | ∀ h, x (g⁻¹ * h) = x h} := by
        have e : {x : Γ → Fin n → ZMod S.p | ∀ h, x (g⁻¹ * h) = x h} =
            ⋂ h, ⋂ i : Fin n, {x | x (g⁻¹ * h) i = x h i} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          exact ⟨fun hx h i => congrFun (hx h) i, fun hx h => funext (hx h)⟩
        rw [e]
        exact MeasurableSet.iInter fun h => MeasurableSet.iInter fun i =>
          measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_pi_apply _))
            ((measurable_pi_apply i).comp (measurable_pi_apply _))
      obtain ⟨c, hc⟩ := exists_conj_notMem_freePosition hθ hpos hE g hg
      have := infinite_freeLimitFactor hθ hpos 0
      have h0 := relIndex_coordinateShiftFixedPoints_productSubshift (A := ZMod S.p)
        (d := transversalRank S) (L := freePosition hθ hpos) (Y := freeLimitFactor hθ hpos)
        (fun l₀ y hy => shift_mem_recodedLimitFactor (positionLift_injective hθ hpos 0) _ _ l₀ hy)
        hc (n := n) hn
      rw [Measure.map_apply hm hmeas, hpre]
      exact measure_eq_zero_of_relIndex_eq_zero hinv
        (measurableSet_coordinateShiftFixedPoints S g n) h0
  · have h := coordinateSoficEntropy_freeLimitSubshift_eq hθ hpos hE hH T hμX hinv
    simp only [hind] at h
    exact ⟨_, isResidualChain_comap_depthChain hθ T, hasPowerIndex_comap_depthChain T, h.1, h.2,
      fun m => soficEntropy_firstCoordinates_freeLimitSubshift_eq hθ hpos hE hH T m hμX hinv⟩

theorem cor_prefix_compatible : ∀ p : ℕ, p.Prime →
    (∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧
      RealizesPrefixCompatibleSums p G) ∧
    ∃ r : ℕ, RealizesPrefixCompatibleSums p (FreeGroup (Fin r)) := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have : Countable (kazhdanGroup (Lueck.Setting.ofPrime p)) := countable_of_fg
  have : Countable (FreeGroup (Fin (schreierRank (Lueck.Setting.ofPrime p)))) := countable_of_fg
  exact ⟨⟨kazhdanGroup (Lueck.Setting.ofPrime p), inferInstance, inferInstance,
    hasPropertyT_of_real (hasKazhdanPropertyT_augmentationKernel _ _),
    prefixCompatible_of_comap _ (kazhdanMap_injective _) (kazhdanMap_chain _)⟩,
    schreierRank (Lueck.Setting.ofPrime p),
    prefixCompatible_of_free _ (freeSchreierMap_injective _)
      (positionEmbedding_mem_range_freeSchreierMap _) (inr_mem_range_freeSchreierMap _)
      (baseProjection_freeSchreierMap_mem _)⟩

theorem fullRange_of_prefixCompatible {p : ℕ} {G : Type} [Group G]
    (h : RealizesPrefixCompatibleSums p G) : HasFullHaarEntropyRange p G := by
  obtain ⟨X, μ, d, w, ⟨h1, h2, h3, h4, h5, h6⟩, -, -, -, -, hsub, -, hT⟩ := h
  refine ⟨X, μ, h1, h2, h3, h4, h5, h6, fun a => ?_⟩
  obtain ⟨T, hTa⟩ := hsub a
  obtain ⟨c, hc, hcp, hμ, hX, -⟩ := hT T
  rw [hTa] at hμ hX
  exact ⟨c, hc, hcp, hμ, hX⟩

theorem sums_of_prefixCompatible {p : ℕ} {G : Type} [Group G]
    (h : RealizesPrefixCompatibleSums p G) : RealizesHaarEntropySums p G := by
  obtain ⟨X, μ, d, w, -, hd, hw, hw0, hns, -, hY, hT⟩ := h
  refine ⟨d, w, hd, hw, hw0, hns, fun m hm => ?_⟩
  obtain ⟨Y, hYX, h1, h2, h3, h4, h5, h6⟩ := hY m hm
  refine ⟨Y, μ.map (firstCoordinates (m * d)), h1, h2, h3, h4, h5, h6, fun T => ?_⟩
  obtain ⟨c, hc, hcp, -, -, hfin⟩ := hT T
  obtain ⟨hμ, hX⟩ := hfin m
  rw [← hYX] at hX
  exact ⟨c, hc, hcp, hμ, hX⟩

theorem thm_common_hosts : ∀ p : ℕ, p.Prime →
    (∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧ RealizesEntropySequences p G ∧
      HasFullHaarEntropyRange p G ∧ RealizesHaarEntropySums p G ∧
      RealizesPrefixCompatibleSums p G) ∧
    ∃ r : ℕ, RealizesEntropySequences p (FreeGroup (Fin r)) ∧
      HasFullHaarEntropyRange p (FreeGroup (Fin r)) ∧
      RealizesHaarEntropySums p (FreeGroup (Fin r)) ∧
      RealizesPrefixCompatibleSums p (FreeGroup (Fin r)) := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have : Countable (kazhdanGroup (Lueck.Setting.ofPrime p)) := countable_of_fg
  have : Countable (FreeGroup (Fin (schreierRank (Lueck.Setting.ofPrime p)))) := countable_of_fg
  exact ⟨⟨kazhdanGroup (Lueck.Setting.ofPrime p), inferInstance, inferInstance,
    hasPropertyT_of_real (hasKazhdanPropertyT_augmentationKernel _ _),
    kazhdan_sequences p, kazhdan_full_range p, kazhdan_sums p,
    prefixCompatible_of_comap _ (kazhdanMap_injective _) (kazhdanMap_chain _)⟩,
    schreierRank (Lueck.Setting.ofPrime p), free_sequences p, free_full_range p, free_sums p,
    prefixCompatible_of_free _ (freeSchreierMap_injective _)
      (positionEmbedding_mem_range_freeSchreierMap _) (inr_mem_range_freeSchreierMap _)
      (baseProjection_freeSchreierMap_mem _)⟩

theorem cor_distinct_subsums : ∀ p : ℕ, p.Prime →
    (∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧ RealizesDistinctSubsums p G) ∧
    ∃ r : ℕ, RealizesDistinctSubsums p (FreeGroup (Fin r)) := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨⟨kazhdanGroup (Lueck.Setting.ofPrime p), inferInstance, inferInstance,
    hasPropertyT_of_real (hasKazhdanPropertyT_augmentationKernel _ _),
    distinctSubsums_of_sums (kazhdan_sums p)⟩, schreierRank (Lueck.Setting.ofPrime p),
    distinctSubsums_of_sums (free_sums p)⟩

end P0061
