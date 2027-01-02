module

public import P0075.Theorems

@[expose] public section

noncomputable section

namespace P0075

open B0198 B0198.Arithmetic B0198.Twists NumberField Filter Topology

structure EconomyHypotheses (𝒜 : RealizationClass) : Prop where
  continuity : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L,
      Continuous fun p : Gal(L/F) × Space (2 * A.dimension) => A.rep p.1 p.2
  equivariance : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, Equivariance A
  polarisation : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, Polarisation A
  rosatiPositive : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, RosatiPositive A
  neronOggShafarevich : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, NeronOggShafarevich A
  kummerIsotropy : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, KummerIsotropy A
  kummerDescent : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, KummerDescent A
  faltings : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, Faltings A
  frobenius : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, NoFrobeniusSigns L A.rep A.badPrimes

section Economy

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L) {𝒜 : RealizationClass}

theorem economy_skew (hE : EconomyHypotheses 𝒜) (hA : A ∈ 𝒜 F L)
    {u : A.Endomorphisms} (hu : A.rosati u = -u) (hu0 : u ≠ 0) :
    GeneratingHypotheses L A.rep A.badPrimes A.localKummer (skewForm A u) where
  continuous := hE.continuity F L A hA
  dyadic := (hE.neronOggShafarevich F L A hA).1
  semisimple := (hE.faltings F L A hA).1
  unramified := (hE.neronOggShafarevich F L A hA).2
  frobenius := hE.frobenius F L A hA
  stable := stable_localKummer A (hE.equivariance F L A hA) (hE.faltings F L A hA)
    (hE.kummerDescent F L A hA)
  ne_zero := skewForm_ne_zero A (hE.polarisation F L A hA) (hE.faltings F L A hA) hu0
  symm := skewForm_symm A (hE.polarisation F L A hA) (hE.faltings F L A hA) hu
  cyclotomic := skewForm_cyclotomic A (hE.equivariance F L A hA) (hE.polarisation F L A hA) u
  isotropic := skewForm_isotropic A (hE.equivariance F L A hA) (hE.kummerDescent F L A hA)
    (hE.kummerIsotropy F L A hA) u

theorem economy_cross (hE : EconomyHypotheses 𝒜) (hA : A ∈ 𝒜 F L) (hd : A.dimension ≠ 0) :
    GeneratingHypotheses L (prodSelf A.rep) A.badPrimes (pairConditions A.rep A.localKummer)
      (crossForm A.weil) :=
  pair_hypotheses A.rep (hE.continuity F L A hA) (hE.neronOggShafarevich F L A hA).1
    (hE.faltings F L A hA).1 (hE.neronOggShafarevich F L A hA).2 (hE.frobenius F L A hA)
    (equivariantStable_localKummer A (hE.equivariance F L A hA) (hE.faltings F L A hA)
      (hE.kummerDescent F L A hA))
    (weil_ne_zero A (hE.polarisation F L A hA) hd) (weil_antisymm A (hE.polarisation F L A hA))
    (hE.polarisation F L A hA).2.2.1 (hE.kummerIsotropy F L A hA)

theorem economy_selmer_finite (hE : EconomyHypotheses 𝒜) (hA : A ∈ 𝒜 F L) (a : SquareClass F) :
    FiniteDimensional ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a) := by
  by_cases hd : A.dimension = 0
  · have := subsingleton_space A hd
    have : Subsingleton (H1 (twist A.rep (quadraticCharacter L a))) := by
      refine ⟨fun c c' => ?_⟩
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨u', rfl⟩ := Submodule.Quotient.mk_surjective _ c'
      rw [show u = u' from Subtype.ext (funext fun _ => Subsingleton.elim _ _)]
    exact Module.Finite.of_basis (Module.Basis.empty (R := ℚ_[2])
      (M := selmer L A.rep A.badPrimes A.localKummer a) (ι := Fin 0))
  · have := selmer_finiteDimensional thm_generating_classes (economy_cross A hE hA hd) a
    exact (selmerRank_le_pair A.rep A.badPrimes A.localKummer a).1

theorem economy_mordellWeil (hE : EconomyHypotheses 𝒜) (hA : A ∈ 𝒜 F L) : MordellWeil A := by
  intro a
  have hK := hE.kummerDescent F L A hA
  have := economy_selmer_finite A hE hA a
  by_contra hnot
  have : Infinite (Module.Free.ChooseBasisIndex ℚ (A.Points a)) := by
    rw [← not_finite_iff_infinite]
    intro _
    exact hnot (Module.Finite.of_basis (Module.Free.chooseBasis ℚ (A.Points a)))
  have hP : LinearIndependent ℚ
      (fun i : Fin (Module.finrank ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a) + 1) =>
        Module.Free.chooseBasis ℚ (A.Points a) (Infinite.natEmbedding _ i)) :=
    (Module.Free.chooseBasis ℚ (A.Points a)).linearIndependent.comp
      (fun i : Fin (Module.finrank ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a) + 1) =>
        Infinite.natEmbedding _ (i : ℕ))
      ((Infinite.natEmbedding _).injective.comp Fin.val_injective)
  have hQ := hK.2.1 a _ _ hP
  have hQ' : LinearIndependent ℚ_[2]
      (fun i : Fin (Module.finrank ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a) + 1) =>
        (⟨A.kummer a (Module.Free.chooseBasis ℚ (A.Points a) (Infinite.natEmbedding _ i)),
          hK.1 a _⟩ : selmer L A.rep A.badPrimes A.localKummer a)) :=
    LinearIndependent.of_comp (selmer L A.rep A.badPrimes A.localKummer a).subtype hQ
  have hc := hQ'.fintype_card_le_finrank
  rw [Fintype.card_fin] at hc
  omega

theorem economy_rankOver_le (hE : EconomyHypotheses 𝒜) (hA : A ∈ 𝒜 F L) (a : SquareClass F) :
    A.rankOver a ≤ Module.finrank ℚ (A.Points a) := by
  have := finiteDimensional_endomorphisms A (hE.rosatiPositive F L A hA)
  rw [AbelianRealization.rankOver, ← Module.finrank_mul_finrank ℚ A.Endomorphisms (A.Points a)]
  exact Nat.le_mul_of_pos_left _ Module.finrank_pos

theorem economy_totallyReal (hE : EconomyHypotheses 𝒜) (hA : A ∈ 𝒜 F L)
    (h : ∀ u, A.rosati u = u) : IsTotallyRealField A.Endomorphisms := by
  have hP := hE.polarisation F L A hA
  have hF := hE.faltings F L A hA
  have := finiteDimensional_endomorphisms A (hE.rosatiPositive F L A hA)
  refine isTotallyRealField_of_trace (fun x y => ?_) fun x hx => ?_
  · have := rosati_mul A hP hF x y
    rw [h, h, h] at this
    exact this
  · have := hE.rosatiPositive F L A hA x hx
    rwa [h] at this

theorem economy_points (hE : EconomyHypotheses 𝒜) (hA : A ∈ 𝒜 F L) {u : A.Endomorphisms}
    (hu : A.rosati u ≠ u) : Vanishes Set.univ fun a => Module.finrank ℚ (A.Points a) := by
  have hP := hE.polarisation F L A hA
  have hF := hE.faltings F L A hA
  have hK := hE.kummerDescent F L A hA
  have hM := economy_mordellWeil A hE hA
  have := finiteDimensional_endomorphisms A (hE.rosatiPositive F L A hA)
  have hs : A.rosati (u - A.rosati u) = -(u - A.rosati u) := by
    rw [rosati_sub A hP hF, rosati_rosati A hP hF, neg_sub]
  have h0 : u - A.rosati u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hH := economy_skew A hE hA hs h0
  refine vanishes_of_generating thm_generating_classes hH _ (fun a ha => ?_) (fun a => ?_)
  · have := hM a
    obtain ⟨P, hP0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℚ)).mp (Nat.pos_of_ne_zero ha)
    exact isGenerating_of_point A (hE.equivariance F L A hA) hF hK a P hP0
  · have := selmer_finiteDimensional thm_generating_classes hH a
    exact (finrank_points_le A hK hM a).trans (Nat.le_add_left _ _)

theorem economy_rankOver (hE : EconomyHypotheses 𝒜) (hA : A ∈ 𝒜 F L) :
    Vanishes Set.univ fun a => A.rankOver a - 1 := by
  have hK := hE.kummerDescent F L A hA
  have hM := economy_mordellWeil A hE hA
  by_cases hd : A.dimension = 0
  · refine vanishes_of_le (s := fun _ => 0) (fun a => ?_) (vanishes_zero _)
    have := economy_rankOver_le A hE hA a
    rw [finrank_points_of_dimension A hK hd a] at this
    omega
  have hH := economy_cross A hE hA hd
  have hD := finiteDimensional_endomorphisms A (hE.rosatiPositive F L A hA)
  refine vanishes_of_generating thm_generating_classes hH _ (fun a ha => ?_) (fun a => ?_)
  · have := hM a
    have : Module.Finite A.Endomorphisms (A.Points a) :=
      Module.Finite.of_restrictScalars_finite ℚ A.Endomorphisms (A.Points a)
    let b := Module.finBasis A.Endomorphisms (A.Points a)
    have h2 : 2 ≤ Module.finrank A.Endomorphisms (A.Points a) := by
      unfold AbelianRealization.rankOver at ha
      omega
    let i0 : Fin (Module.finrank A.Endomorphisms (A.Points a)) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank A.Endomorphisms (A.Points a)) := ⟨1, by omega⟩
    have hinj : Function.Injective ![i0, i1] := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [i0, i1, Fin.ext_iff]
    have hli : LinearIndependent A.Endomorphisms ![b i0, b i1] := by
      convert b.linearIndependent.comp _ hinj using 1
      funext j
      fin_cases j <;> rfl
    exact isGenerating_of_points A (hE.equivariance F L A hA) (hE.faltings F L A hA) hK a _ _ hli
  · have := selmer_finiteDimensional thm_generating_classes hH a
    obtain ⟨hfin, hle⟩ := selmerRank_le_pair A.rep A.badPrimes A.localKummer a
    have h1 := finrank_points_le A hK hM a
    have h2 := economy_rankOver_le A hE hA a
    unfold AbelianRealization.selmerCorank at h1
    omega

theorem economy_selmerCorank (hE : EconomyHypotheses 𝒜) (hA : A ∈ 𝒜 F L)
    (hD : Module.finrank ℚ A.Endomorphisms = 1) :
    Vanishes Set.univ fun a => A.selmerCorank a - 1 := by
  by_cases hd : A.dimension = 0
  · refine vanishes_of_le (s := fun _ => 0) (fun a => ?_) (vanishes_zero _)
    rw [selmerCorank_of_dimension A hd a]
  have hH := economy_cross A hE hA hd
  refine vanishes_of_generating thm_generating_classes hH _ (fun a ha => ?_) (fun a => ?_)
  · have := selmer_finiteDimensional thm_generating_classes hH a
    obtain ⟨hfin, -⟩ := selmerRank_le_pair A.rep A.badPrimes A.localKummer a
    let b := Module.finBasis ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a)
    have h2 : 2 ≤ Module.finrank ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a) := by
      unfold AbelianRealization.selmerCorank selmerRank at ha
      omega
    let i0 : Fin (Module.finrank ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a)) :=
      ⟨0, by omega⟩
    let i1 : Fin (Module.finrank ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a)) :=
      ⟨1, by omega⟩
    have hinj : Function.Injective ![i0, i1] := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [i0, i1, Fin.ext_iff]
    obtain ⟨z1, hz1⟩ := Submodule.Quotient.mk_surjective _ (b i0).1
    obtain ⟨z2, hz2⟩ := Submodule.Quotient.mk_surjective _ (b i1).1
    have hli : LinearIndependent ℚ_[2] ![(Submodule.Quotient.mk z1 :
        H1 (twist A.rep (quadraticCharacter L a))), Submodule.Quotient.mk z2] := by
      have := (b.linearIndependent.comp _ hinj).map' _
        (Submodule.ker_subtype (selmer L A.rep A.badPrimes A.localKummer a))
      convert this using 1
      funext j
      fin_cases j
      · exact hz1
      · exact hz2
    exact isGenerating_of_classes A (hE.faltings F L A hA) hD a z1 z2 (hz1 ▸ (b i0).2)
      (hz2 ▸ (b i1).2) hli
  · have := selmer_finiteDimensional thm_generating_classes hH a
    obtain ⟨hfin, hle⟩ := selmerRank_le_pair A.rep A.badPrimes A.localKummer a
    unfold AbelianRealization.selmerCorank
    omega

theorem economy_excess (hE : EconomyHypotheses 𝒜) (hA : A ∈ 𝒜 F L) :
    Vanishes Set.univ fun a => A.rankOver a - A.minimalRank := by
  by_cases hT : IsTotallyRealField A.Endomorphisms
  · have h1 : A.minimalRank = 1 := by
      unfold AbelianRealization.minimalRank
      rw [ite_eq_left hT]
    rw [h1]
    exact economy_rankOver A hE hA
  · have h0 : A.minimalRank = 0 := by
      unfold AbelianRealization.minimalRank
      rw [ite_eq_right hT]
    obtain ⟨u, hu⟩ : ∃ u, A.rosati u ≠ u := by
      by_contra h
      simp only [ne_eq, not_exists, not_not] at h
      exact hT (economy_totallyReal A hE hA h)
    refine vanishes_of_le (fun a => ?_) (economy_points A hE hA hu)
    rw [h0, Nat.sub_zero]
    exact economy_rankOver_le A hE hA a

end Economy

theorem cor_minimal_rank_economy (𝒜 : RealizationClass) (hE : EconomyHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (k : ℕ) (A : Fin k → AbelianRealization F L) (U : Set (SquareClass F))
    (hA : ∀ i, A i ∈ 𝒜 F L) (hU : PositiveLowerDensity U) :
    Vanishes U (fun a => ∑ i, ((A i).rankOver a - (A i).minimalRank)) ∧
    Tendsto (mass U fun a => ∀ i, (A i).rankOver a ≤ (A i).minimalRank) atTop (𝓝 1) ∧
    Vanishes U fun a => ∑ i,
      if Module.finrank ℚ (A i).Endomorphisms = 1 then (A i).selmerCorank a - 1 else 0 := by
  have h1 : Vanishes U fun a => ∑ i, ((A i).rankOver a - (A i).minimalRank) :=
    vanishes_sum Finset.univ _ fun i _ =>
      vanishes_of_density hU (economy_excess (A i) hE (hA i))
  refine ⟨h1, ?_, vanishes_sum Finset.univ _ fun i _ => ?_⟩
  · rw [mass_congr (P := fun a => ∀ i, (A i).rankOver a ≤ (A i).minimalRank)
      (Q := fun a => ∑ i, ((A i).rankOver a - (A i).minimalRank) = 0) fun a => by
        rw [Finset.sum_eq_zero_iff]
        exact ⟨fun h i _ => Nat.sub_eq_zero_of_le (h i), fun h i => Nat.sub_eq_zero_iff_le.mp
          (h i (Finset.mem_univ i))⟩]
    exact tendsto_mass_zero_of_vanishes hU h1
  · by_cases hD : Module.finrank ℚ (A i).Endomorphisms = 1
    · simpa only [hD, ite_true] using
        vanishes_of_density hU (economy_selmerCorank (A i) hE (hA i) hD)
    · simpa only [hD, ite_false] using vanishes_zero U

theorem economyHypotheses_of_semisimple {𝒜 : RealizationClass}
    (hA : SemisimpleAbelianHypotheses 𝒜) : EconomyHypotheses 𝒜 where
  continuity := hA.continuity
  equivariance := hA.equivariance
  polarisation := hA.polarisation
  rosatiPositive := hA.rosatiPositive
  neronOggShafarevich := hA.neronOggShafarevich
  kummerIsotropy := hA.kummerIsotropy
  kummerDescent := hA.kummerDescent
  faltings := hA.faltings
  frobenius := fun F L _ _ _ _ _ A hA' => noFrobeniusSigns_of_weilBound A (hA.weilBound F L A hA')

end P0075
