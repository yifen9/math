module

public import P0006Four.Kernels
public import P0006Four.Quotients

@[expose] public section

namespace P0006Four

open B0017.Statements B0145.Statements Finset

theorem thm_four : FourFactorThresholds := B0145.R0355

theorem thm_six (E : Type) [AddCommGroup E] (hE : ∀ t : E, t + t = 0) (I : Type) [Fintype I]
    (hI : Fintype.card I ≤ 6) (H : I → AddSubgroup (Cube4 × E)) : GF2Linearizable4 H :=
  (thm_four E hE).1 I hI H

theorem thm_main_i (E : Type) [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0) (n : ℕ)
    (hn : n ≤ 7) (H : Fin n → AddSubgroup (Cube4 × E)) : IsMixedRepresentable (logIndex 2 H) :=
  ((thm_four E hE).2 inferInstance).1 n hn H

theorem thm_main_ii (E : Type) [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0) :
    ∃ H : Fin 8 → AddSubgroup (Cube4 × E), logIndex 2 H ∉ closedCone IsRankFunction :=
  ((thm_four E hE).2 inferInstance).2

theorem cor_sixshadows (E : Type) [AddCommGroup E] (hE : ∀ t : E, t + t = 0) {I : Type}
    (H : I → AddSubgroup (Cube4 × E)) (h : (B0145.FourFactors.reductionIndices H).card ≤ 6) :
    GF2Linearizable4 H := by
  obtain ⟨A, hA⟩ := B0145.FourFactors.small_chartable B0145.FourFactors.certificateValid _ h
  exact B0145.FourFactors.linearizable_of_chartable hE H A hA

theorem recode_profile (E : Type) [AddCommGroup E] [Finite E] {I : Type}
    (H : I → AddSubgroup (Cube4 × E)) [Module (ZMod 2) ((Bits4 × Bits4) × E)]
    (f : Cube4 × E ≃ (Bits4 × Bits4) × E) (U : I → Submodule (ZMod 2) ((Bits4 × Bits4) × E))
    (h : ∀ i x, f x ∈ U i ↔ x ∈ H i) :
    logIndex 2 H = logIndex 2 fun i => (U i).toAddSubgroup := by
  funext s
  have card : Nat.card ↥(s.inf H) = Nat.card ↥(s.inf fun i => (U i).toAddSubgroup) := by
    refine Nat.card_congr (f.subtypeEquiv fun x => ?_)
    simp only [Finset.inf_eq_iInf, AddSubgroup.mem_iInf, Submodule.mem_toAddSubgroup, h]
  rw [logIndex, logIndex, card, Nat.card_congr f]

theorem cor_recode4 (E : Type) [AddCommGroup E] [Finite E] {I : Type}
    {H : I → AddSubgroup (Cube4 × E)} (lin : GF2Linearizable4 H) :
    IsRepresentable 2 (logIndex 2 H) ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V)
        (_ : FiniteDimensional (ZMod 2) V) (U : I → Submodule (ZMod 2) V),
        ∀ s, logIndex 2 H s = dim (s.sup U) :=
  ⟨B0145.FourFactors.representable_of_linearizable lin,
    exists_rank_of_representable (B0145.FourFactors.representable_of_linearizable lin)⟩

theorem recoding_not_hom4 (E : Type) [AddCommGroup E] (hE : ∀ t : E, t + t = 0)
    (f : Cube4 × E ≃ (Bits4 × Bits4) × E) : ¬ ∀ x y, f (x + y) = f x + f y := by
  intro hom
  have two (z : (Bits4 × Bits4) × E) : z + z = 0 := B0145.FourFactors.self_add_self hE z
  have zero : f 0 = 0 := by simpa using (hom 0 0).trans (two (f 0))
  let x : Cube4 × E := ((1, 0, 0, 0), 0)
  have eq : f (x + x) = f 0 := by rw [hom, two, zero]
  have h := congrArg (fun z : Cube4 × E => z.1.1) (f.injective eq)
  simp only [x, Prod.fst_add, Prod.fst_zero] at h
  exact absurd h (by decide)

theorem mixed_of_card (E : Type) [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0)
    {I : Type} [Fintype I] (hI : Fintype.card I ≤ 7) (H : I → AddSubgroup (Cube4 × E)) :
    IsMixedRepresentable (logIndex 2 H) := by
  let e := Fintype.equivFin I
  have h := B0017.Z4Cube.mixed_pull (thm_main_i E hE _ hI (H ∘ e.symm)) e.toEmbedding
  have eq : (fun s => logIndex 2 (H ∘ e.symm) (s.map e.toEmbedding)) = logIndex 2 H := by
    funext s
    simp only [logIndex, inf_map, Function.comp_def, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply]
  exact eq ▸ h

theorem cor_rank4 (E : Type) [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0) (n : ℕ)
    (small : n ≤ 7) (H : Fin n → AddSubgroup (Cube4 × E)) :
    (IsRepresentable 2 (logIndex 2 H) ∨
      ∃ f g, IsRepresentable 2 f ∧ IsRepresentable 7 g ∧ logIndex 2 H = f + g) ∧
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V)
      (_ : FiniteDimensional (ZMod 2) V) (U : Fin n → Submodule (ZMod 2) V)
      (V' : Type) (_ : AddCommGroup V') (_ : Module (ZMod 7) V')
      (_ : FiniteDimensional (ZMod 7) V') (U' : Fin n → Submodule (ZMod 7) V'),
      ∀ s, logIndex 2 H s = dim (s.sup U) + dim (s.sup U')) ∧
    logIndex 2 H ∈ rankCone n ∧
    logIndex 2 H ∈ closedConeOn (Fin n) (IsFiniteFieldProfileOn (Fin n)) := by
  have mix := thm_main_i E hE n small H
  obtain ⟨f, g, a, b, eq⟩ := (mixed_iff _).mp mix
  obtain ⟨V, i₁, i₂, i₃, U, hU⟩ := exists_rank_of_representable a
  obtain ⟨V', j₁, j₂, j₃, U', hU'⟩ := exists_rank_of_representable b
  refine ⟨Or.inr ⟨f, g, a, b, eq⟩,
    ⟨V, i₁, i₂, i₃, U, V', j₁, j₂, j₃, U', fun s => by rw [eq, Pi.add_apply, hU, hU']⟩, ?_,
    mixed_cone mix⟩
  refine ⟨2, fun _ => 1, ![fun s => dim (s.sup U), fun s => dim (s.sup U')],
    Fin.forall_fin_two.mpr ⟨⟨zero_le_one, ZMod 2, V, inferInstance, i₁, i₂, i₃, U, rfl⟩,
      ⟨zero_le_one, ZMod 7, V', inferInstance, j₁, j₂, j₃, U', rfl⟩⟩, ?_⟩
  funext s
  simp [Fin.sum_univ_two, eq, hU, hU']

theorem kernels4_separated (E : Type) [AddCommGroup E] [Finite E] :
    logIndex 2 (kernels4 E) = witnessEntropy ∧ setIneqT (logIndex 2 (kernels4 E)) = 1 ∧
      logIndex 2 (kernels4 E) ∉ closedCone IsRankFunction := by
  rw [logIndex_kernels4]
  exact ⟨rfl, B0017.Witness.separated⟩

theorem eight_minimum4 (E : Type) [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0) :
    (∀ n ≤ 7, ∀ H : Fin n → AddSubgroup (Cube4 × E),
      logIndex 2 H ∈ closedConeOn (Fin n) (IsFiniteFieldProfileOn (Fin n))) ∧
    logIndex 2 (kernels4 E) ∉ closedCone IsRankFunction ∧
    logIndex 2 (kernels4 E) ∉ closedCone IsFqCharacterizable :=
  ⟨fun n hn H => mixed_cone (thm_main_i E hE n hn H), (kernels4_separated E).2.2,
    fun h => (kernels4_separated E).2.2 (finiteField_cone_subset_rank_cone (Fin 8) h)⟩

theorem seven_sharp4 (E : Type) [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0) :
    (∃ f g, IsRepresentable 2 f ∧ IsRepresentable 7 g ∧
      logIndex 2 (fun i : Fin 7 => kernels4 E i.castSucc) = f + g) ∧
    ¬ IsRepresentable 2 (logIndex 2 fun i : Fin 7 => kernels4 E i.castSucc) ∧
    ¬ IsRankFunctionOn (Fin 7) (logIndex 2 fun i : Fin 7 => kernels4 E i.castSucc) ∧
    ¬ IsFiniteFieldProfileOn (Fin 7) (logIndex 2 fun i : Fin 7 => kernels4 E i.castSucc) ∧
    ¬ GF2Linearizable4 (fun i : Fin 7 => kernels4 E i.castSucc) :=
  ⟨(mixed_iff _).mp (thm_main_i E hE 7 le_rfl _), seven_not_binary4 E, seven_not_rank4 E,
    seven_not_finiteField4 E, six_sharp4 E⟩

end P0006Four
