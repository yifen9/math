module

public import P0067Hyper.Targets

@[expose] public section

namespace P0067Hyper

noncomputable section

open B0062.Statements (EL HasPropertyT IsSofic IsLinearSofic)
open B0187.Statements B0191.Statements

universe u v w x

theorem cor_nonsoficLinearSofic (k : Type v) [Field k] :
    ∃ (P : Type) (_ : Group P), Countable P ∧ Group.FG P ∧ HasPropertyT P ∧
      IsLinearSofic k P ∧ ¬ IsHyperlinear P ∧ ¬ IsSofic P := by
  obtain ⟨_, _, hZ, hp⟩ :=
    B0191.thompsonObstruction_of_normalCentralizer.{v} B0191.normalCentralizer
  rcases CharP.exists' k with _ | ⟨p, hprime, _⟩
  · obtain ⟨hc, hT, _, _, _, hh, hl⟩ := hZ
    exact ⟨EL 3 (MonoidAlgebra ℤ thompsonV), inferInstance, hc, B0191.fg_of_hasPropertyT hT, hT,
      hl k, hh, B0191.not_isSofic_of_not_isHyperlinear hh⟩
  · obtain ⟨hc, hT, _, _, _, hh, hl⟩ := hp p hprime.out
    exact ⟨EL 3 (MonoidAlgebra (ZMod p) thompsonV), inferInstance, hc,
      B0191.fg_of_hasPropertyT hT, hT, hl k, hh, B0191.not_isSofic_of_not_isHyperlinear hh⟩

theorem cor_elementaryNonsofic (K : Type) [CommRing K] [Nontrivial K] :
    ¬ IsSofic (EL 3 (MonoidAlgebra K thompsonV)) := by
  obtain ⟨_, _, _, hh, _⟩ := thm_elementaryObstruction.{0,0}.2.2 K
  exact B0191.not_isSofic_of_not_isHyperlinear hh

theorem cor_linearRepresentations (K : Type) [CommRing K] [Nontrivial K] :
    ∃ b : EL 3 (MonoidAlgebra K thompsonV), b ≠ 1 ∧ ∀ (k : Type v) [Field k] (n : ℕ)
      (f : EL 3 (MonoidAlgebra K thompsonV) →* GL (Fin n) k), f b = 1 := by
  obtain ⟨_, _, _, _, ⟨b, hb, he⟩, _⟩ := thm_elementaryObstruction.{v,v}.2.2 K
  exact ⟨b, hb, fun k _ n f => he k (Matrix (Fin n) (Fin n) k) f⟩

theorem cor_normalCentralizer {P : Type u} [Group P] {H : Subgroup P} (hH : IsInfranormal H)
    (h : ∀ b : P, b ≠ 1 → ∃ (k : Type v) (_ : Field k) (n : ℕ) (f : P →* GL (Fin n) k),
      f b ≠ 1) : (Subgroup.centralizer (H : Set P)).Normal :=
  B0191.normal_centralizer_of_representations hH h

theorem exists_obstructed_group (k : Type w) [Field k] :
    ∃ (H : Type) (_ : Group H), Countable H ∧ IsLinearSofic k H ∧ ∃ b : H, b ≠ 1 ∧
      ∀ (K : Type v) [Field K] (R : Type x) [Ring R] [Algebra K R] [FiniteDimensional K R]
        (φ : H →* Rˣ), φ b = 1 := by
  obtain ⟨_, _, hZ, hp⟩ :=
    B0191.thompsonObstruction_of_normalCentralizer.{w} B0191.normalCentralizer
  rcases CharP.exists' k with _ | ⟨p, hprime, _⟩
  · obtain ⟨hc, _, _, _, _, _, hl⟩ := hZ
    obtain ⟨_, _, _, _, hb, _⟩ := thm_elementaryObstruction.{v,x}.2.2 ℤ
    exact ⟨EL 3 (MonoidAlgebra ℤ thompsonV), inferInstance, hc, hl k, hb⟩
  · obtain ⟨hc, _, _, _, _, _, hl⟩ := hp p hprime.out
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hprime.out.one_lt.ne'
    obtain ⟨_, _, _, _, hb, _⟩ := thm_elementaryObstruction.{v,x}.2.2 (ZMod p)
    exact ⟨EL 3 (MonoidAlgebra (ZMod p) thompsonV), inferInstance, hc, hl k, hb⟩

def HasRepresentationTrivialTarget (k : Type w) [Field k] (G : ℕ → Type u) [∀ j, Group (G j)]
    (d : ∀ j, G j → G j → ℝ) : Prop :=
  ∃ (S : Type) (_ : Group S) (e : S → S → ℝ) (ι : ∀ j, G j →* S),
    Infinite S ∧ IsSimpleGroup S ∧ Group.FG S ∧ HasPropertyT S ∧ IsRankMetric k S e ∧
    IsLinearSofic k S ∧ ¬ IsSofic S ∧ ¬ IsHyperlinear S ∧
    (∀ j, Function.Injective (ι j) ∧
      ∀ g h, 8 / 25 * d j g h ≤ e (ι j g) (ι j h) ∧ e (ι j g) (ι j h) ≤ 2 / 5 * d j g h) ∧
    ∀ (K : Type v) [Field K] (R : Type x) [Ring R] [Algebra K R] [FiniteDimensional K R]
      (φ : S →* Rˣ), φ = 1

theorem representationTrivialTarget_of_rankMetric (k : Type w) [Field k] (G : ℕ → Type u)
    [∀ j, Group (G j)] (hc : ∀ j, Countable (G j)) (d : ∀ j, G j → G j → ℝ)
    (hd : ∀ j, IsRankMetric k (G j) (d j)) : HasRepresentationTrivialTarget.{u,v,w,x} k G d := by
  obtain ⟨H, _, hH, hl, b, hb1, hb⟩ := exists_obstructed_group.{v,w,x} k
  obtain ⟨e₀, he₀, _⟩ := B0187.exists_rankMetric_of_isLinearSofic hH hl
  obtain ⟨A, _, a, f, hA, ha, hf⟩ := B0187.exists_countable_joint_embedding G d hc hd
  obtain ⟨L, _, t, l, j, hL, hm, hli, hji, hlt, _⟩ := B0187.exists_joint_embedding hA hH ha he₀
  obtain ⟨_, _, _, _, _, _, _, _, S, _, e, ι, hw⟩ :=
    (thm_nonhyperlinearTargets.{w,w} k (fun _ => L) fun _ => hL).1 (fun _ => t) fun _ => hm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hSi, hSs, hSfg, hST, _, _, hme, hns, _, _, hnh, _, _,
    _, _, hιs⟩ := hw
  obtain ⟨_, _, _, _, hι, hιr⟩ := hιs 0
  refine ⟨S, inferInstance, e, fun m => (ι 0).comp (l.comp (f m)), hSi, hSs, hSfg, hST, hme,
    B0187.isLinearSofic_of_isRankMetric hme, hns, hnh,
    fun m => ⟨hι.comp (hli.comp (hf m).1), fun g g' => ?_⟩, ?_⟩
  · have hd' : t (l (f m g)) (l (f m g')) = d m g g' := (hlt _ _).trans ((hf m).2 g g')
    simpa only [MonoidHom.comp_apply, hd'] using hιr (l (f m g)) (l (f m g'))
  · intro K _ R _ _ _ φ
    have hk : ι 0 (j b) ∈ φ.ker := MonoidHom.mem_ker.mpr (hb K R ((φ.comp (ι 0)).comp j))
    rcases (MonoidHom.normal_ker φ).eq_bot_or_eq_top with h | h
    · rw [h, Subgroup.mem_bot] at hk
      exact absurd (hji ((hι (hk.trans (map_one (ι 0)).symm)).trans (map_one j).symm)) hb1
    · refine MonoidHom.ext fun s => ?_
      have hs : s ∈ φ.ker := by
        rw [h]
        exact Subgroup.mem_top s
      exact MonoidHom.mem_ker.mp hs

theorem cor_representationTrivialTarget :
    CommonEmbedding.{u,w} HasRepresentationTrivialTarget.{u,v,w,x} :=
  B0187.commonEmbedding_of_rankMetric _ fun k _ G _ hc d hd =>
    representationTrivialTarget_of_rankMetric.{u,v,w,x} k G hc d hd

end

end P0067Hyper
