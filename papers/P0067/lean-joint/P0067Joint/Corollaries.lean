module

public import P0067Joint.Theorems
public import B0187.Groups.RankMetric
public import B0190.Groups.Subgroups
public import Mathlib.Algebra.Group.ULift

public section

namespace P0067Joint

open B0062.Statements (IsLinearSofic)
open B0187.Statements (IsRankMetric)
open B0190.Statements (HasJointEmbeddings elementaryGenerators)

universe u v w

theorem cor_generators_of_isomorphism {D : Type v} [Ring D] (g : Fin 2 → D)
    (hg : Subring.closure (Set.range g) = ⊤) {S : Type u} [Group S]
    (σ : S ≃* B0187.ProjectiveElementaryGroup D) :
    Subgroup.closure
      (Set.range fun i => σ.symm (B0187.projectiveMap D (elementaryGenerators g i))) = ⊤ := by
  have hp : Function.Surjective (B0187.projectiveMap D) := QuotientGroup.mk'_surjective _
  have hπ : Function.Surjective (σ.symm.toMonoidHom.comp (B0187.projectiveMap D)) := by
    rw [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
    exact σ.symm.surjective.comp hp
  have h := thm_five_generators D g hg S (σ.symm.toMonoidHom.comp (B0187.projectiveMap D)) hπ
  have he : (σ.symm.toMonoidHom.comp (B0187.projectiveMap D)) ∘ elementaryGenerators g =
      fun i => σ.symm (B0187.projectiveMap D (elementaryGenerators g i)) := by
    funext i
    simp only [Function.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rwa [he] at h

theorem cor_linear_sofic_iff {k : Type v} [Field k] (G : ℕ → Type u) [∀ j, Group (G j)]
    (hc : ∀ j, Countable (G j)) :
    ((∀ j, IsLinearSofic k (G j)) ↔
      ∃ d : ∀ j, G j → G j → ℝ,
        (∀ j, IsRankMetric k (G j) (d j) ∧ ∀ g, g ≠ 1 → 1 / 3 ≤ d j g 1) ∧
          HasJointEmbeddings k G d) ∧
    ((∀ j, IsLinearSofic k (G j)) ↔
      ∃ (S : Type w) (_ : Group S), IsLinearSofic k S ∧
        ∀ j, ∃ ι : G j →* S, Function.Injective ι) := by
  have hJ : ∀ d : ∀ j, G j → G j → ℝ, HasJointEmbeddings k G d →
      ∃ (S : Type) (_ : Group S), IsLinearSofic k S ∧
        ∀ j, ∃ ι : G j →* S, Function.Injective ι := by
    intro _ hd
    obtain ⟨_, _, _, _, _, _, _, _, S, _, _, ι, h⟩ := hd
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, he, -, -, -, -, -, hj⟩ := h
    exact ⟨S, inferInstance, B0187.isLinearSofic_of_isRankMetric he,
      fun j => ⟨ι j, (hj j).2.2.2.1⟩⟩
  have hfwd := (thm_joint_embeddings k G hc).2
  refine ⟨⟨hfwd, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · rintro ⟨d, -, hd⟩ j
    obtain ⟨S, _, hS, hι⟩ := hJ d hd
    obtain ⟨ι, hi⟩ := hι j
    exact B0190.isLinearSofic_of_injective ι hi hS
  · obtain ⟨d, -, hd⟩ := hfwd h
    obtain ⟨S, _, hS, hι⟩ := hJ d hd
    refine ⟨ULift.{w} S, inferInstance,
      B0190.isLinearSofic_of_injective (MulEquiv.ulift : ULift.{w} S ≃* S).toMonoidHom
        (MulEquiv.injective _) hS, fun j => ?_⟩
    obtain ⟨ι, hi⟩ := hι j
    refine ⟨(MulEquiv.ulift : ULift.{w} S ≃* S).symm.toMonoidHom.comp ι, ?_⟩
    intro a a' ha
    apply hi
    simpa using ha
  · rintro ⟨S, _, hS, hι⟩ j
    obtain ⟨ι, hi⟩ := hι j
    exact B0190.isLinearSofic_of_injective ι hi hS

end P0067Joint
