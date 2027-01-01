module

public import B0190.Verify

public section

namespace P0067Joint

universe u v

theorem thm_joint_embeddings :
    B0187.Statements.CommonEmbedding.{u,v} B0190.Statements.HasJointEmbeddings :=
  B0190.R0509.{u,0,v}.1

theorem thm_five_generators : ∀ (R : Type v) [Ring R] (g : Fin 2 → R),
    Subring.closure (Set.range g) = ⊤ →
    ∀ (S : Type u) [Group S] (π : B0187.ElementaryGroup 5 R →* S), Function.Surjective π →
      Subgroup.closure (Set.range (π ∘ B0190.Statements.elementaryGenerators g)) = ⊤ :=
  B0190.R0509.{u,0,v}.2.1

end P0067Joint
