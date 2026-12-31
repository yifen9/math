module

public import P0068.Theorems

@[expose] public section

noncomputable section

namespace P0068

open B0189 B0189.Statements

def complement (G : Graph) : Graph where
  n := G.n
  rel v w := v = w ∨ ¬ G.rel v w
  refl _ := Or.inl rfl
  symm _ _ := Or.imp Eq.symm fun h hw => h (G.symm _ _ hw)

def homomorphicRel (G H : Graph) (a b : Fin G.n × Fin H.n) : Prop :=
  a = b ∨ (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.1 ≠ b.1 ∧ G.rel a.1 b.1 ∧ ¬ H.rel a.2 b.2)

theorem homomorphicRel_symm (G H : Graph) (a b : Fin G.n × Fin H.n)
    (h : homomorphicRel G H a b) : homomorphicRel G H b a := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨h1.symm, Ne.symm h2⟩)
  · exact Or.inr (Or.inr ⟨Ne.symm h1, G.symm _ _ h2, fun h => h3 (H.symm _ _ h)⟩)

def homomorphicProduct (G H : Graph) : Graph where
  n := G.n * H.n
  rel i j := homomorphicRel G H (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
  refl _ := Or.inl rfl
  symm _ _ h := homomorphicRel_symm G H _ _ h

def homomorphicEquiv (G H : Graph) : Fin (homomorphicProduct G H).n ≃ Fin G.n × Fin H.n :=
  finProdFinEquiv.symm

theorem homomorphicProduct_rel (G H : Graph) (a b : Fin G.n × Fin H.n) :
    (homomorphicProduct G H).rel ((homomorphicEquiv G H).symm a) ((homomorphicEquiv G H).symm b) ↔
      a = b ∨ (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.1 ≠ b.1 ∧ G.rel a.1 b.1 ∧ ¬ H.rel a.2 b.2) := by
  change homomorphicRel G H (finProdFinEquiv.symm (finProdFinEquiv a))
    (finProdFinEquiv.symm (finProdFinEquiv b)) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

theorem labelGraph_rel_iff (G H : Graph) (f : Fin H.n → Fin G.n) {y z : Fin H.n}
    (hyz : y ≠ z) :
    (labelGraph G H f).rel y z ↔
      (homomorphicProduct (complement G) (complement H)).rel
        ((homomorphicEquiv (complement G) (complement H)).symm (f y, y))
        ((homomorphicEquiv (complement G) (complement H)).symm (f z, z)) := by
  rw [homomorphicProduct_rel]
  change (f y = f z ∨ (¬ G.rel (f y) (f z) ∧ H.rel y z)) ↔
    ((f y, y) = (f z, z) ∨ (f y = f z ∧ y ≠ z) ∨
      (f y ≠ f z ∧ (f y = f z ∨ ¬ G.rel (f y) (f z)) ∧ ¬ (y = z ∨ ¬ H.rel y z)))
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h, hyz⟩)
    · refine Or.inr (Or.inr ⟨fun h => h1 (by rw [h]; exact G.refl _), Or.inr h1, ?_⟩)
      rintro (h | h)
      · exact hyz h
      · exact h h2
  · rintro (h | ⟨h1, -⟩ | ⟨h1, h2, h3⟩)
    · exact absurd (congrArg Prod.snd h) hyz
    · exact Or.inl h1
    · refine Or.inr ⟨h2.resolve_left h1, ?_⟩
      by_contra h
      exact h3 (Or.inr h)

end P0068

end
