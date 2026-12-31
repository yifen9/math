module

public import P0071.Theorems

public section

namespace P0071

open B0192 B0192.CrossedProduct MulAction

universe u

theorem rightRank_eq_of_isHughesFree {K G : Type u} [DivisionRing K] [Group G]
    (X : CrossedProduct K G) {P Q : DivRep (X.sub ⊤)} (hP : X.IsHughesFree ⊤ P)
    (hQ : X.IsHughesFree ⊤ Q) (m n : ℕ) (A : Matrix (Fin m) (Fin n) (X.sub ⊤)) :
    rightRank (A.map P.map) = rightRank (A.map Q.map) := by
  obtain ⟨e, he, -⟩ := X.exists_unique_ringEquiv_of_isHughesFree hP hQ
  have h : A.map Q.map = (A.map P.map).map e.toRingHom := by
    ext a b
    exact (he (A a b)).symm
  rw [h, rightRank_eq_columnRank, rightRank_eq_columnRank, columnRank_map]

theorem cor_lewin_tree_ranks (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G)
    (X : CrossedProduct K G)
    (he : ∀ v w : T.V, T.graph.Adj v w → IsLocallyCyclic ↥(stabilizer G v ⊓ stabilizer G w))
    (hv : ∀ v : T.V, IsLewin (stabilizer G v))
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))) (hi : ∀ v, X.IsHughesFree _ (i v)) :
    (∃ V : DivRep (X.sub ⊤), X.IsHughesFree ⊤ V ∧ V.IsUniversal) ∧
    (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
    ∀ U : DivRep (X.treeRing T i), U.IsUniversal → ∀ V : DivRep (X.sub ⊤),
      X.IsHughesFree ⊤ V → V.IsUniversal ∧
        ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (X.sub ⊤)),
          rightRank (A.map V.map) = rightRank (A.map (X.treeRep T i U).map) := by
  obtain ⟨hl, hL⟩ := (thm_locally_cyclic_edges G T he).2 hv
  obtain ⟨hex, hall⟩ := thm_tree_combination.1 G K T X i hl hi
  obtain ⟨W, hW, hWu⟩ := hL K X
  refine ⟨⟨W, hW, hWu⟩, hex, fun U hU V hV => ⟨⟨hV.2.1, hV.2.2.1, fun j m n A => ?_⟩,
    rightRank_eq_of_isHughesFree X hV (hall U hU)⟩⟩
  rw [rightRank_eq_of_isHughesFree X hV hW m n A]
  exact hWu.2.2 j m n A

end P0071
