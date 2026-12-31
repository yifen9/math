module

public import P0071.Theorems

public section

namespace P0071

open B0192 B0192.CrossedProduct B0192.CrossedProduct.VertexDiagram MulAction Matrix

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {X : CrossedProduct K G}
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {I : Type*} [Fintype I] [DecidableEq I] {ι : I → Type*}
  [∀ j, Fintype (ι j)] {μ : Type*} [Fintype μ]
  {v w : I → T.V} {P Q : Matrix μ (Σ j, ι j) (X.treeRing T i)}

theorem cor_incidence_minimizers {U : DivRep (X.treeRing T i)} {r : μ → T.V}
    (hg : ∀ M : Subgroup G, M.FG → ∃ N : Subgroup M, N.FiniteIndex ∧ IsLocallyIndicable N)
    (hi : ∀ v, X.IsLinnell _ (i v)) (hu : U.IsUniversal)
    (ht : T.IsEdgeTransversal v w)
    (hp : ∀ a j b, IsVertexEntry T X i (r a) (v j) (P a ⟨j, b⟩))
    (hq : ∀ a j b, IsVertexEntry T X i (r a) (w j) (Q a ⟨j, b⟩))
    (h₀ : ∀ j, v j = w j → ∀ a b, Q a ⟨j, b⟩ = 0) :
    IsBlockIncidenceRank (fun j => (X.coefficientField (X.treeRep T i U)
      (stabilizer G (v j) ⊓ stabilizer G (w j))).subtype) (P.map U.map) (Q.map U.map) :=
  isBlockIncidenceRank_treeRing hg hi hu ht hp hq h₀

theorem cor_incidence_local_sum {x : μ → T.V} {n : I → ℕ} {M : I → Subgroup G}
    (U : DivRep (X.treeRing T i))
    (hp : ∀ a j b, IsVertexEntry T X i (x a) (v j) (P a ⟨j, b⟩))
    (hq : ∀ a j b, IsVertexEntry T X i (x a) (w j) (Q a ⟨j, b⟩))
    (hm : ∀ j, M j ≤ stabilizer G (v j) ⊓ stabilizer G (w j))
    (W : ∀ j, Matrix (ι j) (Fin (n j)) (X.coefficientField (X.treeRep T i U) (M j))) :
    let f : ∀ j, X.coefficientField (X.treeRep T i U) (M j) →+* U.D :=
      fun j => (X.coefficientField (X.treeRep T i U) (M j)).subtype
    let Y := incidenceBlock f W
    let C := Σ j, Fin (n j)
    let y : C ⊕ C → T.V := Sum.elim (fun b => v b.1) (fun b => w b.1)
    let A := fromCols (P.map U.map * Y) (Q.map U.map * Y)
    ∀ {J : Type u} [DecidableEq J] [Fintype J] (t : J → T.V), Function.Injective t →
      ∀ (r : μ → J) (c : C ⊕ C → J), (∀ a, orbitRep G (x a) = t (r a)) →
        (∀ b, orbitRep G (y b) = t (c b)) →
        ∃ B : ∀ j, Matrix {a // r a = j} {b // c b = j} (i (t j)).D,
          (∀ j (a : {a // r a = j}) (b : {b // c b = j}),
            U.map (frame T X i (x a.val)) * A a.val b.val *
              U.map (↑(frame T X i (y b.val))⁻¹ : X.treeRing T i) =
              U.map (X.vertexMap T i (t j) (B j a b))) ∧
          blockIncidenceCost f (P.map U.map) (Q.map U.map) W =
            Fintype.card (Σ j, ι j) - (∑ j, columnRank (W j)) + ∑ j, columnRank (B j) :=
  blockIncidenceCost_eq_sum U hp hq hm W

end P0071
