module

public import P0073.Theorems

@[expose] public noncomputable section

namespace P0073

open B0194 B0194.Statements Filter Topology

universe u v w

theorem cor_quotient_surjection {G : Type u} [Group G] {Q : Type*} [Group Q] (k : Subfield ℂ)
    (ha : ∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ tau k A)
    (q : G →* Q) (hq : Function.Surjective q)
    (hs : IsSofic Q ∨ HasUnitaryRankApproximations Q) {m n : ℕ}
    (A : Mat (MonoidAlgebra k G) m n) : tau k (A.map (MonoidAlgebra.mapDomain q)) ≤ tau k A :=
  tau_quotient_le_of_augmentation k ha q hq hs A

theorem cor_sofic_unitary {G : Type*} [Group G] (h : IsSofic G) :
    HasUnitaryRankApproximations G :=
  h.unitary

open scoped Classical in
theorem cor_unitary_models {G : Type u} {Q : Type v} [Group G] [Group Q] (q : G →* Q)
    {I : Type w} (l : Filter I) (d : I → ℕ) (σ : ∀ i, G → Mat ℂ (d i) (d i))
    (hd : ∀ i, 0 < d i) (h1 : ∀ i, σ i 1 = 1)
    (hu : ∀ i g, σ i g ∈ Matrix.unitaryGroup (Fin (d i)) ℂ)
    (hm : ∀ g h, Tendsto (fun i => ((σ i (g * h) - σ i g * σ i h).rank : ℝ) / d i) l (𝓝 0))
    (ht : ∀ g, Tendsto (fun i => (σ i g).trace / (d i : ℂ)) l
      (𝓝 (if q g = 1 then 1 else 0)))
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    (∀ a, a < vnRank (A.map (MonoidAlgebra.mapDomain q)) →
        ∀ᶠ i in l, a < ((modelMatrix (σ i) A).rank : ℝ) / d i) ∧
      ((∀ g, q g = 1 → Tendsto (fun i => ((σ i g - 1).rank : ℝ) / d i) l (𝓝 0)) →
        (IsAmenable q.range ∨ IsMaximalRank (tauFun ⊤ q.range)) →
        Tendsto (fun i => ((modelMatrix (σ i) A).rank : ℝ) / d i) l
          (𝓝 (vnRank (A.map (MonoidAlgebra.mapDomain q))))) :=
  unitary_rank_convergence.{u, v, w} G Q q I l d σ hd h1 hu hm ht m n A

theorem cor_growing_quotients (G I : Type u) [Group G] (P : FiniteQuotientFamily G I)
    (l : Filter I) [l.NeBot] (h : P.Growing l) :
    (∀ k : Subfield ℂ,
      (∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ tau k A) →
      DominatesModelLimits k G (tauFun k G) ∧
      ∀ (Q : Type v) [Group Q] (q : G →* Q), Function.Surjective q → IsSofic Q →
        ∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n),
          tau k (A.map (MonoidAlgebra.mapDomain q)) ≤ tau k A) ∧
    ((∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), (augRank A : ℝ) ≤ vnRank A) →
      DominatesModelLimits ℂ G (fun _ _ A => vnRank A) ∧
      ∀ (Q : Type v) [Group Q] (q : G →* Q), Function.Surjective q →
        HasUnitaryRankApproximations Q → ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n),
          vnRank (A.map (MonoidAlgebra.mapDomain q)) ≤ vnRank A) :=
  growing_augmentation.{u, v} G I P l h

end P0073
