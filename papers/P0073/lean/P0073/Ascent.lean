module

public import P0073.Theorems
public import Mathlib.Algebra.Field.ULift

@[expose] public noncomputable section

namespace P0073

open B0194 B0194.Statements Filter Topology

universe u

theorem cor_rank_change {G E F D L : Type*} [Group G] [DivisionRing E] [DivisionRing F]
    [DivisionRing D] [DivisionRing L] (i : E →+* F) (φ : MonoidAlgebra E G →+* D)
    (ψ : MonoidAlgebra F G →+* L) (hφ : IsHughesFree E G D φ) (hψ : IsHughesFree F G L ψ)
    (hl : LocallyIndicable G) {m n : ℕ} (A : Mat (MonoidAlgebra E G) m n) :
    rowRank (A.map φ) = rowRank ((A.map (MonoidAlgebra.mapRingHom G i)).map ψ) :=
  hφ.rowRank_mapRingHom i hψ hl A

theorem cor_field_models {G k K D L I : Type*} [Group G] [Field k] [Field K] [DivisionRing D]
    [DivisionRing L] (i : k →+* K) (φ : MonoidAlgebra k G →+* D)
    (ψ : MonoidAlgebra K G →+* L) (hφ : IsHughesFree k G D φ) (hψ : IsHughesFree K G L ψ)
    (hl : LocallyIndicable G) (ω : Ultrafilter I) (d : I → ℕ) (σ : ∀ j, G → Mat K (d j) (d j))
    (hs : IsMatrixModel ω d σ) {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    Tendsto (fun j => (rowRank (twistedModel ψ (σ j)
      (A.map (MonoidAlgebra.mapRingHom G i))) : ℝ) / d j) ω (𝓝 (rowRank (A.map φ) : ℝ)) :=
  hφ.tendsto_twistedModel_mapRingHom i hψ hl ω d σ hs A

theorem cor_limit_change (G E F I : Type u) [Group G] [DivisionRing E] [DivisionRing F]
    (i : E →+* F) (l : Filter I) [l.NeBot] (P : FiniteQuotientFamily G I) (h : P.Growing l)
    {m n : ℕ} (A : Mat (MonoidAlgebra E G) m n) :
    ∃ r : ℕ, Tendsto (fun j => regularRank (A.map (MonoidAlgebra.mapDomain (P.π j)))) l
        (𝓝 (r : ℝ)) ∧
      Tendsto (fun j => regularRank ((A.map (MonoidAlgebra.mapRingHom G i)).map
        (MonoidAlgebra.mapDomain (P.π j)))) l (𝓝 (r : ℝ)) := by
  obtain ⟨hl, ⟨⟨D, _, φ, hφ⟩, _⟩, hc⟩ := thm_A G E I l P h
  obtain ⟨-, ⟨⟨L, _, ψ, hψ⟩, _⟩, hc'⟩ := thm_A G F I l P h
  refine ⟨rowRank (A.map φ), hc D φ hφ m n A, ?_⟩
  rw [hφ.rowRank_mapRingHom i hψ hl A]
  exact hc' L ψ hψ m n _

theorem cor_tau_limit (G I : Type) [Group G] (k : Subfield ℂ) (l : Filter I) [l.NeBot]
    (P : FiniteQuotientFamily G I) (h : P.Growing l) {m n : ℕ}
    (A : Mat (MonoidAlgebra k G) m n) :
    Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) l
      (𝓝 (tau k A)) := by
  obtain ⟨hl, ⟨⟨D, _, φ, hφ⟩, _⟩, hc⟩ := thm_A G k I l P h
  obtain ⟨D', _, ψ, hψ, ht⟩ := hl.exists_hughesFree_subfield k
  have he : rowRank (A.map φ) = rowRank (A.map ψ) :=
    (rowRank_eq_iff_unique_equiv φ ψ hφ.2.1 hψ.2.1).mpr (hφ.unique_equiv hψ hl) m n A
  rw [ht, ← he]
  exact hc D φ hφ m n A

theorem cor_tau_limit_ulift (G I : Type u) [Group G] (k : Subfield ℂ) (l : Filter I)
    [l.NeBot] (P : FiniteQuotientFamily G I) (h : P.Growing l) {m n : ℕ}
    (A : Mat (MonoidAlgebra (ULift.{u} k) G) m n) :
    Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) l
      (𝓝 (tau k (A.map (MonoidAlgebra.mapRingHom G
        (ULift.ringEquiv : ULift.{u} k ≃+* k).toRingHom)))) := by
  obtain ⟨hl, ⟨⟨D, _, φ, hφ⟩, _⟩, hc⟩ := thm_A G (ULift.{u} k) I l P h
  obtain ⟨D', _, ψ, hψ, ht⟩ := hl.exists_hughesFree_subfield k
  rw [ht, ← hφ.rowRank_mapRingHom (ULift.ringEquiv : ULift.{u} k ≃+* k).toRingHom hψ hl A]
  exact hc D φ hφ m n A

end P0073
