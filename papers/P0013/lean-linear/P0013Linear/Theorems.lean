module

public import B0066.Verify

public section

namespace P0013Linear

open B0055.Statements B0066.Statements Finset

theorem thm_quartic_forms : QuarticSymmetricDecomposition := B0066.R0141

theorem thm_quartic_polynomial : QuarticRankBound := B0066.R0142

theorem cor_quartic_forms (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (T : (Fin 4 → V) →ₘₗ[K] K) (r : ℕ)
    (hT : ∀ (σ : Equiv.Perm (Fin 4)) (h : Fin 4 → V), T (h ∘ σ) = T h)
    (hr : PartitionRankLE (⇑T) r) :
    ∃ (k t : ℕ) (ℓ : Fin k → Module.Dual K V) (B : Fin t → LinearMap.BilinForm K V)
      (c : Matrix (Fin t) (Fin t) K),
      3 * k ≤ 10 * r ∧ 3 * t ≤ r ∧ (∀ i x y, B i x y = B i y x) ∧ c.IsSymm ∧ IsUnit c.det ∧
      ∀ h : Fin 4 → V, (∀ j s, ℓ s (h j) = 0) →
        T h = ∑ i, ∑ j, c i j * (B i (h 0) (h 1) * B j (h 2) (h 3) +
          B i (h 0) (h 2) * B j (h 1) (h 3) + B i (h 0) (h 3) * B j (h 1) (h 2)) := by
  obtain ⟨A, a, b, hA, hdec⟩ := hr
  obtain ⟨k, t, ℓ, B, c, hk, ht, hB, hc, hdet, hT'⟩ :=
    thm_quartic_forms K V T r A a b hT hA hdec
  have hR : (univ.filter fun j => (A j).card ≠ 2).card +
      (univ.filter fun j => (A j).card = 2).card = r := by
    rw [add_comm]
    have := card_filter_add_card_filter_not (s := univ) (fun j => (A j).card = 2)
    simpa using this
  exact ⟨k, t, ℓ, B, c, by omega, by omega, hB, hc, hdet, hT'⟩

end P0013Linear
