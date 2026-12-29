module

public import P0030.Theorems
public import B0074
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

namespace P0030

noncomputable section

universe u v w

theorem cor_rank_two_40000 (L : Type v) [AddCommGroup L] [Module ℂ L] (f : ℤ → L →ₗ[ℂ] L)
    (hf : ∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ 2) (j : ℤ) :
    (f j - j • f 1).rank ≤ ((40000 : ℕ) : Cardinal) :=
  thm_integers.{0, v, v} ℂ L L 2 f hf j

theorem cor_rank_two_152 (k : Type u) [Field k] (L : Type v) [AddCommGroup L] [Module k L]
    (f : ℤ → L →ₗ[k] L) (hf : ∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ 2) (j : ℤ) :
    (f j - j • f 1).rank ≤ ((152 : ℕ) : Cardinal) :=
  B0074.R0160.{u, v, v} k L L 2 f hf j

section

variable {k : Type u} [Field k] {L : Type v} [AddCommGroup L] [Module k L] {M : Type w}
  [AddCommGroup M] [Module k M]

theorem rank_defect_sum {A : Type*} [AddCommMonoid A] (r : ℕ) (f : A → L →ₗ[k] M)
    (hf : ∀ a b, (f (a + b) - f a - f b).rank ≤ r) :
    ∀ (d : ℕ) (x : Fin (d + 1) → A),
      (f (∑ i, x i) - ∑ i, f (x i)).rank ≤ ((d * r : ℕ) : Cardinal)
  | 0, x => by simp
  | d + 1, x => by
    have ih := rank_defect_sum r f hf d (fun i => x i.succ)
    simp only [Fin.sum_univ_succ (n := d + 1)]
    have e : f (x 0 + ∑ i : Fin (d + 1), x i.succ) - (f (x 0) + ∑ i : Fin (d + 1), f (x i.succ)) =
        (f (x 0 + ∑ i : Fin (d + 1), x i.succ) - f (x 0) - f (∑ i : Fin (d + 1), x i.succ)) +
          (f (∑ i : Fin (d + 1), x i.succ) - ∑ i : Fin (d + 1), f (x i.succ)) := by abel
    rw [e]
    refine (LinearMap.rank_add_le _ _).trans ?_
    calc _ ≤ (r : Cardinal) + ((d * r : ℕ) : Cardinal) := add_le_add (hf _ _) ih
      _ = (((d + 1) * r : ℕ) : Cardinal) := by push_cast; ring

theorem rank_sum_le (c : ℕ) :
    ∀ (d : ℕ) (g : Fin (d + 1) → L →ₗ[k] M), (∀ i, (g i).rank ≤ c) →
      (∑ i, g i).rank ≤ (((d + 1) * c : ℕ) : Cardinal)
  | 0, g, hg => by simpa using hg 0
  | d + 1, g, hg => by
    rw [Fin.sum_univ_succ]
    refine (LinearMap.rank_add_le _ _).trans ?_
    calc _ ≤ (c : Cardinal) + (((d + 1) * c : ℕ) : Cardinal) :=
          add_le_add (hg 0) (rank_sum_le c d _ fun i => hg i.succ)
      _ = (((d + 1 + 1) * c : ℕ) : Cardinal) := by push_cast; ring

theorem rank_lattice_le (K r d : ℕ)
    (hK : ∀ g : ℤ → L →ₗ[k] M, (∀ a b : ℤ, (g (a + b) - g a - g b).rank ≤ r) →
      ∀ t : ℤ, (g t - t • g 1).rank ≤ ((K * r : ℕ) : Cardinal))
    (f : (Fin (d + 1) → ℤ) → L →ₗ[k] M) (hf : ∀ x y, (f (x + y) - f x - f y).rank ≤ r)
    (x : Fin (d + 1) → ℤ) :
    (f x - ∑ i, x i • f (Pi.single i 1)).rank ≤ (((K * (d + 1) + d) * r : ℕ) : Cardinal) := by
  have hx : ∑ i, Pi.single i (x i) = x := Finset.univ_sum_single x
  have hg : ∀ i,
      (f (Pi.single i (x i)) - x i • f (Pi.single i 1)).rank ≤ ((K * r : ℕ) : Cardinal) := by
    intro i
    refine hK (fun t => f (Pi.single i t)) (fun a b => ?_) (x i)
    simp only [Pi.single_add]
    exact hf _ _
  have e : f x - ∑ i, x i • f (Pi.single i 1) =
      (f (∑ i, Pi.single i (x i)) - ∑ i, f (Pi.single i (x i))) +
        ∑ i, (f (Pi.single i (x i)) - x i • f (Pi.single i 1)) := by
    rw [hx, Finset.sum_sub_distrib]
    abel
  rw [e]
  refine (LinearMap.rank_add_le _ _).trans ?_
  calc _ ≤ ((d * r : ℕ) : Cardinal) + (((d + 1) * (K * r) : ℕ) : Cardinal) :=
        add_le_add (rank_defect_sum r f hf d _) (rank_sum_le (K * r) d _ hg)
    _ = (((K * (d + 1) + d) * r : ℕ) : Cardinal) := by push_cast; ring

theorem cor_lattice_char_zero [CharZero k] (r d : ℕ) (hd : 1 ≤ d)
    (f : (Fin d → ℤ) → L →ₗ[k] M) (hf : ∀ x y, (f (x + y) - f x - f y).rank ≤ r)
    (x : Fin d → ℤ) :
    (f x - ∑ i, x i • f (Pi.single i 1)).rank ≤ (((20000 * d + d - 1) * r : ℕ) : Cardinal) := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [show 20000 * (d + 1) + (d + 1) - 1 = 20000 * (d + 1) + d by omega]
  exact rank_lattice_le 20000 r d (thm_integers.{u, v, w} k L M r) f hf x

theorem cor_lattice (r d : ℕ) (hd : 1 ≤ d)
    (f : (Fin d → ℤ) → L →ₗ[k] M) (hf : ∀ x y, (f (x + y) - f x - f y).rank ≤ r)
    (x : Fin d → ℤ) :
    (f x - ∑ i, x i • f (Pi.single i 1)).rank ≤ (((76 * d + d - 1) * r : ℕ) : Cardinal) := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [show 76 * (d + 1) + (d + 1) - 1 = 76 * (d + 1) + d by omega]
  exact rank_lattice_le 76 r d (B0074.R0160.{u, v, w} k L M r) f hf x

end

end

end P0030
