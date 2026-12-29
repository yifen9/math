module

public import P0030.Reverse
public import B0074

@[expose] public section

namespace P0030

open Matrix Cardinal

universe u v w

theorem cor_reverse_uniform (C : ℝ) (r : ℕ)
    (hC : ∀ (n : ℕ) (f : ℤ → Matrix (Fin n) (Fin n) ℂ),
      (∀ a b, (f (a + b) - f a - f b).rank ≤ r) →
        ∃ g : Matrix (Fin n) (Fin n) ℂ, ∀ x : ℤ, ((f x - x • g).rank : ℝ) ≤ C)
    (k : Type u) [Field k] [CharZero k] (L : Type v) [AddCommGroup L] [Module k L]
    (M : Type w) [AddCommGroup M] [Module k M] (f : ℤ → L →ₗ[k] M)
    (hf : ∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ r) (j : ℤ) :
    ∃ n : ℕ, (f j - j • f 1).rank = n ∧ (n : ℝ) ≤ 2 * C := by
  let h : ℤ → L →ₗ[k] M := fun a => f a - a • f 1
  have h1 : h 1 = 0 := by simp [h]
  have hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r := fun a b => by
    show ((f (a + b) - (a + b) • f 1) - (f a - a • f 1) - (f b - b • f 1)).rank ≤ r
    rw [B0033.normalise]
    exact hf a b
  have habs : (h j).rank ≤ (h j.natAbs).rank + ((2 * r : ℕ) : Cardinal) := by
    rcases Int.natAbs_eq j with hj | hj
    · rw [← hj]
      exact le_self_add
    · have := B0033.rank_le_rank_neg_add hd j
      rwa [show -j = (j.natAbs : ℤ) by omega] at this
  have hfin : (h j).rank < ℵ₀ :=
    (habs.trans (add_le_add (B0033.rank_natCast_le h1 hd j.natAbs) le_rfl)).trans_lt
      (by rw [← Nat.cast_add]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
  refine ⟨n, hn, ?_⟩
  obtain ⟨u, u1, uj, ud⟩ := exists_int_matrix_model h h1 hd j hn
  obtain ⟨u', u1', uj', ud'⟩ := exists_int_complex_model u u1 uj ud
  obtain ⟨g, hg⟩ := hC n u' ud'
  have hrank : (u' j).rank = n := by rw [rank_of_isUnit _ uj', Fintype.card_fin]
  have hg1 : g.rank = (u' 1 - (1 : ℤ) • g).rank := by
    rw [u1', one_smul, zero_sub, B0074.rank_neg]
  have hs : (j • g).rank ≤ g.rank := by
    rw [← Int.cast_smul_eq_zsmul ℂ]
    exact B0074.rank_smul_le _ g
  have e : u' j = (u' j - j • g) + j • g := by abel
  have hle : n ≤ (u' j - j • g).rank + g.rank := by
    calc n = (u' j).rank := hrank.symm
      _ = ((u' j - j • g) + j • g).rank := by rw [← e]
      _ ≤ (u' j - j • g).rank + (j • g).rank := B0074.rank_add_le _ _
      _ ≤ (u' j - j • g).rank + g.rank := add_le_add le_rfl hs
  have h2 := hg j
  have h3 : (g.rank : ℝ) ≤ C := by
    rw [hg1]
    exact hg 1
  have h4 : (n : ℝ) ≤ ((u' j - j • g).rank : ℝ) + (g.rank : ℝ) := by exact_mod_cast hle
  linarith

end P0030
