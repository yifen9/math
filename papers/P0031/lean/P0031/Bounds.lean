module

public import P0031.Count
public import P0031.Matroid

@[expose] public section

namespace P0031

open Finset Matrix B0034 B0034.Statements
open scoped symmDiff

theorem minorCount_le_sum_choose_pairs {K : Type*} [Field K] {n : ℕ}
    (A P : Matrix (Fin n) (Fin n) K) (hP : IsMonomial P) {b : ℕ} (h : (A - P).rank ≤ b) :
    minorCount A ≤ ∑ j ∈ range (min b (n / 2) + 1),
      n.choose (2 * j) * (2 * j).choose j * 2 ^ (n - 2 * j) := by
  classical
  obtain ⟨σ, w, -, hPw⟩ := exists_perm_of_isMonomial hP
  rw [minorCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine le_trans ?_ (card_pairs_le n b)
  refine card_le_card_of_injOn (fun p => (p.1, (p.2.map σ.symm.toEmbedding)ᶜ)) ?_ ?_
  · intro p hp
    rw [mem_coe, mem_filter] at hp
    have hle := card_symmDiff_map_le A P σ w hPw h hp.2
    obtain ⟨hcard, -⟩ := (minor_ne_zero_iff A p.1 p.2).mp hp.2
    set I := p.1
    set J' := p.2.map σ.symm.toEmbedding with hJ'
    have hJ'card : J'.card = I.card := by rw [hJ', card_map, hcard]
    have hdis : Disjoint (I \ J') (J' \ I) := disjoint_sdiff_sdiff
    have hsd : (I \ J').card + (J' \ I).card ≤ (I ∆ J').card := by
      rw [Finset.symmDiff_def, ← card_union_eq_card_add_card.mpr hdis]
    have h1 := card_sdiff_add_card_inter I J'
    have h2 := card_sdiff_add_card_inter J' I
    rw [inter_comm] at h2
    have h3 := card_compl_add_card J'
    rw [Fintype.card_fin] at h3
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · show I.card + J'ᶜ.card = n
      omega
    · show (I ∩ J'ᶜ).card ≤ b
      rw [← sdiff_eq_inter_compl]
      omega
  · intro p _ q _ hpq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    exact Prod.ext h1 (map_injective _ (compl_injective h2))

theorem minorCount_zero (K : Type*) [Field K] (s : ℕ) :
    minorCount (0 : Matrix (Fin s) (Fin s) K) = 1 := by
  classical
  rw [minorCount, Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_one]
  refine ⟨(∅, ∅), ?_⟩
  ext p
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hp
    obtain ⟨hc, hr⟩ := (minor_ne_zero_iff _ p.1 p.2).mp hp
    have hz : (0 : Matrix (Fin s) (Fin s) K).submatrix ((↑) : p.1 → Fin s)
        ((↑) : p.2 → Fin s) = 0 := by
      ext i j
      rfl
    rw [hz, Matrix.rank_zero] at hr
    exact Prod.ext (card_eq_zero.mp (by omega)) (card_eq_zero.mp (by omega))
  · rintro rfl
    rw [minor_empty]
    exact one_ne_zero

def unitBlock (K : Type*) [Field K] (r s : ℕ) : Matrix (Fin (r + s)) (Fin (r + s)) K :=
  (fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 (0 : Matrix (Fin s) (Fin s) K)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

theorem unitBlock_submatrix (K : Type*) [Field K] (r s : ℕ) :
    (unitBlock K r s).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 (0 : Matrix (Fin s) (Fin s) K) := by
  rw [unitBlock, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]

theorem minorCount_unitBlock (K : Type*) [Field K] (r s : ℕ) :
    minorCount (unitBlock K r s) = 2 ^ r := by
  rw [minorCount_of_submatrix_eq _ _ _ (unitBlock_submatrix K r s), minorCount_zero, mul_one]
  exact (cor_monomial_iff (1 : Matrix (Fin r) (Fin r) K)
    (by rw [Matrix.rank_one, Fintype.card_fin])).2 (isMonomial_one K r)

theorem rank_unitBlock (K : Type*) [Field K] (r s : ℕ) : (unitBlock K r s).rank = r := by
  rw [unitBlock, Matrix.rank_submatrix, rank_fromBlocks_zero, Matrix.rank_one, Matrix.rank_zero,
    Fintype.card_fin, add_zero]

theorem le_rank_unitBlock_sub (K : Type*) [Field K] (r s : ℕ)
    {P : Matrix (Fin (r + s)) (Fin (r + s)) K} (hP : IsMonomial P) :
    s ≤ (unitBlock K r s - P).rank := by
  have h := le_rank_add_of_rank_sub_le (unitBlock K r s) P hP le_rfl
  rw [rank_unitBlock] at h
  omega

theorem cor_unit_block (K : Type*) [Field K] (r s : ℕ) :
    minorCount (unitBlock K r s) = 2 ^ r ∧ (unitBlock K r s).rank = r ∧
      ∀ P : Matrix (Fin (r + s)) (Fin (r + s)) K, IsMonomial P →
        s ≤ (unitBlock K r s - P).rank :=
  ⟨minorCount_unitBlock K r s, rank_unitBlock K r s, fun _ hP => le_rank_unitBlock_sub K r s hP⟩

end P0031
