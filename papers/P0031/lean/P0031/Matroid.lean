module

public import P0031.Theorems

@[expose] public section

namespace P0031

open Finset B0034 B0034.Statements
open scoped symmDiff

universe u

theorem card_pairs_le (n k : ℕ) :
    (univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
        p.1.card + p.2.card = n ∧ (p.1 ∩ p.2).card ≤ k).card ≤
      ∑ j ∈ range (min k (n / 2) + 1), n.choose (2 * j) * (2 * j).choose j * 2 ^ (n - 2 * j) := by
  classical
  set T : Finset (Σ _ : ℕ, Σ _ : Finset (Fin n), Finset (Fin n) × Finset (Fin n)) :=
    (range (min k (n / 2) + 1)).sigma fun j =>
      (powersetCard (2 * j) (univ : Finset (Fin n))).sigma fun W =>
        powersetCard j W ×ˢ (Wᶜ).powerset with hT
  have hcard : T.card = ∑ j ∈ range (min k (n / 2) + 1),
      n.choose (2 * j) * (2 * j).choose j * 2 ^ (n - 2 * j) := by
    rw [hT, card_sigma]
    refine sum_congr rfl fun j _ => ?_
    rw [card_sigma]
    have h : ∀ W ∈ powersetCard (2 * j) (univ : Finset (Fin n)),
        (powersetCard j W ×ˢ (Wᶜ).powerset).card = (2 * j).choose j * 2 ^ (n - 2 * j) := by
      intro W hW
      rw [mem_powersetCard] at hW
      rw [card_product, card_powersetCard, card_powerset, card_compl, Fintype.card_fin, hW.2]
    rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_assoc]
  rw [← hcard]
  let f : Finset (Fin n) × Finset (Fin n) →
      (Σ _ : ℕ, Σ _ : Finset (Fin n), Finset (Fin n) × Finset (Fin n)) :=
    fun p => ⟨(p.1 ∩ p.2).card, ⟨p.2 ∆ p.1ᶜ, (p.1 ∩ (p.2 ∆ p.1ᶜ), p.1 \ (p.2 ∆ p.1ᶜ))⟩⟩
  let g : (Σ _ : ℕ, Σ _ : Finset (Fin n), Finset (Fin n) × Finset (Fin n)) →
      Finset (Fin n) × Finset (Fin n) :=
    fun q => (q.2.2.1 ∪ q.2.2.2, q.2.1 ∆ (q.2.2.1 ∪ q.2.2.2)ᶜ)
  have hgf : ∀ p, g (f p) = p := by
    rintro ⟨L, R⟩
    refine Prod.ext ?_ ?_
    · ext i
      simp only [f, g, mem_union, mem_inter, mem_sdiff, mem_symmDiff, mem_compl]
      tauto
    · ext i
      simp only [f, g, mem_union, mem_inter, mem_sdiff, mem_symmDiff, mem_compl]
      tauto
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨L, R⟩ hp
    have hp' : L.card + R.card = n ∧ (L ∩ R).card ≤ k := by
      simpa only [mem_coe, mem_filter, mem_univ, true_and] using hp
    obtain ⟨hp1, hp2⟩ := hp'
    have hW : R ∆ Lᶜ = (L ∩ R) ∪ (L ∪ R)ᶜ := by
      ext i
      simp only [mem_union, mem_inter, mem_symmDiff, mem_compl]
      tauto
    have hdisj : (L ∩ R) ∩ (L ∪ R)ᶜ = ∅ := by
      ext i
      simp only [mem_union, mem_inter, mem_compl, notMem_empty, iff_false]
      tauto
    have h1 := card_union_add_card_inter (L ∩ R) (L ∪ R)ᶜ
    rw [hdisj, card_empty, add_zero, ← hW] at h1
    have h2 := card_union_add_card_inter L R
    have h3 := card_compl (L ∪ R)
    rw [Fintype.card_fin] at h3
    have h4 := card_le_univ (L ∪ R)
    rw [Fintype.card_fin] at h4
    have hcW : (R ∆ Lᶜ).card = 2 * (L ∩ R).card := by omega
    have hLW : L ∩ (R ∆ Lᶜ) = L ∩ R := by
      ext i
      simp only [mem_inter, mem_symmDiff, mem_compl]
      tauto
    have hle : (R ∆ Lᶜ).card ≤ n := by
      have := card_le_univ (R ∆ Lᶜ)
      rwa [Fintype.card_fin] at this
    rw [mem_coe, hT]
    have hmin : (L ∩ R).card ≤ n / 2 := by omega
    refine mem_sigma.2 ⟨mem_range.2 (Nat.lt_succ_of_le (le_min hp2 hmin)),
      mem_sigma.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hcW⟩,
        mem_product.2 ⟨mem_powersetCard.2 ⟨inter_subset_right, ?_⟩, ?_⟩⟩⟩
    · show (L ∩ (R ∆ Lᶜ)).card = (L ∩ R).card
      rw [hLW]
    · refine mem_powerset.2 fun i hi => ?_
      exact mem_compl.2 (mem_sdiff.1 hi).2
  · intro p _ q _ hpq
    have h := congrArg g hpq
    rwa [hgf, hgf] at h

section TwoBases

variable {α : Type u} {n : ℕ} {M : Matroid α} {b c : Fin n → α}
  (hb : Function.Injective b) (hc : Function.Injective c) (hbc : ∀ i j, b i ≠ c j)
  (hE : M.E = Set.range b ∪ Set.range c) (hB : M.IsBase (Set.range b))
  (hC : M.IsBase (Set.range c))

include hb hc hbc hE hB hC

theorem rank_pairs_eq (σ : Equiv.Perm (Fin n)) (I J : Finset (Fin n)) :
    (M.eRk (b '' ↑I ∪ c '' (σ '' ↑J))).toNat =
      (matroidTwoBases hb hc hbc hE hB hC).ρ I (J.map σ.toEmbedding) := by
  rw [matroidTwoBases_ρ hb hc hbc hE hB hC, coe_map, Equiv.coe_toEmbedding]

theorem cor_rank_distance :
    ∃ σ : Equiv.Perm (Fin n), ∀ I J : Finset (Fin n),
      |((M.eRk (b '' ↑I ∪ c '' (σ '' ↑J))).toNat : ℝ) - (I ∪ J).card| ≤
        312 * (Real.logb 2 {S : Set α | M.IsBase S}.ncard - n) := by
  classical
  obtain ⟨_, σ, hσ⟩ := thm_pairing α n M b c hb hc hbc hE hB hC
  obtain ⟨T, hT⟩ : ∃ T, T = matroidTwoBases hb hc hbc hE hB hC := ⟨_, rfl⟩
  refine ⟨σ, fun I J => ?_⟩
  rw [rank_pairs_eq hb hc hbc hE hB hC σ I J, ← hT]
  have h3 := hσ J
  rw [rank_pairs_eq hb hc hbc hE hB hC σ J J, ← hT] at h3
  have h4 := hσ (I ∪ J)
  rw [rank_pairs_eq hb hc hbc hE hB hC σ (I ∪ J) (I ∪ J), ← hT] at h4
  have hup : T.ρ I (J.map σ.toEmbedding) ≤ T.ρ (I ∪ J) ((I ∪ J).map σ.toEmbedding) :=
    T.r_mono (disjSum_mono subset_union_left (map_subset_map.2 subset_union_right))
  have hsub := T.r_submod (I.disjSum (J.map σ.toEmbedding)) (J.disjSum (J.map σ.toEmbedding))
  rw [disjSum_inter_disjSum, disjSum_union_disjSum, inter_self, union_self] at hsub
  have h1 := T.card_le_ρ_right (I ∩ J) (J.map σ.toEmbedding)
  have h2 := T.card_le_ρ_left (I ∪ J) (J.map σ.toEmbedding)
  have hJ : (J.map σ.toEmbedding).card = J.card := card_map _
  unfold TwoBases.ρ at h1 h2 h3 h4 hup ⊢
  have h5 : ((T.r ((I ∩ J).disjSum (J.map σ.toEmbedding)) : ℕ) : ℝ) +
      T.r ((I ∪ J).disjSum (J.map σ.toEmbedding)) ≤
        T.r (I.disjSum (J.map σ.toEmbedding)) + T.r (J.disjSum (J.map σ.toEmbedding)) := by
    exact_mod_cast hsub
  have h6 : ((J.map σ.toEmbedding).card : ℝ) ≤ T.r ((I ∩ J).disjSum (J.map σ.toEmbedding)) := by
    exact_mod_cast h1
  have h7 : ((I ∪ J).card : ℝ) ≤ T.r ((I ∪ J).disjSum (J.map σ.toEmbedding)) := by
    exact_mod_cast h2
  have h8 : ((J.map σ.toEmbedding).card : ℝ) = J.card := by exact_mod_cast hJ
  have h9 : (T.r (I.disjSum (J.map σ.toEmbedding)) : ℝ) ≤
      T.r ((I ∪ J).disjSum ((I ∪ J).map σ.toEmbedding)) := by
    exact_mod_cast hup
  rw [abs_le]
  constructor <;> linarith

theorem ncard_isBase_le_of_rank_le (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (h : ∀ I J : Finset (Fin n), (M.eRk (b '' ↑I ∪ c '' (σ '' ↑J))).toNat ≤ (I ∪ J).card + k) :
    {S : Set α | M.IsBase S}.ncard ≤
      ∑ j ∈ range (min k (n / 2) + 1), n.choose (2 * j) * (2 * j).choose j * 2 ^ (n - 2 * j) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T, T = matroidTwoBases hb hc hbc hE hB hC := ⟨_, rfl⟩
  rw [← matroidTwoBases_numBases hb hc hbc hE hB hC, ← hT, TwoBases.numBases_eq_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (card_le_card_of_injOn (fun p => (p.1, p.2ᶜ.map σ.symm.toEmbedding)) ?_ ?_).trans
    (card_pairs_le n k)
  · rintro ⟨I, J⟩ hp
    have hbase : T.IsBase (I.disjSum Jᶜ) := by
      simpa only [mem_coe, mem_filter, mem_univ, true_and] using hp
    obtain ⟨hind, hr⟩ := hbase
    unfold RankFn.Indep at hind
    rw [card_disjSum] at hind
    rw [T.r_univ] at hr
    have hK : (Jᶜ.map σ.symm.toEmbedding).map σ.toEmbedding = Jᶜ := by
      ext x
      simp only [mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    have hh := h I (Jᶜ.map σ.symm.toEmbedding)
    rw [rank_pairs_eq hb hc hbc hE hB hC σ, ← hT, hK] at hh
    unfold TwoBases.ρ at hh
    have hc1 := card_union_add_card_inter I (Jᶜ.map σ.symm.toEmbedding)
    have hc2 : (Jᶜ.map σ.symm.toEmbedding).card = Jᶜ.card := card_map _
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    show I.card + (Jᶜ.map σ.symm.toEmbedding).card = n ∧
      (I ∩ Jᶜ.map σ.symm.toEmbedding).card ≤ k
    constructor <;> omega
  · rintro ⟨I, J⟩ _ ⟨I', J'⟩ _ hpq
    simp only [Prod.mk.injEq] at hpq ⊢
    exact ⟨hpq.1, compl_injective (map_injective _ hpq.2)⟩

theorem cor_rank_distance_converse (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (h : ∀ I J : Finset (Fin n),
      |((M.eRk (b '' ↑I ∪ c '' (σ '' ↑J))).toNat : ℝ) - (I ∪ J).card| ≤ k) :
    {S : Set α | M.IsBase S}.ncard ≤
      ∑ j ∈ range (min k (n / 2) + 1), n.choose (2 * j) * (2 * j).choose j * 2 ^ (n - 2 * j) := by
  refine ncard_isBase_le_of_rank_le hb hc hbc hE hB hC σ k fun I J => ?_
  have h' := (abs_le.1 (h I J)).2
  have h'' : (((M.eRk (b '' ↑I ∪ c '' (σ '' ↑J))).toNat : ℕ) : ℝ) ≤
      (((I ∪ J).card + k : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h''

theorem cor_two_pow_iff :
    {S : Set α | M.IsBase S}.ncard = 2 ^ n ↔ ∃ σ : Equiv.Perm (Fin n), ∀ I J : Finset (Fin n),
      (M.eRk (b '' ↑I ∪ c '' (σ '' ↑J))).toNat = (I ∪ J).card := by
  constructor
  · intro hN
    obtain ⟨σ, hσ⟩ := cor_rank_distance hb hc hbc hE hB hC
    refine ⟨σ, fun I J => ?_⟩
    have h := hσ I J
    rw [hN] at h
    push_cast at h
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, sub_self, mul_zero] at h
    have h0 := sub_eq_zero.1 (abs_nonpos_iff.1 h)
    exact_mod_cast h0
  · rintro ⟨σ, hσ⟩
    refine le_antisymm ?_ (thm_pairing α n M b c hb hc hbc hE hB hC).1
    have h := ncard_isBase_le_of_rank_le hb hc hbc hE hB hC σ 0 fun I J => (hσ I J).le
    simpa using h

end TwoBases

end P0031
