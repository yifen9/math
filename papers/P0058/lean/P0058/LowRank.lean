module

public import B0178
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

noncomputable section

namespace P0058

open B0178

theorem exists_rep_of_eRank_le_two {α : Type} [Fintype α] (M : Matroid α)
    (hE : M.E = Set.univ) (hr : M.eRank ≤ 2) (K : Type) [Field K] [Infinite K] :
    ∃ v : α → Fin 2 → K, ∀ I : Set α, M.Indep I ↔ LinearIndependent K (fun i : I => v i) := by
  classical
  obtain ⟨n, ⟨g⟩⟩ := Finite.exists_equiv_fin (Set α)
  let f : Set α → K := fun S => Infinite.natEmbedding K (g S)
  have hf : Function.Injective f := fun S T h =>
    g.injective (Fin.val_injective ((Infinite.natEmbedding K).injective h))
  let v : α → Fin 2 → K := fun i => if M.IsLoop i then 0 else ![1, f (M.closure {i})]
  have hmem : ∀ i, i ∈ M.E := fun i => by rw [hE]; exact Set.mem_univ i
  have hv0 : ∀ i, M.IsLoop i → v i = 0 := fun i h => ite_eq_left h
  have hv1 : ∀ i, M.IsNonloop i → v i = ![1, f (M.closure {i})] := fun i h =>
    ite_eq_right fun h' => h'.not_isNonloop h
  have hne : ∀ i, M.IsNonloop i → v i ≠ 0 := by
    intro i h h0
    rw [hv1 i h] at h0
    have := congrFun h0 0
    simp at this
  have hpair : ∀ i j, M.IsNonloop i → M.IsNonloop j → i ≠ j →
      (M.Indep {i, j} ↔ LinearIndepOn K v {i, j}) := by
    intro i j hi hj hij
    rw [linearIndepOn_pair_iff v hij (hne i hi), hv1 i hi, hv1 j hj]
    have key : (∀ c : K, c • ![(1 : K), f (M.closure {i})] ≠ ![1, f (M.closure {j})]) ↔
        M.closure {i} ≠ M.closure {j} := by
      constructor
      · intro h hc
        apply h 1
        rw [one_smul, hc]
      · intro h c hc
        apply h
        apply hf
        have h0 := congrFun hc 0
        have h1 := congrFun hc 1
        simp at h0 h1
        rw [h0, one_mul] at h1
        exact h1
    rw [key, ne_eq, hi.closure_eq_closure_iff_eq_or_dep hj]
    simp [hij]
  refine ⟨v, fun I => ?_⟩
  show M.Indep I ↔ LinearIndepOn K v I
  by_cases hI : I.encard ≤ 2
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, I.encard = m :=
      ⟨_, (Set.toFinite I).encard_eq_coe_toFinset_card⟩
    have hm2 : m ≤ 2 := by
      rw [hm] at hI
      exact_mod_cast hI
    interval_cases m
    · have h0 : I = ∅ := Set.encard_eq_zero.1 (by simpa using hm)
      rw [h0]
      exact iff_of_true M.empty_indep (linearIndepOn_empty K v)
    · obtain ⟨x, rfl⟩ := Set.encard_eq_one.1 (by simpa using hm)
      rw [Matroid.indep_singleton, linearIndepOn_singleton_iff]
      by_cases hx : M.IsLoop x
      · exact iff_of_false hx.not_isNonloop fun h => h (hv0 x hx)
      · have hx' := (Matroid.not_isLoop_iff (hmem x)).1 hx
        exact iff_of_true hx' (hne x hx')
    · obtain ⟨x, y, hxy, rfl⟩ := Set.encard_eq_two.1 (by simpa using hm)
      by_cases hx : M.IsLoop x
      · refine iff_of_false
          (fun h => hx.not_isNonloop (h.isNonloop_of_mem (Set.mem_insert x {y}))) fun h => ?_
        exact (linearIndepOn_singleton_iff K).1
          (LinearIndepOn.mono h (Set.singleton_subset_iff.2 (Set.mem_insert x {y}))) (hv0 x hx)
      by_cases hy : M.IsLoop y
      · have hy' : y ∈ ({x, y} : Set α) := Set.mem_insert_of_mem x (Set.mem_singleton y)
        refine iff_of_false (fun h => hy.not_isNonloop (h.isNonloop_of_mem hy')) fun h => ?_
        exact (linearIndepOn_singleton_iff K).1
          (LinearIndepOn.mono h (Set.singleton_subset_iff.2 hy')) (hv0 y hy)
      exact hpair x y ((Matroid.not_isLoop_iff (hmem x)).1 hx)
        ((Matroid.not_isLoop_iff (hmem y)).1 hy) hxy
  · refine iff_of_false (fun h => hI (h.encard_le_eRank.trans hr)) fun h => hI ?_
    have h2 := LinearIndependent.fintype_card_le_finrank h
    rw [Module.finrank_fin_fun] at h2
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
    exact_mod_cast h2

theorem linearCharacteristicSet_of_eRank_le_two {α : Type} [Fintype α] {M : Matroid α}
    (hE : M.E = Set.univ) (hr : M.eRank ≤ 2) : linearCharacteristicSet M = insert 0 primes := by
  refine subset_antisymm ?_ ?_
  · rintro c ⟨K, _, m, v, rfl, -⟩
    exact ringChar_mem_insert_zero_primes K
  · rintro c (rfl | hp)
    · have : CharZero (AlgebraicClosure ℚ) :=
        charZero_of_injective_algebraMap (algebraMap ℚ (AlgebraicClosure ℚ)).injective
      obtain ⟨v, hv⟩ := exists_rep_of_eRank_le_two M hE hr (AlgebraicClosure ℚ)
      exact ⟨AlgebraicClosure ℚ, inferInstance, 2, v, ringChar.eq_zero, hv⟩
    · have : Fact c.Prime := ⟨hp⟩
      have : CharP (AlgebraicClosure (ZMod c)) c :=
        charP_of_injective_algebraMap (algebraMap (ZMod c) (AlgebraicClosure (ZMod c))).injective c
      obtain ⟨v, hv⟩ := exists_rep_of_eRank_le_two M hE hr (AlgebraicClosure (ZMod c))
      exact ⟨AlgebraicClosure (ZMod c), inferInstance, 2, v, ringChar.eq _ c, hv⟩

theorem hasCharacteristicSets_of_eRank_le_two {α : Type} [Fintype α] [DecidableEq α]
    {M : Matroid α} (hE : M.E = Set.univ) (hr : M.eRank ≤ 2) :
    HasCharacteristicSets M (insert 0 primes) (insert 0 primes) (insert 0 primes) primes := by
  have hL := linearCharacteristicSet_of_eRank_le_two hE hr
  have hsub := linearCharacteristicSet_subset_inter hE
  rw [hL] at hsub
  have hA : algebraicCharacteristicSet M = insert 0 primes := by
    refine subset_antisymm ?_ fun c hc => (hsub hc).1
    rintro c ⟨K, _, rfl, -⟩
    exact ringChar_mem_insert_zero_primes K
  have hA' : algebraicCharacteristicSet M.dual = insert 0 primes := by
    refine subset_antisymm ?_ fun c hc => (hsub hc).2
    rintro c ⟨K, _, rfl, -⟩
    exact ringChar_mem_insert_zero_primes K
  refine ⟨hL, hA, hA', subset_antisymm (flockCharacteristicSet_subset M) fun p hp => ?_⟩
  apply algebraicCharacteristicSet_diff_zero_subset_flockCharacteristicSet M
  rw [hA]
  refine Set.mem_sdiff_of_mem (Set.mem_insert_of_mem 0 hp) fun h0 => ?_
  rw [Set.mem_singleton_iff] at h0
  rw [h0] at hp
  exact Nat.not_prime_zero hp

theorem eRank_le_two_of_lt_three {α : Type} {M : Matroid α} (h : M.eRank < 3) :
    M.eRank ≤ 2 :=
  (ENat.lt_add_one_iff (by simp)).1 (h.trans_eq (by norm_num))

theorem three_le_eRank_of_flock {α : Type} [Fintype α] [DecidableEq α] {M : Matroid α}
    (hE : M.E = Set.univ) (h : flockCharacteristicSet M ≠ primes) : 3 ≤ M.eRank := by
  by_contra h3
  rw [not_le] at h3
  exact h (hasCharacteristicSets_of_eRank_le_two hE (eRank_le_two_of_lt_three h3)).2.2.2

theorem three_le_eRank_of_hasCharacteristicSets {α : Type} [Fintype α] [DecidableEq α]
    {M : Matroid α} {c : Set ℕ} (hE : M.E = Set.univ) (h : HasCharacteristicSets M c c c c) :
    3 ≤ M.eRank := by
  by_contra h3
  rw [not_le] at h3
  obtain ⟨h1, -, -, h4⟩ := hasCharacteristicSets_of_eRank_le_two hE (eRank_le_two_of_lt_three h3)
  obtain ⟨g1, -, -, g4⟩ := h
  have h0 : (0 : ℕ) ∈ primes := by
    rw [← h4, g4, ← g1, h1]
    exact Set.mem_insert 0 primes
  exact Nat.not_prime_zero h0

end P0058
