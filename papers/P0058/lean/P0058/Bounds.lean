module

public import P0058.Count
public import Mathlib.Tactic.Primality

@[expose] public section

noncomputable section

namespace P0058

open B0178

theorem exists_prime_gt_avoid (N b : ℕ) :
    ∃ l : ℕ, l.Prime ∧ b < l ∧
      Fintype.card (PrismPoint N l) ^ 3 * ((l - 1).sqrt + 1) < l - 1 := by
  obtain ⟨l, hl, -, -, hNl, -, -, hs⟩ := exists_prime_log (N := max 1 (max N b)) (by omega)
  refine ⟨l, hl, by omega, lt_of_le_of_lt ?_ hs⟩
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ 3)
  rw [card_prismPoint, card_prismPoint]
  exact Nat.add_le_add (by omega)
    (Nat.mul_le_mul_right _ (show 3 * N + 9 ≤ 3 * max 1 (max N b) + 9 by omega))

theorem card_prismPoint_le_sharp (N l : ℕ) :
    Fintype.card (PrismPoint N l) ≤ (18 * N + 54) * ((chainKinds l).length + 1) ∧
      (18 * N + 54) * ((chainKinds l).length + 1) ≤ (18 * N + 54) * (2 * Nat.log 2 l + 1) := by
  refine ⟨?_, Nat.mul_le_mul_left _ (by have := chainKinds_length_le l; omega)⟩
  rw [card_prismPoint]
  rcases Nat.eq_zero_or_pos (chainKinds l).length with h | h
  · rw [h]
    norm_num
    omega
  · obtain ⟨k, hk⟩ : ∃ k, (chainKinds l).length = k + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hk, Nat.add_sub_cancel]
    nlinarith

theorem cor_size_sharp {c : Set ℕ} (hc : c.Finite) (hp : c ⊆ primes) {N : ℕ}
    (hN : ∏ p ∈ hc.toFinset, p = N) {l : ℕ} (hl : l.Prime) (hlt : N < l)
    (hs : Fintype.card (PrismPoint N l) ^ 3 * ((l - 1).sqrt + 1) < l - 1) :
    ∃ (n : ℕ) (M : Matroid (Fin n)), n ≤ (18 * N + 54) * (2 * Nat.log 2 l + 1) ∧
      M.E = Set.univ ∧ IsSimpleRankThree M ∧ HasCharacteristicSets M c c c c ∧
        ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
          (ν : Finset (Fin n) → R), IsMatroidValuation M ν →
            ∃ a : Fin n → R, linearCharacteristicSetOfBases (initialBases M ν a) ⊆ c := by
  obtain ⟨hN0, hc'⟩ := prime_divisors_prod hc hp
  rw [hN] at hN0 hc'
  obtain ⟨-, -, hs', -⟩ := cor_construction hN0 hl hlt hs
  obtain ⟨M, hE, hM, h, hν⟩ := exists_witness_card hN0 hl.two_le hs'.1
  rw [hc'] at h hν
  obtain ⟨h1, h2⟩ := card_prismPoint_le_sharp N l
  exact ⟨_, M, h1.trans h2, hE, hM, h, hν⟩

theorem card_roots_trinomial {K : Type} [Field K] {l a : ℕ} (hl : l.Prime) (ha : 1 < a)
    (hal : a < l) (c d : K) (S : Finset K)
    (hS : ∀ t ∈ S, t ^ l = 1 ∧ t ^ a + c * t + d = 0) :
    S.card * (S.card - 1) ≤ l - 1 ∧ S.card ≤ (1 + Nat.sqrt (4 * l - 3)) / 2 := by
  classical
  have hl0 : 0 < l := hl.pos
  have h1 : S.card * (S.card - 1) ≤ l - 1 := by
    by_cases hd : d = 0
    · have hs (t) (ht : t ∈ S) : t ^ (a - 1) = -c := by
        have ht₀ := ne_zero_of_pow_eq_one hl.ne_zero (hS t ht).1
        apply mul_right_cancel₀ ht₀
        rw [← pow_succ, Nat.sub_add_cancel ha.le, neg_mul]
        exact eq_neg_of_add_eq_zero_left (by simpa [hd] using (hS t ht).2)
      have hS1 : S.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro t ht u hu
        exact eq_of_pow_eq_pow_of_pow_eq_one (e := a - 1) hl (by omega) (by omega)
          (hS t ht).1 (hS u hu).1 ((hs t ht).trans (hs u hu).symm)
      rw [Nat.sub_eq_zero_of_le hS1, Nat.mul_zero]
      exact Nat.zero_le _
    · have hU : (nontrivialRoots K l).card ≤ l - 1 := by
        rw [nontrivialRoots, Finset.card_erase_of_mem (Polynomial.one_mem_nthRootsFinset hl0)]
        have h2 : (Polynomial.nthRootsFinset l (1 : K)).card ≤ l :=
          (Multiset.toFinset_card_le (Polynomial.nthRoots l (1 : K))).trans
            (Polynomial.card_nthRoots l 1)
        omega
      exact (card_mul_card_sub_one_le_of_trinomial hl (by omega) hal hd S _ hS
        fun u hu hu1 => (mem_nontrivialRoots hl0).2 ⟨hu, hu1⟩).trans hU
  refine ⟨h1, ?_⟩
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · rw [h0]
    exact Nat.zero_le _
  · obtain ⟨t, ht⟩ : ∃ t, S.card = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
    rw [ht, Nat.add_sub_cancel] at h1
    have h4 : 4 * l - 3 = 4 * (l - 1) + 1 := by have := hl.two_le; omega
    have hsq : 2 * t + 1 ≤ Nat.sqrt (4 * l - 3) := by
      rw [Nat.le_sqrt, h4]
      nlinarith
    omega

theorem length_chainKinds_two_mul {n : ℕ} (hn : 0 < n) :
    (chainKinds (2 * n)).length = (chainKinds n).length + 1 := by
  rw [chainKinds.eq_1 (2 * n), ite_eq_right (show ¬ 2 * n ≤ 1 by omega),
    show 2 * n / 2 = n by omega, ite_eq_right (show ¬ 2 * n % 2 = 1 by omega)]
  simp

theorem length_chainKinds_two_mul_add_one {n : ℕ} (hn : 0 < n) :
    (chainKinds (2 * n + 1)).length = (chainKinds n).length + 2 := by
  rw [chainKinds.eq_1 (2 * n + 1), ite_eq_right (show ¬ 2 * n + 1 ≤ 1 by omega),
    show (2 * n + 1) / 2 = n by omega, ite_eq_left (show (2 * n + 1) % 2 = 1 by omega)]
  simp

theorem length_chainKinds_pow_mul (j : ℕ) {n : ℕ} (hn : 0 < n) :
    (chainKinds (2 ^ j * n)).length = (chainKinds n).length + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, length_chainKinds_two_mul (Nat.mul_pos (pow_pos two_pos j) hn),
      ih]
    omega

theorem length_chainKinds_witness :
    (chainKinds 33056565380087650713601).length = 78 := by
  have h1 : (chainKinds 1).length = 0 := by
    have := chainKinds_length_le 1
    rw [Nat.log_one_right] at this
    omega
  have e : (33056565380087650713601 : ℕ) =
      2 * (2 ^ 26 * (2 * (2 ^ 44 * (2 * (2 * 1 + 1) + 1)) + 1)) + 1 := by norm_num
  rw [e, length_chainKinds_two_mul_add_one, length_chainKinds_pow_mul,
    length_chainKinds_two_mul_add_one, length_chainKinds_pow_mul,
    length_chainKinds_two_mul_add_one, length_chainKinds_two_mul_add_one, h1]
  all_goals norm_num

theorem prime_witness : Nat.Prime 33056565380087650713601 := by
  primality (cert := .witnesses [
    .lucas { root := 23, primeFactors := [2, 3, 5, 1289, 20219, 126001] },
    .lucas { root := 6, primeFactors := [2, 7, 23] },
    .lucas { root := 2, primeFactors := [2, 11, 919] },
    .lucas { root := 22, primeFactors := [2, 3, 5, 7] }])

theorem exists_prime_log74 {N : ℕ} (hN0 : N ≠ 0) :
    ∃ l : ℕ, l.Prime ∧ 2 ^ (74 * (1 + Nat.log 2 N)) < l ∧
      l < 2 ^ (74 * (1 + Nat.log 2 N) + 1) ∧ N < l ∧
      Fintype.card (PrismPoint N l) = 8 * N + 22 + (18 * N + 54) * (chainKinds l).length ∧
      Fintype.card (PrismPoint N l) ≤ 8 * N + 22 + (36 * N + 108) * (74 * (1 + Nat.log 2 N)) ∧
      Fintype.card (PrismPoint N l) ^ 3 * ((l - 1).sqrt + 1) < l - 1 := by
  rcases (show N = 1 ∨ 2 ≤ N by omega) with rfl | hN2
  · have h2 : 2 ≤ 33056565380087650713601 := by norm_num
    have heq := card_prismPoint_of_two_le 1 h2
    rw [length_chainKinds_witness] at heq
    rw [Nat.log_one_right]
    refine ⟨33056565380087650713601, prime_witness, by norm_num, by norm_num, by norm_num,
      card_prismPoint_of_two_le 1 h2, by rw [heq]; norm_num, ?_⟩
    have hs : Nat.sqrt (33056565380087650713601 - 1) < 181814645670 :=
      Nat.sqrt_lt'.2 (by norm_num)
    rw [heq]
    calc (8 * 1 + 22 + (18 * 1 + 54) * 78) ^ 3 * (Nat.sqrt (33056565380087650713601 - 1) + 1)
        ≤ (8 * 1 + 22 + (18 * 1 + 54) * 78) ^ 3 * 181814645670 :=
          Nat.mul_le_mul_left _ (by omega)
      _ < 33056565380087650713601 - 1 := by norm_num
  obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 N = L := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [← hL]
    exact Nat.le_log_of_pow_le Nat.one_lt_two (by rw [pow_one]; exact hN2)
  obtain ⟨k, hk⟩ : ∃ k, 74 * (1 + L) = k := ⟨_, rfl⟩
  rw [hL, hk]
  obtain ⟨l, hl, hkl, hlk⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k) (by positivity)
  have h2k : 2 ≤ 2 ^ k :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : l < 2 ^ (k + 1) := by
    rcases lt_or_eq_of_le hlk with h | h
    · rwa [pow_succ']
    · exfalso
      have h2 : 2 = l := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp ⟨2 ^ k, h⟩
      omega
  have hlog : Nat.log 2 l = k := Nat.log_eq_of_pow_le_of_lt_pow hkl.le hlt
  have hh : (chainKinds l).length ≤ 2 * k := by
    rw [← hlog]
    exact chainKinds_length_le l
  have heq := card_prismPoint_of_two_le N hl.two_le
  have hcard : Fintype.card (PrismPoint N l) ≤ 8 * N + 22 + (36 * N + 108) * k := by
    rw [heq]
    refine Nat.add_le_add_left ?_ _
    calc (18 * N + 54) * (chainKinds l).length ≤ (18 * N + 54) * (2 * k) :=
          Nat.mul_le_mul_left _ hh
      _ = (36 * N + 108) * k := by ring
  have hN1 : N < 2 ^ (L + 1) := by
    rw [← hL]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two N
  have hLN : 1 + L ≤ N := by
    have h1 : 2 ^ L ≤ N := by
      rw [← hL]
      exact Nat.pow_log_le_self 2 hN0
    have h2 : L < 2 ^ L := Nat.lt_two_pow_self
    omega
  have hH : 8 * N + 22 + (36 * N + 108) * k < 2 ^ 15 * N ^ 2 := by
    have h1 : (36 * N + 108) * k ≤ (36 * N + 108) * (128 * N) := by
      rw [← hk]
      exact Nat.mul_le_mul_left _ (by omega)
    have h2 : 1 ≤ N := by omega
    nlinarith
  have hbig : 9 * (8 * N + 22 + (36 * N + 108) * k) ^ 6 < 2 ^ k :=
    calc 9 * (8 * N + 22 + (36 * N + 108) * k) ^ 6 ≤ 9 * (2 ^ 15 * N ^ 2) ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH.le 6)
      _ = 9 * 2 ^ 90 * N ^ 12 := by ring
      _ < 2 ^ 94 * N ^ 12 := Nat.mul_lt_mul_of_pos_right (by norm_num)
          (pow_pos (Nat.pos_of_ne_zero hN0) 12)
      _ ≤ 2 ^ 94 * (2 ^ (L + 1)) ^ 12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN1.le 12)
      _ = 2 ^ (12 * L + 106) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs : Fintype.card (PrismPoint N l) ^ 3 * ((l - 1).sqrt + 1) < l - 1 := by
    refine mul_sqrt_add_one_lt (Fintype.card_pos_iff.mpr ⟨PrismPoint.P⟩) ?_
    calc 9 * Fintype.card (PrismPoint N l) ^ 6
        ≤ 9 * (8 * N + 22 + (36 * N + 108) * k) ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard 6)
      _ ≤ l - 1 := by omega
  have hNl : N < l := by
    have : 2 ^ (L + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact ⟨l, hl, hkl, hlt, hNl, heq, hcard, hs⟩

theorem cor_size_log74 {c : Set ℕ} (hc : c.Finite) (hp : c ⊆ primes) {N : ℕ}
    (hN : ∏ p ∈ hc.toFinset, p = N) :
    ∃ l : ℕ, l.Prime ∧ 2 ^ (74 * (1 + Nat.log 2 N)) < l ∧
      l < 2 ^ (74 * (1 + Nat.log 2 N) + 1) ∧
      Fintype.card (PrismPoint N l) = 8 * N + 22 + (18 * N + 54) * (chainKinds l).length ∧
      Fintype.card (PrismPoint N l) ≤ 8 * N + 22 + (36 * N + 108) * (74 * (1 + Nat.log 2 N)) ∧
      ∃ M : Matroid (Fin (Fintype.card (PrismPoint N l))), M.E = Set.univ ∧
        IsSimpleRankThree M ∧ HasCharacteristicSets M c c c c ∧
        ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
          (ν : Finset (Fin (Fintype.card (PrismPoint N l))) → R), IsMatroidValuation M ν →
            ∃ a, linearCharacteristicSetOfBases (initialBases M ν a) ⊆ c := by
  obtain ⟨hN0, hc'⟩ := prime_divisors_prod hc hp
  rw [hN] at hN0 hc'
  obtain ⟨l, hl, hkl, hlt, hNl, heq, hcard, hs⟩ := exists_prime_log74 hN0
  obtain ⟨-, -, hs', -⟩ := cor_construction hN0 hl hNl hs
  obtain ⟨M, hE, hM, h, hν⟩ := exists_witness_card hN0 hl.two_le hs'.1
  rw [hc'] at h hν
  exact ⟨l, hl, hkl, hlt, heq, hcard, M, hE, hM, h, hν⟩

theorem exists_prime_loglog {N : ℕ} (hN0 : N ≠ 0) :
    ∃ l : ℕ, l.Prime ∧
      2 ^ (6 * Nat.log 2 N + 6 * Nat.log 2 (Nat.log 2 N) + 106) < l ∧
      l < 2 ^ (6 * Nat.log 2 N + 6 * Nat.log 2 (Nat.log 2 N) + 106 + 1) ∧ N < l ∧
      Fintype.card (PrismPoint N l) = 8 * N + 22 + (18 * N + 54) * (chainKinds l).length ∧
      Fintype.card (PrismPoint N l) ≤
        8 * N + 22 + (36 * N + 108) * (6 * Nat.log 2 N + 6 * Nat.log 2 (Nat.log 2 N) + 106) ∧
      Fintype.card (PrismPoint N l) ^ 3 * ((l - 1).sqrt + 1) < l - 1 := by
  obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 N = L := ⟨_, rfl⟩
  rw [hL]
  obtain ⟨M, hM⟩ : ∃ M, Nat.log 2 L = M := ⟨_, rfl⟩
  rw [hM]
  obtain ⟨k, hk⟩ : ∃ k, 6 * L + 6 * M + 106 = k := ⟨_, rfl⟩
  rw [hk]
  obtain ⟨l, hl, hkl, hlk⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k) (by positivity)
  have h2k : 2 ≤ 2 ^ k :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : l < 2 ^ (k + 1) := by
    rcases lt_or_eq_of_le hlk with h | h
    · rwa [pow_succ']
    · exfalso
      have h2 : 2 = l := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp ⟨2 ^ k, h⟩
      omega
  have hlog : Nat.log 2 l = k := Nat.log_eq_of_pow_le_of_lt_pow hkl.le hlt
  have hh : (chainKinds l).length ≤ 2 * k := by
    rw [← hlog]
    exact chainKinds_length_le l
  have heq := card_prismPoint_of_two_le N hl.two_le
  have hcard : Fintype.card (PrismPoint N l) ≤ 8 * N + 22 + (36 * N + 108) * k := by
    rw [heq]
    refine Nat.add_le_add_left ?_ _
    calc (18 * N + 54) * (chainKinds l).length ≤ (18 * N + 54) * (2 * k) :=
          Nat.mul_le_mul_left _ hh
      _ = (36 * N + 108) * k := by ring
  have hN1 : N < 2 ^ (L + 1) := by
    rw [← hL]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two N
  have hL1 : L < 2 ^ (M + 1) := by
    rw [← hM]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two L
  have hML : M ≤ L := by
    rw [← hM]
    exact Nat.log_le_self 2 L
  obtain ⟨P, hP⟩ : ∃ P, 2 ^ (M + 1) = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ (L + 1) = Q := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [← hP]; positivity
  have hkP : k ≤ 118 * P := by omega
  have a1 : 1 * k ≤ N * k := Nat.mul_le_mul_right k (by omega)
  have a2 : N * 1 ≤ N * k := Nat.mul_le_mul_left N (by omega)
  have a3 : 1 ≤ N := by omega
  have hH1 : 8 * N + 22 + (36 * N + 108) * k ≤ 174 * (N * k) := by nlinarith
  have hNP : N * P < Q * P := Nat.mul_lt_mul_of_pos_right (by omega) hP0
  have hQP : Q * P = 2 ^ (L + M + 2) := by
    rw [← hQ, ← hP, ← pow_add]
    congr 1
    ring
  have hH : 8 * N + 22 + (36 * N + 108) * k < 2 ^ 15 * 2 ^ (L + M + 2) :=
    calc 8 * N + 22 + (36 * N + 108) * k ≤ 174 * (N * k) := hH1
      _ ≤ 174 * (N * (118 * P)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkP)
      _ = 20532 * (N * P) := by ring
      _ < 20532 * (Q * P) := by linarith
      _ = 20532 * 2 ^ (L + M + 2) := by rw [hQP]
      _ < 2 ^ 15 * 2 ^ (L + M + 2) :=
          Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  have hbig : 9 * (8 * N + 22 + (36 * N + 108) * k) ^ 6 < 2 ^ k :=
    calc 9 * (8 * N + 22 + (36 * N + 108) * k) ^ 6 ≤ 9 * (2 ^ 15 * 2 ^ (L + M + 2)) ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH.le 6)
      _ = 9 * 2 ^ ((15 + (L + M + 2)) * 6) := by rw [← pow_add, ← pow_mul]
      _ < 16 * 2 ^ ((15 + (L + M + 2)) * 6) :=
          Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 2 ^ k := by
          rw [← hk, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
          congr 1
          ring
  have hs : Fintype.card (PrismPoint N l) ^ 3 * ((l - 1).sqrt + 1) < l - 1 := by
    refine mul_sqrt_add_one_lt (Fintype.card_pos_iff.mpr ⟨PrismPoint.P⟩) ?_
    calc 9 * Fintype.card (PrismPoint N l) ^ 6
        ≤ 9 * (8 * N + 22 + (36 * N + 108) * k) ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard 6)
      _ ≤ l - 1 := by omega
  have hNl : N < l := by
    have : 2 ^ (L + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact ⟨l, hl, hkl, hlt, hNl, heq, hcard, hs⟩

theorem cor_size_loglog {c : Set ℕ} (hc : c.Finite) (hp : c ⊆ primes) {N : ℕ}
    (hN : ∏ p ∈ hc.toFinset, p = N) :
    ∃ l : ℕ, l.Prime ∧
      2 ^ (6 * Nat.log 2 N + 6 * Nat.log 2 (Nat.log 2 N) + 106) < l ∧
      l < 2 ^ (6 * Nat.log 2 N + 6 * Nat.log 2 (Nat.log 2 N) + 106 + 1) ∧
      Fintype.card (PrismPoint N l) = 8 * N + 22 + (18 * N + 54) * (chainKinds l).length ∧
      Fintype.card (PrismPoint N l) ≤
        8 * N + 22 + (36 * N + 108) * (6 * Nat.log 2 N + 6 * Nat.log 2 (Nat.log 2 N) + 106) ∧
      ∃ M : Matroid (Fin (Fintype.card (PrismPoint N l))), M.E = Set.univ ∧
        IsSimpleRankThree M ∧ HasCharacteristicSets M c c c c ∧
        ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
          (ν : Finset (Fin (Fintype.card (PrismPoint N l))) → R), IsMatroidValuation M ν →
            ∃ a, linearCharacteristicSetOfBases (initialBases M ν a) ⊆ c := by
  obtain ⟨hN0, hc'⟩ := prime_divisors_prod hc hp
  rw [hN] at hN0 hc'
  obtain ⟨l, hl, hkl, hlt, hNl, heq, hcard, hs⟩ := exists_prime_loglog hN0
  obtain ⟨-, -, hs', -⟩ := cor_construction hN0 hl hNl hs
  obtain ⟨M, hE, hM, h, hν⟩ := exists_witness_card hN0 hl.two_le hs'.1
  rw [hc'] at h hν
  exact ⟨l, hl, hkl, hlt, heq, hcard, M, hE, hM, h, hν⟩

end P0058
