module

public import P0058.Prism
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

noncomputable section

namespace P0058

open B0178

theorem prime_divisors_prod {c : Set ℕ} (hc : c.Finite) (hp : c ⊆ primes) :
    ∏ p ∈ hc.toFinset, p ≠ 0 ∧ {q : ℕ | q.Prime ∧ q ∣ ∏ p ∈ hc.toFinset, p} = c := by
  refine ⟨Finset.prod_ne_zero_iff.mpr fun p h =>
    (show p.Prime from hp (hc.mem_toFinset.mp h)).ne_zero, ?_⟩
  ext q
  constructor
  · rintro ⟨h, hd⟩
    obtain ⟨r, hr, hr'⟩ := (Prime.dvd_finsetProd_iff h.prime id).mp hd
    have hrc := hc.mem_toFinset.mp hr
    rwa [(Nat.prime_dvd_prime_iff_eq h (hp hrc)).mp hr']
  · intro h
    exact ⟨hp h, Finset.dvd_prod_of_mem id (hc.mem_toFinset.mpr h)⟩

theorem exists_witness_card {N l : ℕ} (hN : N ≠ 0) (hl : 2 ≤ l)
    (h : linearCharacteristicSet (prismMatroid N l) = {p | p.Prime ∧ p ∣ N}) :
    ∃ M : Matroid (Fin (Fintype.card (PrismPoint N l))), M.E = Set.univ ∧
      IsSimpleRankThree M ∧
      HasCharacteristicSets M {p | p.Prime ∧ p ∣ N} {p | p.Prime ∧ p ∣ N}
        {p | p.Prime ∧ p ∣ N} {p | p.Prime ∧ p ∣ N} ∧
      ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
        (ν : Finset (Fin (Fintype.card (PrismPoint N l))) → R), IsMatroidValuation M ν →
          ∃ a, linearCharacteristicSetOfBases (initialBases M ν a) ⊆ {p | p.Prime ∧ p ∣ N} := by
  let e := Fintype.equivFin (PrismPoint N l)
  have he : ((prismMatroid N l).mapEquiv e).E = Set.univ := by
    rw [Matroid.mapEquiv_ground_eq, prismMatroid_ground, Set.image_univ, e.surjective.range_eq]
  refine ⟨_, he, isSimpleRankThree_prismMatroid.mapEquiv e, ?_,
    fun _ _ _ _ => exists_initialBases_prismMatroid e hN hl⟩
  exact hasCharacteristicSets_of_initialBases he (fun _ hp => hp.1)
    ((linearCharacteristicSet_mapEquiv _ e).trans h) (exists_initialBases_prismMatroid e hN hl)

theorem card_prismPoint_le_log (N l : ℕ) :
    Fintype.card (PrismPoint N l) ≤ (24 * N + 60) * ((chainKinds l).length + 1) ∧
      (chainKinds l).length ≤ 2 * Nat.log 2 l := by
  have h1 := card_prismPoint_le N l
  unfold prismSize at h1
  exact ⟨h1.trans_eq (by ring), chainKinds_length_le l⟩

theorem cor_size {c : Set ℕ} (hc : c.Finite) (hp : c ⊆ primes) {N : ℕ}
    (hN : ∏ p ∈ hc.toFinset, p = N) {l : ℕ} (hl : l.Prime) (hlt : N < l)
    (hs : Fintype.card (PrismPoint N l) ^ 3 * ((l - 1).sqrt + 1) < l - 1) :
    ∃ (n : ℕ) (M : Matroid (Fin n)), n ≤ (24 * N + 60) * (2 * Nat.log 2 l + 1) ∧
      M.E = Set.univ ∧ IsSimpleRankThree M ∧ HasCharacteristicSets M c c c c ∧
        ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
          (ν : Finset (Fin n) → R), IsMatroidValuation M ν →
            ∃ a : Fin n → R, linearCharacteristicSetOfBases (initialBases M ν a) ⊆ c := by
  obtain ⟨hN0, hc'⟩ := prime_divisors_prod hc hp
  rw [hN] at hN0 hc'
  obtain ⟨-, -, hs', -⟩ := cor_construction hN0 hl hlt hs
  obtain ⟨M, hE, hM, h, hν⟩ := exists_witness_card hN0 hl.two_le hs'.1
  rw [hc'] at h hν
  obtain ⟨h1, h2⟩ := card_prismPoint_le_log N l
  exact ⟨_, M, h1.trans (Nat.mul_le_mul_left _ (by omega)), hE, hM, h, hν⟩

theorem cor_size_explicit {c : Set ℕ} (hc : c.Finite) (hp : c ⊆ primes) {N : ℕ}
    (hN : ∏ p ∈ hc.toFinset, p = N) :
    ∃ (n : ℕ) (M : Matroid (Fin n)),
      n ≤ (24 * N + 60) * (27 + 1290240 * (9 * (3 * (24 * N + 60)) ^ 6)) ∧
      M.E = Set.univ ∧ IsSimpleRankThree M ∧ HasCharacteristicSets M c c c c ∧
        ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
          (ν : Finset (Fin n) → R), IsMatroidValuation M ν →
            ∃ a : Fin n → R, linearCharacteristicSetOfBases (initialBases M ν a) ⊆ c := by
  obtain ⟨T, hT⟩ : ∃ T, (3 * (24 * N + 60)) ^ 6 = T := ⟨_, rfl⟩
  have hT1 : 3 * (24 * N + 60) ≤ T := hT ▸ le_self_pow (by omega) (by norm_num)
  rw [hT]
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ (12 + 645120 * (9 * T)) = m := ⟨_, rfl⟩
  obtain ⟨l, hl, hml, hlm⟩ := Nat.exists_prime_lt_and_le_two_mul m
    (by rw [← hm]; positivity)
  have hk1 : 12 + 645120 * (9 * T) ≤ Nat.log 2 l :=
    Nat.le_log_of_pow_le Nat.one_lt_two (by rw [hm]; exact hml.le)
  have hk2 : Nat.log 2 l ≤ 13 + 645120 * (9 * T) := by
    have hl2 : l ≤ 2 ^ (13 + 645120 * (9 * T)) := by
      rw [show 13 + 645120 * (9 * T) = (12 + 645120 * (9 * T)) + 1 by omega, pow_succ', hm]
      exact hlm
    exact (Nat.log_mono_right hl2).trans_eq (Nat.log_pow Nat.one_lt_two _)
  have hNl : N < l := by
    have h2 := Nat.lt_two_pow_self (n := 12 + 645120 * (9 * T))
    rw [hm] at h2
    omega
  obtain ⟨hcard, hlen⟩ := card_prismPoint_le_log N l
  have h₁ := mul_pow_six_lt_two_pow (9 * T) (Nat.log 2 l) (by omega) (by omega)
  have h₂ : 9 * T * Nat.log 2 l ^ 6 < l := h₁.trans_le (Nat.pow_log_le_self 2 hl.ne_zero)
  have hc6 : ((24 * N + 60) * ((chainKinds l).length + 1)) ^ 3 * ((l - 1).sqrt + 1) < l - 1 := by
    refine mul_sqrt_add_one_lt (by positivity) ?_
    calc 9 * ((24 * N + 60) * ((chainKinds l).length + 1)) ^ 6
        ≤ 9 * ((24 * N + 60) * (3 * Nat.log 2 l)) ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)
      _ = 9 * T * Nat.log 2 l ^ 6 := by rw [← hT]; ring
      _ ≤ l - 1 := by omega
  have hs : Fintype.card (PrismPoint N l) ^ 3 * ((l - 1).sqrt + 1) < l - 1 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard _)) hc6
  obtain ⟨n, M, hn, rest⟩ := cor_size hc hp hN hl hNl hs
  exact ⟨n, M, hn.trans (Nat.mul_le_mul_left _ (by omega)), rest⟩

end P0058
