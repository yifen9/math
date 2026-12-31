module

public import P0058.Size

@[expose] public section

noncomputable section

namespace P0058

open B0178

def missingEquiv (N : ℕ) : {i : Fin (prismSize N) // IsMissing N i} ≃ Fin N where
  toFun i := ⟨i.1.val / 4 - 1, by
    have h := i.2
    unfold IsMissing at h
    omega⟩
  invFun k := ⟨⟨4 * (k.val + 1), by unfold prismSize; omega⟩, by
    show 4 * (k.val + 1) % 4 = 0 ∧ 4 ≤ 4 * (k.val + 1) ∧ 4 * (k.val + 1) ≤ 4 * N
    have := k.isLt
    omega⟩
  left_inv i := by
    obtain ⟨⟨i, hi⟩, h⟩ := i
    unfold IsMissing at h
    apply Subtype.ext
    apply Fin.ext
    show 4 * (i / 4 - 1 + 1) = i
    simp only at h
    omega
  right_inv k := by
    apply Fin.ext
    show 4 * (k.val + 1) / 4 - 1 = k.val
    omega

theorem card_missing (N : ℕ) : Fintype.card {i : Fin (prismSize N) // IsMissing N i} = N :=
  (Fintype.card_congr (missingEquiv N)).trans (Fintype.card_fin N)

theorem card_rung (N : ℕ) :
    Fintype.card {i : Fin (prismSize N) // ¬ IsMissing N i} = 3 * N + 8 := by
  rw [Fintype.card_subtype_compl, card_missing, Fintype.card_fin]
  unfold prismSize
  omega

theorem card_param_sub (N : ℕ) :
    Fintype.card {i : Fin (prismSize N) // ¬ IsMissing N i ∧ i.val ≠ 1} = 3 * N + 7 := by
  have hd : Disjoint (fun i : Fin (prismSize N) => IsMissing N i) (fun i => i.val = 1) :=
    fun r hp hq i hi => (show False by
      have h1 := hp i hi
      have h2 := hq i hi
      unfold IsMissing at h1
      simp only at h2
      omega)
  have h1 : Fintype.card {i : Fin (prismSize N) // IsMissing N i ∨ i.val = 1} =
      Fintype.card {i : Fin (prismSize N) // IsMissing N i} +
        Fintype.card {i : Fin (prismSize N) // i.val = 1} :=
    Fintype.card_subtype_or_disjoint _ _ hd
  have h2 : Fintype.card {i : Fin (prismSize N) // ¬ (IsMissing N i ∨ i.val = 1)} =
      Fintype.card (Fin (prismSize N)) -
        Fintype.card {i : Fin (prismSize N) // IsMissing N i ∨ i.val = 1} :=
    Fintype.card_subtype_compl _
  have h3 : Fintype.card {i : Fin (prismSize N) // i.val = 1} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨⟨1, by unfold prismSize; omega⟩, rfl⟩, fun x => Subtype.ext (Fin.ext x.2)⟩
  have h4 : Fintype.card {i : Fin (prismSize N) // ¬ IsMissing N i ∧ i.val ≠ 1} =
      Fintype.card {i : Fin (prismSize N) // ¬ (IsMissing N i ∨ i.val = 1)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => not_or.symm)
  rw [h4, h2, h1, card_missing, h3, Fintype.card_fin]
  unfold prismSize
  omega

theorem card_param (N : ℕ) : Fintype.card (PrismParam N) = 3 * N + 9 := by
  unfold PrismParam
  rw [Fintype.card_sum, Fintype.card_fin, card_param_sub]

def prismPointEquiv (N l : ℕ) : PrismPoint N l ≃
    Fin 5 ⊕ {i : Fin (prismSize N) // ¬ IsMissing N i} ⊕ (Fin 2 × Fin (prismSize N)) ⊕
      Fin 2 ⊕ (PrismParam N × Fin ((chainKinds l).length - 1)) ⊕
        (PrismParam N × Fin (chainKinds l).length × Fin 5) where
  toFun
    | .P => .inl 0
    | .A => .inl 1
    | .B => .inl 2
    | .Z0 => .inl 3
    | .X1 => .inl 4
    | .rung i => .inr (.inl i)
    | .edge c i => .inr (.inr (.inl (c, i)))
    | .base c => .inr (.inr (.inr (.inl c)))
    | .power q k => .inr (.inr (.inr (.inr (.inl (q, k)))))
    | .gate q k g => .inr (.inr (.inr (.inr (.inr (q, k, g)))))
  invFun
    | .inl k => ![.P, .A, .B, .Z0, .X1] k
    | .inr (.inl i) => .rung i
    | .inr (.inr (.inl (c, i))) => .edge c i
    | .inr (.inr (.inr (.inl c))) => .base c
    | .inr (.inr (.inr (.inr (.inl (q, k))))) => .power q k
    | .inr (.inr (.inr (.inr (.inr (q, k, g))))) => .gate q k g
  left_inv x := by
    cases x <;> rfl
  right_inv x := by
    rcases x with k | i | ⟨c, i⟩ | c | ⟨q, k⟩ | ⟨q, k, g⟩
    · fin_cases k <;> rfl
    all_goals rfl

theorem card_prismPoint (N l : ℕ) :
    Fintype.card (PrismPoint N l) =
      11 * N + 31 + (3 * N + 9) * (5 * (chainKinds l).length + ((chainKinds l).length - 1)) := by
  rw [Fintype.card_congr (prismPointEquiv N l)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_rung,
    card_param_sub]
  unfold prismSize
  ring

theorem card_prismPoint_of_two_le (N : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    Fintype.card (PrismPoint N l) = 8 * N + 22 + (18 * N + 54) * (chainKinds l).length := by
  obtain ⟨h, hh⟩ : ∃ h, (chainKinds l).length = h + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (chainKinds_length_pos hl)).symm⟩
  rw [card_prismPoint, hh, Nat.add_sub_cancel]
  ring

theorem exists_prime_log {N : ℕ} (hN0 : N ≠ 0) :
    ∃ l : ℕ, l.Prime ∧ 2 ^ (128 * (1 + Nat.log 2 N)) < l ∧
      l < 2 ^ (128 * (1 + Nat.log 2 N) + 1) ∧ N < l ∧
      Fintype.card (PrismPoint N l) = 8 * N + 22 + (18 * N + 54) * (chainKinds l).length ∧
      Fintype.card (PrismPoint N l) ≤ 8 * N + 22 + (36 * N + 108) * (128 * (1 + Nat.log 2 N)) ∧
      Fintype.card (PrismPoint N l) ^ 3 * ((l - 1).sqrt + 1) < l - 1 := by
  obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 N = L := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, 128 * (1 + L) = k := ⟨_, rfl⟩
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

theorem cor_size_log {c : Set ℕ} (hc : c.Finite) (hp : c ⊆ primes) {N : ℕ}
    (hN : ∏ p ∈ hc.toFinset, p = N) :
    ∃ l : ℕ, l.Prime ∧ 2 ^ (128 * (1 + Nat.log 2 N)) < l ∧
      l < 2 ^ (128 * (1 + Nat.log 2 N) + 1) ∧
      Fintype.card (PrismPoint N l) = 8 * N + 22 + (18 * N + 54) * (chainKinds l).length ∧
      Fintype.card (PrismPoint N l) ≤ 8 * N + 22 + (36 * N + 108) * (128 * (1 + Nat.log 2 N)) ∧
      ∃ M : Matroid (Fin (Fintype.card (PrismPoint N l))), M.E = Set.univ ∧
        IsSimpleRankThree M ∧ HasCharacteristicSets M c c c c ∧
        ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
          (ν : Finset (Fin (Fintype.card (PrismPoint N l))) → R), IsMatroidValuation M ν →
            ∃ a, linearCharacteristicSetOfBases (initialBases M ν a) ⊆ c := by
  obtain ⟨hN0, hc'⟩ := prime_divisors_prod hc hp
  rw [hN] at hN0 hc'
  obtain ⟨l, hl, hkl, hlt, hNl, heq, hcard, hs⟩ := exists_prime_log hN0
  obtain ⟨-, -, hs', -⟩ := cor_construction hN0 hl hNl hs
  obtain ⟨M, hE, hM, h, hν⟩ := exists_witness_card hN0 hl.two_le hs'.1
  rw [hc'] at h hν
  exact ⟨l, hl, hkl, hlt, heq, hcard, M, hE, hM, h, hν⟩

end P0058
