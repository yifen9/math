module

public import P0051.Corollaries

@[expose] public section

namespace P0051

open B0162 B0162.Statements Finset Matrix

noncomputable section

theorem sum_countVector (a l : ℕ) (x : KSubset l (2 * 2 ^ a - 1) → ZMod 2) :
    ∑ p, (countVector a l x).2 p = -(countVector a l x).1 := by
  have h1 : 1 ≤ 2 * 2 ^ a := by have := Nat.one_le_two_pow (n := a); omega
  have hu : ((2 * 2 ^ a - 1 : ℕ) : ZMod (2 * 2 ^ a)) = -1 := by
    rw [Nat.cast_sub h1, ZMod.natCast_self, Nat.cast_one, zero_sub]
  simp only [countVector, sum_filter]
  rw [sum_comm]
  have hT : ∀ T : KSubset l (2 * 2 ^ a - 1), ∑ p : Fin l,
      (if p ∈ T.1 then ((x T).val : ZMod (2 * 2 ^ a)) else 0) =
        ((2 * 2 ^ a - 1 : ℕ) : ZMod (2 * 2 ^ a)) * (x T).val := by
    intro T
    rw [sum_ite_mem, univ_inter, sum_const, T.2, nsmul_eq_mul]
  rw [sum_congr rfl fun T _ => hT T, ← mul_sum, hu, neg_one_mul]

theorem cor_decoder_solutions (a l : ℕ) :
    ∃ ω : ZMod (2 * 2 ^ a) × (Fin l → ZMod (2 * 2 ^ a)),
      (2 : ℝ) ^ ((l.choose (2 * 2 ^ a - 1) : ℝ) - l * (a + 1)) ≤
        ((solutions (1 : Matrix (KSubset l (2 * 2 ^ a - 1)) _ (ZMod 2)) (decoder a l ω)).card :
          ℝ) := by
  have : NeZero (2 * 2 ^ a) := ⟨by positivity⟩
  have hc : (2 * 2 ^ a) ^ l = 2 ^ (l * (a + 1)) := by
    rw [← pow_succ', ← pow_mul]
    ring
  have he : (2 : ℝ) ^ ((l.choose (2 * 2 ^ a - 1) : ℝ) - l * (a + 1)) =
      2 ^ l.choose (2 * 2 ^ a - 1) / 2 ^ (l * (a + 1)) := by
    rw [Real.rpow_sub two_pos, Real.rpow_natCast,
      show ((l : ℝ) * (a + 1)) = ((l * (a + 1) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  obtain ⟨v, hv⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card
    (fun x : KSubset l (2 * 2 ^ a - 1) → ZMod 2 => (countVector a l x).2)
    (b := (2 : ℝ) ^ l.choose (2 * 2 ^ a - 1) / 2 ^ (l * (a + 1))) (by
      simp only [nsmul_eq_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin, card_kSubset]
      rw [hc]
      push_cast
      rw [mul_div_assoc', mul_div_cancel_left₀ _ (by positivity)])
  refine ⟨(-(∑ p, v p), v), ?_⟩
  rw [he]
  refine hv.trans ?_
  have hsub : (univ.filter fun x => (countVector a l x).2 = v) ⊆
      solutions (1 : Matrix (KSubset l (2 * 2 ^ a - 1)) _ (ZMod 2))
        (decoder a l (-(∑ p, v p), v)) := by
    intro x hx
    have hv' : (countVector a l x).2 = v := (mem_filter.1 hx).2
    have hs := sum_countVector a l x
    rw [hv'] at hs
    have hx' : countVector a l x = (-(∑ p, v p), v) := Prod.ext (by rw [hs, neg_neg]) hv'
    simp only [solutions, mem_filter, mem_univ, true_and, one_mulVec]
    funext S
    rw [← hx']
    exact (decoder_countVector a l x S).symm
  exact_mod_cast card_le_card hsub

theorem cor_decoder_solutions_root (a l : ℕ) (hl : 4 * 2 ^ a ≤ l) :
    ∃ ω : ZMod (2 * 2 ^ a) × (Fin l → ZMod (2 * 2 ^ a)),
      (2 : ℝ) ^ ((l.choose (2 * 2 ^ a - 1) : ℝ) - 64 / 27 * ((2 ^ a : ℕ) : ℝ) * (1 + a) *
          (minRank (intersectionMatrix l (2 ^ a)) : ℝ) ^ ((1 : ℝ) / ((2 ^ a : ℕ) : ℝ))) ≤
        ((solutions (1 : Matrix (KSubset l (2 * 2 ^ a - 1)) _ (ZMod 2)) (decoder a l ω)).card :
          ℝ) := by
  obtain ⟨ω, hω⟩ := cor_decoder_solutions a l
  refine ⟨ω, le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hω⟩
  have h3 := cor_intersection_minRank a l hl
  generalize (minRank (intersectionMatrix l (2 ^ a)) : ℝ) = r at h3 ⊢
  have hx : (0 : ℝ) ≤ 27 * l / (64 * ((2 ^ a : ℕ) : ℝ)) := by positivity
  have hroot : 27 * (l : ℝ) / (64 * ((2 ^ a : ℕ) : ℝ)) ≤
      r ^ ((1 : ℝ) / ((2 ^ a : ℕ) : ℝ)) := by
    calc 27 * (l : ℝ) / (64 * ((2 ^ a : ℕ) : ℝ)) =
          ((27 * l / (64 * ((2 ^ a : ℕ) : ℝ))) ^ (2 ^ a)) ^ ((1 : ℝ) / ((2 ^ a : ℕ) : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast hx (by positivity)]
      _ ≤ r ^ ((1 : ℝ) / ((2 ^ a : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h3 (by positivity)
  have hl' : (l : ℝ) ≤ 64 / 27 * ((2 ^ a : ℕ) : ℝ) * r ^ ((1 : ℝ) / ((2 ^ a : ℕ) : ℝ)) := by
    rw [div_le_iff₀ (by positivity)] at hroot
    linarith
  have ha : (0 : ℝ) ≤ 1 + a := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hl' ha]


theorem ascFactorial_mul_choose_eq (e l : ℕ) :
    (e + 1).ascFactorial (e + 1) * l.choose (2 * e + 1) =
      (l - e).descFactorial (e + 1) * l.choose e := by
  have h1 := Nat.descFactorial_mul_descFactorial (n := l) (show e ≤ 2 * e + 1 by omega)
  rw [show 2 * e + 1 - e = e + 1 by omega, Nat.descFactorial_eq_factorial_mul_choose l e,
    Nat.descFactorial_eq_factorial_mul_choose l (2 * e + 1)] at h1
  have h2 := Nat.factorial_mul_ascFactorial e (e + 1)
  rw [show e + (e + 1) = 2 * e + 1 by ring] at h2
  refine Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos e) ?_
  calc e.factorial * ((e + 1).ascFactorial (e + 1) * l.choose (2 * e + 1)) =
        (2 * e + 1).factorial * l.choose (2 * e + 1) := by rw [← h2]; ring
    _ = (l - e).descFactorial (e + 1) * (e.factorial * l.choose e) := h1.symm
    _ = _ := by ring

theorem sub_pow_le_mul_minRank (e l r : ℕ) (hl : 2 * e ≤ l)
    (hn : l.choose (2 * e + 1) ≤ r * l.choose e) :
    ((l - 2 * e : ℕ) : ℝ) ^ (e + 1) ≤
      ((2 * e + 1).factorial : ℝ) / (e.factorial : ℝ) * r := by
  have hA := ascFactorial_mul_choose_eq e l
  have hB := Nat.pow_sub_le_descFactorial (l - e) (e + 1)
  rw [show l - e + 1 - (e + 1) = l - 2 * e by omega] at hB
  have hc1 : 0 < l.choose e := Nat.choose_pos (by omega)
  have hnat : (l - 2 * e) ^ (e + 1) ≤ (e + 1).ascFactorial (e + 1) * r := by
    refine Nat.le_of_mul_le_mul_right ?_ hc1
    calc (l - 2 * e) ^ (e + 1) * l.choose e ≤ (l - e).descFactorial (e + 1) * l.choose e :=
          Nat.mul_le_mul_right _ hB
      _ = (e + 1).ascFactorial (e + 1) * l.choose (2 * e + 1) := hA.symm
      _ ≤ (e + 1).ascFactorial (e + 1) * (r * l.choose e) := Nat.mul_le_mul_left _ hn
      _ = _ := by ring
  have h2 := Nat.factorial_mul_ascFactorial e (e + 1)
  rw [show e + (e + 1) = 2 * e + 1 by ring] at h2
  have hf : (0 : ℝ) < e.factorial := by exact_mod_cast Nat.factorial_pos e
  have hasc : ((e + 1).ascFactorial (e + 1) : ℝ) = ((2 * e + 1).factorial : ℝ) / e.factorial := by
    rw [eq_div_iff hf.ne', ← h2]
    push_cast
    ring
  have hR : (((l - 2 * e) ^ (e + 1) : ℕ) : ℝ) ≤ (((e + 1).ascFactorial (e + 1) * r : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_pow, Nat.cast_mul, hasc] at hR
  exact hR


theorem cor_decoder_solutions_eventually (a : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l in Filter.atTop, ∃ ω : ZMod (2 * 2 ^ a) × (Fin l → ZMod (2 * 2 ^ a)),
      (2 : ℝ) ^ ((l.choose (2 * 2 ^ a - 1) : ℝ) -
          ((1 + a) * (((2 * 2 ^ a - 1).factorial : ℝ) / ((2 ^ a - 1).factorial : ℝ)) ^
              ((1 : ℝ) / ((2 ^ a : ℕ) : ℝ)) + ε) *
            (minRank (intersectionMatrix l (2 ^ a)) : ℝ) ^ ((1 : ℝ) / ((2 ^ a : ℕ) : ℝ))) ≤
        ((solutions (1 : Matrix (KSubset l (2 * 2 ^ a - 1)) _ (ZMod 2)) (decoder a l ω)).card :
          ℝ) := by
  obtain ⟨e, he⟩ : ∃ e, 2 ^ a = e + 1 :=
    ⟨2 ^ a - 1, by have := Nat.one_le_two_pow (n := a); omega⟩
  filter_upwards [Filter.eventually_ge_atTop
    (4 * (e + 1) + ⌈128 * e * (e + 1) * (a + 1) / (27 * ε)⌉₊)] with l hl
  obtain ⟨ω, hω⟩ := cor_decoder_solutions a l
  refine ⟨ω, le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hω⟩
  have hl4 : 4 * 2 ^ a ≤ l := by omega
  have h3 := cor_intersection_minRank a l hl4
  have hpart := thm_degree.2 a l
  dsimp only at hpart
  obtain ⟨-, -, hn, -⟩ := hpart
  generalize minRank (intersectionMatrix l (2 ^ a)) = r at hn h3 ⊢
  rw [he] at hn h3 ⊢
  rw [show 2 * (e + 1) - 1 = 2 * e + 1 by omega, show e + 1 - 1 = e by omega] at hn ⊢
  have hsub := sub_pow_le_mul_minRank e l r (by omega) hn
  set K := ((2 * e + 1).factorial : ℝ) / (e.factorial : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  set R := (r : ℝ) ^ ((1 : ℝ) / ((e + 1 : ℕ) : ℝ)) with hR
  have hR0 : 0 ≤ R := by positivity
  have hd : ((e + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hroot : ((l - 2 * e : ℕ) : ℝ) ≤ K ^ ((1 : ℝ) / ((e + 1 : ℕ) : ℝ)) * R := by
    have hx : (0 : ℝ) ≤ ((l - 2 * e : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((l - 2 * e : ℕ) : ℝ) =
          (((l - 2 * e : ℕ) : ℝ) ^ (e + 1)) ^ ((1 : ℝ) / ((e + 1 : ℕ) : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast hx (by omega)]
      _ ≤ (K * r) ^ ((1 : ℝ) / ((e + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hsub (by positivity)
      _ = _ := by rw [Real.mul_rpow hK0 (Nat.cast_nonneg _)]
  have hlin : 27 * (l : ℝ) / (64 * ((e + 1 : ℕ) : ℝ)) ≤ R := by
    have hx : (0 : ℝ) ≤ 27 * l / (64 * ((e + 1 : ℕ) : ℝ)) := by positivity
    calc 27 * (l : ℝ) / (64 * ((e + 1 : ℕ) : ℝ)) =
          ((27 * l / (64 * ((e + 1 : ℕ) : ℝ))) ^ (e + 1)) ^ ((1 : ℝ) / ((e + 1 : ℕ) : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast hx (by omega)]
      _ ≤ R := Real.rpow_le_rpow (by positivity) h3 (by positivity)
  have hceil : 128 * (e : ℝ) * (e + 1) * (a + 1) / (27 * ε) ≤ l := by
    have h1 := Nat.le_ceil (128 * (e : ℝ) * (e + 1) * (a + 1) / (27 * ε))
    have h2 : ((4 * (e + 1) + ⌈128 * (e : ℝ) * (e + 1) * (a + 1) / (27 * ε)⌉₊ : ℕ) : ℝ) ≤ l := by
      exact_mod_cast hl
    push_cast at h2
    have : (0 : ℝ) ≤ 4 * ((e : ℝ) + 1) := by positivity
    linarith
  have hsmall : 2 * (e : ℝ) * (a + 1) ≤ ε * R := by
    have he1 : (0 : ℝ) < (e : ℝ) + 1 := by positivity
    rw [div_le_iff₀ (by positivity)] at hceil
    push_cast at hlin
    rw [div_le_iff₀ (by positivity)] at hlin
    have hkey : (64 * ((e : ℝ) + 1)) * (2 * e * (a + 1)) ≤ (64 * ((e : ℝ) + 1)) * (ε * R) := by
      nlinarith [mul_le_mul_of_nonneg_left hlin hε.le]
    exact le_of_mul_le_mul_left hkey (by positivity)
  have hcast : ((l - 2 * e : ℕ) : ℝ) = l - 2 * e := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast] at hroot
  have ha : (0 : ℝ) ≤ 1 + a := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hroot ha]

end

end P0051
