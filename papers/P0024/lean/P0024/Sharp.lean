module

public import P0024.Avg

@[expose] public section

namespace P0024

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0061

universe u

section Sharp

variable {K : Type u} [Field K] {n : ℕ}

theorem bernoulliAvg_add_fun (a b : ℝ) (φ ψ : Finset (Fin n) → Finset (Fin n) → ℝ) :
    bernoulliAvg a b (fun I J => φ I J + ψ I J) = bernoulliAvg a b φ + bernoulliAvg a b ψ := by
  rw [bernoulliAvg_eq_bern, bernoulliAvg_eq_bern, bernoulliAvg_eq_bern]
  simp only [bern_add]

theorem bernoulliAvg_left (a b : ℝ) (g : Finset (Fin n) → ℝ) :
    bernoulliAvg a b (fun I _ => g I) = bern a univ g := by
  rw [bernoulliAvg_eq_bern]
  simp only [bern_const]

theorem bernoulliAvg_right (a b : ℝ) (g : Finset (Fin n) → ℝ) :
    bernoulliAvg a b (fun _ J => g J) = bern b univ g := by
  rw [bernoulliAvg_eq_bern, bern_const]

theorem bern_card_div_sub_eq_zero (hn : 0 < n) (p : ℝ) :
    bern p univ (fun S : Finset (Fin n) => (S.card : ℝ) / n - p) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [bern_sub, bern_div_const, bern_card, bern_const, Finset.card_univ, Fintype.card_fin,
    mul_div_assoc, div_self hnR, mul_one, sub_self]

theorem bern_sq_card_div_sub (hn : 0 < n) (p : ℝ) :
    bern p univ (fun S : Finset (Fin n) => ((S.card : ℝ) / n - p) ^ 2) = p * (1 - p) / n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have e : ∀ S : Finset (Fin n), ((S.card : ℝ) / n - p) ^ 2 =
      ((S.card : ℝ) - p * (univ : Finset (Fin n)).card) ^ 2 / (n : ℝ) ^ 2 := fun S => by
    rw [Finset.card_univ, Fintype.card_fin, ← div_pow, sub_div, mul_div_assoc,
      div_self hnR.ne', mul_one]
  rw [bern_congr fun S _ => e S, bern_div_const, bern_card_sub_sq, Finset.card_univ,
    Fintype.card_fin, div_eq_div_iff (pow_pos hnR 2).ne' hnR.ne']
  ring

theorem bern_abs_card_div_sub_le_sqrt (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bern p univ (fun S : Finset (Fin n) => |(S.card : ℝ) / n - p|) ≤
      Real.sqrt (p * (1 - p) / n) := by
  obtain ⟨m, hm⟩ : ∃ m, m = bern p univ (fun S : Finset (Fin n) => |(S.card : ℝ) / n - p|) :=
    ⟨_, rfl⟩
  have e : ∀ S : Finset (Fin n), (|(S.card : ℝ) / n - p| - m) ^ 2 =
      ((S.card : ℝ) / n - p) ^ 2 + (-(2 * m)) * |(S.card : ℝ) / n - p| + m ^ 2 := fun S => by
    rw [sub_sq, sq_abs]
    ring
  have h0 : 0 ≤ bern p univ (fun S : Finset (Fin n) => (|(S.card : ℝ) / n - p| - m) ^ 2) :=
    bern_nonneg hp0 hp1 fun S _ => sq_nonneg _
  rw [bern_congr fun S _ => e S, bern_add, bern_add, bern_const_mul, bern_const,
    bern_sq_card_div_sub hn, ← hm] at h0
  rw [← hm]
  exact (le_abs_self m).trans (Real.abs_le_sqrt (by nlinarith))

theorem sqrt_mul_one_sub_div_le {z : ℝ} (hn : 0 < n) :
    Real.sqrt (z * (1 - z) / n) ≤ 1 / (2 * Real.sqrt n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show (1 : ℝ) / (2 * Real.sqrt n) = Real.sqrt ((1 / (2 * Real.sqrt n)) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  rw [div_pow, mul_pow, Real.sq_sqrt hnR.le, div_le_div_iff₀ hnR (by nlinarith)]
  nlinarith [mul_nonneg (sq_nonneg (z - 1 / 2)) hnR.le]

theorem abs_le_neg_add_add_abs {w X : ℝ} (h : w ≤ X) : |w| ≤ -w + (X + |X|) := by
  rcases abs_cases w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases abs_cases X with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith

theorem bernoulliAvg_abs_le_sqrt (B : Matrix (Fin n) (Fin n) K) (hn : 0 < n) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    bernoulliAvg a b (fun I J => |(subRank B I J : ℝ) / n - min a b|) ≤
      (min a b - bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) / n) +
        Real.sqrt (min a b * (1 - min a b) / n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have e : a + (-1 / (n : ℝ)) * bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) =
      a - bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) / n := by ring
  have e' : b + (-1 / (n : ℝ)) * bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) =
      b - bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) / n := by ring
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab]
    have hpt : ∀ I J : Finset (Fin n), |(subRank B I J : ℝ) / n - a| ≤
        (a + (-1 / (n : ℝ)) * (subRank B I J : ℝ)) +
          (((I.card : ℝ) / n - a) + |(I.card : ℝ) / n - a|) := fun I J => by
      have hr : (subRank B I J : ℝ) ≤ I.card := by exact_mod_cast subRank_le_card_left B I J
      have h := abs_le_neg_add_add_abs (w := (subRank B I J : ℝ) / n - a)
        (X := (I.card : ℝ) / n - a)
        (by linarith [div_le_div_of_nonneg_right hr hnR.le])
      have e2 : -((subRank B I J : ℝ) / n - a) = a + (-1 / (n : ℝ)) * (subRank B I J : ℝ) := by
        ring
      linarith
    refine (bernoulliAvg_mono ha0 ha1 hb0 hb1 hpt).trans ?_
    rw [bernoulliAvg_add_fun, bernoulliAvg_affine,
      bernoulliAvg_left a b (fun I : Finset (Fin n) => ((I.card : ℝ) / n - a) +
        |(I.card : ℝ) / n - a|), bern_add, bern_card_div_sub_eq_zero hn]
    have h := bern_abs_card_div_sub_le_sqrt hn ha0 ha1
    linarith
  · rw [min_eq_right hab]
    have hpt : ∀ I J : Finset (Fin n), |(subRank B I J : ℝ) / n - b| ≤
        (b + (-1 / (n : ℝ)) * (subRank B I J : ℝ)) +
          (((J.card : ℝ) / n - b) + |(J.card : ℝ) / n - b|) := fun I J => by
      have hr : (subRank B I J : ℝ) ≤ J.card := by exact_mod_cast subRank_le_card_right B I J
      have h := abs_le_neg_add_add_abs (w := (subRank B I J : ℝ) / n - b)
        (X := (J.card : ℝ) / n - b)
        (by linarith [div_le_div_of_nonneg_right hr hnR.le])
      have e2 : -((subRank B I J : ℝ) / n - b) = b + (-1 / (n : ℝ)) * (subRank B I J : ℝ) := by
        ring
      linarith
    refine (bernoulliAvg_mono ha0 ha1 hb0 hb1 hpt).trans ?_
    rw [bernoulliAvg_add_fun, bernoulliAvg_affine,
      bernoulliAvg_right a b (fun J : Finset (Fin n) => ((J.card : ℝ) / n - b) +
        |(J.card : ℝ) / n - b|), bern_add, bern_card_div_sub_eq_zero hn]
    have h := bern_abs_card_div_sub_le_sqrt hn hb0 hb1
    linarith

theorem bernoulliAvg_abs_le_inv_sqrt (B : Matrix (Fin n) (Fin n) K) (hn : 0 < n) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    bernoulliAvg a b (fun I J => |(subRank B I J : ℝ) / n - min a b|) ≤
      (min a b - bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) / n) +
        1 / (2 * Real.sqrt n) := by
  have h1 := bernoulliAvg_abs_le_sqrt B hn ha0 ha1 hb0 hb1
  have h2 := sqrt_mul_one_sub_div_le (n := n) (z := min a b) hn
  linarith

theorem fullRank_prob_le_half (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    bernoulliAvg a b (fun I J =>
      if subRank (kronPow !![(1 : K), 1; 0, 1] k) I J = min I.card J.card then (1 : ℝ)
      else 0) ≤ 1 - a * (1 - b) + 1 / ((b - a) ^ 2 * 2 ^ (k + 1)) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin (2 ^ k), x = finFunctionFinEquiv fun _ => 1 := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((univ : Finset (Fin (2 ^ k))).card : ℝ) := ⟨_, rfl⟩
  have hN : N = 2 ^ k := by
    rw [hNdef, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hNpos : 0 < N := by
    rw [hN]
    positivity
  have hab' : 0 < b - a := sub_pos.mpr hab
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (b - a) * N := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact mul_pos hab' hNpos
  have hpt : ∀ I J : Finset (Fin (2 ^ k)),
      (if subRank (kronPow !![(1 : K), 1; 0, 1] k) I J = min I.card J.card then (1 : ℝ)
        else 0) ≤
        1 - (if x ∈ I then 1 else 0) * (1 - if x ∈ J then 1 else 0) +
          (((I.card : ℝ) - a * N) - ((J.card : ℝ) - b * N)) ^ 2 / c ^ 2 := by
    intro I J
    have h1 : (0 : ℝ) ≤ 1 - (if x ∈ I then 1 else 0) * (1 - if x ∈ J then 1 else 0) := by
      split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ (((I.card : ℝ) - a * N) - ((J.card : ℝ) - b * N)) ^ 2 / c ^ 2 :=
      div_nonneg (sq_nonneg _) (sq_nonneg _)
    by_cases hr : subRank (kronPow !![(1 : K), 1; 0, 1] k) I J = min I.card J.card
    · rw [ite_eq_left hr]
      by_cases hxI : x ∈ I
      · by_cases hxJ : x ∈ J
        · rw [ite_eq_left hxI, ite_eq_left hxJ]
          linarith
        · have hrk : subRank (kronPow !![(1 : K), 1; 0, 1] k) I J ≤ I.card - 1 := by
            unfold subRank
            refine (B0034.rank_le_of_zero_rows _ (univ.erase ⟨x, hxI⟩)
              fun i hi j => ?_).trans ?_
            · have hi' : i = ⟨x, hxI⟩ := by
                by_contra hne
                exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
              rw [Matrix.submatrix_apply, hi']
              exact kronPow_upper_row k hx j fun h => hxJ (h ▸ j.2)
            · simp only [Finset.card_erase_of_mem (Finset.mem_univ (⟨x, hxI⟩ : I)),
                Finset.card_univ,
                Fintype.card_coe, le_refl]
          have hIpos : 0 < I.card := Finset.card_pos.mpr ⟨x, hxI⟩
          have hJI : J.card < I.card := by
            rcases le_total I.card J.card with h | h
            · rw [min_eq_left h] at hr
              omega
            · rw [min_eq_right h] at hr
              omega
          have hJI' : (J.card : ℝ) + 1 ≤ I.card := by exact_mod_cast hJI
          have hD : c ≤ ((I.card : ℝ) - a * N) - ((J.card : ℝ) - b * N) := by
            rw [hc]
            linarith
          have hD2 : c ^ 2 ≤ (((I.card : ℝ) - a * N) - ((J.card : ℝ) - b * N)) ^ 2 :=
            pow_le_pow_left₀ hcpos.le hD 2
          have hD3 : 1 ≤ (((I.card : ℝ) - a * N) - ((J.card : ℝ) - b * N)) ^ 2 / c ^ 2 := by
            rw [le_div_iff₀ (pow_pos hcpos 2), one_mul]
            exact hD2
          linarith
      · rw [ite_eq_right hxI]
        linarith
    · rw [ite_eq_right hr]
      linarith
  have hYm : bern b univ (fun J : Finset (Fin (2 ^ k)) => (J.card : ℝ) - b * N) = 0 := by
    rw [bern_sub, bern_card, bern_const, ← hNdef, sub_self]
  have hY2 : bern b univ (fun J : Finset (Fin (2 ^ k)) => ((J.card : ℝ) - b * N) ^ 2) =
      b * (1 - b) * N := by
    rw [hNdef]
    exact bern_card_sub_sq b univ
  have hX2 : bern a univ (fun I : Finset (Fin (2 ^ k)) => ((I.card : ℝ) - a * N) ^ 2) =
      a * (1 - a) * N := by
    rw [hNdef]
    exact bern_card_sub_sq a univ
  have hD : bernoulliAvg a b (fun I J : Finset (Fin (2 ^ k)) =>
      (((I.card : ℝ) - a * N) - ((J.card : ℝ) - b * N)) ^ 2) =
      a * (1 - a) * N + b * (1 - b) * N := by
    rw [bernoulliAvg_eq_bern]
    have e : ∀ I : Finset (Fin (2 ^ k)), bern b univ (fun J : Finset (Fin (2 ^ k)) =>
        (((I.card : ℝ) - a * N) - ((J.card : ℝ) - b * N)) ^ 2) =
        ((I.card : ℝ) - a * N) ^ 2 + b * (1 - b) * N := fun I => by
      have e1 : ∀ J : Finset (Fin (2 ^ k)),
          (((I.card : ℝ) - a * N) - ((J.card : ℝ) - b * N)) ^ 2 =
          ((I.card : ℝ) - a * N) ^ 2 + (-(2 * ((I.card : ℝ) - a * N))) *
            ((J.card : ℝ) - b * N) + ((J.card : ℝ) - b * N) ^ 2 := fun J => by ring
      rw [bern_congr fun J _ => e1 J, bern_add, bern_add, bern_const, bern_const_mul, hYm, hY2]
      ring
    rw [bern_congr fun I _ => e I, bern_add, bern_const, hX2]
  refine (bernoulliAvg_mono ha.le (by linarith) (by linarith) hb.le fun I J => hpt I J).trans ?_
  rw [bernoulliAvg_add_fun, bernoulliAvg_div_const, hD]
  have hA : bernoulliAvg a b (fun I J : Finset (Fin (2 ^ k)) =>
      1 - (if x ∈ I then (1 : ℝ) else 0) * (1 - if x ∈ J then 1 else 0)) = 1 - a * (1 - b) := by
    rw [bernoulliAvg_eq_bern]
    simp only [bern_sub, bern_const, bern_const_mul, bern_mul_const,
      bern_mem (Finset.mem_univ x)]
  rw [hA]
  have hq : (a * (1 - a) * N + b * (1 - b) * N) / c ^ 2 ≤ 1 / ((b - a) ^ 2 * 2 ^ (k + 1)) := by
    rw [hc, show (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 from pow_succ 2 k, ← hN,
      div_le_div_iff₀ (pow_pos (mul_pos hab' hNpos) 2)
        (mul_pos (pow_pos hab' 2) (mul_pos hNpos two_pos))]
    have hX : 0 ≤ (b - a) ^ 2 * N ^ 2 := by positivity
    nlinarith [mul_nonneg (add_nonneg (sq_nonneg (a - 1 / 2)) (sq_nonneg (b - 1 / 2))) hX]
  linarith

end Sharp

end P0024
