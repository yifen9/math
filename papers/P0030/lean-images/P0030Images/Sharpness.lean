module

public import P0030Images.Fields
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace P0030Images

open Finset B0160 B0160.Statements

def cen (s a : ℕ) : ℤ := if a ≤ s then (a : ℤ) else (a : ℤ) - (2 * s + 1)

def dft (s a b : ℕ) : ℤ := cen s ((a + b) % (2 * s + 1)) - cen s a - cen s b

theorem dft_ne (s a b : ℕ) (ha : a < 2 * s + 1) (hb : b < 2 * s + 1) (h : dft s a b ≠ 0) :
    (a ≤ s ∧ b ≤ s ∧ s < a + b) ∨ (s < a ∧ s < b ∧ a + b < 3 * s + 2) := by
  have hm : (a + b) % (2 * s + 1) = a + b ∨ (a + b) % (2 * s + 1) + (2 * s + 1) = a + b := by
    rcases lt_or_ge (a + b) (2 * s + 1) with h1 | h1
    · exact Or.inl (Nat.mod_eq_of_lt h1)
    · right
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      omega
  have hmlt : (a + b) % (2 * s + 1) < 2 * s + 1 := Nat.mod_lt _ (by omega)
  unfold dft cen at h
  generalize (a + b) % (2 * s + 1) = m at h hm hmlt
  split_ifs at h <;> omega

theorem row_count (s a : ℕ) :
    ∑ b ∈ range (2 * s + 1),
        (if (a ≤ s ∧ b ≤ s ∧ s < a + b) ∨ (s < a ∧ s < b ∧ a + b < 3 * s + 2) then 1 else 0) =
      (if a ≤ s then s + 1 else 3 * s + 2 - a) - (if a ≤ s then s + 1 - a else s + 1) := by
  rw [← card_filter]
  have e : (range (2 * s + 1)).filter
      (fun b => (a ≤ s ∧ b ≤ s ∧ s < a + b) ∨ (s < a ∧ s < b ∧ a + b < 3 * s + 2)) =
        Ico (if a ≤ s then s + 1 - a else s + 1) (if a ≤ s then s + 1 else 3 * s + 2 - a) := by
    ext b
    simp only [mem_filter, mem_range, mem_Ico]
    split_ifs <;> constructor <;> intro h <;> omega
  rw [e, Nat.card_Ico]

theorem sum_row_count (s : ℕ) :
    ∑ a ∈ range (2 * s + 1),
      ((if a ≤ s then s + 1 else 3 * s + 2 - a) - (if a ≤ s then s + 1 - a else s + 1)) =
        s * (s + 1) := by
  rw [show 2 * s + 1 = (s + 1) + s by ring, sum_range_add]
  have h1 : ∀ a ∈ range (s + 1),
      ((if a ≤ s then s + 1 else 3 * s + 2 - a) - (if a ≤ s then s + 1 - a else s + 1)) = a := by
    intro a ha
    rw [mem_range] at ha
    split_ifs <;> omega
  have h2 : ∀ x ∈ range s, ((if s + 1 + x ≤ s then s + 1 else 3 * s + 2 - (s + 1 + x)) -
      (if s + 1 + x ≤ s then s + 1 - (s + 1 + x) else s + 1)) = s - 1 - x + 1 := by
    intro x hx
    rw [mem_range] at hx
    split_ifs <;> omega
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_range_reflect (fun j => j + 1) s]
  have h3 := sum_range_id_mul_two (s + 1)
  have h4 : ∑ i ∈ range (s + 1), i = ∑ i ∈ range s, (i + 1) := by
    rw [sum_range_succ']
    rfl
  rw [Nat.add_sub_cancel] at h3
  rw [← h4]
  linarith

theorem sum_fin_sum_fin (n : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ x : Fin n, ∑ y : Fin n, g x y = ∑ a ∈ range n, ∑ b ∈ range n, g a b := by
  rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range n, g a b)]
  exact sum_congr rfl fun x _ => Fin.sum_univ_eq_sum_range (g x) n

section

variable {p : ℕ} [Fact p.Prime]

theorem logImage_le_log_of_fin_one (T : Matrix (Fin 1) (Fin 1) (ZMod p)) :
    logImage T ≤ Real.log p := by
  rw [logImage_eq_rank_mul, Nat.card_zmod]
  have h : (T.rank : ℝ) ≤ 1 := by
    have := Matrix.rank_le_card_width T
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  calc (T.rank : ℝ) * Real.log p ≤ 1 * Real.log p :=
        mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg p)
    _ = Real.log p := one_mul _

theorem logImage_of_fin_one {z : ZMod p} (hz : z ≠ 0) :
    logImage (Matrix.of fun _ _ : Fin 1 => z) = Real.log p := by
  have hu : IsUnit (Matrix.of fun _ _ : Fin 1 => z) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, Matrix.of_apply]
    exact isUnit_iff_ne_zero.mpr hz
  rw [logImage_eq_rank_mul, Nat.card_zmod, Matrix.rank_of_isUnit _ hu, Fintype.card_fin,
    Nat.cast_one, one_mul]

theorem logImage_one_fin_one : logImage (1 : Matrix (Fin 1) (Fin 1) (ZMod p)) = Real.log p := by
  rw [logImage_eq_rank_mul, Nat.card_zmod, Matrix.rank_one, Fintype.card_fin, Nat.cast_one,
    one_mul]

theorem logImage_of_fin_one_le (z : ZMod p) :
    logImage (Matrix.of fun _ _ : Fin 1 => z) ≤ if z = 0 then 0 else Real.log p := by
  split_ifs with hz
  · have e : (Matrix.of fun _ _ : Fin 1 => z) = 0 := by
      ext i j
      rw [Matrix.of_apply, hz, Matrix.zero_apply]
    rw [e, logImage_zero]
  · exact logImage_le_log_of_fin_one _

theorem cen_cast_ne_zero {s a : ℕ} (ha : a < 2 * s + 1) (ha0 : a ≠ 0) (hp : 2 * s + 1 < p) :
    ((cen s a : ℤ) : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have hlt : |cen s a| < (p : ℤ) := by
    unfold cen
    split_ifs <;> rw [abs_lt] <;> constructor <;> omega
  have h0 := Int.eq_zero_of_abs_lt_dvd h hlt
  unfold cen at h0
  split_ifs at h0 <;> omega

def cenMap (s p : ℕ) (x : Fin (2 * s + 1)) : Matrix (Fin 1) (Fin 1) (ZMod p) :=
  Matrix.of fun _ _ => ((cen s x.val : ℤ) : ZMod p)

theorem cenMap_defect (s : ℕ) (x y : Fin (2 * s + 1)) :
    cenMap s p (x + y) - cenMap s p x - cenMap s p y =
      Matrix.of fun _ _ => ((dft s x.val y.val : ℤ) : ZMod p) := by
  ext i j
  simp only [cenMap, dft, Matrix.sub_apply, Matrix.of_apply, Fin.val_add, Int.cast_sub]

def wrap (s a b : ℕ) : ℕ :=
  if (a ≤ s ∧ b ≤ s ∧ s < a + b) ∨ (s < a ∧ s < b ∧ a + b < 3 * s + 2) then 1 else 0

theorem sum_cenMap_defect_le (s : ℕ) :
    ∑ x, ∑ y, logImage (cenMap s p (x + y) - cenMap s p x - cenMap s p y) ≤
      ((s * (s + 1) : ℕ) : ℝ) * Real.log p := by
  have hb : ∀ x y : Fin (2 * s + 1),
      logImage (cenMap s p (x + y) - cenMap s p x - cenMap s p y) ≤
        (wrap s x.val y.val : ℝ) * Real.log p := by
    intro x y
    rw [cenMap_defect]
    have hle := logImage_of_fin_one_le (p := p) ((dft s x.val y.val : ℤ) : ZMod p)
    by_cases h : dft s x.val y.val = 0
    · have hz : ((dft s x.val y.val : ℤ) : ZMod p) = 0 := by rw [h, Int.cast_zero]
      rw [ite_eq_left hz] at hle
      exact hle.trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
    · have hw : wrap s x.val y.val = 1 := ite_eq_left (dft_ne s x.val y.val x.isLt y.isLt h)
      rw [hw, Nat.cast_one, one_mul]
      exact logImage_le_log_of_fin_one _
  calc ∑ x, ∑ y, logImage (cenMap s p (x + y) - cenMap s p x - cenMap s p y) ≤
        ∑ x : Fin (2 * s + 1), ∑ y : Fin (2 * s + 1), (wrap s x.val y.val : ℝ) * Real.log p :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => hb x y
    _ = ∑ a ∈ range (2 * s + 1), ∑ b ∈ range (2 * s + 1), (wrap s a b : ℝ) * Real.log p :=
        sum_fin_sum_fin (2 * s + 1) fun a b => (wrap s a b : ℝ) * Real.log p
    _ = ((∑ a ∈ range (2 * s + 1), ∑ b ∈ range (2 * s + 1), wrap s a b : ℕ) : ℝ) *
          Real.log p := by
        rw [Nat.cast_sum, sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [Nat.cast_sum, sum_mul]
    _ = ((s * (s + 1) : ℕ) : ℝ) * Real.log p :=
        congrArg (fun t : ℕ => (t : ℝ) * Real.log p)
          ((sum_congr rfl fun a _ => row_count s a).trans (sum_row_count s))

theorem sum_cenMap_ge (s : ℕ) (hp : 2 * s + 1 < p) :
    ((2 * s : ℕ) : ℝ) * Real.log p ≤ ∑ x, logImage (cenMap s p x) := by
  rw [Fin.sum_univ_succ]
  have h : ∀ i : Fin (2 * s), logImage (cenMap s p i.succ) = Real.log p := fun i =>
    logImage_of_fin_one (cen_cast_ne_zero i.succ.isLt (by rw [Fin.val_succ]; omega) hp)
  rw [sum_congr rfl fun i _ => h i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [logImage_nonneg (cenMap s p 0)]

end

theorem ring_mean_coefficient_ge_four (K : ℝ)
    (hK : ∀ s p : ℕ, p.Prime → 2 * s + 1 < p →
      ∀ F : Fin (2 * s + 1) → Matrix (Fin 1) (Fin 1) (ZMod p),
        (Fintype.card (Fin (2 * s + 1)) : ℝ) * ∑ x, logImage (F x) ≤
          K * ∑ x, ∑ y, logImage (F (x + y) - F x - F y)) :
    4 ≤ K := by
  by_contra hlt'
  have hlt : K < 4 := not_le.mp hlt'
  obtain ⟨s, hs⟩ := exists_nat_gt (max 1 ((K - 2) / (4 - K)))
  have hs1 : (1 : ℝ) < s := (le_max_left _ _).trans_lt hs
  have hs2 : K - 2 < s * (4 - K) := by
    have := (le_max_right _ _).trans_lt hs
    rwa [div_lt_iff₀ (by linarith)] at this
  obtain ⟨p, hp2, hp⟩ := Nat.exists_infinite_primes (2 * s + 2)
  have := Fact.mk hp
  have hsp : 2 * s + 1 < p := by omega
  have h := hK s p hp hsp (cenMap s p)
  have hX := sum_cenMap_defect_le (p := p) s
  have hY := sum_cenMap_ge (p := p) s hsp
  have hX0 : 0 ≤ ∑ x, ∑ y, logImage (cenMap s p (x + y) - cenMap s p x - cenMap s p y) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => logImage_nonneg _
  have hL : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [Fintype.card_fin] at h
  set X := ∑ x, ∑ y, logImage (cenMap s p (x + y) - cenMap s p x - cenMap s p y)
  set Y := ∑ x, logImage (cenMap s p x)
  set L := Real.log p
  push_cast at h hX hY
  have h2 : (2 * s + 1) * (2 * s * L) ≤ (2 * s + 1) * Y :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have hpos : 0 < (s : ℝ) * L := mul_pos (by linarith) hL
  rcases le_or_gt 0 K with hK0 | hK0
  · have h1 : K * X ≤ K * (s * (s + 1) * L) := mul_le_mul_of_nonneg_left hX hK0
    have h3 : K * (s + 1) * (s * L) < 2 * (2 * s + 1) * (s * L) :=
      mul_lt_mul_of_pos_right (by linarith) hpos
    linarith
  · have h1 : K * X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK0.le hX0
    have h3 : 0 < (2 * s + 1) * (2 * s * L) :=
      mul_pos (by positivity) (mul_pos (by linarith) hL)
    linarith

theorem pointwise_coefficient_ge (s p : ℕ) (hp : p.Prime) (hs : 1 ≤ s) (hsp : 2 * s + 1 < p)
    (K : ℝ)
    (hK : ∀ F : Fin (2 * s + 1) → Matrix (Fin 1) (Fin 1) (ZMod p),
      (Fintype.card (Fin (2 * s + 1)) : ℝ) ^ 2 * logImage (F 1) ≤
        K * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) +
          Fintype.card (Fin (2 * s + 1)) * ∑ x, logImage (F (x + 1) - F x - F 1)) :
    4 * (2 * s + 1 : ℝ) / (2 * s + 2) ≤ K := by
  have := Fact.mk hp
  have h1v : ((1 : Fin (2 * s + 1)) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 * s + 1 by omega)]
  have hF1 : logImage (cenMap s p 1) = Real.log p :=
    logImage_of_fin_one (cen_cast_ne_zero (1 : Fin (2 * s + 1)).isLt (by rw [h1v]; omega) hsp)
  have hb : ∀ x : Fin (2 * s + 1),
      logImage (cenMap s p (x + 1) - cenMap s p x - cenMap s p 1) ≤
        if x.val = s then Real.log p else 0 := by
    intro x
    rw [cenMap_defect]
    have hle := logImage_of_fin_one_le (p := p)
      ((dft s x.val (1 : Fin (2 * s + 1)).val : ℤ) : ZMod p)
    by_cases h : dft s x.val (1 : Fin (2 * s + 1)).val = 0
    · have hz : ((dft s x.val (1 : Fin (2 * s + 1)).val : ℤ) : ZMod p) = 0 := by
        rw [h, Int.cast_zero]
      rw [ite_eq_left hz] at hle
      refine hle.trans ?_
      split_ifs
      exacts [Real.log_natCast_nonneg p, le_rfl]
    · have h' := dft_ne s x.val _ x.isLt (1 : Fin (2 * s + 1)).isLt h
      rw [h1v] at h'
      rw [ite_eq_left (show x.val = s by omega)]
      exact logImage_le_log_of_fin_one _
  have hcol : ∑ x, logImage (cenMap s p (x + 1) - cenMap s p x - cenMap s p 1) ≤ Real.log p :=
    calc ∑ x, logImage (cenMap s p (x + 1) - cenMap s p x - cenMap s p 1) ≤
          ∑ x : Fin (2 * s + 1), (if x.val = s then Real.log p else 0) :=
          sum_le_sum fun x _ => hb x
      _ = ∑ a ∈ range (2 * s + 1), (if a = s then Real.log p else 0) :=
          Fin.sum_univ_eq_sum_range (fun a => if a = s then Real.log p else 0) _
      _ = Real.log p := by
          rw [sum_ite_eq', ite_eq_left (mem_range.mpr (show s < 2 * s + 1 by omega))]
  have h := hK (cenMap s p)
  have hX := sum_cenMap_defect_le (p := p) s
  have hX0 : 0 ≤ ∑ x, ∑ y, logImage (cenMap s p (x + y) - cenMap s p x - cenMap s p y) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => logImage_nonneg _
  have hL : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [Fintype.card_fin, hF1] at h
  set X := ∑ x, ∑ y, logImage (cenMap s p (x + y) - cenMap s p x - cenMap s p y)
  set Y := ∑ x, logImage (cenMap s p (x + 1) - cenMap s p x - cenMap s p 1)
  set L := Real.log p
  push_cast at h hX
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h2 : (2 * s + 1) * Y ≤ (2 * s + 1) * L := mul_le_mul_of_nonneg_left hcol (by positivity)
  have hpos : 0 < (s : ℝ) * L := mul_pos (by linarith) hL
  rw [div_le_iff₀ (by positivity)]
  by_contra hc
  rw [not_le] at hc
  rcases le_or_gt K 0 with hK0 | hK0
  · have h1 : K * X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK0 hX0
    have h3 : 0 < s * L * (2 * s + 1) := mul_pos hpos (by positivity)
    linarith
  · have h1 : K * X ≤ K * (s * (s + 1) * L) := mul_le_mul_of_nonneg_left hX hK0.le
    have h3 : K * (2 * s + 2) * (s * L) < 4 * (2 * s + 1) * (s * L) :=
      mul_lt_mul_of_pos_right hc hpos
    linarith

theorem column_coefficient_necessary (K c : ℝ) (hc : c < 1) :
    ∃ n p : ℕ, p.Prime ∧ IsUnit ((Fintype.card (Fin (n + 1)) : ℕ) : ZMod p) ∧
      ∃ (F : Fin (n + 1) → Matrix (Fin 1) (Fin 1) (ZMod p)) (a : Fin (n + 1)),
        K * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) +
            c * Fintype.card (Fin (n + 1)) * ∑ x, logImage (F (x + a) - F x - F a) <
          (Fintype.card (Fin (n + 1)) : ℝ) ^ 2 * logImage (F a) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * |K| / (1 - c))
  obtain ⟨p, hp2, hp⟩ := Nat.exists_infinite_primes (n + 2)
  have := Fact.mk hp
  obtain ⟨F, hF⟩ : ∃ F : Fin (n + 1) → Matrix (Fin 1) (Fin 1) (ZMod p),
      ∀ x, F x = if x = 0 then 1 else 0 := ⟨_, fun _ => rfl⟩
  refine ⟨n, p, hp, ?_, F, 0, ?_⟩
  · rw [Fintype.card_fin]
    refine isUnit_iff_ne_zero.mpr fun h => ?_
    have h' := (CharP.cast_eq_zero_iff (ZMod p) p (n + 1)).mp h
    have := Nat.le_of_dvd (Nat.succ_pos n) h'
    omega
  have hL : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hF0 : F 0 = 1 := by rw [hF, ite_eq_left rfl]
  have hl0 : logImage (F 0) = Real.log p := by rw [hF0, logImage_one_fin_one]
  have hcol : ∀ x, logImage (F (x + 0) - F x - F 0) = Real.log p := fun x => by
    rw [add_zero, sub_self, zero_sub, logImage_neg, hl0]
  let g : Fin (n + 1) → ℝ := fun z => if z = 0 then Real.log p else 0
  have hg : ∀ z, 0 ≤ g z := fun z => by
    show 0 ≤ if z = 0 then Real.log p else 0
    split_ifs
    exacts [hL.le, le_rfl]
  have hgsum : ∑ z, g z = Real.log p := by
    show ∑ z, (if z = 0 then Real.log p else 0) = Real.log p
    rw [sum_ite_eq', ite_eq_left (mem_univ _)]
  have hD : ∀ x y, logImage (F (x + y) - F x - F y) ≤ g (x + y) + g x + g y := by
    intro x y
    by_cases h : x + y = 0 ∨ x = 0 ∨ y = 0
    · have hle : logImage (F (x + y) - F x - F y) ≤ Real.log p := logImage_le_log_of_fin_one _
      rcases h with h | h | h
      · have e : g (x + y) = Real.log p := ite_eq_left h
        linarith [hg x, hg y]
      · have e : g x = Real.log p := ite_eq_left h
        linarith [hg (x + y), hg y]
      · have e : g y = Real.log p := ite_eq_left h
        linarith [hg (x + y), hg x]
    · rw [not_or, not_or] at h
      obtain ⟨h1, h2, h3⟩ := h
      have e : F (x + y) - F x - F y = 0 := by
        rw [hF, hF, hF, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, sub_zero, sub_zero]
      rw [e, logImage_zero]
      linarith [hg (x + y), hg x, hg y]
  have hX : ∑ x, ∑ y, logImage (F (x + y) - F x - F y) ≤
      3 * ((n + 1 : ℕ) : ℝ) * Real.log p := by
    calc ∑ x, ∑ y, logImage (F (x + y) - F x - F y) ≤ ∑ x, ∑ y, (g (x + y) + g x + g y) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => hD x y
      _ = ∑ x, (Real.log p + ((n + 1 : ℕ) : ℝ) * g x + Real.log p) := sum_congr rfl fun x _ => by
          rw [sum_add_distrib, sum_add_distrib,
            Fintype.sum_equiv (Equiv.addLeft x) (fun y => g (x + y)) g (fun _ => rfl), hgsum,
            sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 3 * ((n + 1 : ℕ) : ℝ) * Real.log p := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hgsum, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
  have hX0 : 0 ≤ ∑ x, ∑ y, logImage (F (x + y) - F x - F y) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => logImage_nonneg _
  rw [Fintype.card_fin, hl0, sum_congr rfl fun x _ => hcol x, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  set X := ∑ x, ∑ y, logImage (F (x + y) - F x - F y)
  set m : ℝ := ((n + 1 : ℕ) : ℝ) with hmdef
  have hm0 : 0 < m := by rw [hmdef]; positivity
  have hK1 : K * X ≤ |K| * (3 * m * Real.log p) :=
    (mul_le_mul_of_nonneg_right (le_abs_self K) hX0).trans
      (mul_le_mul_of_nonneg_left hX (abs_nonneg K))
  have hm : 3 * |K| < m * (1 - c) := by
    have h1 := (div_lt_iff₀ (by linarith : (0 : ℝ) < 1 - c)).mp hn
    have h2 : (n : ℝ) * (1 - c) ≤ m * (1 - c) :=
      mul_le_mul_of_nonneg_right (by rw [hmdef]; push_cast; linarith) (by linarith)
    linarith
  have h4 : 3 * |K| * (m * Real.log p) < m * (1 - c) * (m * Real.log p) :=
    mul_lt_mul_of_pos_right hm (mul_pos hm0 hL)
  linarith

end P0030Images
