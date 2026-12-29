module

public import P0030Integral.Loss
public import P0030Integral.Corollaries
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Sum

@[expose] public section

namespace P0030Integral

open Matrix B0091

theorem card_filter_dvd_range {d m : ℕ} (hd : 0 < d) (hdm : d ∣ m) :
    ((Finset.range m).filter fun a => d ∣ a).card = m / d := by
  obtain ⟨k, rfl⟩ := hdm
  rw [Nat.mul_div_cancel_left k hd]
  have h : (Finset.range (d * k)).filter (fun a => d ∣ a) =
      (Finset.range k).image fun t => d * t := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ha, t, rfl⟩
      exact ⟨t, lt_of_mul_lt_mul_left ha (Nat.zero_le d), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mul_lt_mul_of_pos_left ht hd, dvd_mul_right d t⟩
  rw [h, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Finset.card_range]

theorem sum_inv_pow_succ {p : ℝ} (hp : 1 < p) (e : ℕ) :
    ∑ j ∈ Finset.range e, ((p ^ (j + 1))⁻¹) = (1 - (p ^ e)⁻¹) / (p - 1) := by
  have h0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have h1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih, eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1, pow_succ,
      mul_inv]
    have h2 : p⁻¹ * p = 1 := inv_mul_cancel₀ h0
    linear_combination (p ^ e)⁻¹ * h2

theorem log_imageCard_natCast_smul_one (n : ℕ) {p : ℕ} (hp : p.Prime) (e a : ℕ) :
    Real.log (imageCard (p ^ e) ((a : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))) =
      n * Real.log p *
        ((e : ℝ) - (((Finset.range e).filter fun j => p ^ (j + 1) ∣ a).card : ℝ)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h1 : imageCard (p ^ e) (((0 : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) = 1 :=
      imageCard_eq_one_of_dvd _ fun i j => by simp
    rw [h1, Nat.cast_one, Real.log_one]
    simp
  · have hfil : (Finset.range e).filter (fun j => p ^ (j + 1) ∣ a) =
        Finset.range (min e (a.factorization p)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff,
        hp.pow_dvd_iff_le_factorization ha.ne']
      omega
    have hane : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    have himg : imageCard (p ^ e) ((a : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) =
        (p ^ (e - min e (a.factorization p))) ^ n := by
      unfold imageCard
      rw [smul_one_eq_diagonal, Matrix.diagonal_map (f := (Int.cast : ℤ → ZMod (p ^ e)))
        Int.cast_zero, card_range_diagonal]
      simp only [card_range_intCast_mul hp e (a : ℤ) hane, Int.natAbs_natCast,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [himg, hfil, Finset.card_range, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow,
      Nat.cast_sub (min_le_left _ _)]
    ring

theorem cyclic_local_loss {m : ℕ} [NeZero m] (n : ℕ) {c : ℝ} (hc : 0 < c) {p e : ℕ}
    (hp : p.Prime) (hpe : p ^ e ∣ m) :
    max 0 ((∑ x : ZMod m, Real.log (imageCard (p ^ e)
        ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))) / (c * m) -
        (∑ x : ZMod m, ∑ y : ZMod m, Real.log (imageCard (p ^ e)
          (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
            (y.val : ℤ) • 1))) / (m : ℝ) ^ 2) =
      n * Real.log p / c * (e - (1 - ((p : ℝ) ^ e)⁻¹) / (p - 1)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hD : (∑ x : ZMod m, ∑ y : ZMod m, Real.log (imageCard (p ^ e)
      (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
        (y.val : ℤ) • 1))) = 0 :=
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
      rw [smul_one_sub, imageCard_eq_one_of_dvd, Nat.cast_one, Real.log_one]
      intro i j
      rw [Matrix.smul_apply, smul_eq_mul]
      apply Dvd.dvd.mul_right
      rw [val_add_sub_val_sub_val]
      split_ifs
      · exact dvd_neg.2 (Int.natCast_dvd_natCast.2 hpe)
      · exact dvd_zero _
  have hval : ∀ j ∈ Finset.range e,
      (((Finset.range m).filter fun a => p ^ (j + 1) ∣ a).card : ℝ) =
        m * ((p : ℝ) ^ (j + 1))⁻¹ := by
    intro j hj
    have hdvd : p ^ (j + 1) ∣ m := (pow_dvd_pow p (Finset.mem_range.1 hj)).trans hpe
    have hne : ((p ^ (j + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos (j + 1)).ne'
    rw [card_filter_dvd_range (pow_pos hp.pos _) hdvd, Nat.cast_div hdvd hne, Nat.cast_pow,
      div_eq_mul_inv]
  have hS : ∑ x : ZMod m, Real.log (imageCard (p ^ e)
      ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))) =
      n * Real.log p * (m * (e - (1 - ((p : ℝ) ^ e)⁻¹) / (p - 1))) := by
    have hz : ∑ x : ZMod m, Real.log (imageCard (p ^ e)
        ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))) =
        ∑ a ∈ Finset.range m, Real.log (imageCard (p ^ e)
          ((a : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))) :=
      sum_zmod_val fun a : ℕ => Real.log (imageCard (p ^ e)
        ((a : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))
    rw [hz]
    simp only [log_imageCard_natCast_smul_one n hp e]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hswap : ∑ a ∈ Finset.range m,
        (((Finset.range e).filter fun j => p ^ (j + 1) ∣ a).card : ℝ) =
        ∑ j ∈ Finset.range e, (((Finset.range m).filter fun a => p ^ (j + 1) ∣ a).card : ℝ) := by
      simp only [Finset.natCast_card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_congr rfl hval, ← Finset.mul_sum, sum_inv_pow_succ hp1 e]
    ring
  have hnn : 0 ≤ (∑ x : ZMod m, Real.log (imageCard (p ^ e)
      ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))) / (c * m) :=
    div_nonneg (Finset.sum_nonneg fun x _ => Real.log_natCast_nonneg _) (mul_pos hc hmpos).le
  rw [hD, zero_div, sub_zero, max_eq_right hnn, hS]
  calc (n : ℝ) * Real.log p * (m * (e - (1 - ((p : ℝ) ^ e)⁻¹) / (p - 1))) / (c * m)
      = n * Real.log p * (e - (1 - ((p : ℝ) ^ e)⁻¹) / (p - 1)) * m / (c * m) := by ring
    _ = n * Real.log p * (e - (1 - ((p : ℝ) ^ e)⁻¹) / (p - 1)) / c :=
        mul_div_mul_right _ _ hmpos.ne'
    _ = n * Real.log p / c * (e - (1 - ((p : ℝ) ^ e)⁻¹) / (p - 1)) := by ring

theorem cyclic_height_lower (m n : ℕ) [NeZero m] :
    ((m : ℝ) - 1) * n * Real.log m / (18 * m) ≤
      (∑ x : ZMod m, Real.log (1 + (((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
        (Int.cast : ℤ → ℝ))ᵀ * ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
          (Int.cast : ℤ → ℝ)).det / 2) / m := by
  obtain ⟨-, -, h, -⟩ := cor_cyclic_chain m n
  have h9 := div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 9)
  convert h9 using 1 <;> ring

theorem cyclic_height_ge (m n : ℕ) [NeZero m] :
    (n : ℝ) * (Real.log m - (1 + Real.log 2 / 2)) * m ≤
      ∑ x : ZMod m, Real.log (1 + (((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
        (Int.cast : ℤ → ℝ))ᵀ * ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
          (Int.cast : ℤ → ℝ)).det / 2 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hterm : ∀ x : ZMod m, (n : ℝ) * (Real.log ((x.val : ℝ) + 1) - Real.log 2 / 2) ≤
      Real.log (1 + (((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
        (Int.cast : ℤ → ℝ))ᵀ * ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
          (Int.cast : ℤ → ℝ)).det / 2 := by
    intro x
    have e : 1 + (((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.cast : ℤ → ℝ))ᵀ *
        ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.cast : ℤ → ℝ) =
        (1 + (x.val : ℝ) * x.val) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [map_intCast_smul_one, transpose_smul, transpose_one, smul_mul_smul_comm,
        Matrix.mul_one, add_smul, one_smul]
      simp only [Int.cast_natCast]
    rw [e, det_smul, det_one, mul_one, Fintype.card_fin, Real.log_pow]
    have hx0 : (0 : ℝ) ≤ x.val := Nat.cast_nonneg _
    have hl : Real.log (((x.val : ℝ) + 1) ^ 2 / 2) ≤ Real.log (1 + (x.val : ℝ) * x.val) :=
      Real.log_le_log (by positivity) (by nlinarith [sq_nonneg ((x.val : ℝ) - 1)])
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hl
    push_cast at hl
    nlinarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (ZMod m))) => hterm x
  have hz : ∑ x : ZMod m, (n : ℝ) * (Real.log ((x.val : ℝ) + 1) - Real.log 2 / 2) =
      ∑ a ∈ Finset.range m, (n : ℝ) * (Real.log ((a : ℝ) + 1) - Real.log 2 / 2) :=
    sum_zmod_val fun a : ℕ => (n : ℝ) * (Real.log ((a : ℝ) + 1) - Real.log 2 / 2)
  rw [hz, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Real.sum_log_add_one_eq_log_factorial] at hsum
  have hst := Stirling.le_log_factorial_stirling (NeZero.ne m)
  have hlm : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have key : (m : ℝ) * Real.log m - m ≤ Real.log (m.factorial : ℝ) := by linarith
  have := mul_le_mul_of_nonneg_left key hn0
  linarith

theorem cyclic_height_tendsto (n : ℕ) (hn : 0 < n) :
    Filter.Tendsto (fun m : ℕ => (∑ x : ZMod (m + 1), Real.log (1 + (((x.val : ℤ) •
        (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.cast : ℤ → ℝ))ᵀ * ((x.val : ℤ) •
          (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.cast : ℤ → ℝ)).det / 2) /
        ((m + 1 : ℕ) : ℝ) / (n * Real.log ((m + 1 : ℕ) : ℝ))) Filter.atTop (nhds 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : Filter.Tendsto (fun m : ℕ => Real.log ((m + 1 : ℕ) : ℝ)) Filter.atTop
      Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have hc : Filter.Tendsto (fun _ : ℕ => (1 + Real.log 2 / 2 : ℝ)) Filter.atTop
      (nhds (1 + Real.log 2 / 2)) := tendsto_const_nhds
  have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have hlow : Filter.Tendsto (fun m : ℕ => 1 - (1 + Real.log 2 / 2) /
      Real.log ((m + 1 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
    have := h1.sub (hc.div_atTop hl)
    rwa [sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h1 ?_ ?_
  · refine Filter.eventually_atTop.2 ⟨1, fun m hm => ?_⟩
    have hM : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 1)
    have hlogM : 0 < Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pos hM
    have hden : 0 < (n : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := mul_pos hn0 hlogM
    have hge := cyclic_height_ge (m + 1) n
    have hCL := congrArg (fun t => t * ((n : ℝ) * ((m + 1 : ℕ) : ℝ)))
      (div_mul_cancel₀ (1 + Real.log 2 / 2) hlogM.ne')
    rw [le_div_iff₀ hden, le_div_iff₀ (by linarith)]
    nlinarith
  · refine Filter.eventually_atTop.2 ⟨1, fun m hm => ?_⟩
    have hM : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 1)
    have hden : 0 < (n : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := mul_pos hn0 (Real.log_pos hM)
    rw [div_le_one hden]
    exact cyclic_height

theorem determinantalDivisor_fin_one (T : Matrix (Fin 1) (Fin 1) ℤ) (hT : T 0 0 ≠ 0) :
    determinantalDivisor (rationalRank T) T = |T 0 0| := by
  have hT1 : T = T 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hr : rationalRank T = 1 := by
    rw [hT1]
    exact rationalRank_smul_one hT
  rw [hr]
  refine Int.dvd_antisymm (determinantalDivisor_nonneg 1 T) (abs_nonneg _) ?_ ?_
  · have h := determinantalDivisor_dvd 1 T
      (Function.Embedding.refl (Fin 1), Function.Embedding.refl (Fin 1))
    rw [Matrix.det_fin_one] at h
    exact (dvd_abs _ _).2 h
  · refine (abs_dvd _ _).2 (Finset.dvd_gcd fun e _ => ?_)
    have h0 : (T.submatrix e.1 e.2).det = T 0 0 := by
      rw [Matrix.det_fin_one, Matrix.submatrix_apply, Subsingleton.elim (e.1 0) 0,
        Subsingleton.elim (e.2 0) 0]
    exact ⟨1, by rw [h0, mul_one]⟩

def spike (G : Type*) [Group G] [DecidableEq G] (M : ℕ) (x : G) : Matrix (Fin 1) (Fin 1) ℤ :=
  if x = 1 then (M : ℤ) • 1 else 0

theorem spike_defect_sum {G : Type*} [Group G] [Fintype G] [DecidableEq G] {M : ℕ}
    (hM : 0 < M) :
    (3 * (Fintype.card G : ℝ) - 2) * Real.log M ≤
      ∑ x, ∑ y, Real.log (determinantalDivisor
        (rationalRank (spike G M (x * y) - spike G M x - spike G M y))
        (spike G M (x * y) - spike G M x - spike G M y) : ℝ) := by
  have hnn : ∀ x y : G, 0 ≤ Real.log (determinantalDivisor
      (rationalRank (spike G M (x * y) - spike G M x - spike G M y))
      (spike G M (x * y) - spike G M x - spike G M y) : ℝ) :=
    fun x y => Real.log_intCast_nonneg _
  have hval : ∀ x y : G, ((spike G M (x * y) - spike G M x - spike G M y) 0 0 = -(M : ℤ) ∨
      (spike G M (x * y) - spike G M x - spike G M y) 0 0 = M) →
      Real.log (determinantalDivisor
        (rationalRank (spike G M (x * y) - spike G M x - spike G M y))
        (spike G M (x * y) - spike G M x - spike G M y) : ℝ) = Real.log M := by
    intro x y h
    have hne : (spike G M (x * y) - spike G M x - spike G M y) 0 0 ≠ 0 := by
      rcases h with h | h <;> rw [h] <;> omega
    rw [determinantalDivisor_fin_one _ hne, Int.cast_abs, Real.log_abs]
    rcases h with h | h <;> rw [h] <;> simp
  have e1 : ∀ y : G, (spike G M (1 * y) - spike G M 1 - spike G M y) 0 0 = -(M : ℤ) := by
    intro y
    by_cases hy : y = 1 <;> simp [spike, hy, Matrix.natCast_apply]
  have e2 : ∀ x : G, (spike G M (x * 1) - spike G M x - spike G M 1) 0 0 = -(M : ℤ) := by
    intro x
    by_cases hx : x = 1 <;> simp [spike, hx, Matrix.natCast_apply]
  have e3 : ∀ x : G, x ≠ 1 → (spike G M (x * x⁻¹) - spike G M x - spike G M x⁻¹) 0 0 = M := by
    intro x hx
    simp [spike, hx, Matrix.natCast_apply]
  have r1 : ∑ y, Real.log (determinantalDivisor
      (rationalRank (spike G M (1 * y) - spike G M 1 - spike G M y))
      (spike G M (1 * y) - spike G M 1 - spike G M y) : ℝ) =
      Fintype.card G * Real.log M := by
    rw [Finset.sum_congr rfl fun y _ => hval 1 y (Or.inl (e1 y)), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have r2 : ∀ x : G, x ≠ 1 → 2 * Real.log M ≤ ∑ y, Real.log (determinantalDivisor
      (rationalRank (spike G M (x * y) - spike G M x - spike G M y))
      (spike G M (x * y) - spike G M x - spike G M y) : ℝ) := by
    intro x hx
    have hne : (1 : G) ≠ x⁻¹ := fun h => hx (inv_eq_one.1 h.symm)
    calc 2 * Real.log M = Real.log (determinantalDivisor
          (rationalRank (spike G M (x * 1) - spike G M x - spike G M 1))
          (spike G M (x * 1) - spike G M x - spike G M 1) : ℝ) +
        Real.log (determinantalDivisor
          (rationalRank (spike G M (x * x⁻¹) - spike G M x - spike G M x⁻¹))
          (spike G M (x * x⁻¹) - spike G M x - spike G M x⁻¹) : ℝ) := by
          rw [hval x 1 (Or.inl (e2 x)), hval x x⁻¹ (Or.inr (e3 x hx))]
          ring
      _ = ∑ y ∈ {1, x⁻¹}, Real.log (determinantalDivisor
          (rationalRank (spike G M (x * y) - spike G M x - spike G M y))
          (spike G M (x * y) - spike G M x - spike G M y) : ℝ) := by
          rw [Finset.sum_pair hne]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun y _ _ => hnn x y
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), r1]
  have hrest := Finset.sum_le_sum (s := Finset.univ.erase (1 : G))
    fun x hx => r2 x (Finset.ne_of_mem_erase hx)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero),
    Nat.cast_one] at hrest
  linarith

theorem spike_height_sum {G : Type*} [Group G] [Fintype G] [DecidableEq G] (M : ℕ) :
    ∑ x, Real.log (1 + ((spike G M x).map (Int.cast : ℤ → ℝ))ᵀ *
      (spike G M x).map (Int.cast : ℤ → ℝ)).det / 2 = Real.log (1 + (M : ℝ) * M) / 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
  have h0 : ∀ x ∈ Finset.univ.erase (1 : G), Real.log (1 + ((spike G M x).map
      (Int.cast : ℤ → ℝ))ᵀ * (spike G M x).map (Int.cast : ℤ → ℝ)).det / 2 = 0 :=
    fun x hx => by simp [spike, Finset.ne_of_mem_erase hx]
  have h1 : 1 + ((spike G M 1).map (Int.cast : ℤ → ℝ))ᵀ * (spike G M 1).map
      (Int.cast : ℤ → ℝ) = (1 + (M : ℝ) * M) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hs1 : spike G M 1 = (M : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ) := by simp [spike]
    rw [hs1, map_intCast_smul_one, transpose_smul, transpose_one,
      smul_mul_smul_comm, Matrix.mul_one, add_smul, one_smul]
    simp only [Int.cast_natCast]
  rw [Finset.sum_eq_zero h0, add_zero, h1, det_smul, det_one, mul_one, Fintype.card_fin, pow_one]

theorem height_coefficient_three {K : ℝ}
    (hK : ∀ (G : Type) [Group G] [Fintype G] (F : G → Matrix (Fin 1) (Fin 1) ℤ),
      (∑ x, ∑ y, Real.log (determinantalDivisor (rationalRank (F (x * y) - F x - F y))
          (F (x * y) - F x - F y) : ℝ)) / (Fintype.card G : ℝ) ^ 2 ≤
        K * ((∑ x, Real.log (1 + ((F x).map (Int.cast : ℤ → ℝ))ᵀ *
          (F x).map (Int.cast : ℤ → ℝ)).det / 2) / (Fintype.card G : ℝ))) :
    3 ≤ K := by
  refine not_lt.1 fun hlt => ?_
  have hK3 : max K 0 < 3 := max_lt hlt (by norm_num)
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨g, hg⟩ := exists_nat_gt (4 / (6 - 2 * max K 0))
  have hγ : (0 : ℝ) < ((g + 1 : ℕ) : ℝ) := by positivity
  have hc0 : 0 < (6 - 2 * max K 0) * ((g + 1 : ℕ) : ℝ) - 4 := by
    have h1 := (div_lt_iff₀ (by linarith : (0 : ℝ) < 6 - 2 * max K 0)).1 hg
    have h2 : (g : ℝ) < ((g + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self g
    nlinarith [mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < 6 - 2 * max K 0)]
  obtain ⟨t, ht⟩ := exists_nat_gt (max K 0 * ((g + 1 : ℕ) : ℝ) /
    ((6 - 2 * max K 0) * ((g + 1 : ℕ) : ℝ) - 4))
  have hM : 0 < 2 ^ t := pow_pos (by norm_num) t
  have hH := hK (Multiplicative (ZMod (g + 1))) (spike _ (2 ^ t))
  have hlow := spike_defect_sum (G := Multiplicative (ZMod (g + 1))) hM
  rw [spike_height_sum] at hH
  simp only [Fintype.card_multiplicative, ZMod.card] at hH hlow
  set γ : ℝ := ((g + 1 : ℕ) : ℝ)
  have hMc : ((2 ^ t : ℕ) : ℝ) = 2 ^ t := by norm_cast
  have hlogM : Real.log ((2 ^ t : ℕ) : ℝ) = t * Real.log 2 := by rw [hMc, Real.log_pow]
  have hM1 : (1 : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := Nat.one_le_cast.2 hM
  have hlog1 : Real.log (1 + ((2 ^ t : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ)) ≤
      Real.log 2 + 2 * (t * Real.log 2) := by
    have hpos : (0 : ℝ) < ((2 ^ t : ℕ) : ℝ) := by linarith
    calc Real.log (1 + ((2 ^ t : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ))
        ≤ Real.log (2 * (((2 ^ t : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ))) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 2 + 2 * (t * Real.log 2) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hpos.ne' hpos.ne',
            hlogM]
          ring
  have hHs0 : 0 ≤ Real.log (1 + ((2 ^ t : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ)) / 2 :=
    div_nonneg (Real.log_nonneg (by nlinarith)) (by norm_num)
  have hS := (div_le_iff₀ (by positivity : (0 : ℝ) < γ ^ 2)).1 hH
  have hS2 : K * (Real.log (1 + ((2 ^ t : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ)) / 2 / γ) * γ ^ 2 =
      K * (Real.log (1 + ((2 ^ t : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ)) / 2) * γ * (γ / γ) := by ring
  rw [hS2, div_self hγ.ne', mul_one] at hS
  have hS3 : K * (Real.log (1 + ((2 ^ t : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ)) / 2) * γ ≤
      max K 0 * ((Real.log 2 + 2 * (t * Real.log 2)) / 2) * γ :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_max_left _ _) hHs0).trans
      (mul_le_mul_of_nonneg_left (by linarith) hK0)) hγ.le
  rw [hlogM] at hlow
  have h7 : (t : ℝ) * Real.log 2 * ((6 - 2 * max K 0) * γ - 4) ≤
      max K 0 * γ * Real.log 2 := by nlinarith
  have h8 : (t : ℝ) * ((6 - 2 * max K 0) * γ - 4) ≤ max K 0 * γ := by
    refine not_lt.1 fun h => ?_
    have := mul_lt_mul_of_pos_right h hL
    nlinarith
  have h9 := (div_lt_iff₀ hc0).1 ht
  linarith

end P0030Integral
