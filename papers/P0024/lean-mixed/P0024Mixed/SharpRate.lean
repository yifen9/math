module

public import P0024Mixed.Consequences

public section

namespace P0024Mixed

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0157.Statements B0061

universe u

theorem abs_integral_sub_min_le_sharp {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc 0 1))
    (hanti : AntitoneOn b (Set.Icc 0 1)) (h0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b u)
    (h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, b u ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |(∫ u in (0 : ℝ)..s, b u) - min s (∫ u in (0 : ℝ)..1, b u)| ≤
      ∫ u in (0 : ℝ)..1, b u * (1 - b u) := by
  have hII : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Set.Icc 0 1) → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∀ y ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable φ MeasureTheory.volume x y :=
    fun hφ x hx y hy => (hφ.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have hc1 : ContinuousOn (fun u => 1 - b u) (Set.Icc 0 1) := continuousOn_const.sub hb
  have hcb : ContinuousOn (fun u => b u * (1 - b u)) (Set.Icc 0 1) := hb.mul hc1
  have hcc : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) := continuousOn_const
  have hI0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, hs1⟩
  have hcs0 := h0 s hs
  have hcs1 := h1 s hs
  have hA := intervalIntegral.integral_mono_on hs0 ((hII hc1 0 hI0 s hs).const_mul (b s))
    (hII hcb 0 hI0 s hs) fun u hu => by
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hs1⟩
      have hbu := hanti hu' hs hu.2
      have hb1 := h1 u hu'
      nlinarith
  have hB := intervalIntegral.integral_mono_on hs1 ((hII hb s hs 1 hI1).const_mul (1 - b s))
    (hII hcb s hs 1 hI1) fun u hu => by
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.trans hu.1, hu.2⟩
      have hbu := hanti hs hu' hu.1
      have hb0 := h0 u hu'
      nlinarith
  rw [intervalIntegral.integral_const_mul] at hA hB
  have hX0 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hs0 fun u hu =>
    sub_nonneg.mpr (h1 u ⟨hu.1, hu.2.trans hs1⟩)
  have hY0 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hs1 fun u hu =>
    h0 u ⟨hs0.trans hu.1, hu.2⟩
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hII hb 0 hI0 s hs)
    (hII hb s hs 1 hI1)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hII hcb 0 hI0 s hs)
    (hII hcb s hs 1 hI1)
  have hX : ∫ u in (0 : ℝ)..s, (1 - b u) = s - ∫ u in (0 : ℝ)..s, b u := by
    rw [intervalIntegral.integral_sub (hII hcc 0 hI0 s hs) (hII hb 0 hI0 s hs),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  rcases le_total s (∫ u in (0 : ℝ)..1, b u) with hsH | hHs
  · rw [min_eq_left hsH, abs_le]
    have hXY : ∫ u in (0 : ℝ)..s, (1 - b u) ≤ ∫ u in s..1, b u := by linarith
    have hm := mul_le_mul_of_nonneg_left hXY (sub_nonneg.mpr hcs1)
    constructor <;> nlinarith
  · rw [min_eq_right hHs, abs_le]
    have hYX : ∫ u in s..1, b u ≤ ∫ u in (0 : ℝ)..s, (1 - b u) := by linarith
    have hm := mul_le_mul_of_nonneg_left hYX hcs0
    constructor <;> nlinarith

theorem min_sub_normExpRank_le_sharp {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {C : Matrix ι ι K} (hC : IsUnit C) {s t : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (s + t) 1 - normExpRank C s t ≤
      ∫ u in (0 : ℝ)..1, (bernGainVar C u t + gainVar C u t) := by
  have hR := normExpRank_eq_add_integral_meanGain hC s t
  have hR1 := normExpRank_eq_add_integral_meanGain hC 1 t
  rw [normExpRank_one_left] at hR1
  have h := abs_integral_sub_min_le_sharp (b := fun u => meanGain C u t)
    (continuous_meanGain _ t).continuousOn (meanGain_antitoneOn _ ht0 ht1)
    (fun u hu => (meanGain_mem_Icc _ hu.1 hu.2 ht0 ht1).1)
    (fun u hu => (meanGain_mem_Icc _ hu.1 hu.2 ht0 ht1).2) hs0 hs1
  have hc : ∫ u in (0 : ℝ)..1, meanGain C u t = 1 - t := by linarith
  rw [hc] at h
  have hmin : min (s + t) 1 = t + min s (1 - t) := by
    rcases le_total s (1 - t) with h' | h'
    · rw [min_eq_left h', min_eq_left (show s + t ≤ 1 by linarith)]
      ring
    · rw [min_eq_right h', min_eq_right (show 1 ≤ s + t by linarith)]
      ring
  have hl : ∫ u in (0 : ℝ)..1, meanGain C u t * (1 - meanGain C u t) =
      ∫ u in (0 : ℝ)..1, (bernGainVar C u t + gainVar C u t) :=
    intervalIntegral.integral_congr fun u _ => meanGain_mul_one_sub C u t
  rw [hl] at h
  rw [hR, hmin]
  have := neg_abs_le ((∫ u in (0 : ℝ)..s, meanGain C u t) - min s (1 - t))
  linarith

noncomputable def sharpBound (D : ℕ) (n Δ : ℝ) : ℝ :=
  (1 / 2 + D * 2 ^ D) * n ^ (-(1 / (2 * D + 2 : ℝ))) + 12 * Δ ^ ((1 : ℝ) / 3)

noncomputable def sharpConstant (D : ℕ) : ℝ := 17 / 2 * ((D : ℝ) + 1) ^ 2 * 2 ^ D

theorem deficit_le_sharpBound {K : Type*} [Field K] {k : ℕ} {d : Fin k → ℕ} {D : ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K} (hD : 1 ≤ D) (hA : ∀ i, IsUnit (A i))
    (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D) {M : Finset (Fin k)} (hM : ∀ a ∈ M, ¬ IsMonomial (A a))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {n : ℕ} (hn1 : 1 ≤ n) (h3n : 3 * n ≤ M.card)
    (hn : (2 : ℝ) ^ (2 * D + 2) ≤ n) {S : Finset (Fin k)} (hSM : S ⊆ M) (hS : S.card = 3 * n)
    (hSmin : B0157.integralRank A t S =
      B0157.minOfCard (B0157.integralRank A t) M (3 * n)) :
    (∀ S' : Finset (Fin k), S ⊆ S' → ∀ s, 0 ≤ s → s ≤ 1 →
      min (s + t) 1 - normExpRank (B0157.subKron A S') s t ≤
        sharpBound D n (B0157.minOfCard (B0157.integralRank A t) M (3 * n) -
          B0157.minOfCard (B0157.integralRank A t) M n)) ∧
      B0157.integralMin t - B0157.minOfCard (B0157.integralRank A t) M (3 * n) ≤
        sharpBound D n (B0157.minOfCard (B0157.integralRank A t) M (3 * n) -
          B0157.minOfCard (B0157.integralRank A t) M n) := by
  have hd1 : ∀ i, 1 ≤ d i := fun i => (hd i).1
  obtain ⟨T, hTS, hT⟩ :=
    B0157.exists_subset_integral_gainVar_le hD hA hd hM ht0 ht1 hn1 h3n hn hSM hS hSmin
  have := B0157.nonempty_subKron_index hd1 T
  have hpt : ∀ S' : Finset (Fin k), S ⊆ S' → ∀ s, 0 ≤ s → s ≤ 1 →
      min (s + t) 1 - normExpRank (B0157.subKron A S') s t ≤
        sharpBound D n (B0157.minOfCard (B0157.integralRank A t) M (3 * n) -
          B0157.minOfCard (B0157.integralRank A t) M n) := by
    intro S' hSS' s hs0 hs1
    have h1 := B0157.normExpRank_subKron_mono hA hd1 (hTS.trans hSS') hs0 hs1 ht0 ht1
    have h2 := min_sub_normExpRank_le_sharp (B0157.subKron_isUnit hA T) hs0 hs1 ht0 ht1
    unfold sharpBound
    linarith
  refine ⟨hpt, ?_⟩
  have hsub : B0157.integralMin t - B0157.integralRank A t S =
      ∫ s in (0 : ℝ)..1, (min (s + t) 1 - normExpRank (B0157.subKron A S) s t) := by
    unfold B0157.integralMin B0157.integralRank
    rw [← intervalIntegral.integral_sub ((B0157.continuous_min_add t).intervalIntegrable 0 1)
      ((continuous_normExpRank _ t).intervalIntegrable 0 1)]
  have hsub' : B0157.integralMin t - B0157.minOfCard (B0157.integralRank A t) M (3 * n) =
      ∫ s in (0 : ℝ)..1, (min (s + t) 1 - normExpRank (B0157.subKron A S) s t) := by
    rw [← hSmin, hsub]
  rw [hsub']
  have h :=intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (((B0157.continuous_min_add t).sub
      (continuous_normExpRank (B0157.subKron A S) t)).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1) (fun s hs => hpt S (subset_refl S) s hs.1 hs.2)
  simpa using h

theorem sharpConstant_pos (D : ℕ) : 0 < sharpConstant D := by
  unfold sharpConstant
  positivity

theorem sharpConstant_ge (D : ℕ) : 4 * (D : ℝ) + 4 ≤ sharpConstant D := by
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h2D : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have h1 : (D : ℝ) + 1 ≤ (D + 1) ^ 2 := by nlinarith
  have h3 : (0 : ℝ) ≤ (D + 1) ^ 2 := by positivity
  unfold sharpConstant
  nlinarith [mul_nonneg h3 (sub_nonneg.mpr h2D)]

theorem sharpConstant_sq {D : ℕ} (hD : 2 ≤ D) : 32 * 12 ^ 3 ≤ sharpConstant D ^ 2 := by
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have h2D : (4 : ℝ) ≤ 2 ^ D := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
  have h1 : (9 : ℝ) ≤ (D + 1) ^ 2 := by nlinarith
  have h3 : (306 : ℝ) ≤ sharpConstant D := by
    unfold sharpConstant
    nlinarith [mul_le_mul h1 h2D (by norm_num) (by positivity)]
  nlinarith

theorem sharpBound_le_of_drop {D : ℕ} (hD : 2 ≤ D) {h L i : ℕ} (hh : 2 * D + 2 ≤ h)
    (hL1 : 2 * h ≤ L) (hL2 : L ≤ 2 * h + 1) (hi : h ≤ i) {X Δ : ℝ}
    (hX : X ≤ 2 * sharpConstant D / Real.sqrt L) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 2 * X / L) :
    sharpBound D ((3 : ℝ) ^ i) Δ ≤ sharpConstant D / Real.sqrt L := by
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h2D : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have hCpos := sharpConstant_pos D
  have hCsq := sharpConstant_sq hD
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
  have hsLh : Real.sqrt L ≤ 2 * h := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (L : ℝ) ≤ 2 * h + 1 := by exact_mod_cast hL2
    nlinarith
  have hA : (1 / 2 + D * 2 ^ D) * ((3 : ℝ) ^ i) ^ (-(1 / (2 * D + 2 : ℝ))) ≤
      sharpConstant D / (2 * Real.sqrt L) := by
    have hp := B0157.pow_rpow_neg_le (D := D) i
    have hi' : (h : ℝ) ≤ i := by exact_mod_cast hi
    have hcD : (0 : ℝ) < 2 * D + 2 := by positivity
    have h1 : 1 / (1 + i / (2 * D + 2 : ℝ)) ≤ (2 * D + 2) / h := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have e : (2 * D + 2 : ℝ) * (1 + i / (2 * D + 2)) = 2 * D + 2 + i := by field_simp
      rw [e]
      linarith
    have haD : (1 / 2 + D * 2 ^ D : ℝ) ≤ (D + 1) * 2 ^ D := by nlinarith
    have hη0 : (0 : ℝ) ≤ ((3 : ℝ) ^ i) ^ (-(1 / (2 * D + 2 : ℝ))) := by positivity
    have hη1 : ((3 : ℝ) ^ i) ^ (-(1 / (2 * D + 2 : ℝ))) ≤ (2 * D + 2) / h := hp.trans h1
    have hpos : (0 : ℝ) ≤ (D + 1) ^ 2 * 2 ^ D := by positivity
    calc (1 / 2 + D * 2 ^ D) * ((3 : ℝ) ^ i) ^ (-(1 / (2 * D + 2 : ℝ)))
        ≤ (D + 1) * 2 ^ D * ((2 * D + 2) / h) := mul_le_mul haD hη1 hη0 (by positivity)
      _ = 2 * (D + 1) ^ 2 * 2 ^ D / h := by ring
      _ ≤ sharpConstant D / (2 * Real.sqrt L) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), sharpConstant]
          nlinarith [mul_le_mul_of_nonneg_left hsLh hpos,
            mul_nonneg hpos (by positivity : (0 : ℝ) ≤ h)]
  have hB : 12 * Δ ^ ((1 : ℝ) / 3) ≤ sharpConstant D / (2 * Real.sqrt L) := by
    have hcube : (Δ ^ ((1 : ℝ) / 3)) ^ 3 = Δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ0]
      norm_num
    have hΔle : Δ ≤ 4 * sharpConstant D / (L * Real.sqrt L) := by
      calc Δ ≤ 2 * X / L := hΔ
        _ ≤ 2 * (2 * sharpConstant D / Real.sqrt L) / L := by gcongr
        _ = 4 * sharpConstant D / (L * Real.sqrt L) := by ring
    have hb0 : (0 : ℝ) ≤ sharpConstant D / (2 * Real.sqrt L) := by positivity
    have ha0 : (0 : ℝ) ≤ 12 * Δ ^ ((1 : ℝ) / 3) := by positivity
    rw [← pow_le_pow_iff_left₀ ha0 hb0 (by norm_num : (3 : ℕ) ≠ 0)]
    have e1 : (12 * Δ ^ ((1 : ℝ) / 3)) ^ 3 = 12 ^ 3 * Δ := by
      calc (12 * Δ ^ ((1 : ℝ) / 3)) ^ 3 = 12 ^ 3 * (Δ ^ ((1 : ℝ) / 3)) ^ 3 := by ring
        _ = 12 ^ 3 * Δ := by rw [hcube]
    have e2 : (sharpConstant D / (2 * Real.sqrt L)) ^ 3 =
        sharpConstant D ^ 3 / (8 * (L * Real.sqrt L)) := by
      rw [div_pow, mul_pow, show Real.sqrt L ^ 3 = L * Real.sqrt L by rw [pow_succ, hsq]]
      norm_num
    rw [e1, e2]
    have hLs : 0 < L * Real.sqrt L := by positivity
    calc (12 : ℝ) ^ 3 * Δ ≤ 12 ^ 3 * (4 * sharpConstant D / (L * Real.sqrt L)) := by gcongr
      _ ≤ sharpConstant D ^ 3 / (8 * (L * Real.sqrt L)) := by
          rw [mul_div_assoc', div_le_div_iff₀ hLs (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right hCsq (le_of_lt (mul_pos hCpos hLs))]
  unfold sharpBound
  have e : sharpConstant D / Real.sqrt L =
      sharpConstant D / (2 * Real.sqrt L) + sharpConstant D / (2 * Real.sqrt L) := by ring
  rw [e]
  linarith

theorem small_le_sharpConstant {D L : ℕ} (hL1 : 1 ≤ L) (hL : L < 4 * D + 4) {Y : ℝ}
    (hY : Y ≤ 1) : Y ≤ sharpConstant D / Real.sqrt L := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hsLL : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_left hLpos.le]
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    nlinarith
  have hLC : (L : ℝ) ≤ sharpConstant D := by
    have : (L : ℝ) ≤ 4 * D + 4 := by exact_mod_cast hL.le
    have := sharpConstant_ge D
    linarith
  rw [le_div_iff₀ hsL]
  by_cases hYn : Y ≤ 0
  · nlinarith [sharpConstant_pos D]
  · push Not at hYn
    nlinarith

theorem exists_drop_sharpBound {D : ℕ} (hD : 2 ≤ D) (E : ℕ → ℝ) (Lmax L : ℕ) (hLm : L ≤ Lmax)
    (h0 : ∀ i ≤ Lmax, 0 ≤ E i) (hanti : ∀ i j, i ≤ j → j ≤ Lmax → E j ≤ E i)
    (hL : 4 * D + 4 ≤ L) (hih : E (L / 2) ≤ sharpConstant D / Real.sqrt (L / 2 : ℕ)) :
    ∃ i, L / 2 ≤ i ∧ i + 1 ≤ L ∧ (2 : ℝ) ^ (2 * D + 2) ≤ (3 : ℝ) ^ i ∧
      sharpBound D ((3 : ℝ) ^ i) (E i - E (i + 1)) ≤ sharpConstant D / Real.sqrt L := by
  set h := L / 2 with hh
  have hh1 : 2 * D + 2 ≤ h := by omega
  have hhL : h < L := by omega
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hsh : Real.sqrt L / 2 ≤ Real.sqrt h := by
    rw [div_le_iff₀ (by norm_num), Real.sqrt_le_left (by positivity)]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (L : ℝ) ≤ 2 * h + 1 := by exact_mod_cast (show L ≤ 2 * h + 1 by omega)
    nlinarith
  have hXb : E h ≤ 2 * sharpConstant D / Real.sqrt L := by
    refine hih.trans ?_
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) hsL]
    nlinarith [sharpConstant_pos D]
  obtain ⟨i, hi1, hi2, hi3⟩ := B0157.exists_drop_le E h (L - h - 1)
  have hLh : h + (L - h - 1) + 1 = L := by omega
  rw [hLh] at hi3
  have hcast : ((L - h - 1 + 1 : ℕ) : ℝ) = L - h := by
    rw [show L - h - 1 + 1 = L - h by omega, Nat.cast_sub hhL.le]
  rw [hcast] at hi3
  have hLh' : (L : ℝ) / 2 ≤ L - h := by
    have : (2 * h : ℝ) ≤ L := by exact_mod_cast (show 2 * h ≤ L by omega)
    linarith
  have hEh0 := h0 h (by omega)
  have hEL0 := h0 L hLm
  have hΔ0 : 0 ≤ E i - E (i + 1) := by
    have := hanti i (i + 1) (by omega) (by omega)
    linarith
  have hΔ : E i - E (i + 1) ≤ 2 * E h / L := by
    refine hi3.trans ?_
    have hpos : (0 : ℝ) < L - h := by linarith
    rw [div_le_div_iff₀ hpos hLpos]
    nlinarith
  refine ⟨i, hi1, by omega, ?_,
    sharpBound_le_of_drop hD hh1 (by omega) (by omega) hi1 hXb hΔ0 hΔ⟩
  calc (2 : ℝ) ^ (2 * D + 2) ≤ 3 ^ (2 * D + 2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ 3 ^ i := pow_le_pow_right₀ (by norm_num) (by omega)

theorem sharp_recursion_bound {D : ℕ} (hD : 2 ≤ D) (E : ℕ → ℝ) (Lmax : ℕ)
    (h0 : ∀ i ≤ Lmax, 0 ≤ E i) (h1 : ∀ i ≤ Lmax, E i ≤ 1)
    (hanti : ∀ i j, i ≤ j → j ≤ Lmax → E j ≤ E i)
    (hstep : ∀ i, i + 1 ≤ Lmax → (2 : ℝ) ^ (2 * D + 2) ≤ (3 : ℝ) ^ i →
      E (i + 1) ≤ sharpBound D ((3 : ℝ) ^ i) (E i - E (i + 1))) :
    ∀ L, 1 ≤ L → L ≤ Lmax → E L ≤ sharpConstant D / Real.sqrt L := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro hL1 hLm
  by_cases hsmall : L < 4 * D + 4
  · exact small_le_sharpConstant hL1 hsmall (h1 L hLm)
  · push Not at hsmall
    have hih := ih (L / 2) (by omega) (by omega) (by omega)
    obtain ⟨i, hi1, hi2, hi3, hb⟩ :=
      exists_drop_sharpBound hD E Lmax L hLm h0 hanti hsmall hih
    have hEL : E L ≤ E (i + 1) := hanti (i + 1) L hi2 hLm
    have hs := hstep i (by omega) hi3
    linarith

theorem sharp_deficit_bound {D : ℕ} (hD : 2 ≤ D) (E : ℕ → ℝ) (Lmax : ℕ)
    (h0 : ∀ i ≤ Lmax, 0 ≤ E i) (h1 : ∀ i ≤ Lmax, E i ≤ 1)
    (hanti : ∀ i j, i ≤ j → j ≤ Lmax → E j ≤ E i)
    (hstep : ∀ i, i + 1 ≤ Lmax → (2 : ℝ) ^ (2 * D + 2) ≤ (3 : ℝ) ^ i →
      E (i + 1) ≤ sharpBound D ((3 : ℝ) ^ i) (E i - E (i + 1)))
    {Y : ℝ} (hY1 : Y ≤ 1)
    (hY : ∀ i, i + 1 ≤ Lmax → (2 : ℝ) ^ (2 * D + 2) ≤ (3 : ℝ) ^ i →
      Y ≤ sharpBound D ((3 : ℝ) ^ i) (E i - E (i + 1))) (hL1 : 1 ≤ Lmax) :
    Y ≤ sharpConstant D / Real.sqrt Lmax := by
  by_cases hsmall : Lmax < 4 * D + 4
  · exact small_le_sharpConstant hL1 hsmall hY1
  · push Not at hsmall
    have hih := sharp_recursion_bound hD E Lmax h0 h1 hanti hstep (Lmax / 2) (by omega)
      (by omega)
    obtain ⟨i, hi1, hi2, hi3, hb⟩ :=
      exists_drop_sharpBound hD E Lmax Lmax le_rfl h0 hanti hsmall hih
    have hs := hY i hi2 hi3
    linarith

theorem three_pow_succ_add_one_le {L : ℕ} (hL : 1 ≤ L) : 3 ^ (L + 1) + 1 ≤ 10 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : 3 ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) := by ring
    have e2 : 10 ^ (n + 1) = 10 * 10 ^ n := by ring
    rw [e, e2]
    omega

theorem log_two_add_le_mul_log_ten {m L : ℕ} (hL1 : 1 ≤ L) (hm : m < 3 ^ (L + 1)) :
    Real.log (2 + m) ≤ L * Real.log 10 := by
  have h1 : 2 + m ≤ 10 ^ L := by
    have := three_pow_succ_add_one_le hL1
    omega
  have h2 : (2 + m : ℝ) ≤ (10 : ℝ) ^ L := by exact_mod_cast h1
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h2

theorem log_ten_le : Real.log 10 ≤ 23105 / 10000 := by
  have h : (10 : ℝ) ^ 3 ≤ 2 ^ 10 := by norm_num
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h'
  have h2 := Real.log_two_lt_d9
  push_cast at h'
  linarith

theorem sharpConstant_sq_mul_log_le {D L m : ℕ} (hL1 : 1 ≤ L) (hm : m < 3 ^ (L + 1)) :
    sharpConstant D ^ 2 * Real.log (2 + m) ≤ (13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D) ^ 2 * L := by
  have hlog := log_two_add_le_mul_log_ten hL1 hm
  have h10 := log_ten_le
  have hLpos : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hAs : 0 ≤ (((D : ℝ) + 1) ^ 2 * 2 ^ D) ^ 2 := sq_nonneg _
  have k1 := mul_le_mul_of_nonneg_left hlog hAs
  have k2 := mul_le_mul_of_nonneg_left h10 (mul_nonneg hAs hLpos)
  have k3 : 0 ≤ (((D : ℝ) + 1) ^ 2 * 2 ^ D) ^ 2 * L := mul_nonneg hAs hLpos
  unfold sharpConstant
  linarith

theorem thm_mixed_rank_sharp (D : ℕ) (K : Type u) [Field K] (k : ℕ) (d : Fin k → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ min a b - bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) /
        ((∏ i, d i : ℕ) : ℝ) ∧
      min a b - bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) /
          ((∏ i, d i : ℕ) : ℝ) ≤
        13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) := by
  classical
  have hd1 : ∀ i, 1 ≤ d i := fun i => (hd i).1
  have hN : 0 < ∏ i, d i := Finset.prod_pos fun i _ => hd1 i
  rw [B0157.deficit_eq (kronProd A) hN a b]
  have hs0 : 0 ≤ 1 - a := by linarith
  have hs1 : 1 - a ≤ 1 := by linarith
  refine ⟨sub_nonneg.mpr (normExpRank_le_min _ hs0 hs1 hb0 hb1), ?_⟩
  set M := univ.filter fun i => ¬ IsMonomial (A i) with hMdef
  have hm : nonMonomialCount A = M.card := by
    rw [nonMonomialCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hm]
  have hRB : normExpRank (B0157.subKron A M) (1 - a) b ≤ normExpRank (kronProd A) (1 - a) b := by
    rw [B0157.normExpRank_kronProd]
    exact B0157.normExpRank_subKron_mono hA hd1 (subset_univ M) hs0 hs1 hb0 hb1
  have hR0 := B0157.normExpRank_nonneg (B0157.subKron A M) hs0 hs1 hb0 hb1
  have hY1 : min ((1 - a) + b) 1 - normExpRank (B0157.subKron A M) (1 - a) b ≤ 1 := by
    have := min_le_right ((1 - a) + b) (1 : ℝ)
    linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h2D : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have hD1sq : (1 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
  have hA1 : (1 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 * 2 ^ D := one_le_mul_of_one_le_of_one_le hD1sq h2D
  have hlogpos : 0 < Real.log (2 + M.card) := by
    apply Real.log_pos
    have : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
    linarith
  have hsqrtpos := Real.sqrt_pos.mpr hlogpos
  by_cases hm3 : M.card < 3
  · have hlog : Real.log (2 + M.card) ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + M.card by positivity)
      have : (M.card : ℝ) ≤ 2 := by exact_mod_cast (show M.card ≤ 2 by omega)
      linarith
    have hsq : Real.sqrt (Real.log (2 + M.card)) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have : 1 ≤ 13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + M.card)) := by
      rw [le_div_iff₀ hsqrtpos]
      linarith
    linarith
  · push Not at hm3
    obtain ⟨a₀, ha₀⟩ : M.Nonempty := card_pos.mp (by omega)
    have hD : 2 ≤ D := by
      have h2 := two_le_of_not_isMonomial (hA a₀) (mem_filter.mp ha₀).2
      have := (hd a₀).2
      omega
    have hD1 : 1 ≤ D := by omega
    set L := Nat.log 3 M.card with hL
    have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by simpa using hm3)
    have hLm : 3 ^ L ≤ M.card := Nat.pow_log_le_self 3 (by omega)
    have hLm' : M.card < 3 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hφmono := B0157.integralRank_mono hA hd1 hb0 hb1
    have hpow : ∀ i ≤ L, 3 ^ i ≤ M.card := fun i hi =>
      (Nat.pow_le_pow_right (by norm_num) hi).trans hLm
    set E : ℕ → ℝ := fun i =>
      B0157.integralMin b - B0157.minOfCard (B0157.integralRank A b) M (3 ^ i) with hE
    have h0 : ∀ i ≤ L, 0 ≤ E i := by
      intro i hi
      obtain ⟨S, -, -, hSeq⟩ := B0157.exists_minOfCard_eq (B0157.integralRank A b) M (hpow i hi)
      have := B0157.integralRank_le_integralMin A hb0 hb1 S
      simp only [hE]
      rw [← hSeq]
      linarith
    have h1 : ∀ i ≤ L, E i ≤ 1 := by
      intro i hi
      obtain ⟨S, -, -, hSeq⟩ := B0157.exists_minOfCard_eq (B0157.integralRank A b) M (hpow i hi)
      have := B0157.integralRank_nonneg A hb0 hb1 S
      have := B0157.integralMin_le_one b
      simp only [hE]
      rw [← hSeq]
      linarith
    have hanti : ∀ i j, i ≤ j → j ≤ L → E j ≤ E i := by
      intro i j hij hj
      have := B0157.minOfCard_mono M hφmono (Nat.pow_le_pow_right (by norm_num) hij) (hpow j hj)
      simp only [hE]
      linarith
    have hlevel : ∀ i, i + 1 ≤ L → (2 : ℝ) ^ (2 * D + 2) ≤ (3 : ℝ) ^ i →
        E (i + 1) ≤ sharpBound D ((3 : ℝ) ^ i) (E i - E (i + 1)) ∧
          min ((1 - a) + b) 1 - normExpRank (B0157.subKron A M) (1 - a) b ≤
            sharpBound D ((3 : ℝ) ^ i) (E i - E (i + 1)) := by
      intro i hi hi3
      obtain ⟨S, hSM, hScard, hSeq⟩ :=
        B0157.exists_minOfCard_eq (B0157.integralRank A b) M (hpow (i + 1) hi)
      have hlev : B0157.minOfCard (B0157.integralRank A b) M (3 ^ (i + 1)) =
          B0157.minOfCard (B0157.integralRank A b) M (3 * 3 ^ i) := by rw [pow_succ']
      have hcast : ((3 ^ i : ℕ) : ℝ) = (3 : ℝ) ^ i := by push_cast; ring
      have h3n : 3 * 3 ^ i ≤ M.card := by rw [← pow_succ']; exact hpow (i + 1) hi
      have hS3 : S.card = 3 * 3 ^ i := by rw [hScard, pow_succ']
      have hn : (2 : ℝ) ^ (2 * D + 2) ≤ ((3 ^ i : ℕ) : ℝ) := by rw [hcast]; exact hi3
      have hdef := deficit_le_sharpBound hD1 hA hd (M := M) (fun a ha => (mem_filter.mp ha).2)
        hb0 hb1 (Nat.one_le_pow _ _ (by norm_num)) h3n hn hSM hS3 (hSeq.trans hlev)
      rw [hcast] at hdef
      have eΔ : E i - E (i + 1) = B0157.minOfCard (B0157.integralRank A b) M (3 * 3 ^ i) -
          B0157.minOfCard (B0157.integralRank A b) M (3 ^ i) := by
        simp only [hE]
        rw [hlev]
        ring
      have eE : E (i + 1) =
          B0157.integralMin b - B0157.minOfCard (B0157.integralRank A b) M (3 * 3 ^ i) := by
        simp only [hE]
        rw [hlev]
      rw [eΔ, eE]
      exact ⟨hdef.2, hdef.1 M hSM (1 - a) hs0 hs1⟩
    have hY := sharp_deficit_bound hD E L h0 h1 hanti (fun i hi hi3 => (hlevel i hi hi3).1) hY1
      (fun i hi hi3 => (hlevel i hi hi3).2) hL1
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
    have hfin : sharpConstant D / Real.sqrt L ≤
        13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + M.card)) := by
      rw [div_le_div_iff₀ hsL hsqrtpos]
      have hl : 0 ≤ sharpConstant D * Real.sqrt (Real.log (2 + M.card)) :=
        mul_nonneg (sharpConstant_pos D).le (Real.sqrt_nonneg _)
      have hr : 0 ≤ 13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D * Real.sqrt L := by positivity
      rw [← pow_le_pow_iff_left₀ hl hr two_ne_zero, mul_pow, mul_pow,
        Real.sq_sqrt hlogpos.le, Real.sq_sqrt hLpos.le]
      exact sharpConstant_sq_mul_log_le hL1 hLm'
    linarith

theorem cor_power_rate_sharp {K : Type u} [Field K] {d : ℕ} {A : Matrix (Fin d) (Fin d) K}
    (hA : IsUnit A) (hA' : ¬ IsMonomial A) (k : ℕ) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ min a b - bernoulliAvg a b (fun I J => (subRank (kronPow A k) I J : ℝ)) / (d : ℝ) ^ k ∧
      min a b - bernoulliAvg a b (fun I J => (subRank (kronPow A k) I J : ℝ)) / (d : ℝ) ^ k ≤
        13 * ((d : ℝ) + 1) ^ 2 * 2 ^ d / Real.sqrt (Real.log (2 + k)) := by
  have hd2 := two_le_of_not_isMonomial hA hA'
  have hN : 0 < ∏ _i : Fin k, d := Finset.prod_pos fun _ _ => by omega
  have hP : 0 < d ^ k := pow_pos (by omega) k
  have h : 0 ≤ min a b - bernoulliAvg a b
        (fun I J => (subRank (kronProd fun _ : Fin k => A) I J : ℝ)) /
          ((∏ _i : Fin k, d : ℕ) : ℝ) ∧
      min a b - bernoulliAvg a b
          (fun I J => (subRank (kronProd fun _ : Fin k => A) I J : ℝ)) /
            ((∏ _i : Fin k, d : ℕ) : ℝ) ≤
        13 * ((d : ℝ) + 1) ^ 2 * 2 ^ d /
          Real.sqrt (Real.log (2 + nonMonomialCount fun _ : Fin k => A)) :=
    thm_mixed_rank_sharp d K k (fun _ => d) (fun _ => A) (fun _ => ⟨by omega, le_rfl⟩)
      (fun _ => hA) a b ha0 ha1 hb0 hb1
  rw [nonMonomialCount_const hA' k, B0157.deficit_eq _ hN, normExpRank_kronProd_const,
    ← B0157.deficit_eq _ hP, Nat.cast_pow] at h
  exact h

theorem cor_power_profile_sharp {K : Type u} [Field K] {d : ℕ} {A : Matrix (Fin d) (Fin d) K}
    (hA : IsUnit A) (hA' : ¬ IsMonomial A) (k : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ min (s + t) 1 - kronNormRank A k s t ∧
      min (s + t) 1 - kronNormRank A k s t ≤
        13 * ((d : ℝ) + 1) ^ 2 * 2 ^ d / Real.sqrt (Real.log (2 + k)) := by
  have hd2 := two_le_of_not_isMonomial hA hA'
  have hP : 0 < d ^ k := pow_pos (by omega) k
  have h := cor_power_rate_sharp hA hA' k (a := 1 - s) (b := t) (by linarith) (by linarith) ht0 ht1
  rw [← Nat.cast_pow, B0157.deficit_eq _ hP, sub_sub_cancel,
    ← kronNormRank_eq_normExpRank] at h
  exact h

end P0024Mixed
