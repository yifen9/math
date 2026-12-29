module

public import P0045.Theorems
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace P0045

open B0113 Finset Filter Asymptotics Topology

noncomputable def leastCoordinates (R h r : ℕ) : ℕ := sInf {N | Feasible R h r N}

theorem cor_closed_form {R : ℕ} (hR : 2 ≤ R) (h r : ℕ) :
    IsLeast {N | Feasible R h r N} (leastCoordinates R h r) ∧
      max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) ≤
        (Nat.clog 2 (leastCoordinates R h r) : ℝ) + 1 ∧
      (Nat.clog 2 (leastCoordinates R h r) : ℝ) + 1 ≤ (180000 * 2 ^ (R - 1) + 1) *
        max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) := by
  obtain ⟨n, hn, hlo, hhi⟩ := least_coordinates_closed_of_upper hR fun _ hg => batch_upper hR hg
  have e : leastCoordinates R h r = n := hn.csInf_eq
  rw [e]
  exact ⟨hn, hlo, hhi⟩

theorem leastCoordinates_ge {R : ℕ} (hR : 2 ≤ R) (h r : ℕ) :
    2 * (h + r) + 1 ≤ leastCoordinates R h r := by
  have hf : Feasible R h r (leastCoordinates R h r) := (cor_closed_form hR h r).1.1
  obtain ⟨f, -, hrob⟩ := hf
  have := card_le_of_dependsOn (dependsOn_univ f) hrob
  rwa [card_univ, Fintype.card_fin] at this

theorem logb_le_clog (n : ℕ) : Real.logb 2 n ≤ Nat.clog 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.logb_zero]
    positivity
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hn), Real.rpow_natCast]
  exact_mod_cast Nat.le_pow_clog (by norm_num) n

theorem clog_le_logb_add_one {n : ℕ} (hn : 1 ≤ n) : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have hlt := Nat.pow_pred_clog_lt_self 2 h1
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have key : ((Nat.clog 2 n).pred : ℝ) < Real.logb 2 n := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hn0, Real.rpow_natCast]
      exact_mod_cast hlt
    have e : ((Nat.clog 2 n).pred : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.pred_eq_sub_one, Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  · have e : n = 1 := by omega
    subst e
    simp [Nat.clog_one_right]

theorem logb_succ_le_clog_add_one (n : ℕ) : Real.logb 2 (n + 1) ≤ Nat.clog 2 n + 1 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
  have e : ((Nat.clog 2 n : ℝ) + 1) = ((Nat.clog 2 n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e, Real.rpow_natCast, pow_succ]
  have h2 : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by norm_num) n
  have h1 : (1 : ℝ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast Nat.one_le_two_pow
  linarith

theorem one_le_logb_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
  exact hx

theorem cor_log_scale {R : ℕ} (hR : 2 ≤ R) (h r : ℕ) :
    max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) ≤
        3 * Real.logb 2 (leastCoordinates R h r + 1) ∧
      Real.logb 2 (leastCoordinates R h r + 1) ≤ (180000 * 2 ^ (R - 1) + 1) *
        max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) := by
  obtain ⟨-, hlo, hhi⟩ := cor_closed_form hR h r
  have hn1 : 1 ≤ leastCoordinates R h r := le_trans (by omega) (leastCoordinates_ge hR h r)
  set n := leastCoordinates R h r
  set M := max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1)))
  have hc := clog_le_logb_add_one hn1
  have hs := logb_succ_le_clog_add_one n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmono : Real.logb 2 n ≤ Real.logb 2 (n + 1) :=
    Real.logb_le_logb_of_le (by norm_num) hn0 (by linarith)
  have hone : 1 ≤ Real.logb 2 (n + 1) :=
    one_le_logb_of_two_le (by have : (1 : ℝ) ≤ n := (by exact_mod_cast hn1); linarith)
  exact ⟨by linarith, hs.trans hhi⟩

theorem exponent_pos {R : ℕ} (hR : 2 ≤ R) :
    0 < (1 : ℝ) / ((R : ℝ) - 1) ∧ (1 : ℝ) / ((R : ℝ) - 1) ≤ 1 := by
  have h2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  refine ⟨div_pos one_pos (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

theorem cor_log_bounds {R : ℕ} (hR : 2 ≤ R) {h r : ℕ} (hs : 2 ≤ h + r) :
    max (Real.logb 2 (h + r)) ((h : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) ≤
        3 * Real.logb 2 (leastCoordinates R h r) ∧
      Real.logb 2 (leastCoordinates R h r) ≤ 3 * (180000 * 2 ^ (R - 1) + 1) *
        max (Real.logb 2 (h + r)) ((h : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) := by
  obtain ⟨-, hlo, hhi⟩ := cor_closed_form hR h r
  have hn5 := leastCoordinates_ge hR h r
  set n := leastCoordinates R h r
  obtain ⟨ha0, ha1⟩ := exponent_pos hR
  set a := (1 : ℝ) / ((R : ℝ) - 1)
  set M := max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ a)
  set X := max (Real.logb 2 (h + r)) ((h : ℝ) ^ a)
  set K : ℝ := 180000 * 2 ^ (R - 1) + 1
  have hsR : (2 : ℝ) ≤ (h : ℝ) + r := by exact_mod_cast hs
  have hlogs : 1 ≤ Real.logb 2 ((h : ℝ) + r) := one_le_logb_of_two_le hsR
  have hX1 : 1 ≤ X := hlogs.trans (le_max_left _ _)
  have hXM : X ≤ M := by
    refine max_le_max ?_ ?_
    · exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    · exact Real.rpow_le_rpow (by positivity) (by linarith) ha0.le
  have hMX : M ≤ 3 * X := by
    refine max_le ?_ ?_
    · have hcube : (h : ℝ) + 2 * r + 2 ≤ ((h : ℝ) + r) ^ 3 := by
        have hh0 : (0 : ℝ) ≤ h := by positivity
        have hsq : (4 : ℝ) ≤ ((h : ℝ) + r) * ((h : ℝ) + r) := by nlinarith
        have hcub : 4 * ((h : ℝ) + r) ≤ ((h : ℝ) + r) ^ 3 := by
          nlinarith [mul_le_mul_of_nonneg_right hsq (show (0 : ℝ) ≤ (h : ℝ) + r by linarith)]
        linarith
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hcube
      rw [Real.logb_pow] at this
      push_cast at this
      linarith [le_max_left (Real.logb 2 ((h : ℝ) + r)) ((h : ℝ) ^ a)]
    · rcases Nat.eq_zero_or_pos h with h0 | hpos
      · rw [h0, Nat.cast_zero, zero_add, Real.one_rpow]
        linarith
      · have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hpos
        have hstep : ((h : ℝ) + 1) ^ a ≤ (2 * (h : ℝ)) ^ a :=
          Real.rpow_le_rpow (by positivity) (by linarith) ha0.le
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hstep
        have h2a : (2 : ℝ) ^ a ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) ha1
        have hha : (0 : ℝ) ≤ (h : ℝ) ^ a := by positivity
        have hhX : (h : ℝ) ^ a ≤ X := le_max_right _ _
        nlinarith
  have hn1 : 1 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hlogn : 1 ≤ Real.logb 2 n := one_le_logb_of_two_le hn2
  have hc := clog_le_logb_add_one hn1
  have hc' := logb_le_clog n
  have hK : (0 : ℝ) ≤ K := by positivity
  refine ⟨by linarith, ?_⟩
  have hKM : K * M ≤ K * (3 * X) := mul_le_mul_of_nonneg_left hMX hK
  linarith

theorem isTheta_of_bounds {α : Type} {l : Filter α} {f g : α → ℝ} (a b : ℝ)
    (hb : ∀ᶠ x in l, 0 ≤ f x ∧ 0 ≤ g x ∧ g x ≤ a * f x ∧ f x ≤ b * g x) : f =Θ[l] g := by
  refine IsBigO.antisymm (IsBigO.of_bound b (hb.mono fun x hx => ?_))
    (IsBigO.of_bound a (hb.mono fun x hx => ?_))
  · rw [Real.norm_of_nonneg hx.1, Real.norm_of_nonneg hx.2.1]
    exact hx.2.2.2
  · rw [Real.norm_of_nonneg hx.1, Real.norm_of_nonneg hx.2.1]
    exact hx.2.2.1

theorem cor_log_theta {R : ℕ} (hR : 2 ≤ R) :
    (fun p : ℕ × ℕ => Real.logb 2 (leastCoordinates R p.1 p.2))
      =Θ[atTop.comap fun p => p.1 + p.2]
      fun p => max (Real.logb 2 ((p.1 : ℝ) + p.2)) ((p.1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) := by
  refine isTheta_of_bounds 3 (3 * (180000 * 2 ^ (R - 1) + 1)) ?_
  refine eventually_comap.2 ((eventually_ge_atTop 2).mono fun s hs p hp => ?_)
  subst hp
  obtain ⟨hlo, hhi⟩ := cor_log_bounds hR hs
  have hsR : (2 : ℝ) ≤ (p.1 : ℝ) + p.2 := by exact_mod_cast hs
  have hX := (one_le_logb_of_two_le hsR).trans (le_max_left _
    ((p.1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))))
  refine ⟨by linarith, by linarith, hlo, hhi⟩

theorem log_theta_fixed_aux {R : ℕ} (hR : 2 ≤ R) (r : ℕ) {a : ℝ}
    (ha : a = (1 : ℝ) / ((R : ℝ) - 1)) :
    (fun h : ℕ => Real.logb 2 (leastCoordinates R h r)) =Θ[atTop] fun h : ℕ => (h : ℝ) ^ a := by
  obtain ⟨ha0, ha1⟩ := exponent_pos hR
  rw [← ha] at ha0 ha1
  have hk : Tendsto (fun h : ℕ => (h, r)) atTop (atTop.comap fun p : ℕ × ℕ => p.1 + p.2) :=
    tendsto_comap_iff.2
      (tendsto_atTop_mono (fun n => show n ≤ n + r from Nat.le_add_right n r) tendsto_id)
  refine ((cor_log_theta hR).comp_tendsto hk).trans ?_
  rw [← ha]
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine isTheta_of_bounds 1 (2 / (a * Real.log 2) + 1)
    ((eventually_ge_atTop (max r 2)).mono fun h hh => ?_)
  dsimp only [Function.comp_apply]
  have hrh : r ≤ h := le_trans (le_max_left _ _) hh
  have h2 : 2 ≤ h := le_trans (le_max_right _ _) hh
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hrR : (r : ℝ) ≤ h := by exact_mod_cast hrh
  have hy : (0 : ℝ) ≤ (h : ℝ) ^ a := by positivity
  have hlog : Real.log ((h : ℝ) + r) ≤ ((h : ℝ) + r) ^ a / a :=
    Real.log_le_rpow_div (by positivity) ha0
  have hpow : ((h : ℝ) + r) ^ a ≤ 2 * (h : ℝ) ^ a := by
    have h1 : ((h : ℝ) + r) ^ a ≤ (2 * (h : ℝ)) ^ a :=
      Real.rpow_le_rpow (by positivity) (by linarith) ha0.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
    have h2a : (2 : ℝ) ^ a ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) ha1
    nlinarith
  have hlog' : Real.log ((h : ℝ) + r) ≤ 2 * (h : ℝ) ^ a / a :=
    hlog.trans (div_le_div_of_nonneg_right hpow ha0.le)
  have hb1 : Real.logb 2 ((h : ℝ) + r) ≤ 2 / (a * Real.log 2) * (h : ℝ) ^ a := by
    rw [← Real.log_div_log, div_le_iff₀ hL]
    have e : 2 / (a * Real.log 2) * (h : ℝ) ^ a * Real.log 2 = 2 * (h : ℝ) ^ a / a := by
      field_simp
    rw [e]
    exact hlog'
  have hc0 : 0 ≤ 2 / (a * Real.log 2) * (h : ℝ) ^ a :=
    mul_nonneg (div_nonneg (by norm_num) (mul_pos ha0 hL).le) hy
  have hlogs : 0 ≤ Real.logb 2 ((h : ℝ) + r) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  refine ⟨le_max_of_le_right hy, hy, by rw [one_mul]; exact le_max_right _ _, ?_⟩
  rw [add_mul, one_mul]
  exact max_le (by linarith) (by linarith)

theorem cor_log_theta_fixed {R : ℕ} (hR : 2 ≤ R) (r : ℕ) :
    (fun h : ℕ => Real.logb 2 (leastCoordinates R h r)) =Θ[atTop]
      fun h : ℕ => (h : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1)) :=
  log_theta_fixed_aux hR r rfl

theorem cor_log_theta_three (r : ℕ) :
    (fun h : ℕ => Real.logb 2 (leastCoordinates 3 h r)) =Θ[atTop]
      fun h : ℕ => (h : ℝ) ^ ((1 : ℝ) / 2) :=
  log_theta_fixed_aux (by norm_num) r (by norm_num)

theorem cor_log_theta_four (r : ℕ) :
    (fun h : ℕ => Real.logb 2 (leastCoordinates 4 h r)) =Θ[atTop]
      fun h : ℕ => (h : ℝ) ^ ((1 : ℝ) / 3) :=
  log_theta_fixed_aux (by norm_num) r (by norm_num)

theorem cor_log_theta_five (r : ℕ) :
    (fun h : ℕ => Real.logb 2 (leastCoordinates 5 h r)) =Θ[atTop]
      fun h : ℕ => (h : ℝ) ^ ((1 : ℝ) / 4) :=
  log_theta_fixed_aux (by norm_num) r (by norm_num)

theorem pow_clog_le_two_mul {x : ℕ} (hx : 2 ≤ x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  have h1 := Nat.pow_pred_clog_lt_self 2 (show 1 < x by omega)
  have h2 : 0 < Nat.clog 2 x := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 x = k + 1 := ⟨Nat.clog 2 x - 1, by omega⟩
  rw [hk] at h1 ⊢
  simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel] at h1
  rw [pow_succ]
  omega

theorem cor_polynomial_size (h r : ℕ) :
    ∃ N, N ≤ (h + 2 * r + 1) * 2 ^ (64 * (2 ^ 27 + 2 ^ 20)) *
        (2 * (h + 2 * r + 2)) ^ (2 ^ 27 + 2 ^ 20) ∧
      Feasible ((h + (64 + Nat.clog 2 (h + 2 * r + 2)) - 1) /
          (64 + Nat.clog 2 (h + 2 * r + 2)) + 1) h r N := by
  obtain ⟨N, hN, hf⟩ :=
    many_batch_upper (h := h) (r := r) (t := 64 + Nat.clog 2 (h + 2 * r + 2)) le_rfl
  refine ⟨N, hN.trans ?_, hf⟩
  have hcle : 2 ^ Nat.clog 2 (h + 2 * r + 2) ≤ 2 * (h + 2 * r + 2) :=
    pow_clog_le_two_mul (by omega)
  generalize Nat.clog 2 (h + 2 * r + 2) = c at hcle ⊢
  generalize 2 ^ 27 + 2 ^ 20 = d
  rw [show d * (64 + c) = 64 * d + c * d by ring, pow_add, pow_mul 2 c d, ← mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcle d)

theorem cor_batches_for_polynomial_size {R h r N : ℕ} {c : ℝ}
    (hf : Feasible R h r N) (hN : (N : ℝ) ≤ ((h : ℝ) + r + 1) ^ c) :
    h + 1 ≤ (⌈c * Real.logb 2 ((h : ℝ) + r + 1)⌉₊ + 1) ^ (R - 1) ∧
      (1 ≤ ⌈c * Real.logb 2 ((h : ℝ) + r + 1)⌉₊ →
        Real.log (h + 1) / Real.log (⌈c * Real.logb 2 ((h : ℝ) + r + 1)⌉₊ + 1) ≤
          ((R - 1 : ℕ) : ℝ)) := by
  set L := ⌈c * Real.logb 2 ((h : ℝ) + r + 1)⌉₊
  have hx : (0 : ℝ) < (h : ℝ) + r + 1 := by positivity
  have hNL : N ≤ 2 ^ L := by
    have e : ((h : ℝ) + r + 1) ^ c = (2 : ℝ) ^ (Real.logb 2 ((h : ℝ) + r + 1) * c) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx]
    have hle : (2 : ℝ) ^ (Real.logb 2 ((h : ℝ) + r + 1) * c) ≤ (2 : ℝ) ^ (L : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [mul_comm]; exact Nat.le_ceil _)
    rw [Real.rpow_natCast] at hle
    rw [e] at hN
    have : (N : ℝ) ≤ (2 : ℝ) ^ L := hN.trans hle
    exact_mod_cast this
  obtain ⟨f, hb, hrob⟩ := hf
  have hmain : h + 1 ≤ (L + 1) ^ (R - 1) :=
    batch_coordinate_lower_bound (Ω := Fin N) (by rw [Fintype.card_fin]; exact hNL) (R - 1)
      h r f hrob hb
  refine ⟨hmain, fun hL1 => ?_⟩
  have hL2 : (1 : ℝ) < (L : ℝ) + 1 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    linarith
  have hlogL : 0 < Real.log ((L : ℝ) + 1) := Real.log_pos hL2
  rw [div_le_iff₀ hlogL]
  have hcast : ((h : ℝ) + 1) ≤ ((L : ℝ) + 1) ^ (R - 1) := by exact_mod_cast hmain
  have := Real.log_le_log (by positivity) hcast
  rwa [Real.log_pow] at this

theorem exponent_eq_ceil {R h r g : ℕ} (hR : 2 ≤ R) (hg : IsLeast (exponentSet R h r) g) :
    g = ⌈max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1)))⌉₊ ∧
      (g : ℝ) <
        max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) + 1 := by
  obtain ⟨hM1, hMg, -⟩ := exponent_real_bounds hR hg
  set M := max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1)))
  have hR1 : ((R : ℝ) - 1) = ((R - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
  have hk : R - 1 ≠ 0 := by omega
  have hexp : (1 : ℝ) / ((R : ℝ) - 1) = ((R - 1 : ℕ) : ℝ)⁻¹ := by rw [hR1, one_div]
  have hq : (0 : ℝ) < h + 2 * r + 2 := by positivity
  have hlog : ∀ t : ℕ, Real.logb 2 (h + 2 * r + 2) ≤ t → h + 2 * r + 2 ≤ 2 ^ t := by
    intro t ht
    rw [Real.logb_le_iff_le_rpow (by norm_num) hq, Real.rpow_natCast] at ht
    exact_mod_cast ht
  have hroot : ∀ t : ℕ, (h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1)) ≤ t → h + 1 ≤ t ^ (R - 1) := by
    intro t ht
    rw [hexp] at ht
    have h0 : (0 : ℝ) ≤ (h + 1 : ℝ) ^ ((R - 1 : ℕ) : ℝ)⁻¹ := by positivity
    have := pow_le_pow_left₀ h0 ht (R - 1)
    rw [Real.rpow_inv_natCast_pow (by positivity) hk] at this
    exact_mod_cast this
  have hmem : ⌈M⌉₊ ∈ exponentSet R h r :=
    ⟨hlog _ ((le_max_left _ _).trans (Nat.le_ceil M)),
      hroot _ ((le_max_right _ _).trans (Nat.le_ceil M))⟩
  have hge : g = ⌈M⌉₊ := le_antisymm (hg.2 hmem) (Nat.ceil_le.2 hMg)
  refine ⟨hge, ?_⟩
  rw [hge]
  exact Nat.ceil_lt_add_one (by linarith)

theorem two_batch_exponent (h r g : ℕ) (hg : IsLeast (exponentSet 2 h r) g) :
    Nat.clog 2 (h + 2 ^ h * (2 * r + 1)) ≤ 2 * g - 1 := by
  have h1 : h + 2 * r + 2 ≤ 2 ^ g := hg.1.1
  have h2 : h + 1 ≤ g ^ (2 - 1) := hg.1.2
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h2
  apply Nat.clog_le_of_le_pow
  have hh : h < 2 ^ h := Nat.lt_two_pow_self
  calc h + 2 ^ h * (2 * r + 1) ≤ 2 ^ h + 2 ^ h * (2 * r + 1) := by omega
    _ = 2 ^ h * (2 * r + 2) := by ring
    _ ≤ 2 ^ (g - 1) * 2 ^ g :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega)
    _ = 2 ^ (2 * g - 1) := by rw [← pow_add]; congr 1; omega

theorem two_batch_exponent_sharp (g : ℕ) (hg : 4 ≤ g) (_he : Even g) (r : ℕ)
    (hr : 2 * r + 1 = 2 ^ g - g - 1) :
    IsLeast (exponentSet 2 (g - 1) r) g ∧
      Nat.clog 2 ((g - 1) + 2 ^ (g - 1) * (2 * r + 1)) = 2 * g - 1 := by
  have hgP : g < 2 ^ g := Nat.lt_two_pow_self
  have hP : 2 ^ g = 2 * 2 ^ (g - 1) := by rw [← pow_succ']; congr 1; omega
  have hQ : g + 1 < 2 ^ (g - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 4 := ⟨g - 4, by omega⟩
    rw [show k + 4 - 1 = k + 1 + 1 + 1 by omega, pow_succ, pow_succ, pow_succ]
    have : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  have hmem : g ∈ exponentSet 2 (g - 1) r := by
    show g - 1 + 2 * r + 2 ≤ 2 ^ g ∧ g - 1 + 1 ≤ g ^ (2 - 1)
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    exact ⟨by omega, by omega⟩
  refine ⟨⟨hmem, fun t ht => ?_⟩, ?_⟩
  · have h2 : g - 1 + 1 ≤ t ^ (2 - 1) := ht.2
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h2
    omega
  set Q := 2 ^ (g - 1) with hQdef
  obtain ⟨m, hm1, hm2⟩ : ∃ m, 2 * r + 1 = m ∧ m + g + 1 = 2 * Q := ⟨2 * r + 1, rfl, by omega⟩
  rw [hm1]
  have e1 : 2 ^ (2 * g - 1) = Q * (2 * Q) := by
    rw [← hP, hQdef, ← pow_add]
    congr 1
    omega
  have e2 : 2 ^ (2 * g - 2) = Q * Q := by
    rw [hQdef, ← pow_add]
    congr 1
    omega
  have hsplit : Q * (2 * Q) = Q * m + Q * (g + 1) := by
    rw [← mul_add]
    congr 1
    omega
  have hdouble : Q * (2 * Q) = 2 * (Q * Q) := by ring
  have hQ0 : 0 < Q := by omega
  have hge : g + 1 ≤ Q * (g + 1) :=
    calc g + 1 = 1 * (g + 1) := (one_mul _).symm
      _ ≤ Q * (g + 1) := Nat.mul_le_mul_right _ (by omega)
  have hlt : Q * (g + 1) < Q * Q := by nlinarith [hQ, hQ0]
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    rw [e1]
    omega
  · have hpow : 2 ^ (2 * g - 2) < g - 1 + Q * m := by
      rw [e2]
      omega
    have := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 hpow
    omega

theorem two_batch_exponent_ratio (r : ℕ) (g : ℕ → ℕ)
    (hg : ∀ h, IsLeast (exponentSet 2 h r) (g h)) :
    Tendsto (fun h => (Nat.clog 2 (h + 2 ^ h * (2 * r + 1)) : ℝ) / g h) atTop (𝓝 1) := by
  set k := Nat.clog 2 (2 * r + 2)
  have hgh : ∀ h, 2 * r + 2 ≤ h → g h = h + 1 := by
    intro h hh
    have hlt : h < 2 ^ h := Nat.lt_two_pow_self
    apply le_antisymm
    · apply (hg h).2
      show h + 2 * r + 2 ≤ 2 ^ (h + 1) ∧ h + 1 ≤ (h + 1) ^ (2 - 1)
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, pow_succ]
      exact ⟨by omega, le_rfl⟩
    · have h2 : h + 1 ≤ g h ^ (2 - 1) := (hg h).1.2
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h2
      exact h2
  have hlow : ∀ h, h ≤ Nat.clog 2 (h + 2 ^ h * (2 * r + 1)) := by
    intro h
    have hm := Nat.mul_le_mul_left (2 ^ h) (show 1 ≤ 2 * r + 1 by omega)
    calc h = Nat.clog 2 (2 ^ h) := (Nat.clog_pow 2 h (by norm_num)).symm
      _ ≤ _ := Nat.clog_mono_right 2 (by omega)
  have hup : ∀ h, Nat.clog 2 (h + 2 ^ h * (2 * r + 1)) ≤ h + k := by
    intro h
    apply Nat.clog_le_of_le_pow
    have hlt : h < 2 ^ h := Nat.lt_two_pow_self
    calc h + 2 ^ h * (2 * r + 1) ≤ 2 ^ h + 2 ^ h * (2 * r + 1) := by omega
      _ = 2 ^ h * (2 * r + 2) := by ring
      _ ≤ 2 ^ h * 2 ^ k := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by norm_num) _)
      _ = 2 ^ (h + k) := (pow_add 2 h k).symm
  have hupper : Tendsto (fun n : ℕ => 1 + (k : ℝ) / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_natCast_div_add_atTop (1 : ℝ))
    hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * r + 2)] with h hh
    rw [hgh h hh]
    push_cast
    have hpos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
    rw [div_le_div_iff_of_pos_right hpos]
    exact_mod_cast hlow h
  · filter_upwards [eventually_ge_atTop (2 * r + 2)] with h hh
    rw [hgh h hh]
    push_cast
    have hpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    rw [div_le_iff₀ (by positivity)]
    have hc : (Nat.clog 2 (h + 2 ^ h * (2 * r + 1)) : ℝ) ≤ h + k := by exact_mod_cast hup h
    have e : (k : ℝ) / h * h = k := div_mul_cancel₀ _ hpos.ne'
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / h := div_nonneg (Nat.cast_nonneg k) hpos.le
    nlinarith

theorem poly_size_aux {h r N d : ℕ} (hh : 2 ≤ h)
    (hN : N ≤ (h + 2 * r + 1) * 2 ^ (64 * d) * (2 * (h + 2 * r + 2)) ^ d) :
    (N : ℝ) ≤ ((h : ℝ) + r + 1) ^ ((2 + 67 * d : ℕ) : ℝ) := by
  set x := h + r + 1 with hx
  have hx2 : 2 ≤ x := by omega
  have hxx : 2 * x ≤ x * x := Nat.mul_le_mul_right x hx2
  have b1 : h + 2 * r + 1 ≤ x ^ 2 := by rw [pow_two]; omega
  have b2 : 2 ^ (64 * d) ≤ x ^ (64 * d) := Nat.pow_le_pow_left hx2 _
  have hx4 : 4 * x ≤ x * x * x := by
    have := Nat.mul_le_mul_right x (show 4 ≤ x * x by omega)
    exact this
  have b3 : 2 * (h + 2 * r + 2) ≤ x ^ 3 := by rw [pow_succ, pow_two]; omega
  have hNx : N ≤ x ^ (2 + 67 * d) := by
    calc N ≤ (h + 2 * r + 1) * 2 ^ (64 * d) * (2 * (h + 2 * r + 2)) ^ d := hN
      _ ≤ x ^ 2 * x ^ (64 * d) * (x ^ 3) ^ d :=
          Nat.mul_le_mul (Nat.mul_le_mul b1 b2) (Nat.pow_le_pow_left b3 d)
      _ = x ^ (2 + 67 * d) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hxr : ((h : ℝ) + r + 1) = (x : ℝ) := by rw [hx]; norm_num
  rw [hxr, Real.rpow_natCast]
  exact_mod_cast hNx

theorem polynomial_batches_upper (r : ℕ) : ∃ c C : ℝ, ∀ h : ℕ, 2 ≤ h → ∃ R N : ℕ,
    (R : ℝ) ≤ C * h / Real.logb 2 h ∧ (N : ℝ) ≤ ((h : ℝ) + r + 1) ^ c ∧ Feasible R h r N := by
  refine ⟨((2 + 67 * (2 ^ 27 + 2 ^ 20) : ℕ) : ℝ), 3, fun h hh => ?_⟩
  obtain ⟨N, hN, hf⟩ := cor_polynomial_size h r
  have hNc := poly_size_aux hh hN
  clear hN
  refine ⟨_, N, ?_, hNc, hf⟩
  · set t := 64 + Nat.clog 2 (h + 2 * r + 2) with ht
    have ht1 : 64 ≤ t := by rw [ht]; omega
    have htR : t * ((h + t - 1) / t + 1) ≤ h + 2 * t := by
      have := Nat.div_mul_le_self (h + t - 1) t
      rw [mul_add, mul_one, mul_comm t]
      omega
    have hL1 : 1 ≤ Real.logb 2 h := one_le_logb_of_two_le (by exact_mod_cast hh)
    have hLt : Real.logb 2 h ≤ t := by
      have e1 : Real.logb 2 h ≤ Real.logb 2 ((h + 2 * r + 2 : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 (by omega))
      have e2 := logb_le_clog (h + 2 * r + 2)
      have e3 : (Nat.clog 2 (h + 2 * r + 2) : ℝ) ≤ t := Nat.cast_le.2 (by omega)
      linarith
    have hLh : Real.logb 2 h ≤ h := by
      have e1 := logb_le_clog h
      have e2 : Nat.clog 2 h ≤ h := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
      have e3 : (Nat.clog 2 h : ℝ) ≤ h := by exact_mod_cast e2
      linarith
    generalize (h + t - 1) / t + 1 = R at htR ⊢
    have htR' : (t : ℝ) * R ≤ h + 2 * t := by exact_mod_cast htR
    have ht0 : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
    rw [le_div_iff₀ (by linarith)]
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have p1 : (R : ℝ) * Real.logb 2 h * t ≤ (h + 2 * Real.logb 2 h) * t := by
      have a1 := mul_le_mul_of_nonneg_left htR' (show (0 : ℝ) ≤ Real.logb 2 h by linarith)
      have a2 := mul_le_mul_of_nonneg_right hLt (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
      nlinarith
    have p2 := le_of_mul_le_mul_right p1 ht0
    linarith
theorem polynomial_batches_lower (r : ℕ) (c : ℝ) : ∃ C' : ℝ, 0 < C' ∧ ∃ h₀ : ℕ, ∀ R h N : ℕ,
    h₀ ≤ h → Feasible R h r N → (N : ℝ) ≤ ((h : ℝ) + r + 1) ^ c →
      C' * Real.log h / Real.log (Real.log h) ≤ R := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  set a := |c| / Real.log 2 with ha
  have ha0 : 0 ≤ a := div_nonneg (abs_nonneg c) hl2.le
  refine ⟨1 / 2, by norm_num, ⌈Real.exp (a + 4)⌉₊ + r + 1, fun R h N hh hf hN => ?_⟩
  have hexp : Real.exp (a + 4) ≤ h := Nat.ceil_le.1 (show ⌈Real.exp (a + 4)⌉₊ ≤ h by omega)
  have hh0 : (0 : ℝ) < h := lt_of_lt_of_le (Real.exp_pos _) hexp
  have hℓ : a + 4 ≤ Real.log h := by
    have := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  set ℓ := Real.log h
  have hℓpos : 0 < Real.log ℓ := Real.log_pos (by linarith)
  obtain ⟨hmain, hpart⟩ := cor_batches_for_polynomial_size hf hN
  set y := Real.logb 2 ((h : ℝ) + r + 1) with hy
  set L := ⌈c * y⌉₊
  rcases Nat.eq_zero_or_pos L with hL0 | hL1
  · rw [hL0, zero_add, one_pow] at hmain
    omega
  have hq := hpart hL1
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hy0 : 0 ≤ y := Real.logb_nonneg (by norm_num) (by linarith)
  have hLc : (L : ℝ) ≤ ⌈|c| * y⌉₊ :=
    Nat.cast_le.2 (Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self c) hy0))
  have hceil : (⌈|c| * y⌉₊ : ℝ) < |c| * y + 1 := Nat.ceil_lt_add_one (mul_nonneg (abs_nonneg c) hy0)
  have h2h : (h : ℝ) + r + 1 ≤ 2 * h := by
    have : (r : ℝ) + 1 ≤ h := by exact_mod_cast (show r + 1 ≤ h by omega)
    linarith
  have hlog : Real.log ((h : ℝ) + r + 1) ≤ Real.log 2 + ℓ := by
    have := Real.log_le_log (by positivity) h2h
    rwa [Real.log_mul (by norm_num) hh0.ne'] at this
  have hcy : |c| * y = a * Real.log ((h : ℝ) + r + 1) := by
    rw [hy, ha, Real.logb]
    ring
  have k1 : |c| * y ≤ a * (1 + ℓ) := by
    rw [hcy]
    exact mul_le_mul_of_nonneg_left (by linarith) ha0
  have k2 : (a + 4) * ℓ ≤ ℓ * ℓ := mul_le_mul_of_nonneg_right hℓ (by linarith)
  have hLsq : (L : ℝ) + 1 ≤ ℓ ^ 2 := by nlinarith
  have hL1' : (1 : ℝ) < (L : ℝ) + 1 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    linarith
  have hlogL1 : 0 < Real.log ((L : ℝ) + 1) := Real.log_pos hL1'
  have hlogL : Real.log ((L : ℝ) + 1) ≤ 2 * Real.log ℓ := by
    have := Real.log_le_log (by linarith) hLsq
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hℓh : ℓ ≤ Real.log ((h : ℝ) + 1) := Real.log_le_log hh0 (by linarith)
  have hR1 : ((R - 1 : ℕ) : ℝ) ≤ R := Nat.cast_le.2 (Nat.sub_le R 1)
  have step : 1 / 2 * ℓ / Real.log ℓ ≤ Real.log ((h : ℝ) + 1) / Real.log ((L : ℝ) + 1) := by
    rw [div_le_div_iff₀ hℓpos hlogL1]
    nlinarith [mul_le_mul_of_nonneg_left hlogL (show (0 : ℝ) ≤ 1 / 2 * ℓ by linarith),
      mul_le_mul_of_nonneg_right hℓh hℓpos.le]
  linarith

end P0045
