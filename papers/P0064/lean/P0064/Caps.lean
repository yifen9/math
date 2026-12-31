module

public import P0064.Profile

public section

namespace P0064

open B0184 B0184.Statements Finset Real Filter Topology

theorem capped_one_le {ε : ℝ} (he : 0 < ε) (h1 : ε < 1) :
    cappedDeficit ε 1 0 ≤ cappedDeficit ε 2 0 ∧ cappedDeficit ε 0 1 ≤ cappedDeficit ε 0 2 := by
  have hP := isLaw_erasure he.le h1.le
  have hc : (Extension.base (erasure ε) hP).cardC ≤ 1 :=
    (Alphabet.card_record _ (fun _ : Bool × Bool => ())).trans (by simp)
  have hd : (Extension.base (erasure ε) hP).cardD ≤ 1 :=
    (Alphabet.card_record _ (fun _ : Bool × Bool => ())).trans (by simp)
  constructor
  · unfold cappedDeficit
    refine csSup_le_csSup (Alphabet.values_bounded he h1 2 0)
      ⟨_, Extension.base (erasure ε) hP, Or.inr hc, Or.inl rfl, rfl⟩ ?_
    rintro _ ⟨s, hs, hs', rfl⟩
    refine ⟨s, Or.inr ?_, hs', rfl⟩
    unfold WithinCap at hs
    omega
  · unfold cappedDeficit
    refine csSup_le_csSup (Alphabet.values_bounded he h1 0 2)
      ⟨_, Extension.base (erasure ε) hP, Or.inl rfl, Or.inr hd, rfl⟩ ?_
    rintro _ ⟨s, hs, hs', rfl⟩
    refine ⟨s, hs, Or.inr ?_, rfl⟩
    unfold WithinCap at hs'
    omega

theorem cor_no_common_cap {k : ℕ} (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, cappedDeficit ε k 0 < erasureDeficit ε 1 ∧
      cappedDeficit ε 0 k < erasureDeficit ε 1 := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    filter_upwards [thm_alphabet_growth.2.2.2.2.1 2 le_rfl,
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with ε h2 he
    obtain ⟨m1, m2⟩ := capped_one_le he.1 he.2
    exact ⟨m1.trans_lt h2.1, m2.trans_lt h2.2⟩
  · exact thm_alphabet_growth.2.2.2.2.1 k h

theorem cap_bounds {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {ε : ℝ} (h : OddsAtLeastSixteen ε)
    (hpow : 4 * exp 29 ≤ logScale ε ^ (1 - θ)) (hL1 : 1 < logScale ε) :
    θ - 24 / log (logScale ε) ≤
        log ((sInf {j : ℕ | CapRetains ε θ j} : ℕ) : ℝ) / log (logScale ε) ∧
      log ((sInf {j : ℕ | CapRetains ε θ j} : ℕ) : ℝ) / log (logScale ε) ≤
        θ + (log 2 + 29) / log (logScale ε) := by
  obtain ⟨k, hk, hk1, hk2⟩ := thm_alphabet_growth.2.2.2.2.2 θ h0 h1 ε h hpow
  rw [hk.csInf_eq]
  have hL0 : 0 < logScale ε := by linarith
  have hℓ : 0 < log (logScale ε) := Real.log_pos hL1
  have hLθ : 1 ≤ logScale ε ^ θ := Real.one_le_rpow hL1.le h0.le
  have hLp : 0 < logScale ε ^ θ := Real.rpow_pos_of_pos hL0 θ
  have hx1 : 1 ≤ exp 29 * logScale ε ^ θ :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hLθ
  have hkpos : 0 < (k : ℝ) := lt_of_lt_of_le (mul_pos (exp_pos _) hLp) hk1
  have hk3 : (k : ℝ) ≤ 2 * (exp 29 * logScale ε ^ θ) := by
    have h4 := Nat.ceil_lt_add_one (show 0 ≤ exp 29 * logScale ε ^ θ by linarith)
    have hk2' : (k : ℝ) ≤ ⌈exp 29 * logScale ε ^ θ⌉₊ := by exact_mod_cast hk2
    linarith
  have hlow : -24 + θ * log (logScale ε) ≤ log k := by
    have h5 := Real.log_le_log (mul_pos (exp_pos _) hLp) hk1
    rw [Real.log_mul (exp_pos _).ne' hLp.ne', Real.log_exp, Real.log_rpow hL0] at h5
    exact h5
  have hup : log k ≤ log 2 + 29 + θ * log (logScale ε) := by
    have h5 := Real.log_le_log hkpos hk3
    rw [Real.log_mul (by norm_num) (mul_pos (exp_pos _) hLp).ne',
      Real.log_mul (exp_pos _).ne' hLp.ne', Real.log_exp, Real.log_rpow hL0] at h5
    linarith
  constructor
  · rw [show θ - 24 / log (logScale ε) = (θ * log (logScale ε) - 24) / log (logScale ε) by
      rw [sub_div, mul_div_assoc, div_self hℓ.ne', mul_one]]
    exact div_le_div_of_nonneg_right (by linarith) hℓ.le
  · rw [show θ + (log 2 + 29) / log (logScale ε) =
        (θ * log (logScale ε) + (log 2 + 29)) / log (logScale ε) by
      rw [add_div (θ * log (logScale ε)), mul_div_assoc, div_self hℓ.ne', mul_one]]
    exact div_le_div_of_nonneg_right (by linarith) hℓ.le

theorem cor_cap_exponent {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    Tendsto (fun ε => log ((sInf {j : ℕ | CapRetains ε θ j} : ℕ) : ℝ) / log (logScale ε))
      (𝓝[>] 0) (𝓝 θ) := by
  have hθ : 0 < 1 - θ := sub_pos.mpr h1
  have hc0 : 0 ≤ (4 * exp 29) ^ (1 / (1 - θ)) := Real.rpow_nonneg (by positivity) _
  have hcp : ((4 * exp 29) ^ (1 / (1 - θ))) ^ (1 - θ) = 4 * exp 29 := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ.ne', Real.rpow_one]
  have hl : Tendsto (fun ε => log (logScale ε)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_logScale
  have ha : Tendsto (fun ε => (24 : ℝ) / log (logScale ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hb : Tendsto (fun ε => (log 2 + 29) / log (logScale ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hlo : Tendsto (fun ε => θ - 24 / log (logScale ε)) (𝓝[>] 0) (𝓝 (θ - 0)) :=
    tendsto_const_nhds.sub ha
  have hhi : Tendsto (fun ε => θ + (log 2 + 29) / log (logScale ε)) (𝓝[>] 0) (𝓝 (θ + 0)) :=
    tendsto_const_nhds.add hb
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  have hev := Alphabet.scale_eventually ((4 * exp 29) ^ (1 / (1 - θ)) + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with ε h
    have hpow : 4 * exp 29 ≤ logScale ε ^ (1 - θ) := by
      rw [← hcp]
      exact Real.rpow_le_rpow hc0 (by linarith [h.2]) hθ.le
    exact (cap_bounds h0 h1 h.1 hpow (by linarith [h.2])).1
  · filter_upwards [hev] with ε h
    have hpow : 4 * exp 29 ≤ logScale ε ^ (1 - θ) := by
      rw [← hcp]
      exact Real.rpow_le_rpow hc0 (by linarith [h.2]) hθ.le
    exact (cap_bounds h0 h1 h.1 hpow (by linarith [h.2])).2

end P0064
