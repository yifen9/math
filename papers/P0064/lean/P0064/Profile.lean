module

public import P0064.Theorems

public section

namespace P0064

open B0184 B0184.Statements Real Filter Topology

theorem tendsto_logScale : Tendsto logScale (𝓝[>] 0) atTop :=
  tendsto_atTop.2 fun b => (Alphabet.scale_eventually b).mono fun _ h => h.2.le

theorem scale_large : ∀ᶠ ε : ℝ in 𝓝[>] 0, ScaleAtLeastSixtyFour ε :=
  (Alphabet.scale_eventually 64).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2.le⟩

theorem normalized_profile_bound {ε : ℝ} (h : ScaleAtLeastSixtyFour ε) {m : ℕ} (hm : 0 < m) :
    |erasureDeficit ε m / (ε * logScale ε) - min 1 (log (m : ℝ) / logScale ε)| ≤
      49 / √(logScale ε) := by
  have hL : 0 < logScale ε := by linarith [h.2.2]
  obtain ⟨-, -, -, -, -, -, ⟨-, -, -, -, hprof, -⟩, -⟩ := thm_block_profile
  have hb := hprof ε h m hm
  have e1 : erasureDeficit ε m / (ε * logScale ε) - min 1 (log (m : ℝ) / logScale ε) =
      (erasureDeficit ε m / ε - lengthProfile ε m) / logScale ε := by
    rw [lengthProfile, sub_div, ← min_div_div_right hL.le, div_self hL.ne', div_div]
  rw [e1, abs_div, abs_of_pos hL, div_le_div_iff₀ hL (Real.sqrt_pos.mpr hL)]
  calc |erasureDeficit ε m / ε - lengthProfile ε m| * √(logScale ε)
      ≤ 49 * √(logScale ε) * √(logScale ε) :=
        mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)
    _ = 49 * logScale ε := by rw [mul_assoc, Real.mul_self_sqrt hL.le]

theorem cor_varying_length (m : ℝ → ℕ) (hm : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < m ε) {α : ℝ}
    (hα : Tendsto (fun ε => log (m ε : ℝ) / logScale ε) (𝓝[>] 0) (𝓝 α)) :
    Tendsto (fun ε => erasureDeficit ε (m ε) / (ε * logScale ε)) (𝓝[>] 0) (𝓝 (min 1 α)) ∧
      Tendsto (fun ε => normalizedGap ε (m ε)) (𝓝[>] 0) (𝓝 (max 0 (1 - α))) := by
  have hq : Tendsto (fun ε => √(logScale ε)) (𝓝[>] 0) atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_logScale
  have h49 : Tendsto (fun ε => 49 / √(logScale ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hq
  have h98 : Tendsto (fun ε => 98 / √(logScale ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hq
  obtain ⟨-, -, -, -, -, -, -, ⟨hgap, -⟩⟩ := thm_block_profile
  constructor
  · have hd : Tendsto (fun ε => erasureDeficit ε (m ε) / (ε * logScale ε) -
        min 1 (log (m ε : ℝ) / logScale ε)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h49
      filter_upwards [scale_large, hm] with ε h hpos
      rw [Real.norm_eq_abs]
      exact normalized_profile_bound h hpos
    have hmin : Tendsto (fun ε => min 1 (log (m ε : ℝ) / logScale ε)) (𝓝[>] 0)
        (𝓝 (min 1 α)) := tendsto_const_nhds.min hα
    have h := hd.add hmin
    simp only [sub_add_cancel, zero_add] at h
    exact h
  · have hd : Tendsto (fun ε => normalizedGap ε (m ε) -
        max 0 (1 - log (m ε : ℝ) / logScale ε)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h98
      filter_upwards [scale_large, hm] with ε h hpos
      rw [Real.norm_eq_abs]
      exact (hgap ε h).2.2 (m ε) hpos
    have hmax : Tendsto (fun ε => max 0 (1 - log (m ε : ℝ) / logScale ε)) (𝓝[>] 0)
        (𝓝 (max 0 (1 - α))) := tendsto_const_nhds.max (tendsto_const_nhds.sub hα)
    have h := hd.add hmax
    simp only [sub_add_cancel, zero_add] at h
    exact h

theorem cor_fixed_length {m : ℕ} (hm : 0 < m) :
    Tendsto (fun ε => erasureDeficit ε m / (ε * log (logScale ε))) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨-, -, -, -, -, -, ⟨-, hfix, -⟩, -⟩ := thm_block_profile
  have hl : Tendsto (fun ε => log (logScale ε)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_logScale
  have hs : Tendsto (fun ε => (16 + log (m : ℝ)) / log (logScale ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hd : Tendsto (fun ε => erasureDeficit ε m / (ε * log (logScale ε)) - 1) (𝓝[>] 0)
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hs
    filter_upwards [hfix m hm, Alphabet.scale_eventually 3] with ε hε h3
    have he := h3.1.1
    have hl0 : 0 < log (logScale ε) := Real.log_pos (by linarith [h3.2])
    have hp : 0 < ε * log (logScale ε) := mul_pos he hl0
    have e : erasureDeficit ε m - ε * log (logScale ε) =
        -(rate (erasure ε) m - (M (erasure ε) - ε * log (logScale ε))) := by
      unfold erasureDeficit deficitRate
      ring
    have e2 : erasureDeficit ε m / (ε * log (logScale ε)) - 1 =
        (erasureDeficit ε m - ε * log (logScale ε)) / (ε * log (logScale ε)) := by
      rw [sub_div, div_self hp.ne']
    rw [Real.norm_eq_abs, e2, abs_div, abs_of_pos hp, e, abs_neg, div_le_div_iff₀ hp hl0]
    calc |rate (erasure ε) m - (M (erasure ε) - ε * log (logScale ε))| * log (logScale ε)
        ≤ ε * (16 + log (m : ℝ)) * log (logScale ε) := mul_le_mul_of_nonneg_right hε hl0.le
      _ = (16 + log (m : ℝ)) * (ε * log (logScale ε)) := by ring
  have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  have h := hd.add hc
  simp only [sub_add_cancel, zero_add] at h
  exact h

end P0064
