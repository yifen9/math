module

public import P0016.Corollaries
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

namespace P0016

open B0070 MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace symmDiff

variable {n : ℕ}

def tailSet (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (halfSpace u 0 \ halfSpace u t) ∪ halfSpace (-u) t

theorem measurableSet_tailSet (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    MeasurableSet (tailSet u t) :=
  ((measurableSet_halfSpace u 0).diff (measurableSet_halfSpace u t)).union
    (measurableSet_halfSpace (-u) t)

theorem disjoint_tailSet (u : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Disjoint (halfSpace u 0 \ halfSpace u t) (halfSpace (-u) t) := by
  rw [Set.disjoint_left]
  rintro x ⟨h0, -⟩ h1
  simp only [halfSpace, Set.mem_ofPred_eq, inner_neg_left] at h0 h1
  linarith

theorem halfSpace_diff_union (u : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    (halfSpace u 0 \ halfSpace u t) ∪ halfSpace u t = halfSpace u 0 := by
  ext x
  simp only [Set.mem_union, Set.mem_sdiff, halfSpace, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨h, -⟩ | h)
    · exact h
    · linarith
  · intro h
    by_cases h' : t ≤ ⟪u, x⟫
    · exact Or.inr h'
    · exact Or.inl ⟨h, h'⟩

theorem measureReal_tailSet {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t : ℝ}
    (ht : 0 < t) : (γ[n]).real (tailSet u t) = 1 / 2 := by
  have hu' : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have e1 := measureReal_union (μ := γ[n])
    (Set.disjoint_sdiff_left : Disjoint (halfSpace u 0 \ halfSpace u t) (halfSpace u t))
    (measurableSet_halfSpace u t)
  rw [halfSpace_diff_union u ht, stdGaussian_real_halfSpace hu,
    stdGaussian_real_halfSpace hu, normalCdf_zero] at e1
  rw [tailSet, measureReal_union (disjoint_tailSet u ht) (measurableSet_halfSpace (-u) t),
    stdGaussian_real_halfSpace hu']
  linarith

theorem tailSet_symmDiff {u : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 < t) :
    tailSet u t ∆ halfSpace u 0 = halfSpace u t ∪ halfSpace (-u) t := by
  ext x
  simp only [tailSet, Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff, halfSpace, Set.mem_ofPred_eq,
    inner_neg_left]
  constructor
  · rintro (⟨(⟨h0, -⟩ | h2), h3⟩ | ⟨h0, h4⟩)
    · exact absurd h0 h3
    · exact Or.inr h2
    · by_contra hc
      exact h4 (Or.inl ⟨h0, (not_or.1 hc).1⟩)
  · rintro (h | h)
    · refine Or.inr ⟨by linarith, ?_⟩
      rintro (⟨-, h'⟩ | h')
      · exact h' h
      · linarith
    · exact Or.inl ⟨Or.inr h, fun h' ↦ by linarith⟩

theorem measureReal_tailSet_symmDiff {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t : ℝ}
    (ht : 0 < t) : (γ[n]).real (tailSet u t ∆ halfSpace u 0) = 2 * (1 - normalCdf t) := by
  have hu' : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have hd : Disjoint (halfSpace u t) (halfSpace (-u) t) := by
    rw [Set.disjoint_left]
    intro x h0 h1
    simp only [halfSpace, Set.mem_ofPred_eq, inner_neg_left] at h0 h1
    linarith
  rw [tailSet_symmDiff ht, measureReal_union hd (measurableSet_halfSpace (-u) t),
    stdGaussian_real_halfSpace hu, stdGaussian_real_halfSpace hu']
  ring

theorem setIntegral_tailSet {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t : ℝ}
    (ht : 0 < t) : ∫ x in tailSet u t, x ∂γ[n] = (phi 0 - 2 * phi t) • u := by
  have hu' : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have hI : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) (γ[n]) := IsGaussian.integrable_id
  have e0 : ∫ x in halfSpace u 0, x ∂γ[n] = phi 0 • u := setIntegral_inner_Ici_id hu 0
  have et : ∫ x in halfSpace u t, x ∂γ[n] = phi t • u := setIntegral_inner_Ici_id hu t
  have em : ∫ x in halfSpace (-u) t, x ∂γ[n] = phi t • (-u) := setIntegral_inner_Ici_id hu' t
  have e1 := setIntegral_union
    (Set.disjoint_sdiff_left : Disjoint (halfSpace u 0 \ halfSpace u t) (halfSpace u t))
    (measurableSet_halfSpace u t) hI.integrableOn hI.integrableOn
  rw [halfSpace_diff_union u ht, e0, et] at e1
  have e2 : ∫ x in halfSpace u 0 \ halfSpace u t, x ∂γ[n] = phi 0 • u - phi t • u :=
    eq_sub_of_add_eq e1.symm
  rw [tailSet, setIntegral_union (disjoint_tailSet u ht) (measurableSet_halfSpace (-u) t)
    hI.integrableOn hI.integrableOn, em, e2, smul_neg, sub_smul, mul_smul, two_smul]
  abel

theorem two_mul_phi_le {t : ℝ} (ht : 2 ≤ t) : 2 * phi t ≤ phi 0 := by
  rw [phi_eq_mul_exp 0 t]
  have h1 : (0 ^ 2 - t ^ 2) / 2 ≤ -2 := by nlinarith
  have h2 : Real.exp ((0 ^ 2 - t ^ 2) / 2) ≤ Real.exp (-2) := Real.exp_le_exp.2 h1
  have h3 : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have h4 : (2 : ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp 2
  have h5 := Real.exp_pos (-2)
  have h6 : Real.exp ((0 ^ 2 - t ^ 2) / 2) ≤ 1 / 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h6 (phi_pos 0).le]

theorem integral_tailSet_ge {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t r : ℝ}
    (ht : 0 < t) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (normalCdf (r * t) - 1 / 2) * (γ[n]).real (tailSet u t ∆ halfSpace u 0) ≤
      ∫ x, ((halfSpace u 0).indicator 1 x - (tailSet u t).indicator 1 x) *
        ornsteinUhlenbeck r ((halfSpace u 0).indicator 1) x ∂γ[n] := by
  have hA := measurableSet_tailSet u t
  have hH := measurableSet_halfSpace u 0
  have hb : (γ[n]).real (halfSpace u 0) = (γ[n]).real (tailSet u t) := by
    rw [(cor_half_param hu 0).2 rfl, measureReal_tailSet hu ht]
  have hs : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hs1 : √(1 - r ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have lf := linearGrowth_abs_indicator_sub (tailSet u t) (halfSpace u 0) hA hH
  have hpt : ∀ x, (normalCdf (r * t) - 1 / 2) *
      |(halfSpace u 0).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
        (tailSet u t).indicator 1 x| ≤
      |(halfSpace u 0).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
        (tailSet u t).indicator 1 x| *
        |normalCdf ((r * ⟪u, x⟫ - 0) / √(1 - r ^ 2)) -
          normalCdf ((r * 0 - 0) / √(1 - r ^ 2))| := by
    intro x
    have e0 : (r * 0 - 0) / √(1 - r ^ 2) = 0 := by ring
    rw [e0, normalCdf_zero, abs_indicator_sub_indicator]
    by_cases hx : x ∈ tailSet u t ∆ halfSpace u 0
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one, one_mul]
      rw [tailSet_symmDiff ht] at hx
      rcases hx with h | h
      · have h' : t ≤ ⟪u, x⟫ := h
        have hle : r * t ≤ (r * ⟪u, x⟫ - 0) / √(1 - r ^ 2) := by
          rw [sub_zero, le_div_iff₀ hs]
          nlinarith [mul_le_mul_of_nonneg_left h' hr0,
            mul_nonneg (mul_nonneg hr0 ht.le) (sub_nonneg.2 hs1)]
        have hm := strictMono_normalCdf.monotone hle
        calc normalCdf (r * t) - 1 / 2
            ≤ normalCdf ((r * ⟪u, x⟫ - 0) / √(1 - r ^ 2)) - 1 / 2 := by linarith
          _ ≤ _ := le_abs_self _
      · have h' : t ≤ ⟪-u, x⟫ := h
        rw [inner_neg_left] at h'
        have hle : (r * ⟪u, x⟫ - 0) / √(1 - r ^ 2) ≤ -(r * t) := by
          rw [sub_zero, div_le_iff₀ hs]
          nlinarith [mul_le_mul_of_nonneg_left h' hr0,
            mul_nonneg (mul_nonneg hr0 ht.le) (sub_nonneg.2 hs1)]
        have hm := strictMono_normalCdf.monotone hle
        rw [normalCdf_neg] at hm
        calc normalCdf (r * t) - 1 / 2
            ≤ 1 / 2 - normalCdf ((r * ⟪u, x⟫ - 0) / √(1 - r ^ 2)) := by linarith
          _ ≤ _ := by
            rw [abs_sub_comm]
            exact le_abs_self _
    · rw [indicator_of_notMem hx, mul_zero, zero_mul]
  have hi : Integrable (fun x ↦ (normalCdf (r * t) - 1 / 2) *
      |(halfSpace u 0).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
        (tailSet u t).indicator 1 x|) (γ[n]) := lf.integrable.const_mul _
  rw [integral_indicator_sub_mul_ornsteinUhlenbeck hA hu hb hr0 hr1,
    ← integral_indicator_one (hA.symmDiff hH), ← integral_const_mul]
  simp_rw [← abs_indicator_sub_indicator]
  exact integral_mono hi (lf.integrable_mul (linearGrowth_abs_normalCdf_affine_sub u r 0 _)) hpt

theorem cor_tail_not_monotone {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (k : ℝ → ℝ)
    {C : ℝ} (hk : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < k r ∧ k r ≤ C * r) :
    ∃ t : ℝ, 2 ≤ t ∧ ¬ MonotoneOn (fun ρ ↦ (halfSpaceNoiseStability ρ (1 / 2) -
      noiseStability ρ (tailSet u t)) / k ρ) (Ioo 0 1) := by
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hk
  have hδ0 : 0 < δ := hδ
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (δ / 2) (1 / 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    exact lt_min (by linarith) (by norm_num)
  have hρδ : ρ < δ := by
    rw [hρdef]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρh : ρ ≤ 1 / 2 := by
    rw [hρdef]
    exact min_le_right _ _
  have hρ1 : ρ < 1 := by linarith
  obtain ⟨hkρ, hkρC⟩ : 0 < k ρ ∧ k ρ ≤ C * ρ := hsub (show ρ ∈ Ioo 0 δ from ⟨hρ0, hρδ⟩)
  have hC : 0 < C := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = normalCdf 1 - 1 / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    have := strictMono_normalCdf (zero_lt_one' ℝ)
    rw [normalCdf_zero] at this
    rw [hcdef]
    linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (2 ^ 21)⁻¹ * c := ⟨_, rfl⟩
  have hL0 : 0 < L := by
    rw [hLdef]
    exact mul_pos (by norm_num) hc0
  have hLk : 0 < L * k ρ := mul_pos hL0 hkρ
  have hq1 : 0 ≤ 2 / ρ := div_nonneg (by norm_num) hρ0.le
  have hq2 : 0 < 8 * C / (L * k ρ) := div_pos (mul_pos (by norm_num) hC) hLk
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 2 + 2 / ρ + 8 * C / (L * k ρ) := ⟨_, rfl⟩
  have ht2 : 2 ≤ t := by
    rw [htdef]
    linarith
  refine ⟨t, ht2, fun hmono ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = t⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hrdef]
    exact inv_pos.2 ht0
  have hrt : r * t = 1 := by
    rw [hrdef]
    exact inv_mul_cancel₀ ht0.ne'
  have hrh : r ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left ht2 hr0.le
    linarith
  have hrρ : r < ρ := by
    have h1 : 2 / ρ < t := by
      rw [htdef]
      linarith
    rw [div_lt_iff₀ hρ0] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hr0
    have e : r * (t * ρ) = ρ := by rw [← mul_assoc, hrt, one_mul]
    linarith
  have hr1 : r < 1 := by linarith
  obtain ⟨hkr, hkrC⟩ : 0 < k r ∧ k r ≤ C * r :=
    hsub (show r ∈ Ioo 0 δ from ⟨hr0, by linarith⟩)
  have hA := measurableSet_tailSet u t
  have hH := measurableSet_halfSpace u 0
  have hb : (γ[n]).real (halfSpace u 0) = (γ[n]).real (tailSet u t) := by
    rw [(cor_half_param hu 0).2 rfl, measureReal_tailSet hu ht0]
  have hprof : ∀ σ ∈ Ico (0 : ℝ) 1,
      halfSpaceNoiseStability σ (1 / 2) = noiseStability σ (halfSpace u 0) := by
    intro σ hσ
    rw [cor_halfSpace_profile hu 0 hσ, (cor_half_param hu 0).2 rfl]
  have hmon := hmono (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr0, hr1⟩)
    (show ρ ∈ Ioo (0 : ℝ) 1 from ⟨hρ0, hρ1⟩) hrρ.le
  dsimp only at hmon
  rw [hprof r ⟨hr0.le, hr1⟩, hprof ρ ⟨hρ0.le, hρ1⟩, div_le_div_iff₀ hkr hkρ] at hmon
  have hΔρ0 : 0 ≤ noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t) :=
    sub_nonneg.2 (cor_borell hA hu hb ⟨hρ0.le, hρ1⟩)
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = 1 - normalCdf t := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQdef]
    linarith [normalCdf_lt_one t]
  have hd : (γ[n]).real (tailSet u t ∆ halfSpace u 0) = 2 * Q := by
    rw [measureReal_tailSet_symmDiff hu ht0, hQdef]
  have hup : noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t) ≤ 4 * Q := by
    have h1 := cor_deficit_le_symmDiff hA hH (ρ := ρ) ⟨hρ0.le, hρ1.le⟩
    rw [hd] at h1
    linarith
  have hφ := two_mul_phi_le ht2
  obtain ⟨h1, -, -⟩ := cor_half hA (measureReal_tailSet hu ht0) hu
    ⟨phi 0 - 2 * phi t, by linarith, setIntegral_tailSet hu ht0⟩ hr0 hr1
  have hη := integral_tailSet_ge hu ht0 hr0.le hr1
  rw [hrt, ← hcdef, hd] at hη
  have hlow := le_trans (mul_le_mul_of_nonneg_left hη
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ (2 ^ 21)⁻¹) (by linarith : (0 : ℝ) ≤ 1 - r))) h1
  have e1 : (noiseStability r (halfSpace u 0) - noiseStability r (tailSet u t)) * k ρ ≤
      (noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t)) * (C * r) := by
    have := mul_le_mul_of_nonneg_left hkrC hΔρ0
    linarith
  have e2 := mul_le_mul_of_nonneg_right hup (mul_pos hC hr0).le
  have e3 : L * Q ≤ noiseStability r (halfSpace u 0) - noiseStability r (tailSet u t) := by
    have := mul_nonneg (mul_pos hc0 hQ0).le (by linarith : (0 : ℝ) ≤ 1 - 2 * r)
    rw [hLdef]
    nlinarith
  have e4 := mul_le_mul_of_nonneg_right e3 hkρ.le
  have e5 : Q * (L * k ρ) ≤ Q * (4 * (C * r)) := by linarith
  have e6 := le_of_mul_le_mul_left e5 hQ0
  have h8 : 8 * C / (L * k ρ) < t := by
    rw [htdef]
    linarith
  rw [div_lt_iff₀ hLk] at h8
  have h9 := mul_lt_mul_of_pos_left h8 hr0
  have e7 : r * (t * (L * k ρ)) = L * k ρ := by rw [← mul_assoc, hrt, one_mul]
  have hCr : 0 < C * r := mul_pos hC hr0
  linarith

theorem cor_not_exists_monotone_quotient :
    ¬ ∃ k : ℝ → ℝ → ℝ,
      (∀ a ∈ Ioo (0 : ℝ) 1,
        Asymptotics.IsEquivalent (𝓝[<] 1) (fun ρ ↦ k ρ a) (fun ρ ↦ √(1 - ρ))) ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, Asymptotics.IsEquivalent (𝓝[>] 0) (fun ρ ↦ k ρ a) id) ∧
      ∀ a ∈ Ioo (0 : ℝ) 1, ∀ (m : ℕ) (A : Set (EuclideanSpace ℝ (Fin m))), MeasurableSet A →
        (γ[m]).real A = a →
        MonotoneOn (fun ρ ↦ (halfSpaceNoiseStability ρ a - noiseStability ρ A) / k ρ a)
          (Ioo 0 1) := by
  rintro ⟨k, -, h0, hmono⟩
  have ha : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hk : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < k r (1 / 2) ∧ k r (1 / 2) ≤ 2 * r := by
    filter_upwards [(h0 _ ha).isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num),
      self_mem_nhdsWithin] with r h hr
    have hr0 : 0 < r := hr
    simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs] at h
    rw [abs_of_pos hr0, abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hu : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  obtain ⟨t, ht, hnot⟩ := cor_tail_not_monotone hu (fun r ↦ k r (1 / 2)) hk
  exact hnot (hmono _ ha 1 _ (measurableSet_tailSet _ t)
    (measureReal_tailSet hu (by linarith)))

theorem cor_tail_const_pos (k : ℝ → ℝ) (C : ℝ)
    (h : ∃ δ > 0, ∀ r ∈ Ioo 0 δ, 0 < k r ∧ k r ≤ C * r) : 0 < C := by
  obtain ⟨δ, hδ, hk⟩ := h
  obtain ⟨h1, h2⟩ := hk (δ / 2) ⟨by linarith, by linarith⟩
  by_contra hc
  nlinarith [not_lt.1 hc]

theorem cor_tail_no_comparison {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (k : ℝ → ℝ)
    {C K δ : ℝ} (hδ : 0 < δ) (hk : ∀ r ∈ Ioo 0 δ, 0 < k r ∧ k r ≤ C * r) :
    ∃ t : ℝ, 2 ≤ t ∧ ∃ r ρ : ℝ, 0 < r ∧ r < ρ ∧ ρ < 1 ∧
      K * ((noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t)) / k ρ) <
        (noiseStability r (halfSpace u 0) - noiseStability r (tailSet u t)) / k r := by
  have hC := cor_tail_const_pos k C ⟨δ, hδ, hk⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (δ / 2) (1 / 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    exact lt_min (by linarith) (by norm_num)
  have hρδ : ρ < δ := by
    rw [hρdef]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρh : ρ ≤ 1 / 2 := by
    rw [hρdef]
    exact min_le_right _ _
  have hρ1 : ρ < 1 := by linarith
  obtain ⟨hkρ, -⟩ := hk ρ ⟨hρ0, hρδ⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = normalCdf 1 - 1 / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    have := strictMono_normalCdf (zero_lt_one' ℝ)
    rw [normalCdf_zero] at this
    rw [hcdef]
    linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (2 ^ 21)⁻¹ * c := ⟨_, rfl⟩
  have hL0 : 0 < L := by
    rw [hLdef]
    exact mul_pos (by norm_num) hc0
  have hLk : 0 < L * k ρ := mul_pos hL0 hkρ
  have hK : 0 < |K| + 1 := by positivity
  have hq1 : 0 ≤ 2 / ρ := div_nonneg (by norm_num) hρ0.le
  have hq2 : 0 < 8 * C * (|K| + 1) / (L * k ρ) :=
    div_pos (mul_pos (mul_pos (by norm_num) hC) hK) hLk
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 2 + 2 / ρ + 8 * C * (|K| + 1) / (L * k ρ) := ⟨_, rfl⟩
  have ht2 : 2 ≤ t := by
    rw [htdef]
    linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = t⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hrdef]
    exact inv_pos.2 ht0
  have hrt : r * t = 1 := by
    rw [hrdef]
    exact inv_mul_cancel₀ ht0.ne'
  have hrh : r ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left ht2 hr0.le
    linarith
  have hrρ : r < ρ := by
    have h1 : 2 / ρ < t := by
      rw [htdef]
      linarith
    rw [div_lt_iff₀ hρ0] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hr0
    have e : r * (t * ρ) = ρ := by rw [← mul_assoc, hrt, one_mul]
    linarith
  have hr1 : r < 1 := by linarith
  obtain ⟨hkr, hkrC⟩ := hk r ⟨hr0, by linarith⟩
  refine ⟨t, ht2, r, ρ, hr0, hrρ, hρ1, ?_⟩
  have hA := measurableSet_tailSet u t
  have hH := measurableSet_halfSpace u 0
  have hb : (γ[n]).real (halfSpace u 0) = (γ[n]).real (tailSet u t) := by
    rw [(cor_half_param hu 0).2 rfl, measureReal_tailSet hu ht0]
  have hΔρ0 : 0 ≤ noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t) :=
    sub_nonneg.2 (cor_borell hA hu hb ⟨hρ0.le, hρ1⟩)
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = 1 - normalCdf t := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQdef]
    linarith [normalCdf_lt_one t]
  have hd : (γ[n]).real (tailSet u t ∆ halfSpace u 0) = 2 * Q := by
    rw [measureReal_tailSet_symmDiff hu ht0, hQdef]
  have hup : noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t) ≤ 4 * Q := by
    have h1 := cor_deficit_le_symmDiff hA hH (ρ := ρ) ⟨hρ0.le, hρ1.le⟩
    rw [hd] at h1
    linarith
  have hφ := two_mul_phi_le ht2
  obtain ⟨h1, -, -⟩ := cor_half hA (measureReal_tailSet hu ht0) hu
    ⟨phi 0 - 2 * phi t, by linarith, setIntegral_tailSet hu ht0⟩ hr0 hr1
  have hη := integral_tailSet_ge hu ht0 hr0.le hr1
  rw [hrt, ← hcdef, hd] at hη
  have hlow := le_trans (mul_le_mul_of_nonneg_left hη
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ (2 ^ 21)⁻¹) (by linarith : (0 : ℝ) ≤ 1 - r))) h1
  have e3 : L * Q ≤ noiseStability r (halfSpace u 0) - noiseStability r (tailSet u t) := by
    have := mul_nonneg (mul_pos hc0 hQ0).le (by linarith : (0 : ℝ) ≤ 1 - 2 * r)
    rw [hLdef]
    nlinarith
  have h8 : 8 * C * (|K| + 1) / (L * k ρ) < t := by
    rw [htdef]
    linarith
  rw [div_lt_iff₀ hLk] at h8
  have h9 := mul_lt_mul_of_pos_left h8 hr0
  have e7 : r * (t * (L * k ρ)) = L * k ρ := by rw [← mul_assoc, hrt, one_mul]
  rw [e7] at h9
  have f1 : K * (noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t)) * k r ≤
      (|K| + 1) * (noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t)) * k r :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) hΔρ0) hkr.le
  have f2 : (|K| + 1) * (noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t)) *
      k r ≤ (|K| + 1) * (4 * Q) * (C * r) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hup hK.le) hkrC hkr.le
      (mul_nonneg hK.le (by linarith))
  have f3 := mul_le_mul_of_nonneg_right e3 hkρ.le
  have f5 := mul_lt_mul_of_pos_left h9 hQ0
  have hP : 0 < Q * (C * ((|K| + 1) * r)) := mul_pos hQ0 (mul_pos hC (mul_pos hK hr0))
  rw [mul_div_assoc', div_lt_div_iff₀ hkρ hkr]
  linarith

theorem cor_tail_ge_at_zero (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (normalCdf (0 * t) - 1 / 2) * (γ[n]).real (tailSet u t ∆ halfSpace u 0) = 0 := by
  rw [zero_mul, normalCdf_zero, sub_self, zero_mul]

theorem cor_tail_spectral_bound {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t r : ℝ}
    (ht : 0 < t) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ x, ((halfSpace u 0).indicator 1 x - (tailSet u t).indicator 1 x) *
        ornsteinUhlenbeck r
          (fun y ↦ (halfSpace u 0).indicator 1 y - (tailSet u t).indicator 1 y) x ∂γ[n] ≤
      r * (γ[n]).real (tailSet u t ∆ halfSpace u 0) := by
  have hA := measurableSet_tailSet u t
  have hH := measurableSet_halfSpace u 0
  have hb : (γ[n]).real (halfSpace u 0) = (γ[n]).real (tailSet u t) := by
    rw [(cor_half_param hu 0).2 rfl, measureReal_tailSet hu ht]
  have hf := (linearGrowth_indicator hH).sub (linearGrowth_indicator hA)
  have h0 := integral_indicator_sub_halfSpace hA u hb
  have h1 := integral_inner_mul_indicator_sub hA hu (setIntegral_tailSet hu ht) 0
  have key := cor_spectral_mean_zero hf h0 hu h1 hr0 hr1
  have hsq : ∫ x, ((halfSpace u 0).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      (tailSet u t).indicator 1 x) ^ 2 ∂γ[n] = (γ[n]).real (tailSet u t ∆ halfSpace u 0) := by
    rw [← integral_indicator_one (hA.symmDiff hH)]
    congr 1
    funext x
    rw [← sq_abs, abs_indicator_sub_indicator]
    by_cases hx : x ∈ tailSet u t ∆ halfSpace u 0
    · rw [indicator_of_mem hx, Pi.one_apply, one_pow]
    · rw [indicator_of_notMem hx, sq, zero_mul]
  rw [hsq] at key
  exact key

theorem cor_tail_deficit_ge {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t r : ℝ}
    (ht : 0 < t) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    2 * (1 - normalCdf t) * (2 * normalCdf (r * t) - 1 - r) ≤
      noiseStability r (halfSpace u 0) - noiseStability r (tailSet u t) := by
  have hA := measurableSet_tailSet u t
  have hH := measurableSet_halfSpace u 0
  rw [noiseStability_sub_noiseStability hA hH ⟨by linarith, hr1.le⟩]
  have h1 := integral_tailSet_ge hu ht hr0 hr1
  have h2 := cor_tail_spectral_bound hu ht hr0 hr1.le
  rw [measureReal_tailSet_symmDiff hu ht] at h1 h2
  linarith

theorem cor_tail_no_comparison_of_tendsto {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (k : ℝ → ℝ) (hk : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < k r) (hk0 : Tendsto k (𝓝[>] 0) (𝓝 0))
    (K : ℝ) :
    ∃ t : ℝ, 2 ≤ t ∧ ∃ r ρ : ℝ, 0 < r ∧ r < ρ ∧ ρ < 1 ∧
      K * ((noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t)) / k ρ) <
        (noiseStability r (halfSpace u 0) - noiseStability r (tailSet u t)) / k r := by
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hk
  have hδ0 : 0 < δ := hδ
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (δ / 2) (1 / 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    exact lt_min (by linarith) (by norm_num)
  have hρδ : ρ < δ := by
    rw [hρdef]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρh : ρ ≤ 1 / 2 := by
    rw [hρdef]
    exact min_le_right _ _
  have hρ1 : ρ < 1 := by linarith
  have hkρ : 0 < k ρ := hsub (show ρ ∈ Ioo 0 δ from ⟨hρ0, hρδ⟩)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = normalCdf 1 - 1 / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    have := strictMono_normalCdf (zero_lt_one' ℝ)
    rw [normalCdf_zero] at this
    rw [hcdef]
    linarith
  have hK : 0 < |K| + 1 := by positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = c * k ρ / (4 * (|K| + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hεdef]
    exact div_pos (mul_pos hc0 hkρ) (by positivity)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < k r ∧ k r < ε :=
    hk.and (hk0.eventually (gt_mem_nhds hε))
  obtain ⟨δ', hδ', hsub'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hδ'0 : 0 < δ' := hδ'
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (min (δ' / 2) (ρ / 2)) c := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hrdef]
    exact lt_min (lt_min (by linarith) (by linarith)) hc0
  have hrδ : r < δ' := by
    rw [hrdef]
    exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hrρ2 : r ≤ ρ / 2 := by
    rw [hrdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hrc : r ≤ c := by
    rw [hrdef]
    exact min_le_right _ _
  have hrρ : r < ρ := by linarith
  have hr1 : r < 1 := by linarith
  obtain ⟨hkr, hkrε⟩ : 0 < k r ∧ k r < ε := hsub' (show r ∈ Ioo 0 δ' from ⟨hr0, hrδ⟩)
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = r⁻¹ := ⟨_, rfl⟩
  have hrt : r * t = 1 := by
    rw [htdef]
    exact mul_inv_cancel₀ hr0.ne'
  have ht2 : 2 ≤ t := by nlinarith
  have ht0 : 0 < t := by linarith
  refine ⟨t, ht2, r, ρ, hr0, hrρ, hρ1, ?_⟩
  have hA := measurableSet_tailSet u t
  have hH := measurableSet_halfSpace u 0
  have hb : (γ[n]).real (halfSpace u 0) = (γ[n]).real (tailSet u t) := by
    rw [(cor_half_param hu 0).2 rfl, measureReal_tailSet hu ht0]
  have hΔρ0 : 0 ≤ noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t) :=
    sub_nonneg.2 (cor_borell hA hu hb ⟨hρ0.le, hρ1⟩)
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = 1 - normalCdf t := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQdef]
    linarith [normalCdf_lt_one t]
  have hup : noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t) ≤ 4 * Q := by
    have h1 := cor_deficit_le_symmDiff hA hH (ρ := ρ) ⟨hρ0.le, hρ1.le⟩
    rw [measureReal_tailSet_symmDiff hu ht0, ← hQdef] at h1
    linarith
  have hlow := cor_tail_deficit_ge hu ht0 hr0.le hr1
  have hΦ1 : normalCdf 1 = c + 1 / 2 := by linarith
  rw [hrt, hΦ1, ← hQdef] at hlow
  have hlow2 : 2 * Q * c ≤
      noiseStability r (halfSpace u 0) - noiseStability r (tailSet u t) := by
    nlinarith [mul_nonneg hQ0.le (sub_nonneg.2 hrc)]
  have f1 : K * (noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t)) * k r ≤
      (|K| + 1) * (noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t)) * k r :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) hΔρ0) hkr.le
  have f2 : (|K| + 1) * (noiseStability ρ (halfSpace u 0) - noiseStability ρ (tailSet u t)) *
      k r ≤ (|K| + 1) * (4 * Q) * k r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup hK.le) hkr.le
  have f3 : (|K| + 1) * (4 * Q) * k r ≤ (|K| + 1) * (4 * Q) * ε :=
    mul_le_mul_of_nonneg_left hkrε.le (mul_nonneg hK.le (by linarith))
  have f4 : (|K| + 1) * (4 * Q) * ε = Q * c * k ρ := by
    have hne : 4 * (|K| + 1) ≠ 0 := by positivity
    rw [hεdef, mul_div_assoc', div_eq_iff hne]
    ring
  have f5 := mul_le_mul_of_nonneg_right hlow2 hkρ.le
  have f6 : 0 < Q * c * k ρ := mul_pos (mul_pos hQ0 hc0) hkρ
  rw [mul_div_assoc', div_lt_div_iff₀ hkρ hkr]
  linarith

theorem cor_tail_not_monotone_of_tendsto {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (k : ℝ → ℝ) (hk : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < k r) (hk0 : Tendsto k (𝓝[>] 0) (𝓝 0)) :
    ∃ t : ℝ, 2 ≤ t ∧ ¬ MonotoneOn (fun ρ ↦ (noiseStability ρ (halfSpace u 0) -
      noiseStability ρ (tailSet u t)) / k ρ) (Ioo 0 1) := by
  obtain ⟨t, ht, r, ρ, hr0, hrρ, hρ1, h⟩ := cor_tail_no_comparison_of_tendsto hu k hk hk0 1
  refine ⟨t, ht, fun hmono ↦ ?_⟩
  have hm := hmono (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr0, by linarith⟩)
    (show ρ ∈ Ioo (0 : ℝ) 1 from ⟨by linarith, hρ1⟩) hrρ.le
  rw [one_mul] at h
  exact absurd hm (not_le.2 h)

theorem cor_not_exists_comparison :
    ¬ ∃ (k : ℝ → ℝ → ℝ) (K : ℝ),
      (∀ a ∈ Ioo (0 : ℝ) 1,
        Asymptotics.IsEquivalent (𝓝[<] 1) (fun ρ ↦ k ρ a) (fun ρ ↦ √(1 - ρ))) ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, Asymptotics.IsEquivalent (𝓝[>] 0) (fun ρ ↦ k ρ a) id) ∧
      ∀ a ∈ Ioo (0 : ℝ) 1, ∀ (m : ℕ) (A : Set (EuclideanSpace ℝ (Fin m))), MeasurableSet A →
        (γ[m]).real A = a → ∀ r ρ : ℝ, 0 < r → r < ρ → ρ < 1 →
        (halfSpaceNoiseStability r a - noiseStability r A) / k r a ≤
          K * ((halfSpaceNoiseStability ρ a - noiseStability ρ A) / k ρ a) := by
  rintro ⟨k, K, -, h0, hcomp⟩
  have ha : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hk : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < k r (1 / 2) ∧ k r (1 / 2) ≤ 2 * r := by
    filter_upwards [(h0 _ ha).isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num),
      self_mem_nhdsWithin] with r h hr
    have hr0 : 0 < r := hr
    simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs] at h
    rw [abs_of_pos hr0, abs_le] at h
    constructor <;> linarith [h.1, h.2]
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hk
  have hu : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  obtain ⟨t, ht, r, ρ, hr0, hrρ, hρ1, hlt⟩ := cor_tail_no_comparison hu
    (fun r ↦ k r (1 / 2)) (C := 2) (K := K) hδ (fun r hr ↦ hsub hr)
  have hprof : ∀ σ ∈ Ico (0 : ℝ) 1, halfSpaceNoiseStability σ (1 / 2) =
      noiseStability σ (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) := by
    intro σ hσ
    rw [cor_halfSpace_profile hu 0 hσ, (cor_half_param hu 0).2 rfl]
  have h := hcomp _ ha 1 _ (measurableSet_tailSet _ t) (measureReal_tailSet hu (by linarith))
    r ρ hr0 hrρ hρ1
  rw [hprof r ⟨hr0.le, by linarith⟩, hprof ρ ⟨by linarith, hρ1⟩] at h
  exact absurd h (not_le.2 hlt)

end P0016
