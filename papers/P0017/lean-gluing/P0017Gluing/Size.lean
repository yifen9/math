module

public import P0017Gluing.Tight

public section

universe u

namespace P0017Gluing

open B0073 Filter Topology
open scoped ENNReal

theorem card_vertex_le_two_mul (N : Network) (hc : N.underlyingGraph.Connected) (u w : N.V)
    (huw : u ≠ w) : Fintype.card N.V ≤ 2 * Fintype.card N.E := by
  have hinc : ∀ v, ∃ x : N.E × Bool,
      (if x.2 then (N.ends x.1).1 else (N.ends x.1).2) = v := by
    intro v
    obtain ⟨y, hy⟩ : ∃ y, y ≠ v := by
      by_cases h : u = v
      · exact ⟨w, fun h' => huw (h.trans h'.symm)⟩
      · exact ⟨u, h⟩
    obtain ⟨q⟩ := hc.preconnected v y
    cases q with
    | nil => exact absurd rfl hy
    | cons hadj _ =>
      rw [Network.underlyingGraph, SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with ⟨e, he⟩ | ⟨e, he⟩
      · exact ⟨(e, true), by simp [he]⟩
      · exact ⟨(e, false), by simp [he]⟩
  choose g hg using hinc
  have hinj : Function.Injective g := fun a b h => by
    have := congrArg (fun x : N.E × Bool => if x.2 then (N.ends x.1).1 else (N.ends x.1).2) h
    simpa only [hg] using this
  calc Fintype.card N.V ≤ Fintype.card (N.E × Bool) := Fintype.card_le_of_injective g hinj
    _ = 2 * Fintype.card N.E := by rw [Fintype.card_prod, Fintype.card_bool, mul_comm]

theorem tendsto_log_cast : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_inv_cast : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem tendsto_const_div_log_cast (c : ℝ) :
    Tendsto (fun k : ℕ => c / Real.log k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_log_cast

theorem tendsto_log_log_div_log_cast :
    Tendsto (fun k : ℕ => Real.log (Real.log k) / Real.log k) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_cast
  refine h.congr fun k => ?_
  simp [Function.comp]

theorem log_cast_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Real.log k :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < k))

theorem tendsto_size_ratio {c₀ c₁ : ℝ} {L : ℕ → ℝ}
    (hlow : ∀ k : ℕ, 2 ≤ k → 6 * (k * Real.log k) ≤ L k)
    (hupp : ∀ k : ℕ, 2 ≤ k → L k ≤ c₁ + Real.log k + (k + 3) * (c₀ + 6 * Real.log k)) :
    Tendsto (fun k : ℕ => L k / (k * Real.log k)) atTop (𝓝 6) := by
  set T : ℕ → ℝ := fun k => c₁ / Real.log k * (k : ℝ)⁻¹ + (k : ℝ)⁻¹ +
    (1 + 3 * (k : ℝ)⁻¹) * (c₀ / Real.log k + 6) with hT
  have hlim : Tendsto T atTop (𝓝 6) := by
    have h := (((tendsto_const_div_log_cast c₁).mul tendsto_inv_cast).add tendsto_inv_cast).add
      (((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (3 : ℝ))).mul
        tendsto_inv_cast)).mul ((tendsto_const_div_log_cast c₀).add
          (tendsto_const_nhds (x := (6 : ℝ)))))
    have e : (0 : ℝ) * 0 + 0 + (1 + 3 * 0) * (0 + 6) = 6 := by norm_num
    rw [e] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hl := log_cast_pos hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [le_div_iff₀ (mul_pos hk0 hl)]
    exact hlow k hk
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hl := log_cast_pos hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [div_le_iff₀ (mul_pos hk0 hl)]
    refine (hupp k hk).trans (le_of_eq ?_)
    simp only [hT]
    field_simp

theorem tendsto_bound_mul {a b d c : ℝ} {L : ℕ → ℝ}
    (hlow : ∀ k : ℕ, 2 ≤ k → 6 * (k * Real.log k) ≤ L k)
    (hL : Tendsto (fun k : ℕ => L k / (k * Real.log k)) atTop (𝓝 6)) :
    Tendsto (fun k : ℕ => (a + (b / k + d / k ^ 2) * c) / (k + 3) * (L k / Real.log (L k)))
      atTop (𝓝 (6 * a)) := by
  have hlog : Tendsto (fun k : ℕ => Real.log (L k) / Real.log k) atTop (𝓝 1) := by
    have h := (((hL.log (by norm_num)).div_atTop tendsto_log_cast).add
      (tendsto_const_nhds (x := (1 : ℝ)))).add tendsto_log_log_div_log_cast
    rw [zero_add, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hl := log_cast_pos hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkl := mul_pos hk0 hl
    have hu : 0 < L k / (k * Real.log k) :=
      div_pos (lt_of_lt_of_le (by positivity) (hlow k hk)) hkl
    have hLk : L k = L k / (k * Real.log k) * (k * Real.log k) := by field_simp
    conv_rhs => rw [hLk]
    rw [Real.log_mul hu.ne' hkl.ne', Real.log_mul hk0.ne' hl.ne']
    field_simp
    ring
  have h := ((((tendsto_const_nhds (x := a)).add
    ((((tendsto_const_nhds (x := b)).mul tendsto_inv_cast).add
      ((tendsto_const_nhds (x := d)).mul (tendsto_inv_cast.mul tendsto_inv_cast))).mul
        (tendsto_const_nhds (x := c)))).mul (tendsto_natCast_div_add_atTop (3 : ℝ))).mul
          hL).mul (hlog.inv₀ one_ne_zero)
  have e : (a + (b * 0 + d * (0 * 0)) * c) * 1 * 6 * (1 : ℝ)⁻¹ = 6 * a := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hl := log_cast_pos hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hL1 : 1 < L k := by
    have h1 : (1 : ℝ) < 6 * (k * Real.log k) := by
      have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have h3 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num at this ⊢
        linarith
      have h4 : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) h2
      nlinarith
    exact h1.trans_le (hlow k hk)
  have hlL : 0 < Real.log (L k) := Real.log_pos hL1
  field_simp

theorem slack_real_le (F r s κ : ℝ) (n : ℕ) (hF0 : 0 ≤ F) (hF : F ≤ r * (s ^ 2 * κ ^ 6))
    (hr1 : 1 ≤ r) (hrs : r ≤ s) (hs2 : 2 ≤ s) (hκ : 2 ≤ κ) :
    3 * (3 * F + 2) * ((3 * F + 2) * (2 * r + 3) + 1) ^ n ≤
      3 * (32 * s ^ 4 * κ ^ 6) ^ (n + 1) := by
  have hs1 : 1 ≤ s ^ 2 := by nlinarith
  have hk1 : 1 ≤ κ ^ 6 := one_le_pow₀ (by linarith)
  have hY1 : 1 ≤ r * (s ^ 2 * κ ^ 6) :=
    one_le_mul_of_one_le_of_one_le hr1 (one_le_mul_of_one_le_of_one_le hs1 hk1)
  have hrY : r * (r * (s ^ 2 * κ ^ 6)) ≤ s ^ 4 * κ ^ 6 := by
    have hr2 : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith) hrs 2
    have hk6 : 0 ≤ s ^ 2 * κ ^ 6 := by positivity
    calc r * (r * (s ^ 2 * κ ^ 6)) = r ^ 2 * (s ^ 2 * κ ^ 6) := by ring
      _ ≤ s ^ 2 * (s ^ 2 * κ ^ 6) := mul_le_mul_of_nonneg_right hr2 hk6
      _ = s ^ 4 * κ ^ 6 := by ring
  have hrY1 : 1 ≤ r * (r * (s ^ 2 * κ ^ 6)) := one_le_mul_of_one_le_of_one_le hr1 hY1
  have hW0 : 0 ≤ s ^ 4 * κ ^ 6 := by positivity
  have hD0 : 0 ≤ 3 * F + 2 := by linarith
  have hD : 3 * F + 2 ≤ 5 * (r * (s ^ 2 * κ ^ 6)) := by linarith
  have hU0 : 0 ≤ (3 * F + 2) * (2 * r + 3) + 1 :=
    add_nonneg (mul_nonneg hD0 (by linarith)) zero_le_one
  have hDU : 3 * F + 2 ≤ (3 * F + 2) * (2 * r + 3) + 1 := by nlinarith
  have hU1 : (3 * F + 2) * (2 * r + 3) ≤ 5 * (r * (s ^ 2 * κ ^ 6)) * (5 * r) :=
    mul_le_mul hD (by linarith) (by linarith) (by linarith)
  have hUW : (3 * F + 2) * (2 * r + 3) + 1 ≤ 32 * s ^ 4 * κ ^ 6 := by nlinarith
  calc 3 * (3 * F + 2) * ((3 * F + 2) * (2 * r + 3) + 1) ^ n
      ≤ 3 * ((3 * F + 2) * (2 * r + 3) + 1) * ((3 * F + 2) * (2 * r + 3) + 1) ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDU (by norm_num))
          (pow_nonneg hU0 _)
    _ = 3 * ((3 * F + 2) * (2 * r + 3) + 1) ^ (n + 1) := by ring
    _ ≤ 3 * (32 * s ^ 4 * κ ^ 6) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU0 hUW _) (by norm_num)

theorem log_size_eq (s κ : ℝ) (hs : 0 < s) (hκ : 0 < κ) (n : ℕ) :
    Real.log (186 * s * κ * (32 * s ^ 4 * κ ^ 6) ^ n) =
      Real.log (186 * s) + Real.log κ + n * (Real.log (32 * s ^ 4) + 6 * Real.log κ) := by
  have h1 : (0 : ℝ) < 186 * s := by positivity
  have h2 : (0 : ℝ) < 32 * s ^ 4 := by positivity
  have h3 : (0 : ℝ) < κ ^ 6 := by positivity
  rw [Real.log_mul (x := 186 * s * κ) (by positivity) (by positivity),
    Real.log_mul (x := 186 * s) (y := κ) h1.ne' hκ.ne', Real.log_pow,
    Real.log_mul (x := 32 * s ^ 4) (y := κ ^ 6) h2.ne' h3.ne', Real.log_pow]
  push_cast
  ring

theorem size_uniform (s κ : ℝ) (hs : 2 ≤ s) (hκ : 2 ≤ κ) :
    Real.log (186 * s) + Real.log κ + (κ + 3) * (Real.log (32 * s ^ 4) + 6 * Real.log κ) ≤
      (33 + 21 / 2 * Real.logb 2 s) * (κ * Real.log κ) := by
  have hs0 : 0 < s := by linarith
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLl : Real.log 2 ≤ Real.log κ := Real.log_le_log (by norm_num) hκ
  have hLs : Real.log 2 ≤ Real.log s := Real.log_le_log (by norm_num) hs
  have h186 : Real.log 186 ≤ 8 * Real.log 2 := by
    calc Real.log 186 ≤ Real.log ((2 : ℝ) ^ 8) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 8 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have e1 : Real.log (186 * s) = Real.log 186 + Real.log s :=
    Real.log_mul (by norm_num) hs0.ne'
  have e2 : Real.log (32 * s ^ 4) = 5 * Real.log 2 + 4 * Real.log s := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    push_cast
    ring
  have e3 : Real.logb 2 s = Real.log s / Real.log 2 := rfl
  have hσ0 : 0 ≤ Real.log s := hL.le.trans hLs
  have hq : Real.log s ≤ Real.log s / Real.log 2 * Real.log κ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    nlinarith [mul_le_mul_of_nonneg_left hLl hσ0]
  have hk0 : (0 : ℝ) ≤ κ := by linarith
  have h1 : κ * Real.log 2 ≤ κ * Real.log κ := mul_le_mul_of_nonneg_left hLl hk0
  have h2 : 2 * Real.log κ ≤ κ * Real.log κ := mul_le_mul_of_nonneg_right hκ (hL.le.trans hLl)
  have h3 : 2 * Real.log s ≤ κ * Real.log s := mul_le_mul_of_nonneg_right hκ hσ0
  have h4 : κ * Real.log s ≤ κ * (Real.log s / Real.log 2 * Real.log κ) :=
    mul_le_mul_of_nonneg_left hq hk0
  have h5 : 0 ≤ κ * Real.log κ := mul_nonneg hk0 (hL.le.trans hLl)
  rw [e1, e2, e3]
  have e4 : (33 + 21 / 2 * (Real.log s / Real.log 2)) * (κ * Real.log κ) =
      33 * (κ * Real.log κ) + 21 / 2 * (κ * (Real.log s / Real.log 2 * Real.log κ)) := by ring
  rw [e4]
  nlinarith

theorem ofReal_inv_le_one_div {a b : ℝ≥0∞} {x : ℝ} (ha : a = 1) (hb : b ≤ ENNReal.ofReal x) :
    ENNReal.ofReal x⁻¹ ≤ a / b := by
  rw [ha, one_div]
  rcases le_or_gt x 0 with hx | hx
  · rw [ENNReal.ofReal_of_nonpos hx, nonpos_iff_eq_zero] at hb
    rw [hb, ENNReal.inv_zero]
    exact le_top
  · rw [ENNReal.ofReal_inv_of_pos hx]
    exact ENNReal.inv_le_inv.mpr hb

section

open B0073.Construction B0152 B0152.Separation

variable {P : Finset ℕ} (hprime : ∀ p ∈ P, p.Prime) {k : ℕ}

include hprime in
theorem slack_le (hP : P.Nonempty) (hk : 2 ≤ k) :
    (slack P k : ℝ) ≤ 3 * (32 * ((P.sup id : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 6) ^ (k + 3) := by
  have hF := fieldSum_le hprime hk
  have hF' : (fieldSum P k : ℝ) ≤ P.card * (((P.sup id : ℕ) : ℝ) ^ 2 * (k : ℝ) ^ 6) := by
    exact_mod_cast hF
  have hS : (slack P k : ℝ) = 3 * (3 * (fieldSum P k : ℝ) + 2) *
      ((3 * (fieldSum P k : ℝ) + 2) * (2 * (P.card : ℝ) + 3) + 1) ^ (k + 2) := by
    unfold slack maxDegree
    push_cast
    ring
  rw [hS]
  exact slack_real_le _ _ _ _ (k + 2) (Nat.cast_nonneg _) hF'
    (by exact_mod_cast Finset.card_pos.2 hP) (by exact_mod_cast card_le_sup hprime)
    (by exact_mod_cast two_le_sup hprime hP) (by exact_mod_cast hk)

theorem card_vertex_le_size (hP : P.Nonempty) (hk : 2 ≤ k)
    (σ : (data hprime hP hk).Assignment) :
    (Fintype.card (GluingData.network (data hprime hP hk) σ).V : ℝ) ≤
      186 * ((P.sup id : ℕ) : ℝ) * k *
        (32 * ((P.sup id : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 6) ^ (k + 3) := by
  have hM : 0 < (data hprime hP hk).sessions := sessionCount_pos (P := P) hk
  have hconn : (GluingData.network (data hprime hP hk) σ).underlyingGraph.Connected :=
    GluingData.network_connected σ (fun i v => by
      have : Fact i.1.Prime := ⟨hprime _ i.2⟩
      exact Layer.reachable_hub hk v)
  have hleaf := GluingData.network_hasLeafTerminals (G := data hprime hP hk) σ
  have hE : Fintype.card (GluingData.network (data hprime hP hk) σ).E =
      Fintype.card (data hprime hP hk).CoreEdge + (data hprime hP hk).sessions * 2 := by
    refine Fintype.card_sum.trans ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have h2 := (card_vertex_le_two_mul _ hconn _ _ (hleaf.2.2.1 ⟨0, hM⟩ ⟨0, hM⟩)).trans_eq
    (congrArg (2 * ·) hE)
  have h2' : (Fintype.card (GluingData.network (data hprime hP hk) σ).V : ℝ) ≤
      2 * ((Fintype.card (data hprime hP hk).CoreEdge : ℝ) + (sessionCount P k : ℝ) * 2) := by
    exact_mod_cast h2
  have hC := gluing_card_coreEdge_le_tight hprime hP hk
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h27 : 27 / (k : ℝ) ≤ 27 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hkr
  have h42 : 42 / (k : ℝ) ^ 2 ≤ 42 / 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hr0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hrs : (P.card : ℝ) ≤ ((P.sup id : ℕ) : ℝ) := by exact_mod_cast card_le_sup hprime
  have hT0 : (0 : ℝ) ≤ sessionCount P k := Nat.cast_nonneg _
  have hb : (27 / (k : ℝ) + 42 / (k : ℝ) ^ 2) * P.card ≤ 24 * P.card :=
    mul_le_mul_of_nonneg_right (by linarith) hr0
  have hC' : (Fintype.card (data hprime hP hk).CoreEdge : ℝ) ≤
      sessionCount P k * (5 * (P.card : ℝ) - 2 + 24 * P.card) :=
    hC.trans (mul_le_mul_of_nonneg_left (by linarith) hT0)
  have hMX : (sessionCount P k : ℝ) = k * slack P k := by
    unfold sessionCount
    push_cast
    ring
  have hsl := slack_le hprime hP hk
  have hX0 : (0 : ℝ) ≤ (32 * ((P.sup id : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 6) ^ (k + 3) := by positivity
  have hsX := mul_le_mul_of_nonneg_right hrs (mul_nonneg hk0.le hX0)
  have hs0 : (0 : ℝ) ≤ ((P.sup id : ℕ) : ℝ) * (k * (32 * ((P.sup id : ℕ) : ℝ) ^ 4 *
      (k : ℝ) ^ 6) ^ (k + 3)) := mul_nonneg (hr0.trans hrs) (mul_nonneg hk0.le hX0)
  calc (Fintype.card (GluingData.network (data hprime hP hk) σ).V : ℝ)
      ≤ 58 * P.card * sessionCount P k := by linarith
    _ = 58 * P.card * k * slack P k := by rw [hMX]; ring
    _ ≤ 58 * P.card * k * (3 * (32 * ((P.sup id : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 6) ^ (k + 3)) :=
        mul_le_mul_of_nonneg_left hsl (by positivity)
    _ ≤ _ := by nlinarith


include hprime in
theorem exists_network_size (hP : P.Nonempty) (k : ℕ) (hk : 2 ≤ k) :
    ∃ N : Network, N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧
      N.HasLeafTerminals ∧
      6 * (k * Real.log k) ≤ Real.log (Fintype.card N.V) ∧
      Real.log (Fintype.card N.V) ≤ sizeConstant P * (k * Real.log k) ∧
      Real.log (Fintype.card N.V) ≤ Real.log (186 * ((P.sup id : ℕ) : ℝ)) + Real.log k +
        (k + 3) * (Real.log (32 * ((P.sup id : ℕ) : ℝ) ^ 4) + 6 * Real.log k) ∧
      (∀ p ∈ P, ∀ (K : Type u) [Field K] [CharP K p],
        N.linearCodingCapacity K = 1 ∧ N.AchievesRate K (2 * exponent p k) (2 * exponent p k)) ∧
      (∀ p ∈ P, ∀ [Fact p.Prime], N.AchievesRate (codingField p k) 1 1) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        N.linearCodingCapacity K ≤
          ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) /
            (k + 3))) ∧
      N.fractionalFlowRate ≤
        ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3)) := by
  obtain ⟨σ, hcyc, hinj⟩ := exists_assignment hprime hP hk
  have hsp := baseDemandOf_injective hprime hP hk
  have hM : 0 < (data hprime hP hk).sessions := sessionCount_pos (P := P) hk
  have hV := card_vertex_le_size hprime hP hk σ
  have hs0 : (0 : ℝ) < ((P.sup id : ℕ) : ℝ) := by
    have := two_le_sup hprime hP
    exact_mod_cast (by omega : 0 < P.sup id)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hpos : (0 : ℝ) < Fintype.card (GluingData.network (data hprime hP hk) σ).V := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨(Sum.inl () : (data hprime hP hk).Vertex)⟩
  have hlog := Real.log_le_log hpos hV
  rw [log_size_eq _ _ hs0 hk0 (k + 3)] at hlog
  have e : ((k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 := by norm_num
  rw [e] at hlog
  refine ⟨GluingData.network (data hprime hP hk) σ,
    GluingData.network_isSimple hcyc hsp (by omega),
    GluingData.network_connected σ (fun i v => ?_), fun _ => rfl,
    GluingData.network_hasLeafTerminals σ, log_card_vertex_ge hprime hP hk,
    log_card_vertex_le hprime hP hk, hlog, fun p hp K _ _ => ?_, fun p hp _ => ?_,
    fun K _ _ => ?_, ?_⟩
  · have : Fact i.1.Prime := ⟨hprime _ i.2⟩
    exact Layer.reachable_hub hk v
  · have : Fact p.Prime := ⟨hprime p hp⟩
    have hm : 0 < 2 * exponent p k := by
      have := exponent_pos (p := p) (k := k)
      omega
    have hlayer : ((data hprime hP hk).layer ⟨p, hp⟩).AchievesRate K (2 * exponent p k)
        (2 * exponent p k) := Layer.achievesRate_charP hk K
    have h : (GluingData.network (data hprime hP hk) σ).AchievesRate K (2 * exponent p k)
        (2 * exponent p k) := by
      by_cases hi : (⟨p, hp⟩ : (data hprime hP hk).I) = (data hprime hP hk).base
      · rw [hi] at hlayer
        exact GluingData.achievesRate_base hsp (fun _ => rfl) hlayer
      · exact GluingData.achievesRate_attached hinj ⟨⟨p, hp⟩, hi⟩ (fun _ => rfl) hlayer
    exact ⟨Network.linearCodingCapacity_eq_one _ (GluingData.network_hasLeafTerminals σ)
      (fun _ => rfl) ⟨0, hM⟩ hm h, h⟩
  · have hlayer : ((data hprime hP hk).layer ⟨p, hp⟩).AchievesRate (codingField p k) 1 1 :=
      Layer.achievesRate_of_network (Construction.network_achievesRate hk)
    by_cases hi : (⟨p, hp⟩ : (data hprime hP hk).I) = (data hprime hP hk).base
    · rw [hi] at hlayer
      exact GluingData.achievesRate_base hsp (fun _ => rfl) hlayer
    · exact GluingData.achievesRate_attached hinj ⟨⟨p, hp⟩, hi⟩ (fun _ => rfl) hlayer
  · exact (GluingData.linearCodingCapacity_le hcyc hsp (by omega) hM K).trans
      (ENNReal.ofReal_le_ofReal (ratio_le_tight hprime hP hk))
  · exact (GluingData.fractionalFlowRate_le hcyc hsp (by omega) hM).trans
      (ENNReal.ofReal_le_ofReal (ratio_le_tight hprime hP hk))

end

theorem cor_simultaneous_vertices : ∀ P : Finset ℕ, P.Nonempty → (∀ p ∈ P, p.Prime) →
    ∃ N : ℕ → Network, (∀ k, 2 ≤ k →
      (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
      (N k).HasLeafTerminals ∧
      6 * (k * Real.log k) ≤ Real.log (Fintype.card (N k).V) ∧
      Real.log (Fintype.card (N k).V) ≤
        (31 + Real.logb 2 (99 * P.card) +
          5 * Real.logb 2 (6 * (2 * P.card + 3) * P.card * ((P.sup id : ℕ) : ℝ) ^ 2)) *
          (k * Real.log k) ∧
      Real.log (Fintype.card (N k).V) ≤
        (33 + 21 / 2 * Real.logb 2 ((P.sup id : ℕ) : ℝ)) * (k * Real.log k) ∧
      (∀ p ∈ P, ∀ (K : Type u) [Field K] [CharP K p],
        (N k).linearCodingCapacity K = 1 ∧
          (N k).AchievesRate K (2 * Nat.clog p (k ^ 3)) (2 * Nat.clog p (k ^ 3))) ∧
      (∀ p ∈ P, ∀ [Fact p.Prime],
        (N k).AchievesRate (GaloisField p (2 * Nat.clog p (k ^ 3))) 1 1) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        (N k).linearCodingCapacity K ≤
          ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3))) ∧
      (N k).fractionalFlowRate ≤
        ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3)) ∧
      ∀ p ∈ P, ∀ (K : Type u) [Field K] [CharP K p] (L : Type u) [Field L] [CharZero L],
        ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3))⁻¹ ≤
            (N k).linearCodingCapacity K / (N k).linearCodingCapacity L ∧
          ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3))⁻¹ ≤
            (N k).linearCodingCapacity K / (N k).fractionalFlowRate) ∧
    Tendsto (fun k : ℕ => Real.log (Fintype.card (N k).V) / (k * Real.log k)) atTop (𝓝 6) ∧
    Tendsto (fun k : ℕ => (5 * (P.card : ℝ) - 2 + (1158 / k + 2304 / k ^ 2) * P.card) / (k + 3) *
      (Real.log (Fintype.card (N k).V) / Real.log (Real.log (Fintype.card (N k).V))))
      atTop (𝓝 (6 * (5 * (P.card : ℝ) - 2))) ∧
    Tendsto (fun k : ℕ => (5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3) *
      (Real.log (Fintype.card (N k).V) / Real.log (Real.log (Fintype.card (N k).V))))
      atTop (𝓝 (6 * (5 * (P.card : ℝ) - 2))) ∧
    Tendsto (fun k : ℕ => ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3))⁻¹ /
      (Real.log (Fintype.card (N k).V) / Real.log (Real.log (Fintype.card (N k).V))))
      atTop (𝓝 (6 * (5 * (P.card : ℝ) - 2))⁻¹) := by
  intro P hP hprime
  have hs2 : (2 : ℝ) ≤ ((P.sup id : ℕ) : ℝ) := by
    exact_mod_cast B0152.Separation.two_le_sup hprime hP
  have h : ∀ k : ℕ, ∃ N : Network, 2 ≤ k →
      N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧
      N.HasLeafTerminals ∧
      6 * (k * Real.log k) ≤ Real.log (Fintype.card N.V) ∧
      Real.log (Fintype.card N.V) ≤
        (31 + Real.logb 2 (99 * P.card) +
          5 * Real.logb 2 (6 * (2 * P.card + 3) * P.card * ((P.sup id : ℕ) : ℝ) ^ 2)) *
          (k * Real.log k) ∧
      Real.log (Fintype.card N.V) ≤
        (33 + 21 / 2 * Real.logb 2 ((P.sup id : ℕ) : ℝ)) * (k * Real.log k) ∧
      Real.log (Fintype.card N.V) ≤ Real.log (186 * ((P.sup id : ℕ) : ℝ)) + Real.log k +
        (k + 3) * (Real.log (32 * ((P.sup id : ℕ) : ℝ) ^ 4) + 6 * Real.log k) ∧
      (∀ p ∈ P, ∀ (K : Type u) [Field K] [CharP K p],
        N.linearCodingCapacity K = 1 ∧
          N.AchievesRate K (2 * Nat.clog p (k ^ 3)) (2 * Nat.clog p (k ^ 3))) ∧
      (∀ p ∈ P, ∀ [Fact p.Prime],
        N.AchievesRate (GaloisField p (2 * Nat.clog p (k ^ 3))) 1 1) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        N.linearCodingCapacity K ≤
          ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3))) ∧
      N.fractionalFlowRate ≤
        ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3)) := by
    intro k
    by_cases hk : 2 ≤ k
    · obtain ⟨N, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11, h12⟩ :=
        exists_network_size.{u} hprime hP k hk
      have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
      refine ⟨N, fun _ => ⟨h1, h2, h3, h4, h5,
        h6.trans_eq (by rw [B0152.Separation.sizeConstant_eq]),
        h8.trans (size_uniform _ _ hs2 hkr), h8, fun p hp K _ _ => ?_, fun p hp _ => ?_,
        h11, h12⟩⟩
      · rw [← B0152.Separation.exponent_eq_clog (hprime p hp).one_lt hk]
        exact h9 p hp K
      · rw [← B0152.Separation.exponent_eq_clog (hprime p hp).one_lt hk]
        exact h10 p hp
    · exact ⟨B0073.BravermanHe.network, fun h => absurd h hk⟩
  choose N hN using h
  have hlow : ∀ k : ℕ, 2 ≤ k → 6 * (k * Real.log k) ≤ Real.log (Fintype.card (N k).V) :=
    fun k hk => (hN k hk).2.2.2.2.1
  have hupp : ∀ k : ℕ, 2 ≤ k → Real.log (Fintype.card (N k).V) ≤
      Real.log (186 * ((P.sup id : ℕ) : ℝ)) + Real.log k +
        (k + 3) * (Real.log (32 * ((P.sup id : ℕ) : ℝ) ^ 4) + 6 * Real.log k) :=
    fun k hk => (hN k hk).2.2.2.2.2.2.2.1
  have hL := tendsto_size_ratio hlow hupp
  have hB := tendsto_bound_mul (a := 5 * (P.card : ℝ) - 2) (b := 1158) (d := 2304)
    (c := (P.card : ℝ)) hlow hL
  have hB' := tendsto_bound_mul (a := 5 * (P.card : ℝ) - 2) (b := 27) (d := 42)
    (c := (P.card : ℝ)) hlow hL
  have hr1 : (1 : ℝ) ≤ P.card := by exact_mod_cast Finset.card_pos.2 hP
  have hne : 6 * (5 * (P.card : ℝ) - 2) ≠ 0 := by
    intro h0
    linarith
  refine ⟨N, fun k hk => ?_, hL, hB, hB', (hB'.inv₀ hne).congr fun k => by
    rw [mul_inv]
    exact (div_eq_mul_inv _ _).symm⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9, h10, h11, h12⟩ := hN k hk
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h9, h10, h11, h12, fun p hp K _ _ L _ _ =>
    ⟨ofReal_inv_le_one_div (h9 p hp K).1 (h11 L), ofReal_inv_le_one_div (h9 p hp K).1 h12⟩⟩

end P0017Gluing
