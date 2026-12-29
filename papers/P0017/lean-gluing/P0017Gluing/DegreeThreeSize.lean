module

public import P0017Gluing.DegreeThree
public import P0017Gluing.Size

public section

universe u

namespace P0017Gluing

open B0073 Filter Topology
open scoped ENNReal

theorem tendsto_bound_mul_twelve {a b d c : ℝ} {L : ℕ → ℝ}
    (hlow : ∀ k : ℕ, 2 ≤ k → 12 * (k * Real.log k) ≤ L k)
    (hL : Tendsto (fun k : ℕ => L k / (k * Real.log k)) atTop (𝓝 12)) :
    Tendsto (fun k : ℕ => (a + (b / k + d / k ^ 2) * c) / (k + 3) * (L k / Real.log (L k)))
      atTop (𝓝 (12 * a)) := by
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
  have e : (a + (b * 0 + d * (0 * 0)) * c) * 1 * 12 * (1 : ℝ)⁻¹ = 12 * a := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hl := log_cast_pos hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hL1 : 1 < L k := by
    have h1 : (1 : ℝ) < 12 * (k * Real.log k) := by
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

theorem log_size_three_eq (s κ : ℝ) (hs : 0 < s) (hκ : 0 < κ) (n m : ℕ) :
    Real.log (2 * (2 * κ ^ 3) ^ m * (96 * s * κ * (32 * s ^ 4 * κ ^ 6) ^ n)) =
      Real.log (192 * s) + m * (Real.log 2 + 3 * Real.log κ) + Real.log κ +
        n * (Real.log (32 * s ^ 4) + 6 * Real.log κ) := by
  have h1 : Real.log (2 * (2 * κ ^ 3) ^ m) = Real.log 2 + m * (Real.log 2 + 3 * Real.log κ) := by
    rw [Real.log_mul (x := 2) (y := (2 * κ ^ 3) ^ m) (by norm_num) (by positivity),
      Real.log_pow, Real.log_mul (x := 2) (y := κ ^ 3) (by norm_num) (by positivity),
      Real.log_pow]
    push_cast
    ring
  have h2 : Real.log (96 * s * κ * (32 * s ^ 4 * κ ^ 6) ^ n) = Real.log (96 * s) + Real.log κ +
      n * (Real.log (32 * s ^ 4) + 6 * Real.log κ) := by
    rw [Real.log_mul (x := 96 * s * κ) (y := (32 * s ^ 4 * κ ^ 6) ^ n) (by positivity)
        (by positivity),
      Real.log_mul (x := 96 * s) (y := κ) (by positivity) hκ.ne', Real.log_pow,
      Real.log_mul (x := 32 * s ^ 4) (y := κ ^ 6) (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h3 : Real.log (192 * s) = Real.log 2 + Real.log (96 * s) := by
    rw [← Real.log_mul (x := 2) (y := 96 * s) (by norm_num) (by positivity)]
    congr 1
    ring
  rw [Real.log_mul (x := 2 * (2 * κ ^ 3) ^ m) (y := 96 * s * κ * (32 * s ^ 4 * κ ^ 6) ^ n)
    (by positivity) (by positivity), h1, h2, h3]
  ring

section

open B0073.Construction B0152 B0152.Separation

variable {P : Finset ℕ} (hprime : ∀ p ∈ P, p.Prime)

theorem exponent_le_cube {p k : ℕ} (hp : 1 < p) (hk : 2 ≤ k) : exponent p k ≤ k ^ 3 := by
  have h8 : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
  show max 1 (Nat.clog p (k ^ 3)) ≤ k ^ 3
  exact max_le (by omega) (Nat.clog_le_of_le_pow (Nat.lt_pow_self hp).le)

include hprime in
theorem exists_network_degree_three (hP : P.Nonempty) (k : ℕ) (hk : 2 ≤ k) :
    ∃ X : Network, X.IsSimple ∧ X.underlyingGraph.Connected ∧ (∀ e, X.cap e = 1) ∧
      X.HasLeafTerminals ∧
      (∀ v, (Finset.univ.filter fun e => (X.ends e).1 = v ∨ (X.ends e).2 = v).card ≤ 3) ∧
      12 * (k * Real.log k) ≤ Real.log (Fintype.card X.V) ∧
      Real.log (Fintype.card X.V) / 2 ≤
        (Real.log 12 / 2 + Real.log (192 * ((P.sup id : ℕ) : ℝ)) +
          ((P.sup id : ℕ) : ℝ) * Real.log 2) + Real.log k +
        (k + 3) * ((Real.log (32 * ((P.sup id : ℕ) : ℝ) ^ 4) + 3 * ((P.sup id : ℕ) : ℝ)) +
          6 * Real.log k) ∧
      (∀ p ∈ P, ∀ [Fact p.Prime], X.AchievesRate (ZMod p) 1 1) ∧
      (∀ p ∈ P, ∀ (K : Type u) [Field K] [CharP K p],
        X.linearCodingCapacity K = 1 ∧ X.AchievesRate K 1 1) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        X.linearCodingCapacity K ≤
          ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3))) ∧
      X.fractionalFlowRate ≤
        ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3)) := by
  obtain ⟨σ, hcyc, hinj⟩ := exists_assignment hprime hP hk
  have hsp := baseDemandOf_injective hprime hP hk
  have hM : 0 < (data hprime hP hk).sessions := sessionCount_pos (P := P) hk
  set N := GluingData.network (data hprime hP hk) σ
  have hsimple : N.IsSimple := GluingData.network_isSimple hcyc hsp (by omega)
  have hconn : N.underlyingGraph.Connected := GluingData.network_connected σ (fun i v => by
    have : Fact i.1.Prime := ⟨hprime _ i.2⟩
    exact Layer.reachable_hub hk v)
  have hleaf : N.HasLeafTerminals := GluingData.network_hasLeafTerminals σ
  have hrate : ∀ p ∈ P, ∀ (K : Type u) [Field K] [CharP K p],
      N.AchievesRate K (2 * exponent p k) (2 * exponent p k) := by
    intro p hp K _ _
    have : Fact p.Prime := ⟨hprime p hp⟩
    have hlayer : ((data hprime hP hk).layer ⟨p, hp⟩).AchievesRate K (2 * exponent p k)
        (2 * exponent p k) := Layer.achievesRate_charP hk K
    by_cases hi : (⟨p, hp⟩ : (data hprime hP hk).I) = (data hprime hP hk).base
    · rw [hi] at hlayer
      exact GluingData.achievesRate_base hsp (fun _ => rfl) hlayer
    · exact GluingData.achievesRate_attached hinj ⟨⟨p, hp⟩, hi⟩ (fun _ => rfl) hlayer
  have hpos : ∀ p ∈ P, 0 < 2 * exponent p k := fun p _ => by
    have := exponent_pos (p := p) (k := k)
    omega
  have hb : 0 < ∏ p ∈ P, 2 * exponent p k := Finset.prod_pos hpos
  have hbN : ∏ p ∈ P, 2 * exponent p k ≤ (2 * k ^ 3) ^ (P.sup id) := by
    have h8 : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
    calc ∏ p ∈ P, 2 * exponent p k ≤ (2 * k ^ 3) ^ P.card :=
          Finset.prod_le_pow_card P _ _ fun p hp =>
            Nat.mul_le_mul_left 2 (exponent_le_cube (hprime p hp).one_lt hk)
      _ ≤ (2 * k ^ 3) ^ (P.sup id) :=
          Nat.pow_le_pow_right (by omega) (card_le_sup hprime)
  obtain ⟨X, hs, hc, hl, hdeg, hconnX, -, -, -, -, hV4, hV12, hK, hKle, hflow⟩ :=
    cor_simultaneous_degree_three.{u} N P _ hb (fun _ => rfl) hsimple.1 ⟨⟨0, hM⟩⟩
      (fun K _ hK => by
        obtain ⟨p, hp, hKp⟩ := hK
        exact ⟨2 * exponent p k, hpos p hp, Finset.dvd_prod_of_mem _ hp, hrate p hp K⟩)
  generalize (∏ p ∈ P, 2 * exponent p k) = B at hb hbN hV4 hV12
  have hE : Fintype.card N.E = Fintype.card (data hprime hP hk).CoreEdge +
      (data hprime hP hk).sessions * 2 := by
    refine Fintype.card_sum.trans ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hSc : Fintype.card N.S = (data hprime hP hk).sessions := Fintype.card_fin _
  have hVN : Fintype.card N.V ≤ 2 * Fintype.card N.E :=
    card_vertex_le_two_mul _ hconn _ _ (hleaf.2.2.1 ⟨0, hM⟩ ⟨0, hM⟩)
  have hNe : Fintype.card N.V ≤ 2 * B * (Fintype.card N.E + Fintype.card N.S) := by
    have h1 := Nat.mul_le_mul (show 1 ≤ B from hb)
      (Nat.le_add_right (Fintype.card N.E) (Fintype.card N.S))
    have h2 : 2 * Fintype.card N.E ≤ 2 * B * (Fintype.card N.E + Fintype.card N.S) := by
      nlinarith [h1]
    exact hVN.trans h2
  have hVX : Fintype.card N.V * Fintype.card N.V ≤ Fintype.card X.V :=
    calc Fintype.card N.V * Fintype.card N.V
        ≤ (2 * B * (Fintype.card N.E + Fintype.card N.S)) *
            (2 * B * (Fintype.card N.E + Fintype.card N.S)) := Nat.mul_le_mul hNe hNe
      _ ≤ 4 * ((2 * B * (Fintype.card N.E + Fintype.card N.S)) *
            (2 * B * (Fintype.card N.E + Fintype.card N.S))) :=
          Nat.le_mul_of_pos_left _ (by norm_num)
      _ ≤ Fintype.card X.V := hV4
  have hVNpos : (0 : ℝ) < Fintype.card N.V := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨(Sum.inl () : (data hprime hP hk).Vertex)⟩
  have hcastX : ((Fintype.card N.V : ℝ) * Fintype.card N.V) ≤ Fintype.card X.V := by
    exact_mod_cast hVX
  have hVXpos : (0 : ℝ) < Fintype.card X.V := lt_of_lt_of_le (mul_pos hVNpos hVNpos) hcastX
  have hlow : 12 * (k * Real.log k) ≤ Real.log (Fintype.card X.V) := by
    have h6 : 6 * (k * Real.log k) ≤ Real.log (Fintype.card N.V) :=
      log_card_vertex_ge hprime hP hk
    have h := Real.log_le_log (mul_pos hVNpos hVNpos) hcastX
    rw [Real.log_mul hVNpos.ne' hVNpos.ne'] at h
    linarith
  have hs2 : (2 : ℝ) ≤ ((P.sup id : ℕ) : ℝ) := by exact_mod_cast two_le_sup hprime hP
  have hs0 : (0 : ℝ) < ((P.sup id : ℕ) : ℝ) := by linarith
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hC := gluing_card_coreEdge_le_tight hprime hP hk
  have h27 : 27 / (k : ℝ) ≤ 27 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hkr
  have h42 : 42 / (k : ℝ) ^ 2 ≤ 42 / 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hr0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hr1 : (1 : ℝ) ≤ P.card := by exact_mod_cast Finset.card_pos.2 hP
  have hrs : (P.card : ℝ) ≤ ((P.sup id : ℕ) : ℝ) := by exact_mod_cast card_le_sup hprime
  have hT0 : (0 : ℝ) ≤ sessionCount P k := Nat.cast_nonneg _
  have hb24 : (27 / (k : ℝ) + 42 / (k : ℝ) ^ 2) * P.card ≤ 24 * P.card :=
    mul_le_mul_of_nonneg_right (by linarith) hr0
  have hC' : (Fintype.card (data hprime hP hk).CoreEdge : ℝ) ≤
      sessionCount P k * (5 * (P.card : ℝ) - 2 + 24 * P.card) :=
    hC.trans (mul_le_mul_of_nonneg_left (by linarith) hT0)
  have hsess : ((data hprime hP hk).sessions : ℝ) = sessionCount P k := rfl
  have hES : (Fintype.card N.E : ℝ) + Fintype.card N.S ≤
      32 * ((P.sup id : ℕ) : ℝ) * sessionCount P k := by
    rw [hE, hSc]
    push_cast
    rw [hsess]
    linarith [mul_le_mul_of_nonneg_right hrs hT0, mul_le_mul_of_nonneg_right hr1 hT0,
      mul_nonneg hs0.le hT0]
  have hMX : (sessionCount P k : ℝ) = k * slack P k := by
    unfold sessionCount
    push_cast
    ring
  have hsl := slack_le hprime hP hk
  have hES2 : (Fintype.card N.E : ℝ) + Fintype.card N.S ≤
      96 * ((P.sup id : ℕ) : ℝ) * k *
        (32 * ((P.sup id : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 6) ^ (k + 3) := by
    have h1 : (sessionCount P k : ℝ) ≤
        k * (3 * (32 * ((P.sup id : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 6) ^ (k + 3)) := by
      rw [hMX]
      exact mul_le_mul_of_nonneg_left hsl hk0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 32 * ((P.sup id : ℕ) : ℝ))
    linarith [hES, h2]
  have hBR : (B : ℝ) ≤ (2 * (k : ℝ) ^ 3) ^ (P.sup id) := by exact_mod_cast hbN
  have he' : 2 * (B : ℝ) * ((Fintype.card N.E : ℝ) + Fintype.card N.S) ≤
      2 * (2 * (k : ℝ) ^ 3) ^ (P.sup id) *
        (96 * ((P.sup id : ℕ) : ℝ) * k *
          (32 * ((P.sup id : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 6) ^ (k + 3)) := by
    gcongr
  have hY0 : (0 : ℝ) ≤ 2 * (B : ℝ) * ((Fintype.card N.E : ℝ) + Fintype.card N.S) := by positivity
  have hV12r : (Fintype.card X.V : ℝ) ≤
      12 * ((2 * (B : ℝ) * ((Fintype.card N.E : ℝ) + Fintype.card N.S)) *
        (2 * (B : ℝ) * ((Fintype.card N.E : ℝ) + Fintype.card N.S))) := by
    exact_mod_cast hV12
  have hYY := mul_le_mul he' he' hY0 (hY0.trans he')
  have hVY := hV12r.trans (mul_le_mul_of_nonneg_left hYY (by norm_num))
  have hYpos : (0 : ℝ) < 2 * (2 * (k : ℝ) ^ 3) ^ (P.sup id) *
      (96 * ((P.sup id : ℕ) : ℝ) * k *
        (32 * ((P.sup id : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 6) ^ (k + 3)) := by
    positivity
  have hlogX := Real.log_le_log hVXpos hVY
  rw [Real.log_mul (x := 12) (by norm_num) (mul_pos hYpos hYpos).ne',
    Real.log_mul hYpos.ne' hYpos.ne', log_size_three_eq _ _ hs0 hk0] at hlogX
  have hlogk : Real.log k ≤ k + 3 := by
    have := Real.log_le_sub_one_of_pos hk0
    linarith
  have hsk := mul_le_mul_of_nonneg_left hlogk hs0.le
  have hupp : Real.log (Fintype.card X.V) / 2 ≤
      (Real.log 12 / 2 + Real.log (192 * ((P.sup id : ℕ) : ℝ)) +
        ((P.sup id : ℕ) : ℝ) * Real.log 2) + Real.log k +
      (k + 3) * ((Real.log (32 * ((P.sup id : ℕ) : ℝ) ^ 4) + 3 * ((P.sup id : ℕ) : ℝ)) +
        6 * Real.log k) := by
    push_cast at hlogX
    linarith [hlogX, hsk]
  refine ⟨X, hs, hconnX hconn, hc, hl, hdeg, hlow, hupp, fun p hp _ => ?_,
    fun p hp K _ _ => hK K ⟨p, hp, inferInstance⟩, fun K _ _ => ?_, ?_⟩
  · exact X.achievesRate_map (ULift.ringEquiv.toRingHom)
      (hK (ULift.{u} (ZMod p)) ⟨p, hp, inferInstance⟩).2
  · exact (hKle K).trans ((GluingData.linearCodingCapacity_le hcyc hsp (by omega) hM K).trans
      (ENNReal.ofReal_le_ofReal (ratio_le_tight hprime hP hk)))
  · exact hflow.trans ((GluingData.fractionalFlowRate_le hcyc hsp (by omega) hM).trans
      (ENNReal.ofReal_le_ofReal (ratio_le_tight hprime hP hk)))

end

theorem cor_simultaneous_degree_three_family : ∀ P : Finset ℕ, P.Nonempty → (∀ p ∈ P, p.Prime) →
    ∃ X : ℕ → Network, (∀ k, 2 ≤ k →
      (X k).IsSimple ∧ (X k).underlyingGraph.Connected ∧ (∀ e, (X k).cap e = 1) ∧
      (X k).HasLeafTerminals ∧
      (∀ v, (Finset.univ.filter fun e => ((X k).ends e).1 = v ∨ ((X k).ends e).2 = v).card ≤ 3) ∧
      12 * (k * Real.log k) ≤ Real.log (Fintype.card (X k).V) ∧
      (∀ p ∈ P, ∀ [Fact p.Prime], (X k).AchievesRate (ZMod p) 1 1) ∧
      (∀ p ∈ P, ∀ (K : Type u) [Field K] [CharP K p],
        (X k).linearCodingCapacity K = 1 ∧ (X k).AchievesRate K 1 1) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        (X k).linearCodingCapacity K ≤
          ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3))) ∧
      (X k).fractionalFlowRate ≤
        ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3))) ∧
    Tendsto (fun k : ℕ => Real.log (Fintype.card (X k).V) / (k * Real.log k)) atTop (𝓝 12) ∧
    Tendsto (fun k : ℕ => (5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3) *
      (Real.log (Fintype.card (X k).V) / Real.log (Real.log (Fintype.card (X k).V))))
      atTop (𝓝 (12 * (5 * (P.card : ℝ) - 2))) := by
  intro P hP hprime
  have h : ∀ k : ℕ, ∃ X : Network, 2 ≤ k →
      X.IsSimple ∧ X.underlyingGraph.Connected ∧ (∀ e, X.cap e = 1) ∧
      X.HasLeafTerminals ∧
      (∀ v, (Finset.univ.filter fun e => (X.ends e).1 = v ∨ (X.ends e).2 = v).card ≤ 3) ∧
      12 * (k * Real.log k) ≤ Real.log (Fintype.card X.V) ∧
      Real.log (Fintype.card X.V) / 2 ≤
        (Real.log 12 / 2 + Real.log (192 * ((P.sup id : ℕ) : ℝ)) +
          ((P.sup id : ℕ) : ℝ) * Real.log 2) + Real.log k +
        (k + 3) * ((Real.log (32 * ((P.sup id : ℕ) : ℝ) ^ 4) + 3 * ((P.sup id : ℕ) : ℝ)) +
          6 * Real.log k) ∧
      (∀ p ∈ P, ∀ [Fact p.Prime], X.AchievesRate (ZMod p) 1 1) ∧
      (∀ p ∈ P, ∀ (K : Type u) [Field K] [CharP K p],
        X.linearCodingCapacity K = 1 ∧ X.AchievesRate K 1 1) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        X.linearCodingCapacity K ≤
          ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3))) ∧
      X.fractionalFlowRate ≤
        ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3)) := by
    intro k
    by_cases hk : 2 ≤ k
    · obtain ⟨X, hX⟩ := exists_network_degree_three.{u} hprime hP k hk
      exact ⟨X, fun _ => hX⟩
    · exact ⟨B0073.BravermanHe.network, fun h => absurd h hk⟩
  choose X hX using h
  have hlow : ∀ k : ℕ, 2 ≤ k → 6 * (k * Real.log k) ≤ Real.log (Fintype.card (X k).V) / 2 :=
    fun k hk => by
      have := (hX k hk).2.2.2.2.2.1
      linarith
  have h6 := tendsto_size_ratio (L := fun k => Real.log (Fintype.card (X k).V) / 2) hlow
    (fun k hk => (hX k hk).2.2.2.2.2.2.1)
  have h12 : Tendsto (fun k : ℕ => Real.log (Fintype.card (X k).V) / (k * Real.log k)) atTop
      (𝓝 12) := by
    have h2 := h6.const_mul 2
    rw [show (2 : ℝ) * 6 = 12 by norm_num] at h2
    refine h2.congr fun k => ?_
    ring
  refine ⟨X, fun k hk => ?_, h12, tendsto_bound_mul_twelve (fun k hk => (hX k hk).2.2.2.2.2.1) h12⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11⟩ := hX k hk
  exact ⟨h1, h2, h3, h4, h5, h6, h8, h9, h10, h11⟩

end P0017Gluing
