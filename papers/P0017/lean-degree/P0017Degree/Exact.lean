module

public import P0017Degree.Tight

public section

universe u

namespace P0017Degree

open B0073 B0073.Construction Filter Topology
open B0083.Network (degreeReduction tail tail_true tail_false IsTerminal Dart NonterminalDart
  dartCount DegreeReductionVertex)

section

open Classical

theorem card_terminal_eq {N : Network} (hleaf : N.HasLeafTerminals) :
    Fintype.card {v : N.V // IsTerminal N v} = Fintype.card N.S * 2 := by
  let φ : N.S × Bool → {v : N.V // IsTerminal N v} := fun x =>
    match x with
    | (i, true) => ⟨N.src i, i, Or.inl rfl⟩
    | (i, false) => ⟨N.snk i, i, Or.inr rfl⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨i, b⟩ ⟨j, c⟩ h
      cases b <;> cases c
      · have h' : N.snk i = N.snk j := congrArg Subtype.val h
        rw [hleaf.2.1 h']
      · have h' : N.snk i = N.src j := congrArg Subtype.val h
        exact absurd h'.symm (hleaf.2.2.1 j i)
      · have h' : N.src i = N.snk j := congrArg Subtype.val h
        exact absurd h' (hleaf.2.2.1 i j)
      · have h' : N.src i = N.src j := congrArg Subtype.val h
        rw [hleaf.1 h']
    · rintro ⟨v, i, h | h⟩
      · exact ⟨(i, true), Subtype.ext h⟩
      · exact ⟨(i, false), Subtype.ext h⟩
  rw [← Fintype.card_of_bijective hφ, Fintype.card_prod, Fintype.card_bool]

theorem card_terminalDart_eq {N : Network} (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2)
    (hleaf : N.HasLeafTerminals) :
    Fintype.card {π : Dart N // IsTerminal N (tail N π)} =
      Fintype.card {v : N.V // IsTerminal N v} := by
  have hL : ∀ v, IsTerminal N v → N.IsLeaf v := by
    rintro v ⟨i, h | h⟩
    · rw [← h]
      exact (hleaf.2.2.2 i).1
    · rw [← h]
      exact (hleaf.2.2.2 i).2
  let ψ : {π : Dart N // IsTerminal N (tail N π)} → {v : N.V // IsTerminal N v} :=
    fun π => ⟨tail N π.1, π.2⟩
  refine Fintype.card_of_bijective (f := ψ) ⟨?_, ?_⟩
  · rintro ⟨⟨e, b⟩, hπ⟩ ⟨⟨f, c⟩, hσ⟩ h
    have h' : tail N (e, b) = tail N (f, c) := congrArg Subtype.val h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hL _ hπ)
    have hmem : ∀ (g : N.E) (s : Bool), tail N (g, s) = tail N (e, b) → g = a := by
      intro g s hs
      have hg : g ∈ ({a} : Finset N.E) := by
        rw [← ha, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        cases s
        · exact Or.inr ((tail_false g).symm.trans hs)
        · exact Or.inl ((tail_true g).symm.trans hs)
      exact Finset.mem_singleton.mp hg
    have hef : e = f := (hmem e b rfl).trans (hmem f c h'.symm).symm
    rw [← hef] at h'
    have hbc : b = c := by
      cases b <;> cases c
      · rfl
      · exact absurd ((tail_true e).symm.trans (h'.symm.trans (tail_false e))) (hloop e)
      · exact absurd ((tail_true e).symm.trans (h'.trans (tail_false e))) (hloop e)
      · rfl
    exact Subtype.ext (Prod.ext hef hbc)
  · rintro ⟨v, hv⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hL v hv)
    have hm := Finset.mem_singleton_self a
    rw [← ha, Finset.mem_filter] at hm
    rcases hm.2 with h | h
    · have h' : tail N (a, true) = v := (tail_true a).trans h
      exact ⟨⟨(a, true), by rw [h']; exact hv⟩, Subtype.ext h'⟩
    · have h' : tail N (a, false) = v := (tail_false a).trans h
      exact ⟨⟨(a, false), by rw [h']; exact hv⟩, Subtype.ext h'⟩

theorem card_degreeReduction_eq {N : Network} (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2)
    (hleaf : N.HasLeafTerminals) :
    Fintype.card N.S ≤ Fintype.card N.E ∧
      Fintype.card (degreeReduction N).V = 2 * Fintype.card N.S +
        (1 + 4 * Fintype.card N.E) * (2 * Fintype.card N.E - 2 * Fintype.card N.S) := by
  have hT := card_terminal_eq hleaf
  have hD := card_terminalDart_eq hloop hleaf
  have hDart : Fintype.card (Dart N) = Fintype.card N.E * 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]
  have hDc : dartCount N = Fintype.card N.E * 2 := hDart
  have hle : Fintype.card N.S * 2 ≤ Fintype.card N.E * 2 := by
    have h := Fintype.card_subtype_le fun π : Dart N => IsTerminal N (tail N π)
    rwa [hD, hT, hDart] at h
  have hN : Fintype.card (NonterminalDart N) =
      Fintype.card N.E * 2 - Fintype.card N.S * 2 := by
    have h := Fintype.card_subtype_compl fun π : Dart N => IsTerminal N (tail N π)
    rwa [hD, hT, hDart] at h
  have h1 : Fintype.card (degreeReduction N).V = Fintype.card N.S * 2 +
      ((Fintype.card N.E * 2 - Fintype.card N.S * 2) +
        (Fintype.card N.E * 2 - Fintype.card N.S * 2) * (Fintype.card N.E * 2 * 2)) := by
    show Fintype.card (DegreeReductionVertex N) = _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, hDc, hT, hN]
  refine ⟨by omega, ?_⟩
  rw [h1, mul_comm 2 (Fintype.card N.E), mul_comm 2 (Fintype.card N.S)]
  ring

variable {p k : ℕ} [Fact p.Prime]

theorem card_demand_le (hk : 2 ≤ k) :
    Fintype.card (Demand p k) ≤ fieldOrder p k * (fieldOrder p k * fiberSize p k) := by
  have h := Fintype.card_subtype_le (IsDeleted p k)
  rw [Fintype.card_prod, card_leftVertex hk, Fintype.card_fin] at h
  exact h.trans_eq (mul_comm _ _)

theorem card_edge_network_core :
    Fintype.card (network p k).E = Fintype.card (CoreBaseEdge p k) +
      Fintype.card (PathIndex p k) * pathLength k + 2 * Fintype.card (Demand p k) := by
  show Fintype.card (Edge p k) = _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod (PathIndex p k), Fintype.card_fin,
    Fintype.card_prod (Demand p k), Fintype.card_bool]
  ring

theorem card_edge_network (hk : 2 ≤ k) :
    Fintype.card (network p k).E = fieldOrder p k * (fieldOrder p k * fiberSize p k) +
      4 * middleCount p k * earlyCount p k * fiberSize p k * pathLength k +
        Fintype.card (Demand p k) := by
  have hd := card_demand_le (p := p) hk
  have e : middleCount p k * (2 * fiberSize p k) * 2 * earlyCount p k * pathLength k =
      4 * middleCount p k * earlyCount p k * fiberSize p k * pathLength k := by ring
  rw [card_edge_network_core, card_coreBaseEdge hk, card_pathIndex hk, e]
  omega

theorem card_degreeReduction_network_eq (hk : 2 ≤ k) :
    Fintype.card (degreeReduction (network p k)).V = 2 * Fintype.card (Demand p k) +
      (1 + 4 * Fintype.card (network p k).E) *
        (2 * Fintype.card (network p k).E - 2 * Fintype.card (Demand p k)) :=
  (card_degreeReduction_eq (network_isSimple hk).1 network_hasLeafTerminals).2

theorem log_card_degreeReduction_ge_sharp (hk : 2 ≤ k) :
    12 * (k * Real.log k) ≤ Real.log (Fintype.card (degreeReduction (network p k)).V) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hE := card_edge_network (p := p) hk
  have hV := card_degreeReduction_network_eq (p := p) hk
  have hQ : (k ^ 6) ^ k ≤ fieldOrder p k * (fieldOrder p k * fiberSize p k) := by
    have h1 : (k ^ 6) ^ k ≤ fieldOrder p k ^ k := Nat.pow_le_pow_left (le_fieldOrder hp) k
    have h2 : fieldOrder p k ^ k ≤ fieldOrder p k ^ (k - 1 + 2) :=
      Nat.pow_le_pow_right fieldOrder_pos (by omega)
    have h3 : fieldOrder p k ^ (k - 1 + 2) =
        fieldOrder p k * (fieldOrder p k * fieldOrder p k ^ (k - 1)) := by
      rw [pow_add]
      ring
    exact (h1.trans h2).trans (h3.le.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_le_fiberSize hk))))
  have h4 : (k ^ 6) ^ k * (k ^ 6) ^ k ≤ (1 + 4 * Fintype.card (network p k).E) *
      (2 * Fintype.card (network p k).E - 2 * Fintype.card (Demand p k)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : (k ^ 6) ^ k * (k ^ 6) ^ k ≤
      Fintype.card (degreeReduction (network p k)).V := by
    rw [hV]
    exact h4.trans (Nat.le_add_left _ _)
  have h6 : ((k : ℝ) ^ 6) ^ k * ((k : ℝ) ^ 6) ^ k ≤
      (Fintype.card (degreeReduction (network p k)).V : ℝ) := by
    exact_mod_cast h5
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpow : (0 : ℝ) < ((k : ℝ) ^ 6) ^ k := pow_pos (pow_pos hk0 6) k
  have h7 := Real.log_le_log (mul_pos hpow hpow) h6
  rw [Real.log_mul hpow.ne' hpow.ne', Real.log_pow, Real.log_pow] at h7
  push_cast at h7
  linarith

theorem card_degreeReduction_network_le (hk : 2 ≤ k) :
    Fintype.card (degreeReduction (network p k)).V ≤
      2048 * (Fintype.card (Demand p k) * Fintype.card (Demand p k)) := by
  have hE := card_edge_network_core (p := p) (k := k)
  have hT := card_coreEdge_le_tight (p := p) hk
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h21 : 21 / (k : ℝ) ≤ 11 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h1 : ((Fintype.card (CoreBaseEdge p k) +
      Fintype.card (PathIndex p k) * pathLength k : ℕ) : ℝ) ≤
      14 * (Fintype.card (Demand p k) : ℝ) :=
    hT.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have h2 : Fintype.card (CoreBaseEdge p k) +
      Fintype.card (PathIndex p k) * pathLength k ≤ 14 * Fintype.card (Demand p k) := by
    exact_mod_cast h1
  rw [card_degreeReduction_network_eq hk]
  have h3 : (1 + 4 * Fintype.card (network p k).E) *
      (2 * Fintype.card (network p k).E - 2 * Fintype.card (Demand p k)) ≤
      (1 + 64 * Fintype.card (Demand p k)) * (30 * Fintype.card (Demand p k)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 := Nat.le_mul_self (Fintype.card (Demand p k))
  linarith

theorem log_card_degreeReduction_le_sharp (hk : 2 ≤ k) :
    Real.log (Fintype.card (degreeReduction (network p k)).V) ≤
      12 * (k * Real.log k) + (35 + 8 * Real.log p) * k := by
  have hp := (Fact.out : p.Prime).one_lt
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : Fintype.card (Demand p k) ≤ (p ^ 2 * k ^ 6) ^ (k + 2) := by
    refine (card_demand_le hk).trans (le_trans ?_ (Nat.pow_le_pow_left (fieldOrder_le hk) _))
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (fiberSize_le hk))).trans_eq ?_
    rw [pow_add]
    ring
  have h1 := (card_degreeReduction_network_le (p := p) hk).trans
    (Nat.mul_le_mul_left 2048 (Nat.mul_le_mul hd hd))
  have h2 : (Fintype.card (degreeReduction (network p k)).V : ℝ) ≤
      2 ^ 11 * (((p : ℝ) ^ 2 * (k : ℝ) ^ 6) ^ (k + 2) * ((p : ℝ) ^ 2 * (k : ℝ) ^ 6) ^ (k + 2)) := by
    have h3 : (Fintype.card (degreeReduction (network p k)).V : ℝ) ≤
        2048 * (((p : ℝ) ^ 2 * (k : ℝ) ^ 6) ^ (k + 2) *
          ((p : ℝ) ^ 2 * (k : ℝ) ^ 6) ^ (k + 2)) := by
      exact_mod_cast h1
    exact h3.trans_eq (by norm_num)
  have hV : (0 : ℝ) < Fintype.card (network p k).V := by
    exact_mod_cast B0083.Construction.card_vertex_pos hk
  have hX : (0 : ℝ) < Fintype.card (degreeReduction (network p k)).V :=
    hV.trans_le (by exact_mod_cast B0083.Construction.card_le_card_degreeReduction_network hk)
  have hpk : (0 : ℝ) < (p : ℝ) ^ 2 * (k : ℝ) ^ 6 := mul_pos (pow_pos hp0 2) (pow_pos hk0 6)
  have hB : (0 : ℝ) < ((p : ℝ) ^ 2 * (k : ℝ) ^ 6) ^ (k + 2) := pow_pos hpk _
  have h4 := Real.log_le_log hX h2
  rw [Real.log_mul (pow_pos (by norm_num) 11).ne' (mul_pos hB hB).ne', Real.log_mul hB.ne' hB.ne',
    Real.log_pow, Real.log_pow, Real.log_mul (pow_pos hp0 2).ne' (pow_pos hk0 6).ne',
    Real.log_pow, Real.log_pow] at h4
  push_cast at h4
  have hlk : Real.log k ≤ k - 1 := Real.log_le_sub_one_of_pos hk0
  have hl2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.le)
  have hkp := mul_le_mul_of_nonneg_right hk2 hlp
  linarith

theorem tendsto_log_card_degreeReduction (p : ℕ) [Fact p.Prime] :
    Tendsto (fun k : ℕ => Real.log (Fintype.card (degreeReduction (network p k)).V) /
      (k * Real.log k)) atTop (𝓝 12) := by
  have hL : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hU : Tendsto (fun k : ℕ => 12 + (35 + 8 * Real.log p) / Real.log k) atTop (𝓝 12) := by
    have h := (tendsto_const_nhds (x := (12 : ℝ))).add
      (hL.const_div_atTop (35 + 8 * Real.log p))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hpos : 0 < (k : ℝ) * Real.log k := mul_pos (by linarith) (Real.log_pos (by linarith))
    rw [le_div_iff₀ hpos]
    exact log_card_degreeReduction_ge_sharp hk
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlogk : 0 < Real.log k := Real.log_pos (by linarith)
    have hpos : 0 < (k : ℝ) * Real.log k := mul_pos (by linarith) hlogk
    have e : (35 + 8 * Real.log p) / Real.log k * Real.log k = 35 + 8 * Real.log p :=
      div_mul_cancel₀ _ hlogk.ne'
    rw [div_le_iff₀ hpos]
    refine (log_card_degreeReduction_le_sharp hk).trans_eq ?_
    linear_combination (-(k : ℝ)) * e

theorem sharp_le_loglog_degreeReduction (p k : ℕ) [Fact p.Prime] (hk : 2 ≤ k) :
    (3 + 21 / (k : ℝ)) / (k + 3) ≤
      (36 + (144 / ((k : ℝ) + 3) + (3 + 12 / ((k : ℝ) + 3)) *
        ((35 + 8 * Real.log p) / Real.log k))) *
        Real.log (Real.log (Fintype.card (degreeReduction (network p k)).V)) /
          Real.log (Fintype.card (degreeReduction (network p k)).V) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq3 : (0 : ℝ) < k + 3 := by linarith
  have hlogk : 0 < Real.log k := Real.log_pos (by linarith)
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.le)
  have hC : (0 : ℝ) ≤ 35 + 8 * Real.log p := by linarith
  have hX1 := log_card_degreeReduction_ge_sharp (p := p) hk
  have hX2 := log_card_degreeReduction_le_sharp (p := p) hk
  set X := Real.log (Fintype.card (degreeReduction (network p k)).V) with hXdef
  have hXpos : 0 < X := lt_of_lt_of_le (mul_pos (by norm_num) (mul_pos hk0 hlogk)) hX1
  have hl2 : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hk2
  have hl2' : -Real.log 2 ≤ (2 : ℝ)⁻¹ - 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rwa [Real.log_inv] at this
  have hkX : (k : ℝ) ≤ X := by
    have : (k : ℝ) * 1 ≤ k * (12 * Real.log k) := mul_le_mul_of_nonneg_left (by linarith) hk0.le
    linarith
  have hY : Real.log k ≤ Real.log X := Real.log_le_log hk0 hkX
  have hr0 : 0 ≤ (3 + 21 / (k : ℝ)) / (k + 3) := by positivity
  have hCL : 0 ≤ (35 + 8 * Real.log p) / Real.log k := div_nonneg hC hlogk.le
  have h144 : 0 ≤ 144 / ((k : ℝ) + 3) := div_nonneg (by norm_num) hq3.le
  have h12 : 0 ≤ 12 / ((k : ℝ) + 3) := div_nonneg (by norm_num) hq3.le
  have hη : 0 ≤ 36 + (144 / ((k : ℝ) + 3) + (3 + 12 / ((k : ℝ) + 3)) *
      ((35 + 8 * Real.log p) / Real.log k)) := by
    have := mul_nonneg (show (0 : ℝ) ≤ 3 + 12 / ((k : ℝ) + 3) by linarith) hCL
    linarith
  have e1 : (3 + 21 / (k : ℝ)) / (k + 3) * k = 3 + 12 / ((k : ℝ) + 3) := by
    field_simp
    ring
  have e3 : (3 + 12 / ((k : ℝ) + 3)) * ((35 + 8 * Real.log p) / Real.log k) *
      Real.log k = (3 + 12 / ((k : ℝ) + 3)) * (35 + 8 * Real.log p) := by
    rw [mul_assoc, div_mul_cancel₀ _ hlogk.ne']
  rw [le_div_iff₀ hXpos]
  calc (3 + 21 / (k : ℝ)) / (k + 3) * X
      ≤ (3 + 21 / (k : ℝ)) / (k + 3) *
          (12 * (k * Real.log k) + (35 + 8 * Real.log p) * k) :=
        mul_le_mul_of_nonneg_left hX2 hr0
    _ = ((3 + 21 / (k : ℝ)) / (k + 3) * k) * (12 * Real.log k + (35 + 8 * Real.log p)) := by
        ring
    _ = (3 + 12 / ((k : ℝ) + 3)) * (12 * Real.log k + (35 + 8 * Real.log p)) := by
        rw [e1]
    _ = (36 + (144 / ((k : ℝ) + 3) + (3 + 12 / ((k : ℝ) + 3)) *
        ((35 + 8 * Real.log p) / Real.log k))) * Real.log k := by
        linear_combination (-1 : ℝ) * e3
    _ ≤ _ := mul_le_mul_of_nonneg_left hY hη

theorem cor_degree_three_loglog_sharp (p : ℕ) [Fact p.Prime] :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ k, 2 ≤ k →
      (∀ (K : Type u) [Field K] [CharZero K],
        (degreeReduction (network p k)).linearCodingCapacity K ≤
          ENNReal.ofReal ((36 + η k) *
            Real.log (Real.log (Fintype.card (degreeReduction (network p k)).V)) /
              Real.log (Fintype.card (degreeReduction (network p k)).V))) ∧
      (degreeReduction (network p k)).fractionalFlowRate ≤
        ENNReal.ofReal ((36 + η k) *
          Real.log (Real.log (Fintype.card (degreeReduction (network p k)).V)) /
            Real.log (Fintype.card (degreeReduction (network p k)).V)) := by
  refine ⟨fun k => 144 / ((k : ℝ) + 3) + (3 + 12 / ((k : ℝ) + 3)) *
    ((35 + 8 * Real.log p) / Real.log k), ?_, fun k hk => ?_⟩
  · have hT : Tendsto (fun k : ℕ => (k : ℝ) + 3) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hL : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3) := tendsto_const_nhds
    have := (hT.const_div_atTop 144).add ((h3.add (hT.const_div_atTop 12)).mul
      (hL.const_div_atTop (35 + 8 * Real.log p)))
    simpa using this
  · have hr := sharp_le_loglog_degreeReduction p k hk
    obtain ⟨h1, h2⟩ := cor_degree_three_tight.{u} p k hk
    exact ⟨fun K _ _ => (h1 K).trans (ENNReal.ofReal_le_ofReal hr),
      h2.trans (ENNReal.ofReal_le_ofReal hr)⟩

end

end P0017Degree
