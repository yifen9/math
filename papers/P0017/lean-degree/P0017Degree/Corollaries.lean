module

public import P0017Degree.Theorems
public import Mathlib.Analysis.Complex.ExponentialBounds

public section

universe u

namespace P0017Degree

open B0073 Filter Topology

theorem ofReal_inv_le_div {a b : ENNReal} {x : ℝ} (ha : a = 1) (hb : b ≤ ENNReal.ofReal x) :
    ENNReal.ofReal x⁻¹ ≤ a / b := by
  rw [ha, one_div]
  rcases le_or_gt x 0 with hx | hx
  · rw [ENNReal.ofReal_of_nonpos hx, nonpos_iff_eq_zero] at hb
    rw [hb, ENNReal.inv_zero]
    exact le_top
  · rw [ENNReal.ofReal_inv_of_pos hx]
    exact ENNReal.inv_le_inv.mpr hb

theorem cor_degree_three_ratio : ∀ p : ℕ, p.Prime → ∃ (N : ℕ → Network) (ε : ℕ → ℝ),
    Tendsto ε atTop (𝓝 0) ∧ ∀ k, 2 ≤ k →
      (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
      (N k).HasLeafTerminals ∧
      (∀ v, (Finset.univ.filter fun e =>
        ((N k).ends e).1 = v ∨ ((N k).ends e).2 = v).card ≤ 3) ∧
      (∀ (K L : Type u) [Field K] [CharP K p] [Field L] [CharZero L],
        ENNReal.ofReal ((k + 3) / (3 + ε k)) ≤
          (N k).linearCodingCapacity K / (N k).linearCodingCapacity L) ∧
      ∀ (K : Type u) [Field K] [CharP K p],
        ENNReal.ofReal ((k + 3) / (3 + ε k)) ≤
          (N k).linearCodingCapacity K / (N k).fractionalFlowRate := by
  intro p hp
  obtain ⟨N, ε, _, _, _, hε, hN⟩ := thm_degree_three_separation.{u} p hp
  refine ⟨N, ε, hε, fun k hk => ?_⟩
  obtain ⟨hs, hc, hcap, hl, hdeg, -, -, hchar, hzero, hflow⟩ := hN k hk
  refine ⟨hs, hc, hcap, hl, hdeg, fun K L _ _ _ _ => ?_, fun K _ _ => ?_⟩
  · have h := ofReal_inv_le_div (hchar K).1 (hzero L)
    rwa [inv_div] at h
  · have h := ofReal_inv_le_div (hchar K).1 hflow
    rwa [inv_div] at h

open Classical in
theorem cor_degree_reduction (N : Network) (hN : N.IsSimple) (hc : N.underlyingGraph.Connected)
    (hleaf : N.HasLeafTerminals) (hcap : ∀ e, N.cap e = 1) (i : N.S) :
    (B0083.Network.degreeReduction N).IsSimple ∧
      (B0083.Network.degreeReduction N).underlyingGraph.Connected ∧
      (∀ e, (B0083.Network.degreeReduction N).cap e = 1) ∧
      (B0083.Network.degreeReduction N).HasLeafTerminals ∧
      (∀ v, (Finset.univ.filter fun e => ((B0083.Network.degreeReduction N).ends e).1 = v ∨
        ((B0083.Network.degreeReduction N).ends e).2 = v).card ≤ 3) ∧
      Fintype.card N.V ≤ Fintype.card (B0083.Network.degreeReduction N).V ∧
      Fintype.card (B0083.Network.degreeReduction N).V ≤ 11 * Fintype.card N.V ^ 4 ∧
      (∀ (K : Type u) [Field K],
        (B0083.Network.degreeReduction N).linearCodingCapacity K ≤ N.linearCodingCapacity K) ∧
      (B0083.Network.degreeReduction N).fractionalFlowRate ≤ N.fractionalFlowRate :=
  ⟨B0083.Network.degreeReduction_isSimple hN,
    B0083.Network.degreeReduction_connected hN hleaf hc i, fun _ => rfl,
    B0083.Network.degreeReduction_hasLeafTerminals hleaf,
    fun v => by convert B0083.Network.degreeReduction_degree_le_three hleaf v,
    B0083.Network.card_le_card_degreeReduction
      (B0083.Network.exists_edge_of_connected hc (hleaf.2.2.1 i i)),
    B0083.Network.card_degreeReduction_le hN,
    fun K _ => B0083.Network.linearCodingCapacity_degreeReduction_le hcap K,
    B0083.Network.fractionalFlowRate_degreeReduction_le hcap⟩

theorem separation_arith {c kr L : ℝ} (hc : 0 < c) (hk : 2 ≤ kr)
    (hge : 6 * (kr * Real.log kr) ≤ L) (hle : L ≤ c * (kr * Real.log kr)) :
    kr ≤ L ∧ (3 + 1152 / kr) / (kr + 3) ≤ 1155 * c * Real.log L / L := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogk : Real.log 2 ≤ Real.log kr := Real.log_le_log (by norm_num) hk
  have hkpos : 0 < kr := by linarith
  have h1 : kr * (1 / 2) ≤ kr * Real.log kr :=
    mul_le_mul_of_nonneg_left (by linarith) hkpos.le
  have hkL : kr ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hlogkL : Real.log kr ≤ Real.log L := Real.log_le_log hkpos hkL
  have h3 : c * (kr * Real.log kr) ≤ c * (kr * Real.log L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogkL hkpos.le) hc.le
  refine ⟨hkL, ?_⟩
  calc (3 + 1152 / kr) / (kr + 3) ≤ 1155 / kr := by
        rw [div_le_div_iff₀ (by linarith) hkpos, add_mul, div_mul_cancel₀ _ hkpos.ne']
        linarith
    _ ≤ 1155 * c * Real.log L / L := by
        rw [div_le_div_iff₀ hkpos hLpos]
        calc 1155 * L ≤ 1155 * (c * (kr * Real.log L)) := by linarith
          _ = 1155 * c * Real.log L * kr := by ring

open Classical in
theorem cor_degree_three_vertices : ∀ p : ℕ, p.Prime → ∃ (N : ℕ → Network) (C : ℝ), 0 < C ∧
    ∀ k, 2 ≤ k →
      (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
      (N k).HasLeafTerminals ∧
      (∀ v, (Finset.univ.filter fun e =>
        ((N k).ends e).1 = v ∨ ((N k).ends e).2 = v).card ≤ 3) ∧
      (k : ℝ) ≤ Real.log (Fintype.card (N k).V) ∧
      (∀ (K : Type u) [Field K] [CharP K p], (N k).linearCodingCapacity K = 1) ∧
      (∀ (K : Type u) [Field K] [CharZero K], (N k).linearCodingCapacity K ≤
        ENNReal.ofReal (C * Real.log (Real.log (Fintype.card (N k).V)) /
          Real.log (Fintype.card (N k).V))) ∧
      (N k).fractionalFlowRate ≤ ENNReal.ofReal (C * Real.log (Real.log (Fintype.card (N k).V)) /
          Real.log (Fintype.card (N k).V)) ∧
      (∀ (K L : Type u) [Field K] [CharP K p] [Field L] [CharZero L],
        ENNReal.ofReal (Real.log (Fintype.card (N k).V) /
            (C * Real.log (Real.log (Fintype.card (N k).V)))) ≤
          (N k).linearCodingCapacity K / (N k).linearCodingCapacity L) ∧
      ∀ (K : Type u) [Field K] [CharP K p],
        ENNReal.ofReal (Real.log (Fintype.card (N k).V) /
            (C * Real.log (Real.log (Fintype.card (N k).V)))) ≤
          (N k).linearCodingCapacity K / (N k).fractionalFlowRate := by
  intro p hp
  have := Fact.mk hp
  refine ⟨fun k => B0083.Network.degreeReduction (Construction.network p k),
    1155 * (4 * (15 + 4 * Real.log p / Real.log 2) + 2), by positivity, fun k hk => ?_⟩
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hkL, hb⟩ := separation_arith (c := 4 * (15 + 4 * Real.log p / Real.log 2) + 2)
    (by positivity) hkr (B0083.Construction.log_card_degreeReduction_ge (p := p) hk)
    (B0083.Construction.log_card_degreeReduction_le (p := p) hk)
  obtain ⟨d⟩ : Nonempty (Construction.Demand p k) :=
    Fintype.card_pos_iff.mp (Construction.card_demand_pos hk)
  have hchar : ∀ (K : Type u) [Field K] [CharP K p],
      (B0083.Network.degreeReduction (Construction.network p k)).linearCodingCapacity K = 1 :=
    fun K _ _ => (B0083.Construction.degreeReduction_capacity_charP (p := p) hk K).1
  have hzero : ∀ (L : Type u) [Field L] [CharZero L],
      (B0083.Network.degreeReduction (Construction.network p k)).linearCodingCapacity L ≤
        ENNReal.ofReal (1155 * (4 * (15 + 4 * Real.log p / Real.log 2) + 2) *
          Real.log (Real.log
            (Fintype.card (B0083.Network.degreeReduction (Construction.network p k)).V)) /
          Real.log (Fintype.card (B0083.Network.degreeReduction (Construction.network p k)).V)) :=
    fun L _ _ => (B0083.Network.linearCodingCapacity_degreeReduction_le (fun _ => rfl) L).trans
      ((Construction.network_capacity_charZero (p := p) hk L).trans
        (ENNReal.ofReal_le_ofReal hb))
  have hflow : (B0083.Network.degreeReduction (Construction.network p k)).fractionalFlowRate ≤
      ENNReal.ofReal (1155 * (4 * (15 + 4 * Real.log p / Real.log 2) + 2) *
        Real.log (Real.log
          (Fintype.card (B0083.Network.degreeReduction (Construction.network p k)).V)) /
        Real.log (Fintype.card (B0083.Network.degreeReduction (Construction.network p k)).V)) :=
    (B0083.Network.fractionalFlowRate_degreeReduction_le (fun _ => rfl)).trans
      ((Construction.fractionalFlowRate_le (p := p) hk).trans (ENNReal.ofReal_le_ofReal hb))
  refine ⟨B0083.Network.degreeReduction_isSimple (Construction.network_isSimple hk),
    B0083.Network.degreeReduction_connected (Construction.network_isSimple hk)
      Construction.network_hasLeafTerminals (Construction.network_connected hk) d, fun _ => rfl,
    B0083.Network.degreeReduction_hasLeafTerminals Construction.network_hasLeafTerminals,
    fun v => ?_, hkL, hchar, hzero, hflow, fun K L _ _ _ _ => ?_, fun K _ _ => ?_⟩
  · convert B0083.Network.degreeReduction_degree_le_three (N := Construction.network p k)
      Construction.network_hasLeafTerminals v
  · have h := ofReal_inv_le_div (hchar K) (hzero L)
    rwa [inv_div] at h
  · have h := ofReal_inv_le_div (hchar K) hflow
    rwa [inv_div] at h

end P0017Degree
