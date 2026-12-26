module

public import P0017.Theorems
public import Mathlib.Analysis.Complex.ExponentialBounds

public section

universe u

namespace P0017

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

theorem cor_separation_ratio : ∀ p : ℕ, p.Prime → ∃ (N : ℕ → Network) (ε : ℕ → ℝ),
    Tendsto ε atTop (𝓝 0) ∧ ∀ k, 2 ≤ k →
      (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
      (N k).HasLeafTerminals ∧
      (∀ (K L : Type u) [Field K] [CharP K p] [Field L] [CharZero L],
        ENNReal.ofReal ((k + 3) / (3 + ε k)) ≤
          (N k).linearCodingCapacity K / (N k).linearCodingCapacity L) ∧
      ∀ (K : Type u) [Field K] [CharP K p],
        ENNReal.ofReal ((k + 3) / (3 + ε k)) ≤
          (N k).linearCodingCapacity K / (N k).fractionalFlowRate := by
  intro p hp
  obtain ⟨N, ε, _, _, _, hε, hN⟩ := thm_separation.{u} p hp
  refine ⟨N, ε, hε, fun k hk => ?_⟩
  obtain ⟨hs, hc, hcap, hl, -, -, hchar, hzero, hflow⟩ := hN k hk
  refine ⟨hs, hc, hcap, hl, fun K L _ _ _ _ => ?_, fun K _ _ => ?_⟩
  · have h := ofReal_inv_le_div (hchar K).1 (hzero L)
    rwa [inv_div] at h
  · have h := ofReal_inv_le_div (hchar K).1 hflow
    rwa [inv_div] at h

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

theorem cor_separation_vertices : ∀ p : ℕ, p.Prime → ∃ (N : ℕ → Network) (C : ℝ), 0 < C ∧
    ∀ k, 2 ≤ k →
      (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
      (N k).HasLeafTerminals ∧ (k : ℝ) ≤ Real.log (Fintype.card (N k).V) ∧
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
  refine ⟨fun k => Construction.network p k, 1155 * (15 + 4 * Real.log p / Real.log 2),
    by positivity, fun k hk => ?_⟩
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hkL, hb⟩ := separation_arith (c := 15 + 4 * Real.log p / Real.log 2) (by positivity)
    hkr (Construction.log_card_vertex_ge (p := p) hk)
    (Construction.log_card_vertex_le (p := p) hk)
  have hzero : ∀ (L : Type u) [Field L] [CharZero L],
      (Construction.network p k).linearCodingCapacity L ≤
        ENNReal.ofReal (1155 * (15 + 4 * Real.log p / Real.log 2) *
          Real.log (Real.log (Fintype.card (Construction.network p k).V)) /
          Real.log (Fintype.card (Construction.network p k).V)) :=
    fun L _ _ => (Construction.network_capacity_charZero (p := p) hk L).trans
      (ENNReal.ofReal_le_ofReal hb)
  have hflow : (Construction.network p k).fractionalFlowRate ≤
      ENNReal.ofReal (1155 * (15 + 4 * Real.log p / Real.log 2) *
        Real.log (Real.log (Fintype.card (Construction.network p k).V)) /
        Real.log (Fintype.card (Construction.network p k).V)) :=
    (Construction.fractionalFlowRate_le (p := p) hk).trans (ENNReal.ofReal_le_ofReal hb)
  refine ⟨Construction.network_isSimple hk, Construction.network_connected hk, fun _ => rfl,
    Construction.network_hasLeafTerminals, hkL,
    fun K _ _ => (Construction.network_capacity_charP (p := p) hk K).1, hzero, hflow,
    fun K L _ _ _ _ => ?_, fun K _ _ => ?_⟩
  · have h := ofReal_inv_le_div (Construction.network_capacity_charP (p := p) hk K).1 (hzero L)
    rwa [inv_div] at h
  · have h := ofReal_inv_le_div (Construction.network_capacity_charP (p := p) hk K).1 hflow
    rwa [inv_div] at h

theorem cor_separation_bound_lt_one (k : ℕ) (hk : 1 ≤ k) :
    (3 + 1152 / (k : ℝ)) / (k + 3) < 1 ↔ 34 ≤ k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [div_lt_one (by positivity)]
  constructor
  · intro h
    by_contra hlt
    have hk33 : (k : ℝ) ≤ 33 := by exact_mod_cast (by omega : k ≤ 33)
    have h' : 1152 / (k : ℝ) < k := by linarith
    rw [div_lt_iff₀ hkpos] at h'
    nlinarith
  · intro h
    have hk34 : (34 : ℝ) ≤ k := by exact_mod_cast h
    have h' : 1152 / (k : ℝ) < k := by
      rw [div_lt_iff₀ hkpos]
      nlinarith
    linarith

theorem cor_flow_le_one (N : Network) (hleaf : N.HasLeafTerminals) (hcap : ∀ e, N.cap e = 1)
    (i : N.S) : N.fractionalFlowRate ≤ 1 := by
  unfold Network.fractionalFlowRate
  refine iSup_le fun r => iSup_le fun _ => iSup_le fun ⟨f, hf⟩ => ENNReal.ofReal_le_one.mpr ?_
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (hleaf.2.2.2 i).1
  have hsrc : N.netOutflow (f i) (N.src i) = r := by
    rw [hf.2.2 i (N.src i), ite_eq_left_of_eq_true _ _ (eq_self _),
      ite_eq_right_of_eq_false _ _ (eq_false (hleaf.2.2.1 i i)), sub_zero]
  have hzero : ∀ e, e ≠ e₀ → (f i e true - f i e false) *
      ((if (N.ends e).1 = N.src i then 1 else 0) -
        (if (N.ends e).2 = N.src i then 1 else 0) : ℝ) = 0 := by
    intro e he
    have hnot : ¬((N.ends e).1 = N.src i ∨ (N.ends e).2 = N.src i) := by
      intro h
      have hmem : e ∈ Finset.univ.filter
          fun e => (N.ends e).1 = N.src i ∨ (N.ends e).2 = N.src i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact h
      rw [he₀, Finset.mem_singleton] at hmem
      exact he hmem
    obtain ⟨hn1, hn2⟩ := not_or.1 hnot
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2)]
    ring
  have hsum : N.netOutflow (f i) (N.src i) = (f i e₀ true - f i e₀ false) *
      ((if (N.ends e₀).1 = N.src i then 1 else 0) -
        (if (N.ends e₀).2 = N.src i then 1 else 0) : ℝ) := by
    unfold Network.netOutflow
    exact Finset.sum_eq_single e₀ (fun e _ he => hzero e he)
      (fun h => absurd (Finset.mem_univ e₀) h)
  have hcoef : |((if (N.ends e₀).1 = N.src i then 1 else 0) -
      (if (N.ends e₀).2 = N.src i then 1 else 0) : ℝ)| ≤ 1 := by
    split_ifs <;> norm_num
  have hnn := hf.1
  have hle : f i e₀ true + f i e₀ false ≤ 1 := by
    have h1 := hf.2.1 e₀
    rw [hcap e₀, Nat.cast_one] at h1
    refine le_trans ?_ h1
    exact Finset.single_le_sum (f := fun j => f j e₀ true + f j e₀ false)
      (fun j _ => add_nonneg (hnn j e₀ true) (hnn j e₀ false)) (Finset.mem_univ i)
  have hdiff : |f i e₀ true - f i e₀ false| ≤ f i e₀ true + f i e₀ false := by
    rw [abs_le]
    constructor <;> linarith [hnn i e₀ true, hnn i e₀ false]
  have key : |N.netOutflow (f i) (N.src i)| ≤ 1 := by
    rw [hsum, abs_mul]
    calc _ ≤ (f i e₀ true + f i e₀ false) * 1 :=
          mul_le_mul hdiff hcoef (abs_nonneg _) (add_nonneg (hnn i e₀ true) (hnn i e₀ false))
      _ ≤ 1 := by linarith
  have habs := le_abs_self (N.netOutflow (f i) (N.src i))
  rw [hsrc] at habs key
  linarith

section

open Classical

theorem cor_flow_mul_le_of_nonpos (p k : ℕ) [Fact p.Prime] {r : ℝ} (hr : r ≤ 0) :
    r * ((k + 3) * Fintype.card (Construction.Demand p k)) ≤
      Fintype.card (Construction.CoreBaseEdge p k) +
        Fintype.card (Construction.PathIndex p k) * Construction.pathLength k := by
  have h1 : (0 : ℝ) ≤ (k + 3) * Fintype.card (Construction.Demand p k) := by positivity
  have h2 : (0 : ℝ) ≤ Fintype.card (Construction.CoreBaseEdge p k) +
      Fintype.card (Construction.PathIndex p k) * Construction.pathLength k := by positivity
  nlinarith

end

theorem cor_separation_bound_degenerate (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 33) (N : Network)
    (hleaf : N.HasLeafTerminals) (hcap : ∀ e, N.cap e = 1) (hS : Nonempty N.S) :
    (∀ (K : Type u) [Field K],
      N.linearCodingCapacity K ≤ ENNReal.ofReal ((3 + 1152 / (k : ℝ)) / (k + 3))) ∧
    N.fractionalFlowRate ≤ ENNReal.ofReal ((3 + 1152 / (k : ℝ)) / (k + 3)) := by
  obtain ⟨i⟩ := hS
  have h1 : (1 : ℝ) ≤ (3 + 1152 / (k : ℝ)) / (k + 3) :=
    not_lt.mp fun h => by have := (cor_separation_bound_lt_one k (by omega)).mp h; omega
  have h1' : (1 : ENNReal) ≤ ENNReal.ofReal ((3 + 1152 / (k : ℝ)) / (k + 3)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1
  exact ⟨fun K _ => (N.linearCodingCapacity_le_one (K := K) hleaf hcap i).trans h1',
    (cor_flow_le_one N hleaf hcap i).trans h1'⟩

end P0017
