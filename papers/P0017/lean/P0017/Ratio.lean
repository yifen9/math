module

public import P0017.Asymptotic
public import P0017.CoreCycle
public import P0017.Separation
public import P0017.FlowCapacity

public section

universe u

namespace P0017

open B0073 B0073.Construction

theorem ratio_key (κ l l' A M a m c : ℝ) (hc0 : 0 < c) (hκ : 0 ≤ κ) (hl : 0 ≤ l)
    (hll : l ≤ l') (hM0 : 0 ≤ M) (hA : a ≤ A) (hM : M ≤ m)
    (hc : 0 ≤ c * a - (4 * κ + c) - 4 * κ * m * (1 + l'))
    (hg : κ * m ^ 2 ≤ a * (c * a - (4 * κ + c) - 4 * κ * m * (1 + l'))) :
    4 * κ * A * M + κ * M ^ 2 + 4 * κ * M * A * l + (4 * κ + c) * A ≤ c * A ^ 2 := by
  have hm : 0 ≤ m := hM0.trans hM
  have hl' : 0 ≤ l' := hl.trans hll
  have hP : 0 ≤ 4 * κ * m * (1 + l') := by
    have := mul_nonneg (mul_nonneg hκ hm) (show (0 : ℝ) ≤ 1 + l' by linarith)
    linarith
  have ha : 0 ≤ a := by
    by_contra h
    have := mul_neg_of_pos_of_neg hc0 (not_le.mp h)
    linarith
  have hA0 : 0 ≤ A := ha.trans hA
  have e1 : κ * A * M ≤ κ * A * m := mul_le_mul_of_nonneg_left hM (mul_nonneg hκ hA0)
  have e2 : κ * (M * M) ≤ κ * (m * m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hM hM hM0 hm) hκ
  have e3 : κ * A * l * M ≤ κ * A * l' * m :=
    mul_le_mul (mul_le_mul_of_nonneg_left hll (mul_nonneg hκ hA0)) hM hM0
      (mul_nonneg (mul_nonneg hκ hA0) hl')
  have e4 : a * (c * a - (4 * κ + c) - 4 * κ * m * (1 + l')) ≤
      A * (c * a - (4 * κ + c) - 4 * κ * m * (1 + l')) := mul_le_mul_of_nonneg_right hA hc
  have e5 : 0 ≤ c * (A * (A - a)) := mul_nonneg hc0.le (mul_nonneg hA0 (by linarith))
  linarith

theorem ratio_poly_sixteen (n t : ℕ) (hn : 6 ≤ n) (ht : n ^ 3 ≤ t) :
    0 ≤ 16 * (((t : ℝ) ^ 2 - 1) / 2 - ((n : ℝ) - 1) * ((t : ℝ) - 1)) - (4 * (n : ℝ) + 16) -
        4 * (n : ℝ) * (2 * ((n : ℝ) - 1) * ((t : ℝ) - 1) + 1) * (1 + ((n : ℝ) + 5) / 2) ∧
      (n : ℝ) * (2 * ((n : ℝ) - 1) * ((t : ℝ) - 1) + 1) ^ 2 ≤
        (((t : ℝ) ^ 2 - 1) / 2 - ((n : ℝ) - 1) * ((t : ℝ) - 1)) *
        (16 * (((t : ℝ) ^ 2 - 1) / 2 - ((n : ℝ) - 1) * ((t : ℝ) - 1)) - (4 * (n : ℝ) + 16) -
        4 * (n : ℝ) * (2 * ((n : ℝ) - 1) * ((t : ℝ) - 1) + 1) * (1 + ((n : ℝ) + 5) / 2)) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = (j + 6) ^ 3 + u := ⟨t - (j + 6) ^ 3, (Nat.add_sub_of_le ht).symm⟩
  push_cast
  have h1 : 0 ≤
      8 * (j:ℝ) ^ 6 + 240 * (j:ℝ) ^ 5 + 2904 * (j:ℝ) ^ 4 + 24 * (j:ℝ) ^ 3 * (u:ℝ) +
        17896 * (j:ℝ) ^ 3 + 384 * (j:ℝ) ^ 2 * (u:ℝ) + 57788 * (j:ℝ) ^ 2 +
        2040 * (j:ℝ) * (u:ℝ) + 16 * (u:ℝ) ^ 2 + 87732 * (j:ℝ) + 3632 * (u:ℝ) + 40888 := by
    positivity
  have h2 : 0 ≤
      8 * (j:ℝ) ^ 12 + 528 * (j:ℝ) ^ 11 + 15848 * (j:ℝ) ^ 10 + 40 * (j:ℝ) ^ 9 * (u:ℝ) +
        285736 * (j:ℝ) ^ 9 + 2016 * (j:ℝ) ^ 8 * (u:ℝ) + 3441676 * (j:ℝ) ^ 8 +
        44936 * (j:ℝ) ^ 7 * (u:ℝ) + 72 * (j:ℝ) ^ 6 * (u:ℝ) ^ 2 + 29120356 * (j:ℝ) ^ 7 +
        581280 * (j:ℝ) ^ 6 * (u:ℝ) + 2448 * (j:ℝ) ^ 5 * (u:ℝ) ^ 2 + 177012856 * (j:ℝ) ^ 6 +
        4808024 * (j:ℝ) ^ 5 * (u:ℝ) + 34552 * (j:ℝ) ^ 4 * (u:ℝ) ^ 2 +
        56 * (j:ℝ) ^ 3 * (u:ℝ) ^ 3 + 776017616 * (j:ℝ) ^ 5 + 26365048 * (j:ℝ) ^ 4 * (u:ℝ) +
        259272 * (j:ℝ) ^ 3 * (u:ℝ) ^ 2 + 960 * (j:ℝ) ^ 2 * (u:ℝ) ^ 3 +
        2421774912 * (j:ℝ) ^ 4 + 95820048 * (j:ℝ) ^ 3 * (u:ℝ) +
        1091596 * (j:ℝ) ^ 2 * (u:ℝ) ^ 2 + 5464 * (j:ℝ) * (u:ℝ) ^ 3 + 16 * (u:ℝ) ^ 4 +
        5201495792 * (j:ℝ) ^ 3 + 222498464 * (j:ℝ) ^ 2 * (u:ℝ) +
        2446836 * (j:ℝ) * (u:ℝ) ^ 2 + 10384 * (u:ℝ) ^ 3 + 7189682196 * (j:ℝ) ^ 2 +
        299430032 * (j:ℝ) * (u:ℝ) + 2283272 * (u:ℝ) ^ 2 + 5576030624 * (j:ℝ) +
        177864416 * (u:ℝ) + 1708677216 := by
    positivity
  constructor <;> linarith

theorem ratio_poly_five (n t : ℕ) (hn : n = 5) (ht : n ^ 3 ≤ t) :
    0 ≤ 17 * (((t : ℝ) ^ 2 - 1) / 2 - ((n : ℝ) - 1) * ((t : ℝ) - 1)) - (4 * (n : ℝ) + 17) -
        4 * (n : ℝ) * (2 * ((n : ℝ) - 1) * ((t : ℝ) - 1) + 1) * (1 + ((n : ℝ) + 5) / 2) ∧
      (n : ℝ) * (2 * ((n : ℝ) - 1) * ((t : ℝ) - 1) + 1) ^ 2 ≤
        (((t : ℝ) ^ 2 - 1) / 2 - ((n : ℝ) - 1) * ((t : ℝ) - 1)) *
        (17 * (((t : ℝ) ^ 2 - 1) / 2 - ((n : ℝ) - 1) * ((t : ℝ) - 1)) - (4 * (n : ℝ) + 17) -
        4 * (n : ℝ) * (2 * ((n : ℝ) - 1) * ((t : ℝ) - 1) + 1) * (1 + ((n : ℝ) + 5) / 2)) := by
  subst hn
  obtain ⟨u, rfl⟩ : ∃ u, t = 125 + u := ⟨t - 125, by norm_num at ht; omega⟩
  push_cast
  have h1 : 0 ≤ 17 * (u:ℝ) ^ 2 + 2194 * (u:ℝ) + 10350 := by positivity
  have h2 : 0 ≤ 17 * (u:ℝ) ^ 4 + 6308 * (u:ℝ) ^ 3 + 788762 * (u:ℝ) ^ 2 + 34289548 * (u:ℝ) +
      131720220 := by
    positivity
  constructor <;> linarith

section

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

theorem ratio_count (c : ℝ) (hc0 : 0 < c) (hk : 2 ≤ k)
    (hc : 0 ≤ c * (((baseOrder p k : ℝ) ^ 2 - 1) / 2 - ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1)) -
        (4 * (k : ℝ) + c) - 4 * (k : ℝ) * (2 * ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1) + 1) *
        (1 + ((k : ℝ) + 5) / 2))
    (hg : (k : ℝ) * (2 * ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1) + 1) ^ 2 ≤
        (((baseOrder p k : ℝ) ^ 2 - 1) / 2 - ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1)) *
        (c * (((baseOrder p k : ℝ) ^ 2 - 1) / 2 - ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1)) -
        (4 * (k : ℝ) + c) - 4 * (k : ℝ) * (2 * ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1) + 1) *
        (1 + ((k : ℝ) + 5) / 2))) :
    (k : ℝ) * ((fieldOrder p k : ℝ) * fieldOrder p k +
        4 * middleCount p k * earlyCount p k * pathLength k) ≤
      (4 * k + c) * (earlyCount p k * ((earlyCount p k : ℝ) - 1)) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hAD := earlyCount_add_degreeBound hp hk
  have hqe := fieldOrder_eq (p := p) (k := k)
  have hMq : middleCount p k + 2 * earlyCount p k = fieldOrder p k := by
    unfold middleCount lateStart; omega
  have hs := cube_le_baseOrder (k := k) hp
  have hD1 : 1 ≤ baseOrder p k := by have := eight_le_cube hk; omega
  have rD : (degreeBound p k : ℝ) = ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1) := by
    rw [degreeBound, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hD1, Nat.cast_one]
  have r1 : (fieldOrder p k : ℝ) ≤ 2 * ((earlyCount p k : ℝ) + degreeBound p k) + 1 := by
    exact_mod_cast (by omega : fieldOrder p k ≤ 2 * (earlyCount p k + degreeBound p k) + 1)
  have r2 : (middleCount p k : ℝ) ≤ 2 * (degreeBound p k : ℝ) + 1 := by
    exact_mod_cast middleCount_le hp hk
  have rL : 2 * (pathLength k : ℝ) ≤ k + 5 := by
    exact_mod_cast (by unfold pathLength; omega : 2 * pathLength k ≤ k + 5)
  have rq : (fieldOrder p k : ℝ) = (baseOrder p k : ℝ) * (baseOrder p k : ℝ) := by
    exact_mod_cast hqe
  have rMq : (middleCount p k : ℝ) + 2 * (earlyCount p k : ℝ) = (fieldOrder p k : ℝ) := by
    exact_mod_cast hMq
  rw [← rMq]
  have hκ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have := ratio_key (k : ℝ) (pathLength k : ℝ) (((k : ℝ) + 5) / 2) (earlyCount p k : ℝ)
    (middleCount p k : ℝ)
    (((baseOrder p k : ℝ) ^ 2 - 1) / 2 - ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1))
    (2 * ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1) + 1) c hc0 hκ (Nat.cast_nonneg _)
    (by linarith) (Nat.cast_nonneg _) (by linarith) (by linarith) hc hg
  linarith

theorem ratio_count_sixteen (hk : 6 ≤ k) :
    (k : ℝ) * ((fieldOrder p k : ℝ) * fieldOrder p k +
        4 * middleCount p k * earlyCount p k * pathLength k) ≤
      (4 * k + 16) * (earlyCount p k * ((earlyCount p k : ℝ) - 1)) := by
  have hs := cube_le_baseOrder (k := k) (Fact.out : p.Prime).one_lt
  obtain ⟨hc, hg⟩ := ratio_poly_sixteen k (baseOrder p k) hk hs
  exact ratio_count 16 (by norm_num) (by omega) hc hg

theorem ratio_count_five (hk : k = 5) :
    (k : ℝ) * ((fieldOrder p k : ℝ) * fieldOrder p k +
        4 * middleCount p k * earlyCount p k * pathLength k) ≤
      (4 * k + 17) * (earlyCount p k * ((earlyCount p k : ℝ) - 1)) := by
  have hs := cube_le_baseOrder (k := k) (Fact.out : p.Prime).one_lt
  obtain ⟨hc, hg⟩ := ratio_poly_five k (baseOrder p k) hk hs
  exact ratio_count 17 (by norm_num) (by omega) hc hg

theorem ratio_card_le (c : ℝ) (hk : 2 ≤ k)
    (key : (k : ℝ) * ((fieldOrder p k : ℝ) * fieldOrder p k +
        4 * middleCount p k * earlyCount p k * pathLength k) ≤
      (4 * k + c) * (earlyCount p k * ((earlyCount p k : ℝ) - 1))) :
    ((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) : ℝ) ≤
      (3 + c / k) * Fintype.card (Demand p k) := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [card_coreBaseEdge hk, card_pathIndex hk, card_demand hk, card_deletedCell hk]
  have h8 := eight_mul_earlyCount hp hk
  have hAD := earlyCount_add_degreeBound hp hk
  have hA1 : 1 ≤ earlyCount p k := by omega
  have hdel : earlyCount p k * (earlyCount p k - 1) * fiberSize p k ≤
      fieldOrder p k * (fieldOrder p k * fiberSize p k) := by
    have : earlyCount p k * (earlyCount p k - 1) ≤ fieldOrder p k * fieldOrder p k :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  push_cast [Nat.cast_sub hdel, Nat.cast_sub hA1]
  have hκ : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set q : ℝ := (fieldOrder p k : ℝ)
  set a : ℝ := (earlyCount p k : ℝ)
  set m : ℝ := (middleCount p k : ℝ)
  set l : ℝ := (pathLength k : ℝ)
  set h : ℝ := (fiberSize p k : ℝ)
  set κ : ℝ := (k : ℝ)
  have hh0 : 0 ≤ h := by positivity
  have hpos : 0 < κ := by linarith
  have goal' : q * (q * h) - a * (a - 1) * h + m * (2 * h) * 2 * a * l ≤
      (3 + c / κ) * (a * (a - 1) * h) := by
    have e : (3 + c / κ) * (a * (a - 1) * h) =
        ((4 * κ + c) * (a * (a - 1))) / κ * h - a * (a - 1) * h := by
      field_simp
      ring
    rw [e]
    have hdiv : q * q + 4 * m * a * l ≤ ((4 * κ + c) * (a * (a - 1))) / κ := by
      rw [le_div_iff₀ hpos]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hdiv hh0]
  linarith

theorem cor_core_ratio_eq (hk : 2 ≤ k) :
    ((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) : ℝ) /
        Fintype.card (Demand p k) =
      ((fieldOrder p k : ℝ) ^ 2 + 4 * middleCount p k * earlyCount p k * pathLength k) /
        (earlyCount p k * ((earlyCount p k : ℝ) - 1)) - 1 := by
  have hp := (Fact.out : p.Prime).one_lt
  have h8 := eight_mul_earlyCount hp hk
  have hAD := earlyCount_add_degreeBound hp hk
  have hA1 : 1 ≤ earlyCount p k := by omega
  have hD := card_demand (p := p) hk
  rw [card_deletedCell hk] at hD
  have hH : (0 : ℝ) < Fintype.card (Demand p k) := by exact_mod_cast card_demand_pos hk
  have hdel : Fintype.card (Demand p k) ≤ fieldOrder p k * (fieldOrder p k * fiberSize p k) := by
    rw [hD]
    have : earlyCount p k * (earlyCount p k - 1) ≤ fieldOrder p k * fieldOrder p k :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hDr : (Fintype.card (Demand p k) : ℝ) =
      earlyCount p k * ((earlyCount p k : ℝ) - 1) * fiberSize p k := by
    rw [hD]
    push_cast [Nat.cast_sub hA1]
    ring
  have hX : (earlyCount p k : ℝ) * ((earlyCount p k : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < earlyCount p k := by exact_mod_cast (by omega : 1 < earlyCount p k)
    exact (mul_pos (by linarith) (by linarith)).ne'
  have hY : (earlyCount p k : ℝ) * ((earlyCount p k : ℝ) - 1) * fiberSize p k ≠ 0 := by
    rw [← hDr]
    exact hH.ne'
  rw [card_coreBaseEdge hk, card_pathIndex hk]
  push_cast [Nat.cast_sub hdel]
  rw [hDr, eq_sub_iff_add_eq, div_add_one hY, div_eq_div_iff hY hX]
  ring

theorem cor_girth_denominator (n : ℕ) : 2 * pathLength n - 1 = n + 3 + n % 2 := by
  unfold pathLength
  omega

theorem mul_card_demand_le_girth (hk : 2 ≤ k) {K : Type u} [Field K] [CharZero K] {m n : ℕ}
    (h : (network p k).AchievesRate K m n) :
    (2 * pathLength k - 1) * (Fintype.card (Demand p k) * m) ≤
      (Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k) * n := by
  obtain ⟨C, hC, hload⟩ := achievesRate_core h
  have hg := girth_bound (coreNetwork p k) K (Demand p k × Fin m) Prod.fst C hC
    (2 * pathLength k) (fun _ _ _ hcv => cor_core_cycle_ge hk hcv)
  rw [Fintype.card_prod, Fintype.card_fin] at hg
  refine hg.trans ((Finset.sum_le_sum fun e _ => hload e).trans (le_of_eq ?_))
  rw [← card_coreEdge]
  show ∑ _e : (coreNetwork p k).E, 1 * n = _
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, one_mul]

theorem capacity_le_girth_ratio (hk : 2 ≤ k) (K : Type u) [Field K] [CharZero K] :
    (network p k).linearCodingCapacity K ≤ ENNReal.ofReal
      (((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) :
        ℝ) / Fintype.card (Demand p k) / ((2 * pathLength k - 1 : ℕ) : ℝ)) := by
  unfold B0073.Network.linearCodingCapacity
  refine iSup₂_le fun m n => iSup₂_le fun hn h => ?_
  have h1 := mul_card_demand_le_girth hk h
  have hL := three_le_pathLength hk
  have hH : (0 : ℝ) < Fintype.card (Demand p k) := by exact_mod_cast card_demand_pos hk
  generalize hG : 2 * pathLength k - 1 = G at h1 ⊢
  have hGpos : (0 : ℝ) < G := by exact_mod_cast (by omega : 0 < G)
  have h1' : (G : ℝ) * (Fintype.card (Demand p k) * m) ≤
      ((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) :
        ℝ) * n := by exact_mod_cast h1
  have hreal : (m : ℝ) ≤
      ((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) :
        ℝ) / Fintype.card (Demand p k) / G * n := by
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hH hGpos)]
    linarith
  refine ENNReal.div_le_of_le_mul ?_
  have hx : (0 : ℝ) ≤
      ((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) :
        ℝ) / Fintype.card (Demand p k) / G := by positivity
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_natCast m]
  exact ENNReal.ofReal_le_ofReal hreal

theorem flow_le_girth_ratio (hk : 2 ≤ k) :
    (network p k).fractionalFlowRate ≤ ENNReal.ofReal
      (((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) :
        ℝ) / Fintype.card (Demand p k) / ((2 * pathLength k - 1 : ℕ) : ℝ)) :=
  (P0017.Network.fractionalFlowRate_le_linearCodingCapacity (network p k) ℚ).trans
    (capacity_le_girth_ratio hk ℚ)

theorem cor_girth_ratio (hk : 2 ≤ k) :
    (∀ (K : Type u) [Field K] [CharZero K], (network p k).linearCodingCapacity K ≤
      min 1 (ENNReal.ofReal
        (((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) :
          ℝ) / Fintype.card (Demand p k) / ((2 * pathLength k - 1 : ℕ) : ℝ)))) ∧
      (network p k).fractionalFlowRate ≤ min 1 (ENNReal.ofReal
        (((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) :
          ℝ) / Fintype.card (Demand p k) / ((2 * pathLength k - 1 : ℕ) : ℝ))) := by
  obtain ⟨d⟩ : Nonempty (Demand p k) := Fintype.card_pos_iff.mp (card_demand_pos hk)
  exact ⟨fun K _ _ => le_min
      ((network p k).linearCodingCapacity_le_one network_hasLeafTerminals (fun _ => rfl) d)
      (capacity_le_girth_ratio hk K),
    le_min (cor_flow_le_one _ network_hasLeafTerminals (fun _ => rfl) d)
      (flow_le_girth_ratio hk)⟩

theorem ratio_div_le (r : ℝ) (n G : ℕ) (hn : 5 ≤ n) (hG : G = 2 * pathLength n - 1)
    (h6 : 6 ≤ n → r ≤ 3 + 16 / n) (h5 : n = 5 → r ≤ 3 + 17 / n) :
    r / G ≤ (3 + 16 / n) / (n + 3) := by
  rcases Nat.lt_or_ge n 6 with h | h
  · obtain rfl : n = 5 := by omega
    have hr := h5 rfl
    have hG9 : G = 9 := by
      rw [hG]
      unfold pathLength
      omega
    subst hG9
    norm_num at hr
    have key : r / 9 ≤ (3 + 16 / 5) / (5 + 3) := by
      norm_num
      linarith
    exact_mod_cast key
  · have hr := h6 h
    have hGk : n + 3 ≤ G := by
      rw [hG]
      unfold pathLength
      omega
    have hGk' : (n : ℝ) + 3 ≤ G := by exact_mod_cast hGk
    have hn3 : (0 : ℝ) < n + 3 := by positivity
    have hB : (0 : ℝ) ≤ 3 + 16 / (n : ℝ) := by positivity
    rw [div_le_iff₀ (by linarith)]
    calc r ≤ 3 + 16 / (n : ℝ) := hr
      _ = (3 + 16 / (n : ℝ)) / (n + 3) * (n + 3) := (div_mul_cancel₀ _ hn3.ne').symm
      _ ≤ (3 + 16 / (n : ℝ)) / (n + 3) * G :=
        mul_le_mul_of_nonneg_left hGk' (div_nonneg hB hn3.le)

theorem cor_separation_sixteen (hk : 2 ≤ k) :
    (∀ (K : Type u) [Field K] [CharZero K],
      (network p k).linearCodingCapacity K ≤ ENNReal.ofReal ((3 + 16 / k) / (k + 3))) ∧
      (network p k).fractionalFlowRate ≤ ENNReal.ofReal ((3 + 16 / k) / (k + 3)) := by
  have hH : (0 : ℝ) < Fintype.card (Demand p k) := by exact_mod_cast card_demand_pos hk
  have hX : min 1 (ENNReal.ofReal
      (((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) :
        ℝ) / Fintype.card (Demand p k) / ((2 * pathLength k - 1 : ℕ) : ℝ))) ≤
      ENNReal.ofReal ((3 + 16 / k) / (k + 3)) := by
    rcases Nat.lt_or_ge k 5 with h | h
    · refine (min_le_left _ _).trans (ENNReal.one_le_ofReal.mpr ?_)
      interval_cases k <;> norm_num
    · refine (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal ?_)
      refine ratio_div_le _ k (2 * pathLength k - 1) h rfl (fun h6 => ?_) (fun h5 => ?_)
      · rw [div_le_iff₀ hH]
        exact ratio_card_le 16 hk (ratio_count_sixteen h6)
      · rw [div_le_iff₀ hH]
        exact ratio_card_le 17 hk (ratio_count_five h5)
  obtain ⟨h1, h2⟩ := cor_girth_ratio (p := p) hk
  exact ⟨fun K _ _ => (h1 K).trans hX, h2.trans hX⟩

end

end

end P0017
