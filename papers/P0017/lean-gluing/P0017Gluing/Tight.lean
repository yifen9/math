module

public import P0017Gluing.Theorems
public import P0017Gluing.Corollaries

public section

universe u

namespace P0017Gluing

open B0073 B0073.Construction

section

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

theorem tight_key (κ l l' A M a m : ℝ) (hκ : 0 ≤ κ) (hl : 0 ≤ l) (hll : l ≤ l') (hM0 : 0 ≤ M)
    (hA : a ≤ A) (hM : M ≤ m)
    (hc : 0 ≤ 21 * a - (4 * κ + 21) - 4 * κ * m * (1 + l'))
    (hg : κ * m ^ 2 ≤ a * (21 * a - (4 * κ + 21) - 4 * κ * m * (1 + l'))) :
    4 * κ * A * M + κ * M ^ 2 + 4 * κ * M * A * l + (4 * κ + 21) * A ≤ 21 * A ^ 2 := by
  have hm : 0 ≤ m := hM0.trans hM
  have hl' : 0 ≤ l' := hl.trans hll
  have hP : 0 ≤ 4 * κ * m * (1 + l') := by
    have := mul_nonneg (mul_nonneg hκ hm) (show (0 : ℝ) ≤ 1 + l' by linarith)
    linarith
  have ha : 0 ≤ a := by linarith
  have hA0 : 0 ≤ A := ha.trans hA
  have e1 : κ * A * M ≤ κ * A * m := mul_le_mul_of_nonneg_left hM (mul_nonneg hκ hA0)
  have e2 : κ * (M * M) ≤ κ * (m * m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hM hM hM0 hm) hκ
  have e3 : κ * A * l * M ≤ κ * A * l' * m :=
    mul_le_mul (mul_le_mul_of_nonneg_left hll (mul_nonneg hκ hA0)) hM hM0
      (mul_nonneg (mul_nonneg hκ hA0) hl')
  have e4 : a * (21 * a - (4 * κ + 21) - 4 * κ * m * (1 + l')) ≤
      A * (21 * a - (4 * κ + 21) - 4 * κ * m * (1 + l')) := mul_le_mul_of_nonneg_right hA hc
  have e5 : 0 ≤ A * (A - a) := mul_nonneg hA0 (by linarith)
  linarith

theorem tight_poly (n t : ℕ) (h : (3 ≤ n ∧ n ^ 3 ≤ t) ∨ (n = 2 ∧ 9 ≤ t)) :
    0 ≤ 21 * (((t : ℝ) ^ 2 - 1) / 2 - ((n : ℝ) - 1) * ((t : ℝ) - 1)) - (4 * (n : ℝ) + 21) -
        4 * (n : ℝ) * (2 * ((n : ℝ) - 1) * ((t : ℝ) - 1) + 1) * (1 + ((n : ℝ) + 5) / 2) ∧
      (n : ℝ) * (2 * ((n : ℝ) - 1) * ((t : ℝ) - 1) + 1) ^ 2 ≤
        (((t : ℝ) ^ 2 - 1) / 2 - ((n : ℝ) - 1) * ((t : ℝ) - 1)) *
        (21 * (((t : ℝ) ^ 2 - 1) / 2 - ((n : ℝ) - 1) * ((t : ℝ) - 1)) - (4 * (n : ℝ) + 21) -
        4 * (n : ℝ) * (2 * ((n : ℝ) - 1) * ((t : ℝ) - 1) + 1) * (1 + ((n : ℝ) + 5) / 2)) := by
  rcases h with ⟨hn, ht⟩ | ⟨rfl, ht⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = (j + 3) ^ 3 + u := ⟨t - (j + 3) ^ 3, (Nat.add_sub_of_le ht).symm⟩
    push_cast
    have h1 : 0 ≤
      26 * (j:ℝ) ^ 6 + 372 * (j:ℝ) ^ 5 + 2098 * (j:ℝ) ^ 4 + 68 * (j:ℝ) ^ 3 * (u:ℝ) +
        5836 * (j:ℝ) ^ 3 + 516 * (j:ℝ) ^ 2 * (u:ℝ) + 8170 * (j:ℝ) ^ 2 + 1288 * (j:ℝ) * (u:ℝ) +
        5180 * (j:ℝ) + 42 * (u:ℝ) ^ 2 + 1140 * (u:ℝ) + 876 := by positivity
    have h2 : 0 ≤
      13 * (j:ℝ) ^ 12 + 420 * (j:ℝ) ^ 11 + 6126 * (j:ℝ) ^ 10 + 60 * (j:ℝ) ^ 9 * (u:ℝ) +
        53256 * (j:ℝ) ^ 9 + 1476 * (j:ℝ) ^ 8 * (u:ℝ) + 306699 * (j:ℝ) ^ 8 +
        15932 * (j:ℝ) ^ 7 * (u:ℝ) + 1229288 * (j:ℝ) ^ 7 + 102 * (j:ℝ) ^ 6 * (u:ℝ) ^ 2 +
        99096 * (j:ℝ) ^ 6 * (u:ℝ) + 3503024 * (j:ℝ) ^ 6 + 1692 * (j:ℝ) ^ 5 * (u:ℝ) ^ 2 +
        391836 * (j:ℝ) ^ 5 * (u:ℝ) + 7111360 * (j:ℝ) ^ 5 + 11542 * (j:ℝ) ^ 4 * (u:ℝ) ^ 2 +
        1023288 * (j:ℝ) ^ 4 * (u:ℝ) + 10117239 * (j:ℝ) ^ 4 + 76 * (j:ℝ) ^ 3 * (u:ℝ) ^ 3 +
        41628 * (j:ℝ) ^ 3 * (u:ℝ) ^ 2 + 1769804 * (j:ℝ) ^ 3 * (u:ℝ) + 9684756 * (j:ℝ) ^ 3 +
        636 * (j:ℝ) ^ 2 * (u:ℝ) ^ 3 + 84246 * (j:ℝ) ^ 2 * (u:ℝ) ^ 2 +
        1961848 * (j:ℝ) ^ 2 * (u:ℝ) + 5735210 * (j:ℝ) ^ 2 + 1736 * (j:ℝ) * (u:ℝ) ^ 3 +
        91432 * (j:ℝ) * (u:ℝ) ^ 2 + 1270232 * (j:ℝ) * (u:ℝ) + 1737384 * (j:ℝ) + 21 * (u:ℝ) ^ 4 +
        1620 * (u:ℝ) ^ 3 + 41850 * (u:ℝ) ^ 2 + 367500 * (u:ℝ) + 141012 := by positivity
    constructor <;> linarith
  · obtain ⟨u, rfl⟩ : ∃ u, t = 9 + u := ⟨t - 9, by omega⟩
    push_cast
    have h1 : 0 ≤ 42 * (u:ℝ) ^ 2 + 384 * (u:ℝ) + 124 := by positivity
    have h2 : 0 ≤ 21 * (u:ℝ) ^ 4 + 528 * (u:ℝ) ^ 3 + 4446 * (u:ℝ) ^ 2 + 12736 * (u:ℝ) + 1656 := by
      positivity
    constructor <;> linarith

theorem tight_count (hk : 2 ≤ k) :
    (k : ℝ) * ((fieldOrder p k : ℝ) * fieldOrder p k +
        4 * middleCount p k * earlyCount p k * pathLength k) ≤
      (4 * k + 21) * (earlyCount p k * ((earlyCount p k : ℝ) - 1)) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hAD := earlyCount_add_degreeBound hp hk
  have hs := cube_le_baseOrder (k := k) hp
  have hqe := fieldOrder_eq (p := p) (k := k)
  have hMq : middleCount p k + 2 * earlyCount p k = fieldOrder p k := by
    unfold middleCount lateStart; omega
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
  have gen : (3 ≤ k ∧ k ^ 3 ≤ baseOrder p k) ∨ (k = 2 ∧ 9 ≤ baseOrder p k) →
      (k : ℝ) * (((middleCount p k : ℝ) + 2 * (earlyCount p k : ℝ)) *
        ((middleCount p k : ℝ) + 2 * (earlyCount p k : ℝ)) +
        4 * middleCount p k * earlyCount p k * pathLength k) ≤
      (4 * k + 21) * (earlyCount p k * ((earlyCount p k : ℝ) - 1)) := by
    intro h
    obtain ⟨hc, hg⟩ := tight_poly k (baseOrder p k) h
    have hκ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have := tight_key (k : ℝ) (pathLength k : ℝ) (((k : ℝ) + 5) / 2) (earlyCount p k : ℝ)
      (middleCount p k : ℝ)
      (((baseOrder p k : ℝ) ^ 2 - 1) / 2 - ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1))
      (2 * ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1) + 1) hκ (Nat.cast_nonneg _)
      (by linarith) (Nat.cast_nonneg _) (by linarith) (by linarith) hc hg
    linarith
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · obtain rfl : k = 2 := by omega
    rcases Nat.lt_or_ge (baseOrder p 2) 9 with h9 | h9
    · have hs8 : baseOrder p 2 = 8 := by norm_num at hs; omega
      have hD7 : degreeBound p 2 = 7 := by simp [degreeBound, hs8]
      have hq : fieldOrder p 2 = 64 := by simp [hqe, hs8]
      have hA : earlyCount p 2 = 25 := by omega
      have hM : middleCount p 2 = 14 := by omega
      have hL : pathLength 2 = 3 := by unfold pathLength; norm_num
      rw [hA, hM, hL]
      norm_num
    · exact gen (Or.inr ⟨rfl, h9⟩)
  · exact gen (Or.inl ⟨h3, hs⟩)

theorem card_coreEdge_le_tight (hk : 2 ≤ k) :
    ((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) : ℝ) ≤
      (3 + 21 / k) * Fintype.card (Demand p k) := by
  have hp := (Fact.out : p.Prime).one_lt
  have key := tight_count (p := p) hk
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
      (3 + 21 / κ) * (a * (a - 1) * h) := by
    have e : (3 + 21 / κ) * (a * (a - 1) * h) =
        ((4 * κ + 21) * (a * (a - 1))) / κ * h - a * (a - 1) * h := by
      field_simp
      ring
    rw [e]
    have hdiv : q * q + 4 * m * a * l ≤ ((4 * κ + 21) * (a * (a - 1))) / κ := by
      rw [le_div_iff₀ hpos]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hdiv hh0]
  linarith

end

end

section

open B0152 B0152.Separation Finset

variable {P : Finset ℕ} (hprime : ∀ p ∈ P, p.Prime) {k : ℕ}

open Classical in
theorem gluing_card_coreEdge_le_tight (hP : P.Nonempty) (hk : 2 ≤ k) :
    (Fintype.card (data hprime hP hk).CoreEdge : ℝ) ≤
      sessionCount P k * (5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hkne : (k : ℝ) ≠ 0 := hk0.ne'
  have hMX : (sessionCount P k : ℝ) = k * slack P k := by
    unfold sessionCount
    push_cast
    ring
  have hIcard : Fintype.card (data hprime hP hk).I = P.card := card_I hprime hP hk
  have hlayer : ∀ i : (data hprime hP hk).I,
      ((data hprime hP hk).copies i * Fintype.card ((data hprime hP hk).layer i).E : ℝ) ≤
        sessionCount P k * (3 + 27 / k + 42 / k / k) := by
    intro i
    have : Fact i.1.Prime := ⟨hprime _ i.2⟩
    have h1 : (Fintype.card ((data hprime hP hk).layer i).E : ℝ) ≤
        (3 + 21 / k) * Fintype.card ((data hprime hP hk).layer i).S := by
      have h := card_coreEdge_le_tight (p := i.1) hk
      have e : Fintype.card ((data hprime hP hk).layer i).E =
          Fintype.card (CoreBaseEdge i.1 k) + Fintype.card (PathIndex i.1 k) * pathLength k :=
        Layer.card_edge
      rw [e]
      exact h
    have h2 : ((data hprime hP hk).copies i * Fintype.card ((data hprime hP hk).layer i).S : ℝ) ≤
        sessionCount P k + 2 * slack P k := by
      have h1 := copies_mul_le hprime (k := k) i
      have h2 := card_demand_le_slack hprime hk i
      have h : copiesOf hprime k i * Fintype.card (layerOf hprime k i).S ≤
          sessionCount P k + 2 * slack P k := by linarith
      exact_mod_cast h
    have hc0 : (0 : ℝ) ≤ (data hprime hP hk).copies i := by positivity
    have h3 : (0 : ℝ) ≤ 3 + 21 / k := by positivity
    calc ((data hprime hP hk).copies i * Fintype.card ((data hprime hP hk).layer i).E : ℝ)
        ≤ (data hprime hP hk).copies i *
            ((3 + 21 / k) * Fintype.card ((data hprime hP hk).layer i).S) :=
          mul_le_mul_of_nonneg_left h1 hc0
      _ = (3 + 21 / k) *
            ((data hprime hP hk).copies i * Fintype.card ((data hprime hP hk).layer i).S) := by
          ring
      _ ≤ (3 + 21 / k) * (sessionCount P k + 2 * slack P k) :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = sessionCount P k * (3 + 27 / k + 42 / k / k) := by
          rw [hMX]
          field_simp
          ring
  have hcard := GluingData.card_coreEdge (G := data hprime hP hk)
  have hP1 : 1 ≤ P.card := Finset.card_pos.2 hP
  have hI : Fintype.card {i // i ≠ (data hprime hP hk).base} ≤ P.card - 1 := by
    have h := Fintype.card_subtype_lt (p := fun i => i ≠ (data hprime hP hk).base)
      (x := (data hprime hP hk).base) (by simp)
    rw [hIcard] at h
    omega
  have hI' : (Fintype.card {i // i ≠ (data hprime hP hk).base} : ℝ) ≤ P.card - 1 := by
    have e : ((P.card - 1 : ℕ) : ℝ) = P.card - 1 := by
      rw [Nat.cast_sub hP1]
      simp
    rw [← e]
    exact_mod_cast hI
  have hsum : (∑ i, ((data hprime hP hk).copies i : ℝ) *
      Fintype.card ((data hprime hP hk).layer i).E) ≤
        P.card * (sessionCount P k * (3 + 27 / k + 42 / k / k)) := by
    calc (∑ i, ((data hprime hP hk).copies i : ℝ) *
          Fintype.card ((data hprime hP hk).layer i).E)
        ≤ ∑ _i : (data hprime hP hk).I, (sessionCount P k : ℝ) * (3 + 27 / k + 42 / k / k) :=
          sum_le_sum fun i _ => hlayer i
      _ = _ := by
          rw [sum_const, card_univ, hIcard, nsmul_eq_mul]
  rw [hcard]
  push_cast
  calc (∑ i, ((data hprime hP hk).copies i : ℝ) * Fintype.card ((data hprime hP hk).layer i).E) +
        Fintype.card {i // i ≠ (data hprime hP hk).base} * (sessionCount P k * 2)
      ≤ P.card * (sessionCount P k * (3 + 27 / k + 42 / k / k)) +
          (P.card - 1) * (sessionCount P k * 2) :=
        add_le_add hsum (mul_le_mul_of_nonneg_right hI' (by positivity))
    _ = sessionCount P k * (5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) := by
        ring

theorem ratio_le_tight (hP : P.Nonempty) (hk : 2 ≤ k) :
    (Fintype.card (data hprime hP hk).CoreEdge : ℝ) / ((((k + 4 : ℕ) : ℝ) - 1) *
      (data hprime hP hk).sessions) ≤
        (5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3) := by
  have h := gluing_card_coreEdge_le_tight hprime hP hk
  have hM : (0 : ℝ) < (data hprime hP hk).sessions := by
    exact_mod_cast sessionCount_pos (P := P) hk
  have hk3 : (0 : ℝ) < k + 3 := by positivity
  have e : (((k + 4 : ℕ) : ℝ) - 1) = k + 3 := by
    push_cast
    ring
  have hs : ((data hprime hP hk).sessions : ℝ) = sessionCount P k := rfl
  rw [e, div_le_div_iff₀ (by positivity) hk3]
  rw [hs] at hM ⊢
  calc (Fintype.card (data hprime hP hk).CoreEdge : ℝ) * (k + 3)
      ≤ sessionCount P k * (5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) * (k + 3) :=
        mul_le_mul_of_nonneg_right h hk3.le
    _ = _ := by ring

include hprime in
theorem exists_network_tight (hP : P.Nonempty) (k : ℕ) (hk : 2 ≤ k) :
    ∃ N : Network, N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧
      N.HasLeafTerminals ∧
      6 * (k * Real.log k) ≤ Real.log (Fintype.card N.V) ∧
      Real.log (Fintype.card N.V) ≤ sizeConstant P * (k * Real.log k) ∧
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
  refine ⟨GluingData.network (data hprime hP hk) σ,
    GluingData.network_isSimple hcyc hsp (by omega),
    GluingData.network_connected σ (fun i v => ?_), fun _ => rfl,
    GluingData.network_hasLeafTerminals σ, log_card_vertex_ge hprime hP hk,
    log_card_vertex_le hprime hP hk, fun p hp K _ _ => ?_, fun p hp _ => ?_, fun K _ _ => ?_, ?_⟩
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

theorem cor_simultaneous_construction : ∀ P : Finset ℕ, P.Nonempty → (∀ p ∈ P, p.Prime) →
    ∃ N : ℕ → Network, ∀ k, 2 ≤ k →
      (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
      (N k).HasLeafTerminals ∧
      6 * (k * Real.log k) ≤ Real.log (Fintype.card (N k).V) ∧
      Real.log (Fintype.card (N k).V) ≤
        (31 + Real.logb 2 (99 * P.card) +
          5 * Real.logb 2 (6 * (2 * P.card + 3) * P.card * ((P.sup id : ℕ) : ℝ) ^ 2)) *
          (k * Real.log k) ∧
      (∀ p ∈ P, ∀ (K : Type u) [Field K] [CharP K p],
        (N k).linearCodingCapacity K = 1 ∧
          (N k).AchievesRate K (2 * Nat.clog p (k ^ 3)) (2 * Nat.clog p (k ^ 3))) ∧
      (∀ p ∈ P, ∀ [Fact p.Prime],
        (N k).AchievesRate (GaloisField p (2 * Nat.clog p (k ^ 3))) 1 1) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        (N k).linearCodingCapacity K ≤
          ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3))) ∧
      (N k).fractionalFlowRate ≤
        ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (27 / k + 42 / k ^ 2) * P.card) / (k + 3)) := by
  intro P hP hprime
  have h : ∀ k : ℕ, ∃ N : Network, 2 ≤ k →
      N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧
      N.HasLeafTerminals ∧
      6 * (k * Real.log k) ≤ Real.log (Fintype.card N.V) ∧
      Real.log (Fintype.card N.V) ≤
        (31 + Real.logb 2 (99 * P.card) +
          5 * Real.logb 2 (6 * (2 * P.card + 3) * P.card * ((P.sup id : ℕ) : ℝ) ^ 2)) *
          (k * Real.log k) ∧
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
    · obtain ⟨N, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        exists_network_tight.{u} hprime hP k hk
      refine ⟨N, fun _ => ⟨h1, h2, h3, h4, h5,
        h6.trans_eq (by rw [B0152.Separation.sizeConstant_eq]),
        fun p hp K _ _ => ?_, fun p hp _ => ?_, h9, h10⟩⟩
      · rw [← B0152.Separation.exponent_eq_clog (hprime p hp).one_lt hk]
        exact h7 p hp K
      · rw [← B0152.Separation.exponent_eq_clog (hprime p hp).one_lt hk]
        exact h8 p hp
    · exact ⟨B0073.BravermanHe.network, fun h => absurd h hk⟩
  choose N hN using h
  exact ⟨N, hN⟩

theorem bound_tight_le (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    (5 * r - 2 + (27 / k + 42 / k ^ 2) * r) / (k + 3) ≤
      (5 * r - 2 + (1158 / k + 2304 / k ^ 2) * r) / (k + 3) := by
  gcongr <;> norm_num

section

open B0152 B0152.Separation Finset
open scoped ENNReal

variable {P : Finset ℕ} (hprime : ∀ p ∈ P, p.Prime) {k : ℕ}

theorem cor_simultaneous_exact_bound (hP : P.Nonempty) (hk : 2 ≤ k)
    (σ : (data hprime hP hk).Assignment)
    (hcyc : CycleBound GluingData.edgeEnds (GluingData.present (GluingData.finalStage σ)) (k + 4)) :
    (∀ (K : Type u) [Field K] [CharZero K],
      (GluingData.network (data hprime hP hk) σ).linearCodingCapacity K ≤
        ENNReal.ofReal (min 1 ((2 * ((P.card : ℝ) - 1) +
          ∑ i, ((data hprime hP hk).copies i * Fintype.card ((data hprime hP hk).layer i).S /
              ((data hprime hP hk).sessions : ℝ)) *
            ((Fintype.card ((data hprime hP hk).layer i).E : ℝ) /
              Fintype.card ((data hprime hP hk).layer i).S)) / (k + 3)))) ∧
    (GluingData.network (data hprime hP hk) σ).fractionalFlowRate ≤
      ENNReal.ofReal (min 1 ((2 * ((P.card : ℝ) - 1) +
        ∑ i, ((data hprime hP hk).copies i * Fintype.card ((data hprime hP hk).layer i).S /
            ((data hprime hP hk).sessions : ℝ)) *
          ((Fintype.card ((data hprime hP hk).layer i).E : ℝ) /
            Fintype.card ((data hprime hP hk).layer i).S)) / (k + 3))) := by
  revert σ
  set G := data hprime hP hk
  intro σ hcyc
  have hsp := baseDemandOf_injective hprime hP hk
  have hM : 0 < G.sessions := sessionCount_pos (P := P) hk
  have hMr : (0 : ℝ) < G.sessions := by exact_mod_cast hM
  have hk3 : (0 : ℝ) < k + 3 := by positivity
  have hIcard : Fintype.card G.I = P.card := card_I hprime hP hk
  have hP1 : 1 ≤ P.card := Finset.card_pos.2 hP
  have hI : Fintype.card {i // i ≠ G.base} ≤ P.card - 1 := by
    have h := Fintype.card_subtype_lt (p := fun i => i ≠ G.base) (x := G.base) (by simp)
    rw [hIcard] at h
    omega
  have hI' : (Fintype.card {i // i ≠ G.base} : ℝ) ≤ P.card - 1 := by
    have e : ((P.card - 1 : ℕ) : ℝ) = P.card - 1 := by
      rw [Nat.cast_sub hP1]
      simp
    rw [← e]
    exact_mod_cast hI
  have hterm : ∀ i : G.I,
      ((G.copies i : ℝ) * Fintype.card (G.layer i).S / (G.sessions : ℝ)) *
          ((Fintype.card (G.layer i).E : ℝ) / Fintype.card (G.layer i).S) =
        (G.copies i : ℝ) * Fintype.card (G.layer i).E / G.sessions := by
    intro i
    have hS : (0 : ℝ) < Fintype.card (G.layer i).S := by
      exact_mod_cast card_layer_pos hprime hk i
    rw [div_mul_div_comm, div_eq_div_iff (mul_pos hMr hS).ne' hMr.ne']
    ring
  have hreal : (Fintype.card G.CoreEdge : ℝ) / ((((k + 4 : ℕ) : ℝ) - 1) * G.sessions) ≤
      (2 * ((P.card : ℝ) - 1) +
        ∑ i, ((G.copies i : ℝ) * Fintype.card (G.layer i).S / (G.sessions : ℝ)) *
          ((Fintype.card (G.layer i).E : ℝ) / Fintype.card (G.layer i).S)) / (k + 3) := by
    simp only [hterm]
    rw [← Finset.sum_div]
    have e : (((k + 4 : ℕ) : ℝ) - 1) = k + 3 := by
      push_cast
      ring
    have hcard := GluingData.card_coreEdge (G := G)
    have hcr : (Fintype.card G.CoreEdge : ℝ) =
        (∑ i, (G.copies i : ℝ) * Fintype.card (G.layer i).E) +
          Fintype.card {i // i ≠ G.base} * ((G.sessions : ℝ) * 2) := by
      exact_mod_cast hcard
    have hR : (2 * ((P.card : ℝ) - 1) +
        (∑ i, (G.copies i : ℝ) * Fintype.card (G.layer i).E) / G.sessions) / (k + 3) =
        ((∑ i, (G.copies i : ℝ) * Fintype.card (G.layer i).E) +
          ((P.card : ℝ) - 1) * ((G.sessions : ℝ) * 2)) / ((k + 3) * G.sessions) := by
      rw [div_eq_div_iff hk3.ne' (mul_pos hk3 hMr).ne']
      have hc : (∑ i, (G.copies i : ℝ) * Fintype.card (G.layer i).E) / G.sessions *
          G.sessions = ∑ i, (G.copies i : ℝ) * Fintype.card (G.layer i).E :=
        div_mul_cancel₀ _ hMr.ne'
      linear_combination ((k : ℝ) + 3) * hc
    rw [e, hR, hcr]
    gcongr ?_ / _
    linarith [mul_le_mul_of_nonneg_right hI' (by positivity : (0 : ℝ) ≤ (G.sessions : ℝ) * 2)]
  have hleaf := GluingData.network_hasLeafTerminals σ
  have hcap : ∀ e, (GluingData.network G σ).cap e = 1 := fun _ => rfl
  have hmin : ∀ x : ℝ≥0∞, x ≤ 1 → x ≤ ENNReal.ofReal (Fintype.card G.CoreEdge /
      ((((k + 4 : ℕ) : ℝ) - 1) * G.sessions)) → x ≤ ENNReal.ofReal (min 1
        ((2 * ((P.card : ℝ) - 1) +
          ∑ i, ((G.copies i : ℝ) * Fintype.card (G.layer i).S / (G.sessions : ℝ)) *
            ((Fintype.card (G.layer i).E : ℝ) / Fintype.card (G.layer i).S)) / (k + 3))) := by
    intro x h1 h2
    rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
    exact le_min h1 (h2.trans (ENNReal.ofReal_le_ofReal hreal))
  refine ⟨fun K _ _ => hmin _ ?_ ?_, hmin _ ?_ ?_⟩
  · exact (GluingData.network G σ).linearCodingCapacity_le_one (K := K) hleaf hcap ⟨0, hM⟩
  · exact GluingData.linearCodingCapacity_le hcyc hsp (by omega) hM K
  · exact flow_le_one _ hleaf hcap ⟨0, hM⟩
  · exact GluingData.fractionalFlowRate_le hcyc hsp (by omega) hM

end

theorem bound_tight_lt_one_iff (r : ℕ) (hr : 1 ≤ r) (k : ℕ) :
    (5 * (r : ℝ) - 2 + (27 / k + 42 / k ^ 2) * r) / (k + 3) < 1 ↔ 5 * r + 1 ≤ k := by
  have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have e0 : (27 / ((0 : ℕ) : ℝ) + 42 / ((0 : ℕ) : ℝ) ^ 2) = 0 := by
      simp
    rw [e0, zero_mul, add_zero]
    constructor
    · intro h
      rw [div_lt_one (by positivity)] at h
      push_cast at h
      linarith
    · intro h
      omega
  have hx0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := hx0.ne'
  have e : 5 * (r : ℝ) - 2 + (27 / k + 42 / k ^ 2) * r =
      ((5 * (r : ℝ) - 2) * (k : ℝ) ^ 2 + 27 * r * k + 42 * r) / (k : ℝ) ^ 2 := by
    field_simp
    ring
  rw [div_lt_one (by positivity), e, div_lt_iff₀ (by positivity)]
  constructor
  · intro h
    by_contra hlt
    have hle : (k : ℝ) ≤ 5 * r := by exact_mod_cast (by omega : k ≤ 5 * r)
    nlinarith [mul_nonneg (sub_nonneg.2 hle) (sq_nonneg (k : ℝ)),
      mul_nonneg (sub_nonneg.2 hle) hx0.le, mul_nonneg (by linarith : (0 : ℝ) ≤ r) hx0.le]
  · intro h
    have ht : (0 : ℝ) ≤ k - 5 * r - 1 := by
      have : ((5 * r + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast h
      push_cast at this
      linarith
    have hR0 : (0 : ℝ) ≤ r := by linarith
    nlinarith [mul_nonneg ht (sq_nonneg (k : ℝ)), mul_nonneg ht ht, mul_nonneg ht hR0,
      mul_nonneg (sub_nonneg.2 hR) hR0]

theorem bound_tight_le_div (r : ℝ) (hr : 0 ≤ r) (k : ℕ) (hk : 2 ≤ k) :
    (5 * r - 2 + (27 / k + 42 / k ^ 2) * r) / (k + 3) ≤ 58 / 5 * r / k := by
  have hx : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx0 : (0 : ℝ) < k := by linarith
  have hkne : (k : ℝ) ≠ 0 := hx0.ne'
  have h1 : 42 / (k : ℝ) ≤ 21 := by
    rw [div_le_iff₀ hx0]
    linarith
  have e : (5 * r - 2 + (27 / k + 42 / k ^ 2) * r) * k =
      5 * r * k - 2 * k + 27 * r + 42 / k * r := by
    field_simp
    ring
  rw [div_le_div_iff₀ (by positivity) hx0, e]
  nlinarith [mul_le_mul_of_nonneg_right h1 hr, mul_nonneg (by linarith : (0 : ℝ) ≤ k - 2) hr]

end P0017Gluing
