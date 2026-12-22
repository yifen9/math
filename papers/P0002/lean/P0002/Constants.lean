module

public import P0002.Corollaries
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace P0002

section Numbers

open B0009.Statements B0009.Pebbling B0009.Pebbling.Repeated

theorem nodes_eq (n : ℕ) :
    B0006.nodes n = 2 ^ (n + 1) - 1 ∧ B0009.Resolution.nodes n = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [B0006.nodes, B0009.Resolution.nodes, ih.1, ih.2, pow_succ]
    have := Nat.one_le_two_pow (n := n + 1)
    constructor <;> omega

theorem capacity_one (m : ℕ) : Batch.capacity 1 m = 64 * m + 293 := by
  simp only [Batch.capacity, Replay.axiomCost, Batch.support, Replay.lineWidth]
  ring

theorem charge_threshold_factor_one :
    Batch.charge 1 = 3 * 64 + 64 * B0009.Resolution.nodes 18 ∧
    Batch.charge 1 = 33554560 ∧
    Bounds.threshold 1 = Batch.capacity 1 4 ∧ Bounds.threshold 1 = 549 ∧
    Bounds.factor 1 = 14 * Bounds.threshold 1 * Batch.charge 1 ∧
    Bounds.factor 1 = 257900348160 ∧
    Bounds.factor 1 + Batch.charge 1 = 257933902720 ∧
    2 * Bounds.factor 1 + 3 * Batch.charge 1 + 6 * Bounds.threshold 1 * Batch.charge 1 =
      626430080640 := by
  refine ⟨by decide, by decide, rfl, by decide, rfl, by decide, by decide, by decide⟩

end Numbers

section Explicit

open B0009.Statements B0009.Pebbling B0009.Pebbling.Repeated

theorem thm_curve_explicit : ∀ r n : ℕ, 0 < r → r ≤ n → ∃ Q : BlockCNF,
    (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1) * 64) ∧
    (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
    (∀ s d l, Refutes Q 1 s Semantic d l → 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
    (∀ s, 549 ≤ s → 12*s ≤ r →
      (∀ d l, Refutes Q 1 s Semantic d l → r*n*n ≤ 192*s*d ∧ d ≤ l) ∧
      (∃ d l, Refutes Q 1 s Syntax d l ∧ s*l ≤ 257933902720 * (r*n*n))) ∧
    (∃ d l, Refutes Q 1 (549*r) Syntax d l ∧ l ≤ 257933902720 * (2*r*n+1)) := by
  obtain ⟨-, -, -, hC, -, -, hK, -⟩ := charge_threshold_factor_one
  rw [← hC, ← hK]
  intro r n hr tall
  have hn := hr.trans_le tall
  obtain ⟨lo, hi, width⟩ := Bounds.dimensions (by decide : 0 < 1) hr hn
  refine ⟨Replay.problem (Bounds.shape r n hr hn).graph 1, ⟨lo, hi⟩, width,
    fun _ _ _ => Bounds.baseline (by decide), ?_, ?_⟩
  · intro s room wide
    have pos := (Bounds.threshold_pos 1).trans_le room
    obtain ⟨d, l, path, bound⟩ := Bounds.upper (hr := hr) (hn := hn) (by omega) room
    exact ⟨fun _ _ => Bounds.resolution_lower pos wide tall, d, l, path,
      bound.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))⟩
  · obtain ⟨d, l, h, bound⟩ := Bounds.fast 1 hr hn
    rw [Nat.mul_comm (Bounds.threshold 1)]
    rw [Nat.mul_comm] at bound
    exact ⟨d, l, h, bound.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))⟩

theorem cor_range_explicit : ∀ r n : ℕ, 0 < r → r ≤ n → 3 ≤ r * n →
    ∃ Q : BlockCNF,
      (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1) * 64) ∧
      (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
      (∀ s d l, Refutes Q 1 s Semantic d l → 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
      (∀ s, 549 ≤ s → 12*s ≤ r →
        (∀ d l, Refutes Q 1 s Semantic d l → r*n*n ≤ 192*s*d ∧ d ≤ l) ∧
        (∃ d l, Refutes Q 1 s Syntax d l ∧ s*l ≤ 626430080640 * (r*n*n))) ∧
      (∃ d l, Refutes Q 1 (549*r) Syntax d l ∧ l ≤ 626430080640 * (2*r*n+1)) ∧
      (∀ s d l z, Cumulative Q 1 s Semantic d l z →
        r*r*n ≤ 32*z ∧ 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
      (∀ s, 549 ≤ s → 4*s ≤ r →
        (∀ d l z, Cumulative Q 1 s Semantic d l z →
          r*n*n ≤ 8*z ∧ r*n*n ≤ 8*(s*d) ∧ d ≤ l) ∧
        (∃ d l z, Cumulative Q 1 s Syntax d l z ∧
          s*l ≤ 626430080640 * (r*n*n) ∧ z ≤ 626430080640 * (r*n*n))) ∧
      (∃ d l z, Cumulative Q 1 (549*r) Syntax d l z ∧
        l ≤ 626430080640 * (r*n) ∧ z ≤ 626430080640 * (r*r*n)) ∧
      (∀ s, 4*s ≤ r →
        (∀ d l z, Cumulative Q 1 s Semantic d l z → r*n*n ≤ 8*(s*d) ∧ d ≤ l) ∧
        (∀ d l, Refutes Q 1 s Semantic d l → r*n*n ≤ 8*(s*d) ∧ d ≤ l)) := by
  obtain ⟨-, -, -, hC, -, -, -, hK⟩ := charge_threshold_factor_one
  rw [← hK, ← hC]
  intro r n hr tall large
  have hn := hr.trans_le tall
  obtain ⟨lo, hi, width⟩ := Bounds.dimensions (by decide : 0 < 1) hr hn
  refine ⟨Replay.problem (Bounds.shape r n hr hn).graph 1, ⟨lo, hi⟩, width,
    fun _ _ _ => Bounds.baseline (by decide), ?_, ?_,
    fun _ _ _ _ => Cost.any_budget tall large, ?_, ?_, ?_⟩
  · intro s room wide
    have pos := (Bounds.threshold_pos 1).trans_le room
    obtain ⟨d, l, path, bound⟩ := Bounds.upper (hr := hr) (hn := hn) (by omega) room
    exact ⟨fun _ _ => Bounds.resolution_lower pos wide tall, d, l, path,
      bound.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · obtain ⟨d, l, h, bound⟩ := Bounds.fast 1 hr hn
    rw [Nat.mul_comm r] at h
    rw [Nat.mul_comm] at bound
    exact ⟨d, l, h, bound.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · intro s room small
    obtain ⟨d, l, path, bound⟩ := Bounds.upper (hr := hr) (hn := hn) (by omega) room
    obtain ⟨z, bill⟩ := path.cumulative
    refine ⟨fun _ _ _ => Cost.low_budget tall large small, d, l, z, bill,
      bound.trans (Nat.mul_le_mul_right _ (by omega)), ?_⟩
    have le := bill.bound.trans (Nat.mul_le_mul_left 2 bound)
    rw [← Nat.mul_assoc] at le
    exact le.trans (Nat.mul_le_mul_right _ (by omega))
  · obtain ⟨d, l, z, bill, len, vol⟩ := Cost.cheap hr hn
    exact ⟨d, l, z, bill, len.trans (Nat.mul_le_mul_right _ (by omega)),
      vol.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · intro s small
    refine ⟨fun _ _ _ h => (Cost.low_budget tall large small h).2, fun _ _ h => ?_⟩
    obtain ⟨z, h'⟩ := h.cumulative
    exact (Cost.low_budget tall large small h').2

theorem lem_cumlower_range : ∃ C K : ℕ, 0 < C ∧ ∀ r n : ℕ, 0 < r → r ≤ n → 3 ≤ r * n →
    ∃ Q : BlockCNF,
      (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1) * 64) ∧
      (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
      (∀ s d l, Refutes Q 1 s Semantic d l → 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
      (∀ s, C ≤ s → 12*s ≤ r →
        (∀ d l, Refutes Q 1 s Semantic d l → r*n*n ≤ 192*s*d ∧ d ≤ l) ∧
        (∃ d l, Refutes Q 1 s Syntax d l ∧ s*l ≤ K * (r*n*n))) ∧
      (∃ d l, Refutes Q 1 (C*r) Syntax d l ∧ l ≤ K * (2*r*n+1)) ∧
      (∀ s d l z, Cumulative Q 1 s Semantic d l z →
        r*r*n ≤ 32*z ∧ 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
      (∀ s, C ≤ s → 4*s ≤ r →
        (∀ d l z, Cumulative Q 1 s Semantic d l z →
          r*n*n ≤ 8*z ∧ r*n*n ≤ 8*(s*d) ∧ d ≤ l) ∧
        (∃ d l z, Cumulative Q 1 s Syntax d l z ∧
          s*l ≤ K * (r*n*n) ∧ z ≤ K * (r*n*n))) ∧
      (∃ d l z, Cumulative Q 1 (C*r) Syntax d l z ∧
        l ≤ K * (r*n) ∧ z ≤ K * (r*r*n)) ∧
      (∀ s, 4*s ≤ r →
        (∀ d l z, Cumulative Q 1 s Semantic d l z → r*n*n ≤ 8*(s*d) ∧ d ≤ l) ∧
        (∀ d l, Refutes Q 1 s Semantic d l → r*n*n ≤ 8*(s*d) ∧ d ≤ l)) :=
  ⟨549, 626430080640, by norm_num, cor_range_explicit⟩

theorem thm_cumulative_explicit : ∀ r n : ℕ, 0 < r → r ≤ n → 3 ≤ r*n → ∃ Q : BlockCNF,
    (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1)*64) ∧
    (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
    (∀ s d l z, Cumulative Q 1 s Semantic d l z →
      r*r*n ≤ 32*z ∧ 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
    (∀ s, 549 ≤ s → 4*s ≤ r →
      (∀ d l z, Cumulative Q 1 s Semantic d l z →
        r*n*n ≤ 8*z ∧ r*n*n ≤ 8*(s*d) ∧ d ≤ l) ∧
      (∃ d l z, Cumulative Q 1 s Syntax d l z ∧
        s*l ≤ 626430080640 * (r*n*n) ∧ z ≤ 626430080640 * (r*n*n))) ∧
    (∃ d l z, Cumulative Q 1 (549*r) Syntax d l z ∧
      l ≤ 626430080640 * (r*n) ∧ z ≤ 626430080640 * (r*r*n)) := by
  intro r n hr tall large
  obtain ⟨Q, i1, i2, -, -, -, i6, i7, i8, -⟩ := cor_range_explicit r n hr tall large
  exact ⟨Q, i1, i2, i6, i7, i8⟩

theorem cor_gain_explicit : ∀ s ≥ 549, ∀ gain floor : ℕ, ∃ Q : BlockCNF,
    floor < Q.card ∧ (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
    (∃ d l z, Cumulative Q 1 s Syntax d l z) ∧
    (∃ d l z, Cumulative Q 1 (4*549*s) Syntax d l z ∧
      ∀ d' l' z', Cumulative Q 1 s Semantic d' l' z' →
        gain*l < d' ∧ d' ≤ l' ∧ gain*z < z') := by
  intro s hs gain floor
  obtain ⟨count, width, ⟨d, l, z, slow, -⟩, fast⟩ := cor_gain_refutation s hs gain floor
  exact ⟨_, count, width, ⟨d, l, z, slow⟩, fast⟩

theorem ladder_refutation_bounds (r n : ℕ) (hr : 0 < r) (tall : r ≤ n) :
    let Q := Replay.problem (Bounds.shape r n hr (hr.trans_le tall)).graph 1
    (∀ s d l, Refutes Q 1 s Semantic d l → 2*r*n+1 ≤ 4*d) ∧
    (∀ s, 549 ≤ min s n →
      ∃ d l, Refutes Q 1 s Syntax d l ∧ min s n * l ≤ 257900348160 * (r*n*n)) ∧
    Batch.capacity 1 (r+1) = 64*r+357 ∧
    (∀ s, 64*r+357 ≤ s → ∃ d l, Refutes Q 1 s Syntax d l ∧ l ≤ 33554560 * (2*r*n+1)) := by
  intro Q
  have hn := hr.trans_le tall
  obtain ⟨-, hX, -, hC, -, hF, -, -⟩ := charge_threshold_factor_one
  have cap : Batch.capacity 1 (r+1) = 64*r+357 := by rw [capacity_one]; ring
  refine ⟨fun _ _ _ h => (Bounds.baseline (by decide) h).1, fun s room => ?_, cap,
    fun s room => ?_⟩
  · obtain ⟨d, l, path, bound⟩ := Bounds.upper (hr := hr) (hn := hn) (k := 1) (s := min s n)
      (min_le_right ..) (hC ▸ room)
    exact ⟨d, l, B0009.Resolution.raise_bounds (min_le_left ..) le_rfl path, hF ▸ bound⟩
  · obtain ⟨d, l, path, bound⟩ := Batch.cached (Bounds.shape r n hr hn) 1
    rw [Bounds.size hr hn, hX, Nat.mul_comm (2*r*n+1)] at bound
    have room' : Batch.capacity 1 ((Bounds.shape r n hr hn).r + 1) ≤ s := by
      rw [show (Bounds.shape r n hr hn).r = r from rfl, cap]
      exact room
    exact ⟨d, l, B0009.Resolution.raise_bounds room' le_rfl path, bound⟩

theorem lem_ladder_size {k : ℕ} (hk : 0 < k) :
    (∀ p : Shape,
      (∀ A ∈ Replay.problem p.graph k, ProperClause A ∧ A.card ≤ Replay.lineWidth k) ∧
      (Replay.problem p.graph k).card ≤ (p.r*p.b + p.h*p.r + 1) * Replay.axiomCost k ∧
      p.r*p.b + p.h*p.r ≤ (B0009.blocks (Replay.problem p.graph k)).card ∧
      (B0009.blocks (Replay.problem p.graph k)).card ≤
        Replay.lineWidth k * (Replay.problem p.graph k).card) ∧
    (∀ p : B0006.Shape,
      (∀ A ∈ B0006.problem p.graph k, B0006.Statements.ProperClause A ∧
        A.card ≤ B0006.lineWidth k) ∧
      (B0006.problem p.graph k).card ≤ (p.r*p.b + p.h*p.r + 1) * B0006.axiomCost k ∧
      p.r*p.b + p.h*p.r ≤ (B0006.Statements.blocks (B0006.problem p.graph k)).card ∧
      (B0006.Statements.blocks (B0006.problem p.graph k)).card ≤
        B0006.lineWidth k * (B0006.problem p.graph k).card) := by
  refine ⟨fun p => ?_, fun p => ?_⟩
  all_goals
    obtain ⟨count, width⟩ := p.input_size k
    rw [p.size] at count
    refine ⟨width, count, by rw [← p.size]; exact p.variables hk, ?_⟩
    rw [Nat.mul_comm]
    exact Finset.card_biUnion_le_card_mul _ (fun C => C.image Prod.fst) _
      (fun C hc => Finset.card_image_le.trans (width C hc).2)

end Explicit

section Arithmetic

theorem two_pow_le_fanout_pow (k r : ℕ) : 2 ^ (r * (k - 1)) ≤ (1 + k + k * 2 ^ r) ^ (k - 1) := by
  rw [pow_mul]
  rcases k with _ | k
  · simp
  · exact Nat.pow_le_pow_left
      ((Nat.le_mul_of_pos_left _ k.succ_pos).trans (Nat.le_add_left _ _)) _

theorem fanout_pow_le_four_pow (k r : ℕ) (hr : 0 < r) :
    (1 + k + k * 2 ^ r) ^ (k - 1) ≤ 4 ^ (k ^ 2 * r) := by
  have a : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have b : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h1 : 1 + k + k * 2 ^ r ≤ 2 ^ (k + r + 1) := by
    calc 1 + k + k * 2 ^ r ≤ (k + 1) * (2 * 2 ^ r) := by
          nlinarith [Nat.mul_le_mul_left k b]
      _ ≤ 2 ^ k * (2 * 2 ^ r) := Nat.mul_le_mul_right _ a
      _ = 2 ^ (k + r + 1) := by ring
  have h3 : (k + r + 1) * (k - 1) ≤ 2 * (k ^ 2 * r) := by
    rcases k with _ | _ | k
    · simp
    · simp
    · simp only [Nat.add_sub_cancel]
      nlinarith [Nat.mul_le_mul_left (k * k) hr, Nat.mul_le_mul_left k hr]
  calc (1 + k + k * 2 ^ r) ^ (k - 1) ≤ (2 ^ (k + r + 1)) ^ (k - 1) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((k + r + 1) * (k - 1)) := (pow_mul ..).symm
    _ ≤ 2 ^ (2 * (k ^ 2 * r)) := Nat.pow_le_pow_right (by norm_num) h3
    _ = 4 ^ (k ^ 2 * r) := by rw [pow_mul]; norm_num

theorem price_bound_le_four_pow (k r s : ℕ) (hk : 0 < k) (hr : 0 < r) (hs : 0 < s) :
    2 * ((1 + k + k * 2 ^ r) ^ (k - 1) * s ^ k) ≤ (2 * s * k) ^ (k + 1) * 4 ^ (k ^ 2 * r) := by
  have two : 2 * s ^ k ≤ (2 * s * k) ^ (k + 1) := by
    calc 2 * s ^ k ≤ 2 ^ (k + 1) * s ^ (k + 1) :=
          Nat.mul_le_mul (Nat.le_self_pow (by omega) 2) (Nat.pow_le_pow_right hs (by omega))
      _ = (2 * s) ^ (k + 1) := (mul_pow ..).symm
      _ ≤ (2 * s * k) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hk) _
  calc 2 * ((1 + k + k * 2 ^ r) ^ (k - 1) * s ^ k)
      = (1 + k + k * 2 ^ r) ^ (k - 1) * (2 * s ^ k) := by ring
    _ ≤ 4 ^ (k ^ 2 * r) * (2 * s * k) ^ (k + 1) :=
        Nat.mul_le_mul (fanout_pow_le_four_pow k r hr) two
    _ = _ := Nat.mul_comm ..

theorem sum_pow_lt_card_mul_pow (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    m * (∑ j ∈ Finset.Ico 1 k, (k * (m - 1)) ^ j) + (m * (k * (m - 1)) ^ (k - 1) - 1) <
      k * m * (k * (m - 1) + 1) ^ (k - 1) := by
  obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set B := (k + 1) * (m - 1)
  set P := (B + 1) ^ k
  have each : ∀ j ∈ Finset.Ico 1 (k + 1), B ^ j ≤ P := fun j hj =>
    (Nat.pow_le_pow_left (Nat.le_succ B) j).trans
      (Nat.pow_le_pow_right (Nat.succ_pos B) (by simp at hj; omega))
  have sum : ∑ j ∈ Finset.Ico 1 (k + 1), B ^ j ≤ k * P := by
    have := Finset.sum_le_sum each
    simpa using this
  have top : m * B ^ k ≤ m * P := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ B) k)
  have pos : 1 ≤ m * P := Nat.mul_le_mul hm (Nat.one_le_pow _ _ (Nat.succ_pos B))
  have left : m * ∑ j ∈ Finset.Ico 1 (k + 1), B ^ j ≤ k * (m * P) := by
    calc _ ≤ m * (k * P) := Nat.mul_le_mul_left _ sum
      _ = k * (m * P) := by ring
  have right : (k + 1) * m * P = k * (m * P) + m * P := by ring
  omega

end Arithmetic

end P0002
