module

public import P0002.Compile

@[expose] public section

namespace P0002

section Transport

variable {α : Type} [DecidableEq α] {F D E : Finset α} {ok : Finset α → Prop} {d l : ℕ}

theorem trace_b0006_to_b0009 {rule rule' : Finset α → α → Prop} (hr : ∀ D A, rule D A → rule' D A)
    (h : B0006.Statements.Trace F rule ok D E d l) : B0009.Statements.Trace F rule' ok D E d l := by
  induction h with
  | idle o => exact .idle o
  | next _ mv o ih =>
    refine .next ih ?_ o
    cases mv with
    | load src => exact .load src
    | infer reason => exact .infer (hr _ _ reason)
    | drop present => exact .drop present

theorem trace_b0009_to_b0006 {rule rule' : Finset α → α → Prop} (hr : ∀ D A, rule D A → rule' D A)
    (h : B0009.Statements.Trace F rule ok D E d l) : B0006.Statements.Trace F rule' ok D E d l := by
  induction h with
  | idle o => exact .idle o
  | next _ mv o ih =>
    refine .next ih ?_ o
    cases mv with
    | load src => exact .load src
    | infer reason => exact .infer (hr _ _ reason)
    | drop present => exact .drop present

theorem syntactic_to_syntax {D : B0006.Statements.Family} {φ : B0006.Statements.Formula}
    (h : B0006.Statements.Syntactic D φ) : B0009.Statements.Syntax D φ := by
  cases h with
  | cut left right => exact .cut left right
  | introAnd left right => exact .introAnd left right
  | elimAnd src sub => exact .elimAnd src sub
  | weaken src sub => exact .weaken src sub

end Transport

section Gain

open B0009.Statements

theorem volume_length_le {Q : BlockCNF} {k s : ℕ} {rule : Family → Formula → Prop}
    {D : Family} {d l z : ℕ} (h : Volume Q k s rule D d l z) : l ≤ z := by
  induction h with
  | start => exact le_rfl
  | @next D E d l z a b _ act _ ih =>
    cases act with
    | @load A _ =>
      have : 0 < (insert A D).card := Finset.card_pos.mpr (Finset.insert_nonempty A D)
      omega
    | @infer A _ =>
      have : 0 < (insert A D).card := Finset.card_pos.mpr (Finset.insert_nonempty A D)
      omega
    | drop => omega

theorem cumulative_length_le {Q : BlockCNF} {k s : ℕ} {rule : Family → Formula → Prop}
    {d l z : ℕ} (h : Cumulative Q k s rule d l z) : l ≤ z := by
  obtain ⟨_, path, _⟩ := h
  exact volume_length_le path

theorem gap_large_one (s : ℕ) : gapLarge 1 s = 208 * s + 1093 := by
  norm_num [gapLarge, gapRoom, gapR, gapPi, gapBeta, gapKappa, gapKappa1, gapKappa3, gapWidth]
  ring

theorem gapS0_one : gapS0 1 = 989 := by decide

theorem gain_of_gap : ∀ s ≥ 989, ∀ gain floor : ℕ, ∃ Q : BlockCNF,
    floor < Q.card ∧ (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
    (∃ d l z, Cumulative Q 1 s Syntax d l z) ∧
    (∃ d l z, Cumulative Q 1 (210*s) Syntax d l z ∧
      ∀ d' l' z', Cumulative Q 1 s Semantic d' l' z' →
        gain*l < d' ∧ d' ≤ l' ∧ gain*z < z') := by
  intro s hs gain floor
  have big : gapLarge 1 s ≤ 210 * s := by rw [gap_large_one]; omega
  obtain ⟨-, family⟩ := rem_constants 1 (by norm_num) s (by rw [gapS0_one]; exact hs)
  let X := 2 * (210 * s) * gapC3 1 s
  let n := 8 * (gain * X) + 6 * floor + 6
  have hn_def : n = 8 * (gain * X) + 6 * floor + 6 := rfl
  obtain ⟨-, ⟨lo, -⟩, width, lower, ⟨d₀, l₀, slow, -⟩, -, ⟨d, l, fast, len⟩⟩ := family n
  let Q := B0006.problem (B0006.instanceAt (gapPi 1 s) n).graph 1
  have toCurve {t a b : ℕ} (h : B0006.Statements.Refutes Q 1 t ResWeak a b) :
      Refutes Q 1 t Syntax a b := by
    obtain ⟨F, path, done⟩ := h
    exact ⟨F, trace_b0006_to_b0009 (fun _ _ h => syntactic_to_syntax (ResWeak.syntactic h)) path,
      done⟩
  obtain ⟨z₀, slowBill⟩ := (toCurve slow).cumulative
  have fast' : Refutes Q 1 (210 * s) Syntax d l :=
    B0009.Resolution.raise_bounds big le_rfl (toCurve fast)
  obtain ⟨z, bill⟩ := fast'.cumulative
  have vol := bill.bound
  have hlo : n + 1 ≤ Q.card * (3 * (1 + 1)) := lo
  refine ⟨Q, by omega, fun A hA => width A hA, ⟨d₀, l₀, z₀, slowBill⟩, ⟨d, l, z, bill, ?_⟩⟩
  intro d' l' z' h
  have sem : B0006.Statements.Refutes Q 1 s B0006.Statements.Semantic d' l' := by
    obtain ⟨F, path, done⟩ := h.refutes
    exact ⟨F, trace_b0009_to_b0006 (fun _ _ h => h) path, done⟩
  obtain ⟨quad, dl⟩ := lower d' l' sem
  have lz := cumulative_length_le h
  have hn : 8 * (gain * X) ≤ n := by omega
  have key : 4 * (gain * X * (n + 1)) ≤ n * n := by
    calc 4 * (gain * X * (n + 1)) ≤ 8 * (gain * X) * n := by
          have : n + 1 ≤ 2 * n := by omega
          calc 4 * (gain * X * (n + 1)) ≤ 4 * (gain * X * (2 * n)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
            _ = 8 * (gain * X) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right _ hn
  have lb : gain * l ≤ gain * X * (n + 1) := by
    calc gain * l ≤ gain * (gapC3 1 s * (n + 1)) := Nat.mul_le_mul_left _ len
      _ ≤ gain * (X * (n + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by
          change gapC3 1 s ≤ 2 * (210 * s) * gapC3 1 s
          exact Nat.le_mul_of_pos_left _ (by omega)))
      _ = gain * X * (n + 1) := by ring
  have zb : gain * z ≤ gain * X * (n + 1) := by
    calc gain * z ≤ gain * (2 * (210 * s * l)) := Nat.mul_le_mul_left _ vol
      _ ≤ gain * (2 * (210 * s * (gapC3 1 s * (n + 1)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ len))
      _ = gain * X * (n + 1) := by ring
  exact ⟨by omega, dl, by omega⟩

end Gain

end P0002
