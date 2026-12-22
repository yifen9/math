module

public import B0010.Statements.Basic
public import B0054.Verify

@[expose] public section

namespace P0003Tests

open B0010.Statements

variable {n : ℕ}

theorem localHom_eq_b0054 (F : CNF n) (k : ℕ) : localHom F k = B0053.partialSolutions F k := rfl

theorem consistencyClosure_eq_b0054 (k : ℕ) (S : Family n) :
    consistencyClosure k S = B0053.consistencyClosure k S := rfl

theorem integerExtendable_iff_b0054 (k : ℕ) (S : Family n) (C : Finset (Fin n)) (s : Partial C) :
    IntegerExtendable k S C s ↔ B0053.IntegerExtendable k S C s := Iff.rfl

theorem vanishes_iff_b0054 (S : Family n) : Vanishes S ↔ B0053.Vanishes S := Iff.rfl

theorem rounds_eq_b0054 (F : CNF n) (k : ℕ) : ∀ r, rounds F k r = B0053.rounds F k r
  | 0 => rfl
  | r + 1 => by
    show consistencyClosure k (integerFilter k (rounds F k r)) = _
    rw [rounds_eq_b0054 F k r]
    rfl

theorem widthAtMost_iff_b0054 (F : CNF n) (d : ℕ) : WidthAtMost F d ↔ B0053.WidthAtMost F d :=
  Iff.rfl

theorem occurrencesAtMost_iff_b0054 (F : CNF n) (d : ℕ) :
    OccurrencesAtMost F d ↔ B0053.OccurrencesAtMost F d := Iff.rfl

theorem extend_eq_b0054 {m : ℕ} (F : CNF n) (G : CNF (n + m)) : extend F G = B0053.extend F G :=
  rfl

theorem boundedDefinitions_iff_b0054 (n m b : ℕ) (G : CNF (n + m)) :
    BoundedDefinitions n m b G ↔ B0053.BoundedDefinitions n m b G := Iff.rfl

inductive TestRun (k : ℕ) (T₀ : Family n) : Family n → ℕ → ℕ → Prop
  | start : TestRun k T₀ T₀ 0 0
  | pass {T : Family n} {q f : ℕ} (C : Finset (Fin n)) (s : Partial C) :
      TestRun k T₀ T q f → T C s → IntegerExtendable k T C s → TestRun k T₀ T (q + 1) f
  | fail {T : Family n} {q f : ℕ} (C : Finset (Fin n)) (s : Partial C) :
      TestRun k T₀ T q f → T C s → ¬ IntegerExtendable k T C s →
        TestRun k T₀
          (consistencyClosure k fun U u => T U u ∧ (⟨U, u⟩ : Σ V, Partial V) ≠ ⟨C, s⟩)
          (q + 1) (f + 1)

theorem testRun_iff {k : ℕ} {T₀ T : Family n} {q f : ℕ} :
    TestRun k T₀ T q f ↔ B0054.TestRun k T₀ T q f := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | pass C s _ hs he ih => exact .pass C s ih hs he
    | fail C s _ hs he ih => exact .fail C s ih hs he
  · intro h
    induction h with
    | start => exact .start
    | pass C s _ hs he ih => exact .pass C s ih hs he
    | fail C s _ hs he ih => exact .fail C s ih hs he

def AdaptiveSingleTestBounds : Prop :=
  ∀ k t N : ℕ, 1 ≤ k → 1 ≤ t → 1200 * k ≤ N →
    ∃ (n : ℕ) (F : CNF n),
      WidthAtMost F 3 ∧ OccurrencesAtMost F 5 ∧ t * N ^ 2 ≤ n ∧ n ≤ 2 ^ 18 * (t * N ^ 2) ∧
      (∀ b : ℕ, 1 ≤ b → b ≤ N / (1200 * k) →
        1 ≤ N / 100 / (6 * k * b) - 1 ∧
        ∀ (m : ℕ) (G : CNF (n + m)), BoundedDefinitions n m b G →
          ∀ (T : Family (n + m)) (q f : ℕ), TestRun k (rounds (extend F G) k 0) T q f →
            Vanishes T → (t - 1) * (N / 100 / (6 * k * b) - 1) + 1 ≤ f) ∧
      N ≤ 4800 * k * (N / 100 / (6 * k) - 1) ∧
      (3 ≤ k → ∀ (m : ℕ) (G : CNF (n + m)),
        ∃ (T : Family (n + m)) (q : ℕ), TestRun k (rounds (extend F G) k 0) T q q ∧
          Vanishes T ∧ q ≤ (t - 1) * N + 1)

theorem adaptiveSingleTestBounds_iff :
    AdaptiveSingleTestBounds ↔ B0054.Statements.AdaptiveSingleTests := by
  unfold AdaptiveSingleTestBounds
  simp only [rounds_eq_b0054, testRun_iff]
  exact Iff.rfl

theorem thm_tests : AdaptiveSingleTestBounds := adaptiveSingleTestBounds_iff.2 B0054.R0115

theorem extend_nil (F : CNF n) : extend F ([] : CNF (n + 0)) = F := by
  have e : ∀ c : Clause n, embedClause 0 c = c := fun c => by
    unfold embedClause
    exact (List.map_congr_left (g := id) fun l _ => rfl).trans (List.map_id c)
  unfold extend
  rw [List.append_nil]
  exact (List.map_congr_left (g := id) fun c _ => e c).trans (List.map_id F)

theorem boundedDefinitions_nil (n b : ℕ) : BoundedDefinitions n 0 b ([] : CNF (n + 0)) :=
  ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun _ _ hc => by simp at hc⟩

theorem cor_tests (k t N : ℕ) (hk : 3 ≤ k) (ht : 1 ≤ t) (hN : 1200 * k ≤ N) :
    ∃ (n : ℕ) (F : CNF n), WidthAtMost F 3 ∧ OccurrencesAtMost F 5 ∧
      t * N ^ 2 ≤ n ∧ n ≤ 2 ^ 18 * (t * N ^ 2) ∧
      (∀ (T : Family n) (q f : ℕ), TestRun k (rounds F k 0) T q f → Vanishes T →
        (t - 1) * N < 4800 * k * f) ∧
      ∃ (T : Family n) (q : ℕ), TestRun k (rounds F k 0) T q q ∧ Vanishes T ∧
        q ≤ (t - 1) * N + 1 := by
  obtain ⟨n, F, hw, ho, h1, h2, hlow, hN', hup⟩ := thm_tests k t N (by omega) ht hN
  have hb : 1 ≤ N / (1200 * k) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  obtain ⟨-, hf⟩ := hlow 1 le_rfl hb
  have h0 := hf 0 [] (boundedDefinitions_nil n 1)
  obtain ⟨T, q, hr, hv, hq⟩ := hup hk 0 []
  rw [extend_nil] at h0 hr
  refine ⟨n, F, hw, ho, h1, h2, fun T q f hr hv => ?_, T, q, hr, hv, hq⟩
  have hf' := h0 T q f hr hv
  rw [Nat.mul_one] at hf'
  generalize N / 100 / (6 * k) - 1 = h at hf' hN'
  calc (t - 1) * N ≤ (t - 1) * (4800 * k * h) := Nat.mul_le_mul_left _ hN'
    _ = 4800 * k * ((t - 1) * h) := by ring
    _ < 4800 * k * ((t - 1) * h) + 4800 * k := lt_add_of_pos_right _ (by omega)
    _ = 4800 * k * ((t - 1) * h + 1) := by ring
    _ ≤ 4800 * k * f := Nat.mul_le_mul_left _ hf'

end P0003Tests
