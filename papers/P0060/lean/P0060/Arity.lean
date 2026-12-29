module

public import P0060.Basic

@[expose] public section

namespace P0060

open B0174.Statements

universe u

def PairRankStability : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (k : Type u) [Field k] (n : ℕ) (A B : Matrix (Fin n) (Fin n) k),
      ((A * B - B * A).rank : ℝ) < δ * n →
        ∃ A' B' : Matrix (Fin n) (Fin n) k, A' * B' = B' * A' ∧
          ((A - A').rank : ℝ) < ε * n ∧ ((B - B').rank : ℝ) < ε * n ∧
          (IsUnit A → IsUnit A') ∧ (IsUnit B → IsUnit B')

def SameSizeRepair (F : Type u) [Field F] (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) F),
    (∀ i j, ((A i * A j - A j * A i).rank : ℝ) < δ * n) →
      ∃ B : Fin k → Matrix (Fin n) (Fin n) F, (∀ i j, B i * B j = B j * B i) ∧
        ∀ i, ((A i - B i).rank : ℝ) < ε * n

def SameSizeUnitRepair (F : Type u) [Field F] (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) F),
    (∀ i, IsUnit (A i)) → (∀ i j, ((A i * A j - A j * A i).rank : ℝ) < δ * n) →
      ∃ B : Fin k → Matrix (Fin n) (Fin n) F, (∀ i, IsUnit (B i)) ∧
        (∀ i j, B i * B j = B j * B i) ∧ ∀ i, ((A i - B i).rank : ℝ) < ε * n

def FlexibleUnitRepair (F : Type u) [Field F] (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) F),
    (∀ i, IsUnit (A i)) → (∀ i j, ((A i * A j - A j * A i).rank : ℝ) < δ * n) →
      ∃ (n' : ℕ) (B : Fin k → Matrix (Fin n') (Fin n') F), (∀ i j, B i * B j = B j * B i) ∧
        ∀ i, (padDist (A i) (B i) : ℝ) < ε * n

theorem pos_of_comm_rank_lt {F : Type u} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    {δ : ℝ} (hδ : 0 < δ) (h : ((M * M - M * M).rank : ℝ) < δ * n) : (0 : ℝ) < n := by
  rw [sub_self, Matrix.rank_zero, Nat.cast_zero] at h
  by_contra hn
  rw [not_lt] at hn
  nlinarith

theorem repair_le_two (hpair : PairRankStability.{u}) (F : Type u) [Field F] (k : ℕ) (hk : k ≤ 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) F),
      (∀ i j, ((A i * A j - A j * A i).rank : ℝ) < δ * n) →
        ∃ B : Fin k → Matrix (Fin n) (Fin n) F, (∀ i j, B i * B j = B j * B i) ∧
          (∀ i, ((A i - B i).rank : ℝ) < ε * n) ∧ ((∀ i, IsUnit (A i)) → ∀ i, IsUnit (B i)) := by
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact ⟨1, one_pos, fun _ A _ => ⟨A, fun i => i.elim0, fun i => i.elim0, fun h => h⟩⟩
  · refine ⟨1, one_pos, fun _ A hA => ⟨A, fun i j => by rw [Subsingleton.elim i j], ?_, id⟩⟩
    have hn := pos_of_comm_rank_lt (A 0) one_pos (hA 0 0)
    intro i
    rw [sub_self, Matrix.rank_zero, Nat.cast_zero]
    exact mul_pos hε hn
  · obtain ⟨δ, hδ, h⟩ := hpair ε hε
    refine ⟨δ, hδ, fun n A hA => ?_⟩
    obtain ⟨A', B', hc, h0, h1, hu0, hu1⟩ := h F n (A 0) (A 1) (hA 0 1)
    refine ⟨![A', B'], ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · rfl
      · exact hc
      · exact hc.symm
      · rfl
    · intro i
      fin_cases i
      · exact h0
      · exact h1
    · intro hu i
      fin_cases i
      · exact hu0 (hu 0)
      · exact hu1 (hu 1)

theorem not_sameSizeRepair (F : Type u) [Field F] [CharZero F] (k : ℕ) (hk : 3 ≤ k) :
    ¬ SameSizeRepair F k := by
  intro h
  obtain ⟨δ, hδ, hrep⟩ := h (1 / (644 * 10 ^ 13)) (by positivity)
  obtain ⟨n, A, -, -, hc, hfar⟩ := B0174.R0440.{u} F k hk δ hδ
  obtain ⟨B, hB, hAB⟩ := hrep n A hc
  obtain ⟨i, hi⟩ := hfar n B hB
  rw [padDist_same] at hi
  have := hAB i
  linarith

theorem not_sameSizeUnitRepair (F : Type u) [Field F] [CharZero F] (k : ℕ) (hk : 3 ≤ k) :
    ¬ SameSizeUnitRepair F k := by
  intro h
  obtain ⟨δ, hδ, hrep⟩ := h (1 / (644 * 10 ^ 13)) (by positivity)
  obtain ⟨n, A, -, hu, hc, hfar⟩ := B0174.R0440.{u} F k hk δ hδ
  obtain ⟨B, -, hB, hAB⟩ := hrep n A hu hc
  obtain ⟨i, hi⟩ := hfar n B hB
  rw [padDist_same] at hi
  have := hAB i
  linarith

theorem not_flexibleUnitRepair (F : Type u) [Field F] [CharZero F] (k : ℕ) (hk : 3 ≤ k) :
    ¬ FlexibleUnitRepair F k := by
  intro h
  obtain ⟨δ, hδ, hrep⟩ := h (1 / (644 * 10 ^ 13)) (by positivity)
  obtain ⟨n, A, -, hu, hc, hfar⟩ := B0174.R0440.{u} F k hk δ hδ
  obtain ⟨n', B, hB, hAB⟩ := hrep n A hu hc
  obtain ⟨i, hi⟩ := hfar n' B hB
  have := hAB i
  linarith

theorem cor_arity (hpair : PairRankStability.{u}) (F : Type u) [Field F] [CharZero F] (k : ℕ) :
    (SameSizeRepair F k ↔ k ≤ 2) ∧ (SameSizeUnitRepair F k ↔ k ≤ 2) ∧
      (FlexibleUnitRepair F k ↔ k ≤ 2) := by
  refine ⟨⟨fun h => ?_, fun hk ε hε => ?_⟩, ⟨fun h => ?_, fun hk ε hε => ?_⟩,
    ⟨fun h => ?_, fun hk ε hε => ?_⟩⟩
  · by_contra hk
    exact not_sameSizeRepair F k (by omega) h
  · obtain ⟨δ, hδ, hrep⟩ := repair_le_two hpair F k hk ε hε
    exact ⟨δ, hδ, fun n A hA => (hrep n A hA).imp fun B hB => ⟨hB.1, hB.2.1⟩⟩
  · by_contra hk
    exact not_sameSizeUnitRepair F k (by omega) h
  · obtain ⟨δ, hδ, hrep⟩ := repair_le_two hpair F k hk ε hε
    refine ⟨δ, hδ, fun n A hu hA => ?_⟩
    obtain ⟨B, hB, hAB, hU⟩ := hrep n A hA
    exact ⟨B, hU hu, hB, hAB⟩
  · by_contra hk
    exact not_flexibleUnitRepair F k (by omega) h
  · obtain ⟨δ, hδ, hrep⟩ := repair_le_two hpair F k hk ε hε
    refine ⟨δ, hδ, fun n A _ hA => ?_⟩
    obtain ⟨B, hB, hAB, -⟩ := hrep n A hA
    exact ⟨n, B, hB, fun i => by rw [padDist_same]; exact hAB i⟩

end P0060
