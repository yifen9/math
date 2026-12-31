module

public import P0062Forms.Theorems
public import Mathlib.Algebra.Field.ULift

public section

namespace P0062Forms

open B0177 B0177.RankProfile B0179 B0179.RankProfile B0179.TermSystem B0179.Machine RingExpr

universe u

def FieldWitness (N : ℕ) (a b : Form N) (α : ℝ) : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (ε : ℝ), 0 < ε →
    ∃ (m : ℕ) (n : Fin N → ℕ) (X : ∀ i, RM F m (n i)),
      0 < evaluate b (profile (fieldRank F) X) ∧
        evaluate a (profile (fieldRank F) X) < (α + ε) * evaluate b (profile (fieldRank F) X)

theorem mem_regularProfiles_of_field (F : Type u) [Field F] {N m : ℕ} {n : Fin N → ℕ}
    (X : ∀ i, RM F m (n i)) : profile (fieldRank F) X ∈ regularProfiles.{u} N :=
  mem_regularProfiles_of_algebra (fieldRank F) X F

theorem charZero_ulift_rat : CharZero (ULift.{u} ℚ) :=
  ⟨fun i j he => by
    have h' : (i : ℚ) = (j : ℚ) := congrArg ULift.down he
    exact_mod_cast h'⟩

theorem exactRatio_of_fieldWitness {N : ℕ} {a b : Form N} {α : ℝ}
    (hlow : ∀ h ∈ regularProfiles.{u} N, α * evaluate b h ≤ evaluate a h)
    (hf : FieldWitness.{u} N a b α) : ExactRatio (regularProfiles.{u} N) a b α := by
  refine ⟨hlow, fun ε hε => ?_⟩
  have := charZero_ulift_rat.{u}
  obtain ⟨m, n, X, h₁, h₂⟩ := hf (ULift.{u} ℚ) ε hε
  exact ⟨_, mem_regularProfiles_of_field _ X, h₁, h₂⟩

theorem upper_of_field {ι : Type} [DecidableEq ι] {k : ℕ} {E : Fin k → RingExpr ι × RingExpr ι}
    {P Z : ι} (hP : var P ∈ support E) (hZ : var Z ∈ support E) (F : Type u) [Field F] {m : ℕ}
    (v : ι → RM F m m) (L : ℕ) {c : ℝ} (hp : 0 < (fieldRank F).rank (v P))
    (hv : 2 * (fieldRank F).rank (v Z) + L * errorSum E (fieldRank F) v <
      c * (fieldRank F).rank (v P)) :
    ∃ (m' : ℕ) (n : Fin (circuit E).size → ℕ) (X : ∀ i, RM F m' (n i)),
      0 < evaluate (readVariable E P) (profile (fieldRank F) X) ∧
        evaluate (numerator E Z L) (profile (fieldRank F) X) <
          c * evaluate (readVariable E P) (profile (fieldRank F) X) := by
  refine ⟨_, _, (circuit E).matrixConfiguration (assignment E v), ?_, ?_⟩
  · rw [readVariable, evaluate_rankForm E v _ hP]
    exact hp
  · rw [evaluate_numerator, readVariable, readVariable, evaluate_rankForm E v _ hP,
      evaluate_rankForm E v _ hZ, evaluate_defect]
    exact hv

theorem witness_of_bound {ι : Type} [DecidableEq ι] {k : ℕ} {E : Fin k → RingExpr ι × RingExpr ι}
    {P Z : ι} {α K : ℝ} (hm : MatrixBound.{u} E P Z α K) (ha : 0 ≤ α) (hu : α ≤ 1) (hk : 0 ≤ K)
    (hP : var P ∈ support E) (hZ : var Z ∈ support E) {L : ℕ}
    (hL : (K * totalCost E + 3) * 1000 ≤ L)
    (hf : FieldWitness.{u} _ (numerator E Z L) (readVariable E P) α) :
    ∃ (N : ℕ) (a b : Form N), (∀ h, IsPolymatroid h → 0 ≤ evaluate a h ∧ 0 ≤ evaluate b h) ∧
      ExactRatio (regularProfiles.{u} N) a b α ∧ FieldWitness.{u} N a b α :=
  ⟨_, _, _, fun _ hh => ⟨numerator_nonneg _ _ L hh,
    Circuit.rankForm_nonneg (C := circuit E) hh _⟩,
    exactRatio_of_fieldWitness (hm.lower ha hu hk hP hZ hL) hf, hf⟩

set_option maxRecDepth 8192 in
theorem fieldWitness_unit {α : ℝ} (ha : 0 ≤ α) (hs : UpperSemicomputable α) (hu : α ≤ 1) :
    ∃ (N : ℕ) (a b : Form N), (∀ h, IsPolymatroid h → 0 ≤ evaluate a h ∧ 0 ≤ evaluate b h) ∧
      ExactRatio (regularProfiles.{u} N) a b α ∧ FieldWitness.{u} N a b α := by
  obtain ⟨M, β, hk, hw, hc, hb, hu', ht⟩ := Program.exists_machine hs hu
  obtain ⟨L, hL⟩ := exists_nat_gt ((penalty M.counters * totalCost M.equations + 3) * 1000)
  refine witness_of_bound (matrixBound.{u} hk hw ⟨ha, hu⟩ β hb hu' hc) ha hu (penalty_nonneg _)
    M.input_mem M.output_mem hL.le ?_
  intro F _ _ ε hε
  obtain ⟨j, hj⟩ := ht ε hε
  have hd : 0 < α + ε - 2 * β j := sub_pos.mpr hj
  obtain ⟨T, hT⟩ := hc j
  obtain ⟨n, v, hp, hz, he⟩ := Computes.witness F hk hw hT (L / (α + ε - 2 * β j))
  refine upper_of_field M.input_mem M.output_mem F v L
    ((div_nonneg (Nat.cast_nonneg _) hd.le).trans_lt hp) ?_
  rw [hz]
  change 2 * _ + (L : ℝ) * M.defect (fieldRank F) v < _
  rw [he]
  linarith [(div_lt_iff₀ hd).mp hp]

theorem fieldWitness_scaled {N : ℕ} {a b : Form N} {α : ℝ} {k : ℕ} (hk : 0 < k)
    (h : FieldWitness.{u} N a b (α / k)) : FieldWitness.{u} N (scaled k a) b α := by
  intro F _ _ ε hε
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨m, n, X, h₁, h₂⟩ := h F (ε / k) (div_pos hε hk')
  refine ⟨m, n, X, h₁, ?_⟩
  rw [evaluate_scaled]
  have h₃ := mul_lt_mul_of_pos_left h₂ hk'
  rwa [← mul_assoc, mul_add, mul_div_cancel₀ _ hk'.ne', mul_div_cancel₀ _ hk'.ne'] at h₃

theorem fieldWitness_exists (α : ℝ) (hα : 0 ≤ α) (hs : UpperSemicomputable α) :
    ∃ (N : ℕ) (a b : Form N), (∀ h, IsPolymatroid h → 0 ≤ evaluate a h ∧ 0 ≤ evaluate b h) ∧
      ExactRatio (regularProfiles.{u} N) a b α ∧ FieldWitness.{u} N a b α := by
  obtain ⟨k, hk⟩ := exists_nat_gt α
  have hk' := hα.trans_lt hk
  have hpos : 0 < k := by exact_mod_cast hk'
  obtain ⟨N, a, b, hg, he, hf⟩ := fieldWitness_unit.{u} (div_nonneg hα hk'.le)
    (hs.div_nat hpos) ((div_le_one hk').mpr hk.le)
  refine ⟨N, scaled k a, b, fun h hh => ?_, ?_, fieldWitness_scaled hpos hf⟩
  · rw [evaluate_scaled]
    exact ⟨mul_nonneg hk'.le (hg h hh).1, (hg h hh).2⟩
  · simpa only [mul_div_cancel₀ _ hk'.ne'] using he.mul hpos


theorem thm_witness_field (α : ℝ) (hα : 0 ≤ α) (hs : UpperSemicomputable α) :
    ∃ (N : ℕ) (a b : Form N), (∀ h, IsPolymatroid h → 0 ≤ evaluate a h ∧ 0 ≤ evaluate b h) ∧
      ExactRatio (regularProfiles.{u} N) a b α ∧ ExactRatio (realizableProfiles.{u} N) a b α ∧
      ∀ (F : Type u) [Field F] [CharZero F] (ε : ℝ), 0 < ε →
        ∃ (m : ℕ) (n : Fin N → ℕ) (X : ∀ i, RM F m (n i)),
          profile (fieldRank F) X ∈ regularProfiles.{u} N ∧
            profile (fieldRank F) X ∈ realizableProfiles.{u} N ∧
            0 < evaluate b (profile (fieldRank F) X) ∧
            evaluate a (profile (fieldRank F) X) <
              (α + ε) * evaluate b (profile (fieldRank F) X) := by
  obtain ⟨N, a, b, hg, he, hf⟩ := fieldWitness_exists.{u} α hα hs
  refine ⟨N, a, b, hg, he, by rw [regularRankProfiles.{u} N]; exact he, ?_⟩
  intro F _ _ ε hε
  obtain ⟨m, n, X, h₁, h₂⟩ := hf F ε hε
  have hm := mem_regularProfiles_of_field F X
  exact ⟨m, n, X, hm, by rw [regularRankProfiles.{u} N]; exact hm, h₁, h₂⟩

theorem thm_witness_rational (α : ℝ) (hα : 0 ≤ α) (hs : UpperSemicomputable α) :
    ∃ (N : ℕ) (a b : Form N), (∀ h, IsPolymatroid h → 0 ≤ evaluate a h ∧ 0 ≤ evaluate b h) ∧
      ExactRatio (regularProfiles.{u} N) a b α ∧ ExactRatio (realizableProfiles.{u} N) a b α ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (m : ℕ) (n : Fin N → ℕ) (X : ∀ i, RM (ULift.{u} ℚ) m (n i)),
          profile (fieldRank (ULift.{u} ℚ)) X ∈ regularProfiles.{u} N ∧
            profile (fieldRank (ULift.{u} ℚ)) X ∈ realizableProfiles.{u} N ∧
            0 < evaluate b (profile (fieldRank (ULift.{u} ℚ)) X) ∧
            evaluate a (profile (fieldRank (ULift.{u} ℚ)) X) <
              (α + ε) * evaluate b (profile (fieldRank (ULift.{u} ℚ)) X) := by
  obtain ⟨N, a, b, hg, he, hr, hf⟩ := thm_witness_field.{u} α hα hs
  have := charZero_ulift_rat.{u}
  exact ⟨N, a, b, hg, he, hr, fun ε hε => hf (ULift.{u} ℚ) ε hε⟩

theorem output_shift (M : Machine) (a : Fin M.counters → ℕ) (j : ℕ) :
    ∃ d : ℕ, (d : ℝ) * 32 = 32 ^ j * M.output 32 a (j + 1) := by
  induction j with
  | zero =>
    cases hl : (M.edgeAt a 0).label
    · exact ⟨0, by rw [output, hl]; simp [output, Label.factor, Label.increment]⟩
    · exact ⟨1, by rw [output, hl]; simp [output, Label.factor, Label.increment]⟩
    · exact ⟨0, by rw [output, hl]; simp [output, Label.factor, Label.increment]⟩
    · exact ⟨0, by rw [output, hl]; simp [output, Label.factor, Label.increment]⟩
  | succ j ih =>
    obtain ⟨d, hd⟩ := ih
    cases hl : (M.edgeAt a (j + 1)).label
    · refine ⟨1024 * d, ?_⟩
      rw [output, hl]
      simp only [Label.factor, Label.increment]
      push_cast
      linear_combination 1024 * hd
    · refine ⟨1024 * d + 32 ^ j * 32 ^ (j + 2), ?_⟩
      rw [output, hl]
      simp only [Label.factor, Label.increment]
      push_cast
      linear_combination 1024 * hd
    · refine ⟨512 * d, ?_⟩
      rw [output, hl]
      simp only [Label.factor, Label.increment]
      push_cast
      linear_combination 512 * hd
    · refine ⟨d, ?_⟩
      rw [output, hl]
      simp only [Label.factor, Label.increment]
      linear_combination hd

theorem output_tail {M : Machine} {m T : ℕ} {β : ℝ} (h : M.Computes m T β) (j : ℕ)
    (hj : j ≤ T) : M.output 32 (M.initial m) (T + (T - j)) = 32 ^ j * β := by
  induction hj using Nat.decreasingInduction with
  | self => simpa using h.value
  | of_succ j hj ih =>
    rw [show T + (T - j) = T + (T - (j + 1)) + 1 by omega, output,
      h.divide j hj, ih, Label.factor, show Label.divide.increment = 0 by rfl, pow_succ]
    ring

theorem scaled_value {M : Machine} {m T : ℕ} {β : ℝ} (h : M.Computes m T β) :
    ∃ b : ℕ, (b : ℝ) = 32 ^ (T + T - 2) * β := by
  cases T with
  | zero =>
    have hv := h.value
    simp only [output, pow_zero, one_mul] at hv
    exact ⟨0, by rw [Nat.cast_zero, ← hv, mul_zero]⟩
  | succ k =>
    obtain ⟨d, hd⟩ := output_shift M (M.initial m) k
    rw [h.value] at hd
    refine ⟨d, ?_⟩
    rw [show k + 1 + (k + 1) - 2 = k + k by omega]
    apply mul_right_cancel₀ (show (32 : ℝ) ≠ 0 by norm_num)
    rw [hd]
    ring

theorem scaled_output {M : Machine} {m T : ℕ} {β : ℝ} (h : M.Computes m T β) {b : ℕ}
    (hb : (b : ℝ) = 32 ^ (T + T - 2) * β) (j : ℕ) :
    ∃ y : ℕ, j ≤ T + T + 1 → (y : ℝ) = 32 ^ (T + T - 2) * M.output 32 (M.initial m) j := by
  by_cases h₁ : T + T + 1 < j
  · exact ⟨0, fun h' => absurd h' (by omega)⟩
  by_cases h₂ : j = T + T + 1
  · refine ⟨32 * b, fun _ => ?_⟩
    rw [h₂, h.output_last]
    push_cast
    rw [hb]
    ring
  by_cases h₃ : T ≤ j
  · obtain ⟨i, rfl⟩ : ∃ i, j = T + i := ⟨j - T, by omega⟩
    refine ⟨32 ^ (T - i) * b, fun _ => ?_⟩
    rw [show T + i = T + (T - (T - i)) by omega, output_tail h (T - i) (by omega)]
    push_cast
    rw [hb]
    ring
  rcases j with _ | k
  · exact ⟨0, fun _ => by simp [output]⟩
  obtain ⟨d, hd⟩ := output_shift M (M.initial m) k
  refine ⟨32 ^ (T + T - 2 + 1 - k) * d, fun _ => ?_⟩
  have hp : (32 : ℝ) ^ (T + T - 2) * 32 = 32 ^ (T + T - 2 + 1 - k) * 32 ^ k := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  apply mul_right_cancel₀ (show (32 : ℝ) ≠ 0 by norm_num)
  push_cast
  linear_combination (32 : ℝ) ^ (T + T - 2 + 1 - k) * hd -
    M.output 32 (M.initial m) (k + 1) * hp

theorem multiplicity_sharp {M : Machine} {m T : ℕ} {β : ℝ} (h : M.Computes m T β) (c : ℕ) :
    ∃ d : Machine.Multiplicity M m (T + T + 1) β, d.start = 32 ^ (T + T - 2) * c := by
  obtain ⟨b, hb⟩ := scaled_value h
  choose w hw using scaled_output h hb
  let P := 32 ^ (T + T - 2) * c
  let Z := b * c
  let X (j : ℕ) := 32 ^ j * (32 ^ m * P)
  let Y (j : ℕ) := w j * c * 32 ^ m
  have hz : (Z : ℝ) = β * P := by
    simp only [Z, P, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hb]
    ring
  have hy (j : ℕ) (hj : j ≤ T + T + 1) :
      (Y j : ℝ) = M.output 32 (M.initial m) j * (32 ^ m * P) := by
    simp only [Y, P, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hw j hj]
    ring
  refine ⟨⟨P, Z, X, Y, hz, by simp [X], ?_, ?_, ?_⟩, rfl⟩
  · have H := hy (T + T + 1) le_rfl
    rw [h.output_last] at H
    have H' : (Y (T + T + 1) : ℝ) = 32 * (32 ^ m * Z) := by rw [H, hz]; ring
    exact_mod_cast H'
  · intro j _
    unfold X
    ring
  · intro j hj
    have H := hy (j + 1) hj
    rw [output, add_mul, mul_assoc, ← hy j hj.le] at H
    have hx : (X j : ℝ) = 32 ^ j * (32 ^ m * P) := by simp [X]
    cases hl : (M.edgeAt (M.initial m) j).label <;>
      simp only [hl, Label.factor, Label.increment] at H
    · have h' : (Y (j + 1) : ℝ) = 32 * Y j := by linarith
      exact_mod_cast h'
    · rw [pow_succ] at H
      have h' : (Y (j + 1) : ℝ) = 32 * Y j + 32 * X j := by linarith
      exact_mod_cast h'
    · have h' : (Y (j + 1) : ℝ) = 16 * Y j := by linarith
      exact_mod_cast h'
    · have h' : (Y j : ℝ) = 32 * Y (j + 1) := by linarith
      exact_mod_cast h'

end P0062Forms
