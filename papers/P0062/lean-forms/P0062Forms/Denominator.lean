module

public import P0062Forms.Theorems

@[expose] public section

namespace P0062Forms

open B0177 B0177.RankProfile B0179 B0179.RankProfile B0179.HaltingProbability

universe u

def shiftPair (c : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + p.1 * c * (1 - p.2), p.2 + (1 - p.2) - 1)

theorem shiftPair_zero (c a : ℕ) : shiftPair c (a, 0) = (a * (c + 1), 0) := by
  refine Prod.ext ?_ ?_
  · show a + a * c * (1 - 0) = a * (c + 1)
    rw [Nat.sub_zero]
    ring
  · show 0 + (1 - 0) - 1 = 0
    rfl

theorem shiftPair_succ (c a q : ℕ) : shiftPair c (a, q + 1) = (a, q) := by
  refine Prod.ext ?_ ?_
  · show a + a * c * (1 - (q + 1)) = a
    rw [Nat.sub_eq_zero_of_le (by omega), mul_zero, add_zero]
  · show q + 1 + (1 - (q + 1)) - 1 = q
    omega

theorem primrec_shiftPair (c : ℕ) : Primrec (shiftPair c) := by
  have h : Primrec fun p : ℕ × ℕ => (p.1 + p.1 * c * (1 - p.2), p.2 + (1 - p.2) - 1) :=
    (Primrec.nat_add.comp Primrec.fst (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp Primrec.fst (Primrec.const c))
      (Primrec.nat_sub.comp (Primrec.const 1) Primrec.snd))).pair
    (Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_sub.comp (Primrec.const 1) Primrec.snd)) (Primrec.const 1))
  exact h

theorem computable_lowerCut_of_succ {x : ℝ} (hx : 0 ≤ x)
    (hc : ComputablePred fun p : ℕ × ℕ => lowerCut x (p.1, p.2 + 1)) :
    ComputablePred (lowerCut x) := by
  classical
  obtain ⟨c, hcx⟩ := exists_nat_gt x
  have hh : ComputablePred fun p : ℕ × ℕ =>
      lowerCut x ((shiftPair c p).1, (shiftPair c p).2 + 1) :=
    Computable.computablePred (hc.decide.comp (primrec_shiftPair c).to_comp)
  refine hh.of_eq fun p => ?_
  obtain ⟨a, q⟩ := p
  cases q with
  | zero =>
    rw [shiftPair_zero]
    have e1 : ((a * (c + 1) : ℕ) : ℝ) = a * (c + 1) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have e2 : (((0 : ℕ) + 1 : ℕ) : ℝ) = 1 := by
      rw [zero_add, Nat.cast_one]
    show ((a * (c + 1) : ℕ) : ℝ) ≤ x * (((0 : ℕ) + 1 : ℕ) : ℝ) ↔ (a : ℝ) ≤ x * ((0 : ℕ) : ℝ)
    rw [e1, e2, Nat.cast_zero, mul_one, mul_zero]
    constructor
    · intro h
      by_contra hn
      have h1 : (1 : ℝ) ≤ a := by
        rcases Nat.eq_zero_or_pos a with ha | ha
        · subst ha
          simp at hn
        · have ha' : 1 ≤ a := ha
          exact_mod_cast ha'
      nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ c + 1)]
    · intro h
      have ha : (a : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg a)
      rw [ha, zero_mul]
      exact hx
  | succ q =>
    rw [shiftPair_succ]

theorem cor_positive_denominators : ∃ (N : ℕ) (a b : Form N),
    UndecidableValidity (regularProfiles.{u} N) a b ∧
      UndecidableValidity (realizableProfiles.{u} N) a b ∧
      ∀ D ∈ ({regularProfiles.{u} N, realizableProfiles.{u} N} : Set (Set (Profile N))),
        ¬ ComputablePred fun p : ℕ × ℕ => Valid D (difference a b (p.1, p.2 + 1)) := by
  have hl : 0 ≤ HaltingProbability.limit := zero_le_one.trans HaltingProbability.one_le_limit
  obtain ⟨N, a, b, hg, he⟩ :=
    Machine.regularOptimalRatio.{u} _ hl HaltingProbability.upperSemicomputable
  have hb : ∀ t ∈ regularProfiles.{u} N, 0 ≤ evaluate b t :=
    fun t ht => (hg t (regularProfiles_polymatroid ht)).2
  have hu : UndecidableValidity (regularProfiles.{u} N) a b :=
    ⟨fun hc => not_computable_lowerCut (computable_lowerCut_of_validity he hb hc),
      fun hc => not_computable_lowerCut (hc.of_eq (valid_difference_iff he hb))⟩
  have hp : ¬ ComputablePred fun p : ℕ × ℕ =>
      Valid (regularProfiles.{u} N) (difference a b (p.1, p.2 + 1)) := fun hc =>
    not_computable_lowerCut (computable_lowerCut_of_succ hl
      (hc.of_eq fun p => valid_difference_iff he hb (p.1, p.2 + 1)))
  refine ⟨N, a, b, hu, ?_, ?_⟩
  · rw [regularRankProfiles.{u} N]
    exact hu
  · rintro D (rfl | rfl)
    · exact hp
    · rw [regularRankProfiles.{u} N]
      exact hp

end P0062Forms
