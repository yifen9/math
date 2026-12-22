import B0046.Verify
import P0003.Instance
import P0003.Hierarchy

namespace P0003

open B0010 B0010.Statements B0010.Encoding

variable {n : ℕ}

theorem localHom_eq_partialSolutions (F : CNF n) (k : ℕ) :
    localHom F k = B0046.partialSolutions F k := rfl

theorem consistencyClosure_eq_b0046 (k : ℕ) (S : Family n) :
    consistencyClosure k S = B0046.consistencyClosure k S := rfl

theorem integerFilter_eq_b0046 (k : ℕ) (S : Family n) :
    integerFilter k S = B0046.integerFilter k S := rfl

theorem cohomologicallyConsistent_iff_b0046 (F : CNF n) (k : ℕ) :
    CohomologicallyConsistent F k ↔ B0046.CohomologicallyConsistent F k := Iff.rfl

theorem vanishes_iff_b0046 (S : Family n) : Vanishes S ↔ B0046.Vanishes S := Iff.rfl

theorem rounds_eq_b0046 (F : CNF n) (k : ℕ) : ∀ r, rounds F k r = B0046.rounds F k r
  | 0 => rfl
  | r + 1 => by
    rw [rounds_succ, rounds_eq_b0046 F k r]
    rfl

theorem operator_eq_b0046 (k : ℕ) : operator k = B0046.operator (n := n) k :=
  funext fun _ => funext fun _ => funext fun _ => propext (and_congr_right' and_comm)

theorem restrict_eq_b0046 {U W : Finset (Fin n)} (h : U ⊆ W) (s : B0010.Statements.Partial W) :
    B0010.Statements.restrict h s = B0046.restrict h s := rfl

theorem marginal_eq_b0046 {U W : Finset (Fin n)} (h : U ⊆ W)
    (f : B0010.Statements.Partial W → ℤ) :
    B0010.Statements.marginal h f = B0046.marginal h f := rfl

theorem compatible_iff_b0046 (k : ℕ) (r : B0010.System n) :
    B0010.Compatible k r ↔ B0046.Compatible k r := Iff.rfl

theorem supported_iff_b0046 (S : Family n) (r : B0010.System n) :
    B0010.Supported S r ↔ B0046.Supported S r := Iff.rfl

theorem integerExtendable_iff_b0046 (k : ℕ) (S : Family n) (C : Finset (Fin n))
    (s : B0010.Statements.Partial C) :
    B0010.Statements.IntegerExtendable k S C s ↔ B0046.IntegerExtendable k S C s := Iff.rfl

theorem stable_of_filter_step {k : ℕ} (Φ : Family n → Family n)
    (hsub : ∀ T, Subfamily (Φ T) (integerFilter k T))
    (hfix : ∀ T, (∀ U s, Φ T U s → IntegerExtendable k (Φ T) U s) → Φ (Φ T) = Φ T)
    (S : ℕ → Family n) (hS : ∀ r, S (r + 1) = Φ (S r)) :
    ∀ r, ∑ j ∈ Finset.range k, n.choose j + 1 ≤ r →
      S r = S (∑ j ∈ Finset.range k, n.choose j + 1) :=
  B0046.stable_of_step Φ hsub hfix S hS

theorem thm_stabilise (F : CNF n) (k : ℕ) :
    ((∀ r : ℕ, ∑ j ∈ Finset.range k, n.choose j + 1 ≤ r →
        rounds F k r = rounds F k (∑ j ∈ Finset.range k, n.choose j + 1)) ∧
      (Vanishes (rounds F k (∑ j ∈ Finset.range k, n.choose j + 1)) ↔
        ¬ CohomologicallyConsistent F k)) ∧
    ((∀ r : ℕ, ∑ j ∈ Finset.range k, n.choose j + 1 ≤ r →
        (operator k)^[r] (localHom F k) =
          (operator k)^[∑ j ∈ Finset.range k, n.choose j + 1] (localHom F k)) ∧
      (Vanishes ((operator k)^[∑ j ∈ Finset.range k, n.choose j + 1] (localHom F k)) ↔
        ¬ CohomologicallyConsistent F k)) := by
  obtain ⟨h1, h2⟩ := B0046.R0102 n F k
  obtain ⟨h3, h4⟩ := B0046.R0103 n F k
  refine ⟨⟨fun r hr => ?_, ?_⟩, fun r hr => ?_, ?_⟩
  · rw [rounds_eq_b0046, rounds_eq_b0046]
    exact h1 r hr
  · rw [rounds_eq_b0046]
    exact h2
  · rw [operator_eq_b0046]
    exact h3 r hr
  · rw [operator_eq_b0046]
    exact h4

theorem exists_rejectsWithin_iff (F : CNF n) (k : ℕ) :
    (∃ r, RejectsWithin F k r) ↔ RejectsWithin F k (∑ j ∈ Finset.range k, n.choose j + 1) :=
  (thm_fixpoint n F k).trans (thm_stabilise F k).1.2.symm

theorem rejectsInExactly_le {F : CNF n} {k t : ℕ} (h : RejectsInExactly F k t) :
    t ≤ ∑ j ∈ Finset.range k, n.choose j + 1 := by
  by_contra hlt
  have e := (thm_stabilise F k).1.1
  refine h.1 fun U s hs => h.2 U s ?_
  rw [e t (by omega), ← e (t - 1) (by omega)]
  exact hs

theorem greatestFixpoint_eq_iterate (F : CNF n) (k : ℕ) :
    greatestFixpoint F k =
      (operator k)^[∑ j ∈ Finset.range k, n.choose j + 1] (localHom F k) :=
  family_ext (fun _ _ h => h _) fun U s h m => by
    rcases le_total m (∑ j ∈ Finset.range k, n.choose j + 1) with hm | hm
    · exact iterate_anti k _ hm U s h
    · rw [(thm_stabilise F k).2.1 m hm]
      exact h

theorem conghaileOperator_iterate_stable (F : CNF n) (k : ℕ) :
    ∀ r, ∑ j ∈ Finset.range k, n.choose j + 1 ≤ r →
      (conghaileOperator k)^[r] (localHom F k) =
        (conghaileOperator k)^[∑ j ∈ Finset.range k, n.choose j + 1] (localHom F k) :=
  fun r hr => by
    rw [conghaileOperator_iterate_eq F k, conghaileOperator_iterate_eq F k]
    exact (thm_stabilise F k).2.1 r hr

theorem maximalRounds_stable (F : CNF n) {k : ℕ} (hk : k ≤ n) :
    ∀ r, ∑ j ∈ Finset.range k, n.choose j + 1 ≤ r →
      maximalRounds F k r = maximalRounds F k (∑ j ∈ Finset.range k, n.choose j + 1) :=
  fun r hr => by
    rw [maximalRounds_eq_rounds F hk, maximalRounds_eq_rounds F hk]
    exact (thm_stabilise F k).1.1 r hr

theorem sum_choose_le {k : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range k, n.choose j ≤ k * n ^ (k - 1) :=
  calc ∑ j ∈ Finset.range k, n.choose j ≤ ∑ _j ∈ Finset.range k, n ^ (k - 1) :=
        Finset.sum_le_sum fun j hj => (Nat.choose_le_pow n j).trans
          (Nat.pow_le_pow_right hn (by rw [Finset.mem_range] at hj; omega))
    _ = k * n ^ (k - 1) := by simp

theorem cor_stabilise (F : CNF n) (k : ℕ) :
    ((∃ r, RejectsWithin F k r) ↔
      RejectsWithin F k (∑ j ∈ Finset.range k, n.choose j + 1)) ∧
    (∀ t, 1 ≤ t → RejectsInExactly F k t → t ≤ ∑ j ∈ Finset.range k, n.choose j + 1) ∧
    (greatestFixpoint F k =
        (operator k)^[∑ j ∈ Finset.range k, n.choose j + 1] (localHom F k) ∧
      ∀ r, ∑ j ∈ Finset.range k, n.choose j + 1 ≤ r →
        (conghaileOperator k)^[r] (localHom F k) =
          (conghaileOperator k)^[∑ j ∈ Finset.range k, n.choose j + 1] (localHom F k)) ∧
    (k ≤ n → ∀ r, ∑ j ∈ Finset.range k, n.choose j + 1 ≤ r →
      maximalRounds F k r = maximalRounds F k (∑ j ∈ Finset.range k, n.choose j + 1)) ∧
    (1 ≤ n → ∑ j ∈ Finset.range k, n.choose j ≤ k * n ^ (k - 1)) :=
  ⟨exists_rejectsWithin_iff F k, fun _ _ h => rejectsInExactly_le h,
    ⟨greatestFixpoint_eq_iterate F k, conghaileOperator_iterate_stable F k⟩,
    fun hk => maximalRounds_stable F hk, fun hn => P0003.sum_choose_le hn⟩

theorem cor_bounds_instances {k t N : ℕ} (hk : 4 ≤ k) (ht : 2 ≤ t) (hN : 1200 * k ≤ N)
    (G : TwoCycle N) (hG : Robust G (N / 100)) :
    t * N ^ 2 ≤ 2 ^ 22 * numVars t G ∧
    t ≤ ∑ j ∈ Finset.range k, (numVars t G).choose j + 1 ∧
    ∑ j ∈ Finset.range k, (numVars t G).choose j + 1 ≤ k * numVars t G ^ (k - 1) + 1 ∧
    Vanishes ((operator k)^[∑ j ∈ Finset.range k, (numVars t G).choose j + 1]
      (localHom (formula t G) k)) := by
  have hv : t * N ^ 2 ≤ 2 ^ 22 * numVars t G := (card_vars_bounds t G (by omega)).1
  have hn : 1 ≤ numVars t G := Nat.one_le_iff_ne_zero.2 fun h0 => by
    simp [h0] at hv
    omega
  have hR : RejectsWithin (formula t G) k t := Upper.rejectsWithin_formula hk
  exact ⟨hv, rejectsInExactly_le ⟨not_rejectsWithin_formula G (by omega) hN hG (by omega), hR⟩,
    Nat.add_le_add_right (P0003.sum_choose_le hn) 1,
    (thm_stabilise (formula t G) k).2.2.2 (not_consistent_of_rejects hR)⟩

end P0003
