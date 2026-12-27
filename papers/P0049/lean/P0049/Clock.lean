module

public import P0049.Theorems

@[expose] public section

namespace P0049

open B0155 Matrix Finset SimpleGraph

noncomputable section

def rowDistance {S : Type} [Fintype S] [DecidableEq S] (L : Matrix S S ℝ) (t : ℝ) (x : S) : ℝ :=
  totalVariation (transitionMatrix L t x) fun _ => 1 / (Fintype.card S : ℝ)

theorem generator_mul {S : Type} [Fintype S] [DecidableEq S] (c : ℝ) (q : S → S → ℝ) :
    generator (fun x y => c * q x y) = c • generator q := by
  ext x y
  simp only [generator, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [Finset.mul_sum]
  · ring

theorem interchangeRates_smul {n k : ℕ} (c : ℝ) (w : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin k ↪ Fin n) :
    interchangeRates k (c • w) x y = c * interchangeRates k w x y := by
  unfold interchangeRates
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [Matrix.smul_apply, smul_eq_mul]
  · rw [mul_zero]

theorem independentWalksRates_smul {n k : ℕ} (c : ℝ) (w : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin k → Fin n) :
    independentWalksRates k (c • w) x y = c * independentWalksRates k w x y := by
  unfold independentWalksRates
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [Matrix.smul_apply, smul_eq_mul]
  · rw [mul_zero]

theorem transitionMatrix_interchange_smul {n k : ℕ} (c : ℝ) (w : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) :
    transitionMatrix (generator (interchangeRates k (c • w))) t =
      transitionMatrix (generator (interchangeRates k w)) (t * c) := by
  have h : interchangeRates k (c • w) = fun x y => c * interchangeRates k w x y :=
    funext fun x => funext fun y => interchangeRates_smul c w x y
  rw [h, generator_mul, transitionMatrix_smul]

theorem transitionMatrix_independentWalks_smul {n k : ℕ} (c : ℝ)
    (w : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    transitionMatrix (generator (independentWalksRates k (c • w))) t =
      transitionMatrix (generator (independentWalksRates k w)) (t * c) := by
  have h : independentWalksRates k (c • w) = fun x y => c * independentWalksRates k w x y :=
    funext fun x => funext fun y => independentWalksRates_smul c w x y
  rw [h, generator_mul, transitionMatrix_smul]

theorem rowDistance_interchange_smul {n k : ℕ} (c : ℝ) (w : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : Fin k ↪ Fin n) :
    rowDistance (generator (interchangeRates k (c • w))) t x =
      rowDistance (generator (interchangeRates k w)) (t * c) x := by
  unfold rowDistance
  rw [transitionMatrix_interchange_smul]

theorem rowDistance_independentWalks_smul {n k : ℕ} (c : ℝ) (w : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : Fin k → Fin n) :
    rowDistance (generator (independentWalksRates k (c • w))) t x =
      rowDistance (generator (independentWalksRates k w)) (t * c) x := by
  unfold rowDistance
  rw [transitionMatrix_independentWalks_smul]

theorem rowDistance_interchange_full {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x : Fin n ↪ Fin n) :
    rowDistance (generator (interchangeRates n w)) t x =
      worstCaseDistance (generator (interchangeRates n w)) t := by
  obtain ⟨e, he, hq⟩ := interchange_transitive w x
  subst he
  rw [worstCaseDistance_interchange]
  exact totalVariation_row_equiv e hq t _

theorem rowDistance_interchange_restrictLast (m : ℕ) (w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (t : ℝ) (x : Fin m ↪ Fin (m + 1)) :
    rowDistance (generator (interchangeRates m w)) t x =
      worstCaseDistance (generator (interchangeRates (m + 1) w)) t := by
  obtain ⟨y, rfl⟩ := (restrictLast_bijective m).2 x
  have h := totalVariation_row_equiv (q := interchangeRates (m + 1) w)
    (q' := interchangeRates m w) (Equiv.ofBijective _ (restrictLast_bijective m))
    (interchangeRates_restrictLast m w) t y
  exact h.trans (rowDistance_interchange_full w t y)

theorem rowDistance_lt_of_full {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (h : worstCaseDistance (generator (independentWalksRates n w)) t <
      worstCaseDistance (generator (interchangeRates n w)) t) (x : Fin n ↪ Fin n) :
    rowDistance (generator (independentWalksRates n w)) t (x : Fin n → Fin n) <
      rowDistance (generator (interchangeRates n w)) t x := by
  rw [rowDistance_interchange_full]
  exact (totalVariation_le_worstCaseDistance _ t _).trans_lt h

theorem rowDistance_lt_of_restrictLast {m : ℕ} {w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {t : ℝ}
    (h : worstCaseDistance (generator (independentWalksRates m w)) t <
      worstCaseDistance (generator (interchangeRates m w)) t) (x : Fin m ↪ Fin (m + 1)) :
    rowDistance (generator (independentWalksRates m w)) t (x : Fin m → Fin (m + 1)) <
      rowDistance (generator (interchangeRates m w)) t x := by
  rw [rowDistance_interchange_restrictLast, ← worstCaseDistance_interchange_restrictLast]
  exact (totalVariation_le_worstCaseDistance _ t _).trans_lt h

theorem cycle_degree (v : Fin 4) : (cycleGraph 4).degree v = 2 :=
  cycleGraph_degree_three_le

theorem prism_degree (v : Fin 6) : triangularPrism.degree v = 3 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  revert v
  decide +kernel

theorem cor_cycle_common_start :
    (∀ v : Fin 4, (cycleGraph 4).degree v = 2) ∧
    (∀ t : ℝ, Real.log 10 / 2 ≤ t → ∀ x : Fin 4 ↪ Fin 4,
      rowDistance (generator (independentWalksRates 4 cycleFourRates)) t (x : Fin 4 → Fin 4) <
        rowDistance (generator (interchangeRates 4 cycleFourRates)) t x) ∧
    (∀ t : ℝ, Real.log 3 / 2 ≤ t → ∀ x : Fin 3 ↪ Fin 4,
      rowDistance (generator (independentWalksRates 3 cycleFourRates)) t (x : Fin 3 → Fin 4) <
        rowDistance (generator (interchangeRates 3 cycleFourRates)) t x) ∧
    (∀ t : ℝ, Real.log 10 ≤ t → ∀ x : Fin 4 ↪ Fin 4,
      rowDistance (generator (independentWalksRates 4 ((1 / 2 : ℝ) • cycleFourRates))) t
          (x : Fin 4 → Fin 4) <
        rowDistance (generator (interchangeRates 4 ((1 / 2 : ℝ) • cycleFourRates))) t x) ∧
    ∀ t : ℝ, Real.log 3 ≤ t → ∀ x : Fin 3 ↪ Fin 4,
      rowDistance (generator (independentWalksRates 3 ((1 / 2 : ℝ) • cycleFourRates))) t
          (x : Fin 3 → Fin 4) <
        rowDistance (generator (interchangeRates 3 ((1 / 2 : ℝ) • cycleFourRates))) t x := by
  refine ⟨cycle_degree, fun t ht x => rowDistance_lt_of_full (thm_cycle_tail t ht) x,
    fun t ht x => rowDistance_lt_of_restrictLast (thm_cycle_three t ht).2.2 x,
    fun t ht x => ?_, fun t ht x => ?_⟩
  · rw [rowDistance_interchange_smul, rowDistance_independentWalks_smul]
    exact rowDistance_lt_of_full (thm_cycle_tail _ (by linarith)) x
  · rw [rowDistance_interchange_smul, rowDistance_independentWalks_smul]
    exact rowDistance_lt_of_restrictLast (thm_cycle_three _ (by linarith)).2.2 x

theorem cor_prism_common_start :
    (∀ v : Fin 6, triangularPrism.degree v = 3) ∧
    (∀ t : ℝ, 7 / 2 ≤ t → ∀ x : Fin 6 ↪ Fin 6,
      rowDistance (generator (independentWalksRates 6 prismRates)) t (x : Fin 6 → Fin 6) <
        rowDistance (generator (interchangeRates 6 prismRates)) t x) ∧
    (∀ t : ℝ, 7 / 2 ≤ t → ∀ x : Fin 5 ↪ Fin 6,
      rowDistance (generator (independentWalksRates 5 prismRates)) t (x : Fin 5 → Fin 6) <
        rowDistance (generator (interchangeRates 5 prismRates)) t x) ∧
    (∀ t : ℝ, 21 / 2 ≤ t → ∀ x : Fin 6 ↪ Fin 6,
      rowDistance (generator (independentWalksRates 6 ((1 / 3 : ℝ) • prismRates))) t
          (x : Fin 6 → Fin 6) <
        rowDistance (generator (interchangeRates 6 ((1 / 3 : ℝ) • prismRates))) t x) ∧
    ∀ t : ℝ, 21 / 2 ≤ t → ∀ x : Fin 5 ↪ Fin 6,
      rowDistance (generator (independentWalksRates 5 ((1 / 3 : ℝ) • prismRates))) t
          (x : Fin 5 → Fin 6) <
        rowDistance (generator (interchangeRates 5 ((1 / 3 : ℝ) • prismRates))) t x := by
  refine ⟨prism_degree, fun t ht x => rowDistance_lt_of_full (thm_prism_tail t ht) x,
    fun t ht x => rowDistance_lt_of_restrictLast (thm_prism_five_tail t ht) x,
    fun t ht x => ?_, fun t ht x => ?_⟩
  · rw [rowDistance_interchange_smul, rowDistance_independentWalks_smul]
    exact rowDistance_lt_of_full (thm_prism_tail _ (by linarith)) x
  · rw [rowDistance_interchange_smul, rowDistance_independentWalks_smul]
    exact rowDistance_lt_of_restrictLast (thm_prism_five_tail _ (by linarith)) x

end

end P0049
