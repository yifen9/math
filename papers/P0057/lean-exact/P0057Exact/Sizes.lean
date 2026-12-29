module

public import P0057Exact.Theorems

@[expose] public section

namespace P0057Exact

open Finset Matrix Filter Topology B0173
open scoped ComplexOrder Kronecker

noncomputable section

def IsExceptional (M : TwoQubitMatrix) (ε : ℝ) : Prop :=
  (M.PosDef ∧ ε < threshold (conditionNumber M)) ∨
    ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosDef ∧
      (M = P ⊗ₖ B ∨ M = B ⊗ₖ P) ∧ ε < threshold (conditionNumber B)

theorem cor_sizeOrders :
    (∀ M : TwoQubitMatrix, M.PosDef → ∀ ε : ℝ, 0 < ε → ε < 1 →
      (threshold (conditionNumber M) ≤ ε → ∀ n : ℕ, 2 ≤ n → sparsificationNumber M n ε = 1) ∧
      (ε < threshold (conditionNumber M) → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        c * n ≤ sparsificationNumber M n ε ∧ (sparsificationNumber M n ε : ℝ) ≤ C * n)) ∧
    (∀ (M : TwoQubitMatrix) (P B : Matrix (Fin 2) (Fin 2) ℂ), P.PosSemidef → P.rank = 1 →
      B.PosDef → (M = P ⊗ₖ B ∨ M = B ⊗ₖ P) → ∀ ε : ℝ, 0 < ε → ε < 1 →
      (threshold (conditionNumber B) ≤ ε → ∀ n : ℕ, 2 ≤ n → sparsificationNumber M n ε = n) ∧
      (ε < threshold (conditionNumber B) → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        c * n ^ 2 ≤ sparsificationNumber M n ε ∧
          (sparsificationNumber M n ε : ℝ) ≤ C * n ^ 2)) ∧
    (∀ (M : TwoQubitMatrix) (P B : Matrix (Fin 2) (Fin 2) ℂ), P.PosSemidef → P.rank = 1 →
      B.PosSemidef → B ≠ 0 → ¬ B.PosDef → (M = P ⊗ₖ B ∨ M = B ⊗ₖ P) →
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        c * n ^ 2 ≤ sparsificationNumber M n ε ∧
          (sparsificationNumber M n ε : ℝ) ≤ C * n ^ 2) ∧
    (∀ M : TwoQubitMatrix, M.PosSemidef → M ≠ 0 → ¬ M.PosDef →
      (¬ ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosSemidef ∧
        (M = P ⊗ₖ B ∨ M = B ⊗ₖ P)) →
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ n : ℕ, 2 ≤ n →
        n / 2 ≤ nonRedundancyNumber M n ∧
        nonRedundancyNumber M n ≤ sparsificationNumber M n ε ∧
        (sparsificationNumber M n ε : ℝ) ≤ C * n * Real.log (2 * n) ^ 8 / ε ^ 2) := by
  refine ⟨fun M hM ε hε hε1 => positiveDefiniteClassification M hM ε hε hε1, ?_, ?_, ?_⟩
  · intro M P B hP hr hB hM ε hε hε1
    refine ⟨fun hT n hn => sparsificationNumber_eq_of_rankOneProduct hP hr hB hM hn hε.le hε1 hT,
      fun hT => ?_⟩
    exact (rankOneProductClassification M P B hP hr hB.posSemidef (ne_zero_of_posDef hB) hM ε hε
      hε1).2 (Or.inr hT)
  · intro M P B hP hr hB hB0 hBn hM ε hε hε1
    exact (rankOneProductClassification M P B hP hr hB hB0 hM ε hε hε1).2 (Or.inl hBn)
  · intro M hM hM0 hMn hprod
    obtain ⟨C, hC, h⟩ := explicitClassification.2.2 M hM hM0 hMn hprod
    refine ⟨C, hC, fun ε hε hε1 n hn => ⟨div_two_le_nonRedundancyNumber hM hM0 hMn,
      nonRedundancyNumber_le_sparsificationNumber hM hε.le hε1 n, (h ε hε hε1 n hn).2⟩⟩

theorem pairOperator_zero {n : ℕ} (i j : Fin n) : pairOperator (0 : TwoQubitMatrix) i j = 0 := by
  ext c c'
  simp [pairOperator]

theorem hamiltonian_zero_left {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) :
    hamiltonian (0 : TwoQubitMatrix) w = 0 := by
  simp [hamiltonian, pairOperator_zero]

theorem hamiltonian_eq_zero_of_offDiag {n : ℕ} (M : TwoQubitMatrix)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, i ≠ j → w i j = 0) : hamiltonian M w = 0 := by
  unfold hamiltonian
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · rw [hw i j h, Complex.ofReal_zero, zero_smul]
  · rfl

theorem supportCount_zero {n : ℕ} : supportCount (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [supportCount]

theorem minSparsifierSize_eq_zero_of_hamiltonian {n : ℕ} {M : TwoQubitMatrix} {ε : ℝ}
    {w : Matrix (Fin n) (Fin n) ℝ} (hH : hamiltonian M w = 0)
    (h0 : hamiltonian M (0 : Matrix (Fin n) (Fin n) ℝ) = 0) : minSparsifierSize M ε w = 0 := by
  have hs : IsSparsifier M ε w 0 := by
    refine ⟨fun _ _ => le_rfl, fun _ _ _ _ => rfl, ?_, ?_⟩
    · rw [hH, h0, smul_zero, sub_zero]
      exact PosSemidef.zero
    · rw [hH, h0, smul_zero, sub_zero]
      exact PosSemidef.zero
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨0, hs, supportCount_zero⟩)

theorem eq_empty_of_isNonRedundant_zero {n : ℕ} {E : Finset (Fin n × Fin n)}
    (hE : IsNonRedundant (0 : TwoQubitMatrix) E) : E = ∅ := by
  have htop : ∀ F : Finset (Fin n × Fin n), groundSpace (0 : TwoQubitMatrix) F = ⊤ := by
    intro F
    simp [groundSpace, pairOperator_zero]
  rcases E.eq_empty_or_nonempty with h | ⟨e, he⟩
  · exact h
  · exact absurd ((htop (E.erase e)).trans (htop E).symm) (hE.2 e he)

theorem eq_empty_of_isNonRedundant_lt_two {n : ℕ} (hn : n < 2) {M : TwoQubitMatrix}
    {E : Finset (Fin n × Fin n)} (hE : IsNonRedundant M E) : E = ∅ := by
  rcases E.eq_empty_or_nonempty with h | ⟨e, he⟩
  · exact h
  · have h1 := hE.1 e he
    have h2 : (e.1 : ℕ) ≠ e.2 := fun h => h1 (Fin.ext h)
    have h3 := e.1.isLt
    have h4 := e.2.isLt
    omega

theorem cor_boundary :
    (∀ (n : ℕ) (ε : ℝ),
      nonRedundancyNumber 0 n = 0 ∧ sparsificationNumber 0 n ε = 0) ∧
    (∀ (M : TwoQubitMatrix) (n : ℕ) (ε : ℝ), n < 2 →
      nonRedundancyNumber M n = 0 ∧ sparsificationNumber M n ε = 0) ∧
    (∀ (M : TwoQubitMatrix) (n : ℕ) (ε : ℝ) (w : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, i ≠ j → w i j = 0) → minSparsifierSize M ε w = 0) := by
  refine ⟨fun n ε => ⟨?_, ?_⟩, fun M n ε hn => ⟨?_, ?_⟩, fun M n ε w hw => ?_⟩
  · refine Nat.eq_zero_of_le_zero (nonRedundancyNumber_le fun E hE => ?_)
    rw [eq_empty_of_isNonRedundant_zero hE, Finset.card_empty]
  · refine Nat.eq_zero_of_le_zero (sparsificationNumber_le_of_forall fun w _ => ?_)
    exact (minSparsifierSize_eq_zero_of_hamiltonian (hamiltonian_zero_left w)
      (hamiltonian_zero_left 0)).le
  · refine Nat.eq_zero_of_le_zero (nonRedundancyNumber_le fun E hE => ?_)
    rw [eq_empty_of_isNonRedundant_lt_two hn hE, Finset.card_empty]
  · have h := sparsificationNumber_le_mul_pred M n ε
    have h2 : n * (n - 1) = 0 := by
      interval_cases n <;> rfl
    rw [h2] at h
    omega
  · exact minSparsifierSize_eq_zero_of_hamiltonian (hamiltonian_eq_zero_of_offDiag M hw)
      (hamiltonian_eq_zero_of_offDiag M fun _ _ _ => rfl)

theorem minEigenvalue_maxEigenvalue_diagonal :
    spectrum ℝ (diagonal ![(1 : ℂ), 2]) = {1, 2} ∧
      minEigenvalue (diagonal ![(1 : ℂ), 2]) = 1 ∧
      maxEigenvalue (diagonal ![(1 : ℂ), 2]) = 2 := by
  have hs : spectrum ℝ (diagonal ![(1 : ℂ), 2]) = {1, 2} := by
    ext r
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.algebraMap_eq_diagonal,
      diagonal_sub, det_diagonal, Fin.prod_univ_two, isUnit_iff_ne_zero, not_not,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    change ((r : ℂ) - 1) * ((r : ℂ) - 2) = 0 ↔ r = 1 ∨ r = 2
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · left
        exact_mod_cast sub_eq_zero.1 h
      · right
        exact_mod_cast sub_eq_zero.1 h
    · rintro (rfl | rfl) <;> norm_num
  refine ⟨hs, ?_, ?_⟩
  · rw [minEigenvalue, hs, csInf_pair]
    norm_num
  · rw [maxEigenvalue, hs, csSup_pair]
    norm_num

theorem posDef_diagonal_one_two : (diagonal ![(1 : ℂ), 2]).PosDef := by
  rw [posDef_diagonal_iff]
  intro t
  fin_cases t <;> norm_num

theorem cor_valuedExample {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef) (hr : P.rank = 1)
    {M : TwoQubitMatrix} (hM : M = P ⊗ₖ diagonal ![1, 2] ∨ M = diagonal ![1, 2] ⊗ₖ P)
    {n : ℕ} (hn : 2 ≤ n) :
    nonRedundancyNumber M n = n ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 3 / 5 →
      ⌈(3 - 5 * ε) / (3 - ε) * (n ^ 2 / 4 : ℕ)⌉₊ ≤ sparsificationNumber M n ε ∧
      n / 2 * ⌈(3 - 5 * ε) / (3 - ε) * (n - n / 2 : ℕ)⌉₊ ≤ sparsificationNumber M n ε) ∧
    (∀ ε : ℝ, 3 / 5 ≤ ε → ε < 1 → sparsificationNumber M n ε = n) := by
  have hB := posDef_diagonal_one_two
  obtain ⟨-, hmin, hmax⟩ := minEigenvalue_maxEigenvalue_diagonal
  have hN : nonRedundancyNumber (P ⊗ₖ diagonal ![(1 : ℂ), 2]) n = n :=
    nonRedundancyNumber_kronecker_posDef hP hr hB hn
  refine ⟨?_, fun ε hε hε' => ?_, fun ε hε hε1 => ?_⟩
  · rcases hM with rfl | rfl
    · exact hN
    · rw [nonRedundancyNumber_kronecker_comm]
      exact hN
  · rw [sparsificationNumber_eq_of_kronecker hM]
    obtain ⟨p, q, μ, hμ, hp, hq, hPp, hPq⟩ := exists_unit_vectors_of_rank_eq_one hP hr
    have hS : ∀ m : ℕ, (∀ w', IsSparsifier (P ⊗ₖ diagonal ![(1 : ℂ), 2]) ε
        (completeBipartiteWeight n) w' → m ≤ supportCount w') →
        m ≤ sparsificationNumber (P ⊗ₖ diagonal ![(1 : ℂ), 2]) n ε := fun m h =>
      le_sparsificationNumber (hP.kronecker hB.posSemidef) hε (completeBipartiteWeight_nonneg n) h
    have key : ∀ w', IsSparsifier (P ⊗ₖ diagonal ![(1 : ℂ), 2]) ε
        (completeBipartiteWeight n) w' →
        (3 - 5 * ε) / (3 - ε) * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ supportCount w' ∧
        n / 2 * ⌈(3 - 5 * ε) / (3 - ε) * ((n - n / 2 : ℕ) : ℝ)⌉₊ ≤ supportCount w' := by
      intro w' hw'
      have h := le_supportCount_of_isSparsifier_bipartite (u := Pi.single 0 1)
        (v := Pi.single 1 1) (α := 1) (β := 2) hμ zero_le_one two_pos hε (by nlinarith) hp hq
        (by simp [dotProduct, Fin.sum_univ_two]) (by simp [dotProduct, Fin.sum_univ_two])
        (dotProduct_mulVec_of_eq_smul hp hPp) (by rw [hPq, dotProduct_zero])
        (by simp [dotProduct, mulVec, Fin.sum_univ_two, diagonal])
        (by simp [dotProduct, mulVec, Fin.sum_univ_two, diagonal]) hw'
      have e : ((1 - ε) * 2 ^ 2 - (1 + ε) * 1 ^ 2) /
          ((1 - ε) * 2 ^ 2 - (1 + ε) * 1 ^ 2 + 2 * ε * 1 * 2) = (3 - 5 * ε) / (3 - ε) := by
        congr 1 <;> ring
      rw [e] at h
      exact h
    exact ⟨hS _ fun w' hw' => Nat.ceil_le.2 (key w' hw').1, hS _ fun w' hw' => (key w' hw').2⟩
  · rw [sparsificationNumber_eq_of_kronecker hM]
    refine le_antisymm (sparsificationNumber_kronecker_le hP hB (by linarith) hε1 ?_) ?_
    · rw [hmin, hmax]
      nlinarith
    · have h := nonRedundancyNumber_le_sparsificationNumber (hP.kronecker hB.posSemidef)
        (by linarith) hε1 n
      rwa [hN] at h

theorem cor_orderedDiagonal :
    (diagonal ![(0 : ℂ), 1]).PosSemidef ∧ (diagonal ![(0 : ℂ), 1]).rank = 1 ∧
      diagonal ![(0 : ℂ), 1] ⊗ₖ diagonal ![(1 : ℂ), 2] =
        diagonal fun x : Fin 2 × Fin 2 => ![![(0 : ℂ), 0], ![1, 2]] x.1 x.2 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [posSemidef_diagonal_iff]
    intro t
    fin_cases t <;> norm_num
  · rw [rank_diagonal, Fintype.card_eq_one_iff]
    refine ⟨⟨1, by simp⟩, ?_⟩
    rintro ⟨i, hi⟩
    fin_cases i
    · simp at hi
    · exact Subtype.ext rfl
  · rw [diagonal_kronecker_diagonal]
    congr 1
    funext x
    rcases x with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp

theorem mul_self_eq_of_idempotent {m : Type} [Fintype m] {A : Matrix m m ℂ} (h : A * A = A)
    {v : m → ℂ} (hv : star v ⬝ᵥ v = 1) {μ : ℂ} (hAv : A *ᵥ v = μ • v) : μ * μ = μ := by
  have h2 : A *ᵥ (A *ᵥ v) = A *ᵥ v := by rw [mulVec_mulVec, h]
  rw [hAv, mulVec_smul, hAv, smul_smul] at h2
  have h3 := congrArg (fun x => star v ⬝ᵥ x) h2
  simpa only [dotProduct_smul, hv, smul_eq_mul, mul_one] using h3

theorem mulVec_eigenvectorBasis_ofReal {m : Type} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (k : m) :
    A *ᵥ (⇑(hA.eigenvectorBasis k) : m → ℂ) =
      ((hA.eigenvalues k : ℝ) : ℂ) • (⇑(hA.eigenvectorBasis k) : m → ℂ) := by
  rw [hA.mulVec_eigenvectorBasis k]
  funext t
  simp [Complex.real_smul]

theorem kronecker_mulVec_prod (A C : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → ℂ) :
    (A ⊗ₖ C) *ᵥ (fun z : Fin 2 × Fin 2 => x z.1 * y z.2) =
      fun z => (A *ᵥ x) z.1 * (C *ᵥ y) z.2 := by
  funext ⟨a, b⟩
  simp only [mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem dotProduct_prod (x y : Fin 2 → ℂ) :
    star (fun z : Fin 2 × Fin 2 => x z.1 * y z.2) ⬝ᵥ (fun z => x z.1 * y z.2) =
      (star x ⬝ᵥ x) * (star y ⬝ᵥ y) := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul', Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem eq_one_of_mul_self {c : ℝ} (hc : 0 < c) (h : c * c = c) : c = 1 := by
  have h2 : c * (c - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith

theorem threshold_one : threshold 1 = 0 := by
  norm_num [threshold]

theorem not_isExceptional_of_idempotent {M : TwoQubitMatrix} (hMM : M * M = M) {ε : ℝ}
    (hε : 0 < ε) : ¬ IsExceptional M ε := by
  rintro (⟨hM, hT⟩ | ⟨P, B, hP, hr, hB, hMPB, hT⟩)
  · have hone : ∀ k, hM.1.eigenvalues k = 1 := by
      intro k
      have h := mul_self_eq_of_idempotent hMM (eigenvectorBasis_dotProduct_self hM.1 k)
        (mulVec_eigenvectorBasis_ofReal hM.1 k)
      exact eq_one_of_mul_self (hM.eigenvalues_pos k) (by exact_mod_cast h)
    obtain ⟨k₀, hk₀⟩ := exists_eigenvalues_eq_minEigenvalue hM.1
    obtain ⟨k₁, hk₁⟩ := exists_eigenvalues_eq_maxEigenvalue hM.1
    rw [conditionNumber, ← hk₀, ← hk₁, hone k₀, hone k₁, div_one, threshold_one] at hT
    linarith
  · obtain ⟨p, -, μ, hμ, hp, -, hPp, -⟩ := exists_unit_vectors_of_rank_eq_one hP hr
    have key : ∀ k, μ * hB.1.eigenvalues k = 1 := by
      intro k
      have hu := eigenvectorBasis_dotProduct_self hB.1 k
      have hBu := mulVec_eigenvectorBasis_ofReal hB.1 k
      have h : ((μ : ℂ) * (hB.1.eigenvalues k : ℂ)) * ((μ : ℂ) * (hB.1.eigenvalues k : ℂ)) =
          (μ : ℂ) * (hB.1.eigenvalues k : ℂ) := by
        rcases hMPB with rfl | rfl
        · refine mul_self_eq_of_idempotent hMM
            (v := fun z => p z.1 * (⇑(hB.1.eigenvectorBasis k) : Fin 2 → ℂ) z.2) ?_ ?_
          · rw [dotProduct_prod, hp, hu, mul_one]
          · rw [kronecker_mulVec_prod, hPp, hBu]
            funext z
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
        · refine mul_self_eq_of_idempotent hMM
            (v := fun z => (⇑(hB.1.eigenvectorBasis k) : Fin 2 → ℂ) z.1 * p z.2) ?_ ?_
          · rw [dotProduct_prod, hp, hu, mul_one]
          · rw [kronecker_mulVec_prod, hPp, hBu]
            funext z
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
      exact eq_one_of_mul_self (mul_pos hμ (hB.eigenvalues_pos k)) (by exact_mod_cast h)
    obtain ⟨k₀, hk₀⟩ := exists_eigenvalues_eq_minEigenvalue hB.1
    obtain ⟨k₁, hk₁⟩ := exists_eigenvalues_eq_maxEigenvalue hB.1
    have he : hB.1.eigenvalues k₁ = hB.1.eigenvalues k₀ :=
      mul_left_cancel₀ hμ.ne' ((key k₁).trans (key k₀).symm)
    rw [conditionNumber, ← hk₀, ← hk₁, he, div_self (hB.eigenvalues_pos k₀).ne',
      threshold_one] at hT
    linarith

theorem cor_projection {M : TwoQubitMatrix} (hM : M.PosSemidef) (hM0 : M ≠ 0)
    (hMM : M * M = M) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ¬ IsExceptional M ε ∧ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      nonRedundancyNumber M n ≤ sparsificationNumber M n ε ∧
      (sparsificationNumber M n ε : ℝ) ≤ C * Real.log (2 * n) ^ 8 * nonRedundancyNumber M n := by
  have hT := not_isExceptional_of_idempotent hMM hε
  obtain ⟨C, hC⟩ := (weightedSparsification.2 M hM hM0 ε hε hε1).1.2 hT
  exact ⟨hT, C, fun n hn => ⟨nonRedundancyNumber_le_sparsificationNumber hM hε.le hε1 n, hC n hn⟩⟩

theorem log_two_mul_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.log (2 * n) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem le_four_log_div {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {x y : ℝ}
    (hx : 0 ≤ x) (h : x ≤ 4 * y) : x ≤ 4 * Real.log (2 * n) ^ 8 * y / ε ^ 2 := by
  have hL : 1 ≤ Real.log (2 * n) ^ 8 := one_le_pow₀ (log_two_mul_ge_one hn)
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hy : 0 ≤ 4 * y := hx.trans h
  rw [le_div_iff₀ (pow_pos hε 2)]
  calc x * ε ^ 2 ≤ x * 1 := mul_le_mul_of_nonneg_left hε2 hx
    _ ≤ 4 * y * 1 := by linarith
    _ ≤ 4 * y * Real.log (2 * n) ^ 8 := mul_le_mul_of_nonneg_left hL hy
    _ = 4 * Real.log (2 * n) ^ 8 * y := by ring

theorem cor_goodSideConstant {M : TwoQubitMatrix} (hM : M.PosSemidef) (hM0 : M ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ¬ IsExceptional M ε → ∀ n : ℕ, 2 ≤ n →
      (sparsificationNumber M n ε : ℝ) ≤
        C * Real.log (2 * n) ^ 8 * nonRedundancyNumber M n / ε ^ 2 := by
  by_cases hpd : M.PosDef
  · refine ⟨4, by norm_num, fun ε hε hε1 hT n hn =>
      le_four_log_div hn hε hε1 (Nat.cast_nonneg _) ?_⟩
    have hthr : threshold (conditionNumber M) ≤ ε :=
      le_of_not_gt fun h => hT (Or.inl ⟨hpd, h⟩)
    rw [(positiveDefiniteClassification M hpd ε hε hε1).1 hthr n hn,
      nonRedundancyNumber_posDef hpd hn]
    norm_num
  by_cases hprod : ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧
      B.PosSemidef ∧ (M = P ⊗ₖ B ∨ M = B ⊗ₖ P)
  · obtain ⟨P, B, hP, hr, hB, hMPB⟩ := hprod
    have hB0 : B ≠ 0 := by
      rintro rfl
      apply hM0
      rcases hMPB with rfl | rfl <;> simp
    refine ⟨4, by norm_num, fun ε hε hε1 hT n hn =>
      le_four_log_div hn hε hε1 (Nat.cast_nonneg _) ?_⟩
    by_cases hBpd : B.PosDef
    · have hthr : threshold (conditionNumber B) ≤ ε :=
        le_of_not_gt fun h => hT (Or.inr ⟨P, B, hP, hr, hBpd, hMPB, h⟩)
      have hS := sparsificationNumber_eq_of_rankOneProduct hP hr hBpd hMPB hn hε.le hε1 hthr
      have hN : nonRedundancyNumber M n = n :=
        (((exactSizes n ε hε.le hε1).2.2.2 hn).2.2 M P B hP hr hBpd hMPB).1
      rw [hS, hN]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · have hrB := rank_eq_one_of_not_posDef hB hB0 hBpd
      have h4 : sparsificationNumber M n ε < 4 * nonRedundancyNumber M n := by
        rcases hMPB with rfl | rfl
        · exact ((exactSizes n ε hε.le hε1).2.2.2 hn).2.1 P B hP hr hB hrB
        · exact ((exactSizes n ε hε.le hε1).2.2.2 hn).2.1 B P hB hrB hP hr
      exact_mod_cast h4.le
  · obtain ⟨C, hC, h⟩ := explicitClassification.2.2 M hM hM0 hpd hprod
    refine ⟨3 * C, by linarith, fun ε hε hε1 _ n hn => ?_⟩
    have hS := (h ε hε hε1 n hn).2
    have hN1 := one_le_nonRedundancyNumber hM0 hn
    have hN2 := div_two_le_nonRedundancyNumber (n := n) hM hM0 hpd
    have hn3 : (n : ℝ) ≤ 3 * nonRedundancyNumber M n := by
      have : n ≤ 3 * nonRedundancyNumber M n := by omega
      exact_mod_cast this
    have hL : 0 ≤ Real.log (2 * n) ^ 8 :=
      pow_nonneg (by linarith [log_two_mul_ge_one hn]) 8
    have hε2 : 0 < ε ^ 2 := pow_pos hε 2
    have hmul : C * n * Real.log (2 * n) ^ 8 ≤
        3 * C * Real.log (2 * n) ^ 8 * nonRedundancyNumber M n := by
      have := mul_le_mul_of_nonneg_left hn3 hC.le
      have := mul_le_mul_of_nonneg_right this hL
      linarith
    calc (sparsificationNumber M n ε : ℝ) ≤ C * n * Real.log (2 * n) ^ 8 / ε ^ 2 := hS
      _ ≤ 3 * C * Real.log (2 * n) ^ 8 * nonRedundancyNumber M n / ε ^ 2 :=
        (div_le_div_iff_of_pos_right hε2).2 hmul

theorem exists_log_pow_lt_mul (k : ℕ) (c C : ℝ) (hc : 0 < c) :
    ∃ n : ℕ, 2 ≤ n ∧ C * Real.log (2 * n) ^ k < c * n := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  have h2 : Tendsto (fun n : ℕ => (2 * n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have h3 := h1.comp h2
  have hC1 : 0 < |C| + 1 := by positivity
  have hpos : 0 < c / (2 * (|C| + 1)) := by positivity
  obtain ⟨n, hn, hn2⟩ := ((h3.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop 2)).exists
  simp only [Function.comp_apply, one_mul, add_zero] at hn
  refine ⟨n, hn2, ?_⟩
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < 2 * n := by linarith
  rw [div_lt_iff₀ hnpos] at hn
  have hL : 0 ≤ Real.log (2 * n) ^ k := pow_nonneg (Real.log_nonneg (by linarith)) k
  calc C * Real.log (2 * n) ^ k ≤ |C| * Real.log (2 * n) ^ k :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hL
    _ ≤ (|C| + 1) * Real.log (2 * n) ^ k := by nlinarith
    _ < (|C| + 1) * (c / (2 * (|C| + 1)) * (2 * n)) := mul_lt_mul_of_pos_left hn hC1
    _ = c * n := by
      rw [div_mul_eq_mul_div, mul_div_assoc', div_eq_iff (by positivity)]
      ring

theorem cor_noLogPower {M : TwoQubitMatrix} (hM : M.PosSemidef) (hM0 : M ≠ 0) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hT : IsExceptional M ε) (k : ℕ) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      (sparsificationNumber M n ε : ℝ) ≤ C * Real.log (2 * n) ^ k * nonRedundancyNumber M n := by
  obtain ⟨c, -, hc, hcS⟩ := (weightedSparsification.2 M hM hM0 ε hε hε1).2 hT
  rintro ⟨C, hC⟩
  obtain ⟨n, hn, hlt⟩ := exists_log_pow_lt_mul k c C hc
  have h1 := hcS n hn
  have h2 := hC n hn
  have hN : (1 : ℝ) ≤ nonRedundancyNumber M n := by
    exact_mod_cast one_le_nonRedundancyNumber hM0 hn
  have h3 : 0 < (c * n - C * Real.log (2 * n) ^ k) * nonRedundancyNumber M n :=
    mul_pos (by linarith) (by linarith)
  nlinarith

end

end P0057Exact
