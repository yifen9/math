module

public import P0057.Theorems

@[expose] public section

namespace P0057

open B0156 Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

lemma hamiltonian_filter_ne_zero (M : TwoQubitMatrix) (H : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℝ) :
    hamiltonian M (H.filter fun T => w T ≠ 0) w = hamiltonian M H w := by
  unfold hamiltonian
  rw [sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : w T = 0 <;> simp [h]

theorem cor_support_sparsifier {M : TwoQubitMatrix} {H : Finset (Fin n × Fin n)}
    {w₀ w : Fin n × Fin n → ℝ} {ε : ℝ}
    (h : IsSparsifier M (H.filter fun T => w₀ T ≠ 0) w₀ w ε) :
    IsSparsifier M H w₀ w ε ∧ (∀ T, w₀ T = 0 → w T = 0) ∧
      supportCard H w = supportCard (H.filter fun T => w₀ T ≠ 0) w := by
  obtain ⟨h0, hoff, hlo, hup⟩ := h
  have hsub : (H.filter fun T => w₀ T ≠ 0) ⊆ H := filter_subset _ _
  have hw : hamiltonian M (H.filter fun T => w₀ T ≠ 0) w = hamiltonian M H w := by
    unfold hamiltonian
    refine sum_subset hsub fun T _ hT => ?_
    rw [hoff T hT]
    simp
  have hw₀ := hamiltonian_filter_ne_zero M H w₀
  refine ⟨⟨h0, fun T hT => hoff T fun h' => hT (hsub h'), ?_, ?_⟩, fun T hT => hoff T ?_, ?_⟩
  · rw [← hw, ← hw₀]
    exact hlo
  · rw [← hw, ← hw₀]
    exact hup
  · simp [hT]
  · unfold supportCard
    congr 1
    ext T
    simp only [mem_filter]
    constructor
    · rintro ⟨hT, hwT⟩
      refine ⟨⟨hT, fun h0' => hwT (hoff T ?_)⟩, hwT⟩
      simp [h0']
    · rintro ⟨⟨hT, _⟩, hwT⟩
      exact ⟨hT, hwT⟩

theorem cor_support (M : TwoQubitMatrix) (ε : ℝ) (P : ℕ → Prop)
    (h : ∀ H : Finset (Fin n × Fin n), DistinctPairs H → ∀ w₀ : Fin n × Fin n → ℝ,
      (∀ T, 0 ≤ w₀ T) → ∃ w, IsSparsifier M H w₀ w ε ∧ P (supportCard H w))
    (H : Finset (Fin n × Fin n)) (hH : DistinctPairs H) (w₀ : Fin n × Fin n → ℝ)
    (hw₀ : ∀ T, 0 ≤ w₀ T) :
    ∃ w, IsSparsifier M H w₀ w ε ∧ (∀ T, w₀ T = 0 → w T = 0) ∧ P (supportCard H w) := by
  obtain ⟨w, hw, hP⟩ :=
    h (H.filter fun T => w₀ T ≠ 0) (fun T hT => hH T (mem_filter.mp hT).1) w₀ hw₀
  obtain ⟨h1, h2, h3⟩ := cor_support_sparsifier hw
  refine ⟨w, h1, h2, ?_⟩
  rw [h3]
  exact hP

theorem cor_support_positive_definite (M : TwoQubitMatrix) (a b ε : ℝ) (hM : M.PosDef)
    (hab : ExtremeEigenvalues M a b) (hε0 : 0 < ε) (hε1 : ε < 1) (H : Finset (Fin n × Fin n))
    (hH : DistinctPairs H) (w₀ : Fin n × Fin n → ℝ) (hw₀ : ∀ T, 0 ≤ w₀ T) :
    ∃ w, IsSparsifier M H w₀ w ε ∧ (∀ T, w₀ T = 0 → w T = 0) ∧
      (supportCard H w : ℝ) ≤ ⌈3 * (b / a) * (n + 3) / ε ^ 2⌉ :=
  cor_support M ε (fun k => (k : ℝ) ≤ ⌈3 * (b / a) * (n + 3) / ε ^ 2⌉)
    (thm_classification.2.1 M a b ε hM hab hε0 hε1 n) H hH w₀ hw₀

theorem cor_support_entangled (M : TwoQubitMatrix) (hM : M.PosSemidef) (hdet : M.det = 0)
    (hE : HasEntangledRange M) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ H : Finset (Fin n × Fin n), DistinctPairs H → ∀ w₀ : Fin n × Fin n → ℝ,
        (∀ T, 0 ≤ w₀ T) → ∃ w, IsSparsifier M H w₀ w ε ∧ (∀ T, w₀ T = 0 → w T = 0) ∧
          (supportCard H w : ℝ) ≤ C * n * Real.log (2 * n) ^ 8 / ε ^ 2 := by
  obtain ⟨C, hC⟩ := thm_classification.2.2.2.2.2.2 M hM hdet hE
  exact ⟨C, fun n hn ε hε0 hε1 => cor_support M ε
    (fun k => (k : ℝ) ≤ C * n * Real.log (2 * n) ^ 8 / ε ^ 2) (hC n hn ε hε0 hε1).2.1⟩

noncomputable def groundSpace (M : TwoQubitMatrix) (H : Finset (Fin n × Fin n)) :
    Submodule ℂ (Config n → ℂ) :=
  ⨅ T ∈ H, LinearMap.ker (localTerm M T.1 T.2).mulVecLin

lemma mem_groundSpace {M : TwoQubitMatrix} {H : Finset (Fin n × Fin n)} {ψ : Config n → ℂ} :
    ψ ∈ groundSpace M H ↔ ∀ T ∈ H, localTerm M T.1 T.2 *ᵥ ψ = 0 := by
  simp [groundSpace, Submodule.mem_iInf]

theorem cor_deletion (M : TwoQubitMatrix) (H : Finset (Fin n × Fin n)) :
    NonRedundant M H ↔ ∀ T ∈ H, groundSpace M (H.erase T) ≠ groundSpace M H := by
  constructor
  · intro h T hT heq
    obtain ⟨ψ, hker, hne⟩ := h T hT
    have hψ : ψ ∈ groundSpace M (H.erase T) := mem_groundSpace.mpr fun T' hT' =>
      hker T' (mem_erase.mp hT').2 (mem_erase.mp hT').1
    rw [heq] at hψ
    exact hne (mem_groundSpace.mp hψ T hT)
  · intro h T hT
    have hle : groundSpace M H ≤ groundSpace M (H.erase T) := fun ψ hψ =>
      mem_groundSpace.mpr fun T' hT' => mem_groundSpace.mp hψ T' (mem_erase.mp hT').2
    obtain ⟨ψ, hψ, hnot⟩ : ∃ ψ ∈ groundSpace M (H.erase T), ψ ∉ groundSpace M H := by
      by_contra hc
      exact h T hT (le_antisymm (fun ψ hψ => not_not.mp fun hn => hc ⟨ψ, hψ, hn⟩) hle)
    refine ⟨ψ, fun T' hT' hne => mem_groundSpace.mp hψ T' (mem_erase.mpr ⟨hne, hT'⟩), ?_⟩
    intro h0
    apply hnot
    refine mem_groundSpace.mpr fun T' hT' => ?_
    by_cases hTT : T' = T
    · rw [hTT]
      exact h0
    · exact mem_groundSpace.mp hψ T' (mem_erase.mpr ⟨hTT, hT'⟩)

lemma sq_le_nine_mul_halves (hn : 2 ≤ n) :
    2 * (n : ℝ) ^ 2 ≤ 9 * (((n / 2 : ℕ) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) := by
  have h : 2 * n ^ 2 ≤ 9 * ((n / 2) * ((n + 1) / 2)) := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h1 : 2 * k / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [h1, h2]
      nlinarith
    · have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have hk : 1 ≤ k := by omega
      rw [h1, h2]
      nlinarith
  exact_mod_cast h

theorem cor_weighted_lower_posDef (M : TwoQubitMatrix) (a b ε : ℝ) (hM : M.PosDef)
    (hab : ExtremeEigenvalues M a b) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hf : (1 + ε) * a ^ 2 < (1 - ε) * b ^ 2) :
    0 < ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
        ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b) / 3 ∧
      ∀ n : ℕ, 2 ≤ n → ∃ H : Finset (Fin n × Fin n), DistinctPairs H ∧
        ∀ w, IsSparsifier M H 1 w ε → ∀ H' : Finset (Fin n × Fin n), DistinctPairs H' →
          NonRedundant M H' →
          ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
              ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b) / 3 * n * H'.card ≤
            (supportCard H w : ℝ) := by
  obtain ⟨ha, -, hb⟩ := eigen_data hM hab
  have hx : 0 < ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
      ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b) :=
    div_pos (by linarith) (add_pos (by linarith) (mul_pos (mul_pos (mul_pos two_pos hε0) ha) hb))
  refine ⟨div_pos hx (by norm_num), fun n hn => ?_⟩
  obtain ⟨H, hH, hlow⟩ := thm_classification.2.2.2.1 M a b ε hM hab hε0 hε1 hf n hn
  refine ⟨H, hH, fun w hw H' hH' hN => ?_⟩
  have hc : (H'.card : ℝ) ≤ 1 := by exact_mod_cast card_le_one_of_nonRedundant hM hH' hN
  have h3 := le_three_mul_half hn
  have hl := hlow w hw
  set x := ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
    ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hxn : 0 ≤ x / 3 * n := mul_nonneg (div_nonneg hx.le (by norm_num)) hn0
  calc x / 3 * n * H'.card ≤ x / 3 * n * 1 := mul_le_mul_of_nonneg_left hc hxn
    _ ≤ x * ((n / 2 : ℕ) : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left h3 hx.le]
    _ ≤ (supportCard H w : ℝ) := hl

theorem cor_weighted_lower_product (p : Fin 2 → ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (a b ε : ℝ)
    (hp : p ≠ 0) (hB : B.PosDef) (hab : ExtremeEigenvalues B a b) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hf : (1 + ε) * a ^ 2 < (1 - ε) * b ^ 2) :
    0 < 2 * (((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
        ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b)) / 9 ∧
      ∀ n : ℕ, 2 ≤ n → ∀ M ∈ ({vecMulVec p (star p) ⊗ₖ B, B ⊗ₖ vecMulVec p (star p)} :
        Set TwoQubitMatrix), ∃ H : Finset (Fin n × Fin n), DistinctPairs H ∧
        ∀ w, IsSparsifier M H 1 w ε → ∀ H' : Finset (Fin n × Fin n), DistinctPairs H' →
          NonRedundant M H' →
          2 * (((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
              ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b)) / 9 * n * H'.card ≤
            (supportCard H w : ℝ) := by
  obtain ⟨ha, -, hb⟩ := eigen_data hB hab
  have hx : 0 < ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
      ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b) :=
    div_pos (by linarith) (add_pos (by linarith) (mul_pos (mul_pos (mul_pos two_pos hε0) ha) hb))
  have hB0 : B ≠ 0 := by
    rintro rfl
    obtain ⟨-, -, ⟨v, hv, hBv⟩, -⟩ := hab
    rw [zero_mulVec] at hBv
    rcases smul_eq_zero.mp hBv.symm with h | h
    · exact ha.ne' (by exact_mod_cast h)
    · exact hv h
  refine ⟨div_pos (mul_pos two_pos hx) (by norm_num), fun n hn M hM => ?_⟩
  obtain ⟨H, hH, hlow⟩ :=
    thm_classification.2.2.2.2.2.1 p B a b ε hp hB.posSemidef hB0 hab hε0 hε1 hf n hn M hM
  refine ⟨H, hH, fun w hw H' hH' hN => ?_⟩
  have hc : (H'.card : ℝ) ≤ n := by
    have hc' : H'.card ≤ n := by
      rcases hM with rfl | rfl
      · exact card_le_of_nonRedundant_left hB hH' hN
      · exact card_le_of_nonRedundant_right hB hH' hN
    exact_mod_cast hc'
  have h9 := sq_le_nine_mul_halves hn
  have hl := hlow w hw
  set x := ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
    ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hxn : 0 ≤ 2 * x / 9 * n := mul_nonneg (div_nonneg (by linarith) (by norm_num)) hn0
  calc 2 * x / 9 * n * H'.card ≤ 2 * x / 9 * n * n := mul_le_mul_of_nonneg_left hc hxn
    _ ≤ x * (((n / 2 : ℕ) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_left h9 hx.le]
    _ ≤ (supportCard H w : ℝ) := hl

end P0057
