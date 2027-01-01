module

public import P0059.Theorems

@[expose] public section

namespace P0059

open B0172 B0172.Statements

theorem modulus_aux {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2 * ε / t + (1 + ε) * t = 2 * √(2 * ε * (1 + ε)) := by
  set t := √(2 * ε / (1 + ε)) with ht_def
  have hq : 0 < 2 * ε / (1 + ε) := by positivity
  have ht0 : 0 < t := Real.sqrt_pos.2 hq
  have ht2 : t ^ 2 = 2 * ε / (1 + ε) := Real.sq_sqrt hq.le
  have ht2' : t ^ 2 * (1 + ε) = 2 * ε := by
    rw [ht2]
    field_simp
  have ht1 : t < 1 := by
    by_contra h
    have h' : 1 ≤ t := not_lt.1 h
    have h1 : 1 ≤ t ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + ε)
    linarith
  refine ⟨t, ht0, ht1, ?_⟩
  have e1 : 2 * ε / t = (1 + ε) * t := by
    field_simp
    nlinarith
  have e2 : √(2 * ε * (1 + ε)) = (1 + ε) * t := by
    rw [show 2 * ε * (1 + ε) = ((1 + ε) * t) ^ 2 by nlinarith]
    exact Real.sqrt_sq (by positivity)
  rw [e1, e2]
  ring

theorem cor_modulus (k n : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (hk : 0 < k) (hn : 0 < n)
    (hB : B.PosSemidef) :
    ((∀ i j, |B i j - if i = j then 1 else 0| ≤ 0) →
      ∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)),
        kernelValue B A = ∑ i, ‖moment (A i)‖ ^ 2) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → (∀ i j, |B i j - if i = j then 1 else 0| ≤ ε) →
      (∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
        |kernelValue B A - ∑ i, ‖moment (A i)‖ ^ 2| ≤ 2 * √(2 * ε * (1 + ε))) ∧
      ∀ A A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A → IsPartition A' →
        (∀ A'' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A'' →
          kernelValue B A'' ≤ kernelValue B A) →
        (∀ A'' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A'' →
          ∑ i, ‖moment (A'' i)‖ ^ 2 ≤ ∑ i, ‖moment (A' i)‖ ^ 2) →
        |kernelValue B A - ∑ i, ‖moment (A' i)‖ ^ 2| ≤ 2 * √(2 * ε * (1 + ε)) := by
  obtain ⟨_, _, _, hA1, _⟩ := thm_reduction
  refine ⟨fun h0 A ↦ ?_, fun ε hε0 hε1 hε ↦ ?_⟩
  · have hBI : ∀ i j, B i j = if i = j then 1 else 0 := fun i j ↦
      sub_eq_zero.1 (abs_nonpos_iff.1 (h0 i j))
    unfold kernelValue
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hBI, ite_eq_right (Ne.symm hj), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h), hBI, ite_eq_left rfl, one_mul,
      real_inner_self_eq_norm_sq]
  obtain ⟨t, ht0, ht1, ht⟩ := modulus_aux hε0 hε1
  have hbd : ∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
      |kernelValue B A - ∑ i, ‖moment (A i)‖ ^ 2| ≤ 2 * √(2 * ε * (1 + ε)) := fun A hA ↦ by
    rw [← ht]
    exact (hA1 k n B hk hn hB).2 A ε t hA hε0.le hε ht0 ht1
  refine ⟨hbd, fun A A' hA hA' hmax hmax' ↦ abs_sub_le_iff.2 ⟨?_, ?_⟩⟩
  · have h1 := (abs_sub_le_iff.1 (hbd A hA)).1
    have h2 := hmax' A hA
    linarith
  · have h1 := (abs_sub_le_iff.1 (hbd A' hA')).2
    have h2 := hmax A' hA'
    linarith

end P0059
