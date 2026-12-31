module

public import P0064.Theorems

@[expose] public section

noncomputable section

namespace P0064

open B0184 Finset Real Filter Topology Set

def extractionBound (d : ℕ) (η τ : ℝ) (s : ℕ) (K t : ℝ) : ℝ :=
  2 * η + 4 * entropyModulus d τ + 2 * log (d : ℝ) / s + 6 * entropyModulus d (√(K ^ s * t / 2))

theorem extraction_step {A B : Type} [Fintype A] [Fintype B] (P : Table A B)
    (hP : IsLaw P) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) {s : ℕ} (hs : 0 < s) {ξ : ℝ}
    (hξ : 0 < ξ) :
    T P ≤ extractionBound (cellCount P) η τ s (roundFactor (cellCount P) η τ) (Tinf P + ξ) := by
  have hK0 : 0 ≤ roundFactor (cellCount P) η τ ^ s :=
    pow_nonneg (by linarith [one_le_roundFactor (cellCount P) hη τ]) s
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt
    (show (⨅ n : ℕ, rate P (n + 1)) < Tinf P + ξ / 2 by
      change Tinf P < _
      linarith)
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr n.succ_pos
  have := nonempty_extension (isLaw_power hP (n + 1))
  obtain ⟨r, hr⟩ := exists_costT_lt (P := power P (n + 1))
    (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * (ξ / 2) by positivity)
  have hT : T (power P (n + 1)) < (Tinf P + ξ / 2) * ((n + 1 : ℕ) : ℝ) := by
    rw [rate, div_lt_iff₀ hN] at hn
    exact hn
  have hc : r.costT < ((n + 1 : ℕ) : ℝ) * (Tinf P + ξ) := by linarith
  have he := thm_block_bound_and_criterion.1 P hP (n + 1) n.succ_pos r η τ hη hτ s hs
  have hm : entropyModulus (cellCount P)
      (√(roundFactor (cellCount P) η τ ^ s * r.costT / (2 * ((n + 1 : ℕ) : ℝ)))) ≤
      entropyModulus (cellCount P) (√(roundFactor (cellCount P) η τ ^ s * (Tinf P + ξ) / 2)) := by
    apply entropyModulus_mono (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hc.le hK0]
  unfold extractionBound
  linarith

theorem cor_stabilized_extraction {A B : Type} [Fintype A] [Fintype B] (P : Table A B)
    (hP : IsLaw P) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) {s : ℕ} (hs : 0 < s) :
    T P ≤ 2 * η + 4 * entropyModulus (cellCount P) τ + 2 * log (cellCount P : ℝ) / s +
      6 * entropyModulus (cellCount P)
        (√((roundFactor (cellCount P) η τ) ^ s * Tinf P / 2)) := by
  have hcont : Continuous
      (fun t => extractionBound (cellCount P) η τ s (roundFactor (cellCount P) η τ) t) := by
    unfold extractionBound
    exact continuous_const.add (continuous_const.mul ((continuous_entropyModulus _).comp
      (Real.continuous_sqrt.comp ((continuous_const.mul continuous_id).div_const 2))))
  have h0 : Tendsto (fun ξ : ℝ => Tinf P + ξ) (𝓝 0) (𝓝 (Tinf P + 0)) :=
    tendsto_const_nhds.add tendsto_id
  rw [add_zero] at h0
  have ht : Tendsto
      (fun ξ => extractionBound (cellCount P) η τ s (roundFactor (cellCount P) η τ) (Tinf P + ξ))
      (𝓝[>] 0)
      (𝓝 (extractionBound (cellCount P) η τ s (roundFactor (cellCount P) η τ) (Tinf P))) :=
    ((hcont.tendsto (Tinf P)).comp h0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ξ hξ =>
    extraction_step P hP hη hτ hs hξ)

end P0064
