module

public import B0098

public section

namespace P0009Marginal

open Matrix B0098 B0098.Statements Filter Topology B0031 B0031.Statements
open scoped ComplexOrder MatrixOrder

theorem slack_cap (ε δ : ℝ) (hε : 0 < ε) (hδ1 : δ < 1 / 1000) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e : Pair → Pair → Word, (e = cutAB ∨ e = cutAC) →
      ∀ M : Matrix (Fin n → Pair) (Fin n → Pair) ℂ, M.PosSemidef →
      smoothMinEntropyNormalised ε (pairMarginal e (rhoPow n)) - ((n * δ : ℝ) : EReal) ≤
        minEntropy M →
      (Real.exp (-(n * rate)) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) - M).PosSemidef := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (1 / 1000 - δ) / 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    linarith
  have hl3 := one_lt_log_three
  have hL : 0 < Real.log 3 := by linarith
  have hα : 0 < 2 * θ ^ 2 / Real.log 3 ^ 2 :=
    div_pos (mul_pos (by norm_num) (pow_pos hθ0 2)) (pow_pos hL 2)
  obtain ⟨N₁, hN₁⟩ := exists_nat_exp_le hα (pow_pos hε 2)
  obtain ⟨N₂, hN₂⟩ := exists_nat_exp_le hα (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (Real.log 2 / θ)
  refine ⟨max (max N₁ N₂) N₃, fun n hn e he M hM h => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hn
  have hnθ : Real.log 2 ≤ n * θ := by
    have h3 : (N₃ : ℝ) ≤ n := by exact_mod_cast hn3
    have h4 := (div_lt_iff₀ hθ0).mp (hN₃.trans_le h3)
    linarith
  have hW := conjTranspose_witnessBasis_mul n
  have hμ : ∀ J : Fin n → Fin 4, 0 ≤ ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) :=
    fun J => Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
  have hw := typical_weight n θ hθ0.le
  generalize hηdef : ∑ J : Fin n → Fin 4,
      (if Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - θ))) <
          ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6)
        then ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) else 0) = η at hw
  have hrw : -(2 * (n : ℝ) * θ ^ 2 / Real.log 3 ^ 2) = -(2 * θ ^ 2 / Real.log 3 ^ 2 * n) := by
    ring
  have hη1 : η ≤ ε ^ 2 := by
    rw [hrw] at hw
    exact hw.trans (hN₁ n hn1)
  have hη2 : η ≤ 1 / 2 := by
    rw [hrw] at hw
    exact hw.trans (hN₂ n hn2)
  obtain ⟨Γ, hΓ, htrΓ, hlam, hP⟩ := exists_normalised_truncation (witnessBasis n)
    hW _ hμ (sum_prod_weight n) (Real.exp_pos _).le hηdef (by linarith)
  rw [← pairMarginal_rhoPow_eq] at hP
  have hPε : purifiedDistance (pairMarginal cutAB (rhoPow n)) Γ ≤ ε :=
    hP.trans ((Real.sqrt_le_sqrt hη1).trans_eq (Real.sqrt_sq hε.le))
  have hre : Γ.trace.re = 1 := by rw [htrΓ, Complex.one_re]
  have hc := Real.exp_pos (-(n * (Real.log 2 + Real.log 3 / 2 - θ)))
  have hlam2 : lamMax Γ ≤ Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - θ) - Real.log 2)) := by
    refine hlam.trans ?_
    rw [show -((n : ℝ) * (Real.log 2 + Real.log 3 / 2 - θ) - Real.log 2) =
      Real.log 2 + -(n * (Real.log 2 + Real.log 3 / 2 - θ)) by ring, Real.exp_add,
      Real.exp_log (by norm_num), div_le_iff₀ (by linarith)]
    nlinarith
  have hmin := le_minEntropy_of_lamMax_le hlam2
  have hball : purifiedDistance (pairMarginal e (rhoPow n)) Γ ≤ ε := by
    rcases he with rfl | rfl
    · exact hPε
    · rw [pairMarginal_cutAC_eq_cutAB]
      exact hPε
  have h1 : (((n * (Real.log 2 + Real.log 3 / 2 - θ) - Real.log 2 : ℝ) : EReal) -
      ((n * δ : ℝ) : EReal)) ≤ minEntropy M :=
    (EReal.sub_le_sub (hmin.trans (le_iSup₂_of_le Γ ⟨hΓ, hre, hball⟩ le_rfl)) le_rfl).trans h
  rw [← EReal.coe_sub] at h1
  have h2 := lamMax_le_of_le_minEntropy h1
  refine (lamMax_le_iff hM.1 _).mp (h2.trans (Real.exp_le_exp.mpr ?_))
  have hnδ : (n : ℝ) * θ = n * (1 / 1000 - δ) / 2 := by
    rw [hθ]
    ring
  rw [rate]
  linarith

theorem cor_df_slack (ε δ : ℝ) (hε : 0 < ε) (hδ1 : δ < 1 / 1000) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ σ : Matrix (Fin n → Word) (Fin n → Word) ℂ, Subnormalised σ →
      smoothMinEntropyNormalised ε (pairMarginal cutAB (rhoPow n)) - ((n * δ : ℝ) : EReal) ≤
        minEntropy (pairMarginal cutAB σ) →
      smoothMinEntropyNormalised ε (pairMarginal cutAC (rhoPow n)) - ((n * δ : ℝ) : EReal) ≤
        minEntropy (pairMarginal cutAC σ) →
      fidelity (rhoPow n) σ ^ 2 ≤ Real.exp (-(n : ℝ) / 2000000) ∧
        Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ purifiedDistance (rhoPow n) σ ∧
        1 - Real.exp (-(n : ℝ) / 2000000) ≤ traceDistance (rhoPow n) σ := by
  obtain ⟨N, hN⟩ := slack_cap ε δ hε hδ1
  refine ⟨N, fun n hn σ hσ hAB hAC => ?_⟩
  have hO := no_simultaneous_smoothing n σ hσ.1 hσ.2
    (Or.inr ⟨hN n hn cutAB (Or.inl rfl) _ (posSemidef_pairMarginal cutAB (Or.inl rfl) hσ.1).1 hAB,
      hN n hn cutAC (Or.inr rfl) _ (posSemidef_pairMarginal cutAC (Or.inr rfl) hσ.1).1 hAC⟩)
  exact witness_distances hσ hO.2.2

theorem cor_df_losses (ε δ : ℝ) (hε : 0 < ε) (hδ1 : δ < 1 / 1000) (L : ℕ → ℝ)
    (hL : ∃ᶠ n in atTop, L n ≤ n * δ) :
    ∃ᶠ n in atTop, ∀ σ : Matrix (Fin n → Word) (Fin n → Word) ℂ, Subnormalised σ →
      smoothMinEntropyNormalised ε (pairMarginal cutAB (rhoPow n)) - ((L n : ℝ) : EReal) ≤
        minEntropy (pairMarginal cutAB σ) →
      smoothMinEntropyNormalised ε (pairMarginal cutAC (rhoPow n)) - ((L n : ℝ) : EReal) ≤
        minEntropy (pairMarginal cutAC σ) →
      fidelity (rhoPow n) σ ^ 2 ≤ Real.exp (-(n : ℝ) / 2000000) ∧
        Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ purifiedDistance (rhoPow n) σ ∧
        1 - Real.exp (-(n : ℝ) / 2000000) ≤ traceDistance (rhoPow n) σ := by
  obtain ⟨N, hN⟩ := cor_df_slack ε δ hε hδ1
  refine (hL.and_eventually (eventually_ge_atTop N)).mono fun n hn σ hσ hAB hAC => ?_
  have hle := EReal.sub_le_sub (le_refl (smoothMinEntropyNormalised ε
    (pairMarginal cutAB (rhoPow n)))) (EReal.coe_le_coe_iff.mpr hn.1)
  have hle' := EReal.sub_le_sub (le_refl (smoothMinEntropyNormalised ε
    (pairMarginal cutAC (rhoPow n)))) (EReal.coe_le_coe_iff.mpr hn.1)
  exact hN n hn.2 σ hσ (hle.trans hAB) (hle'.trans hAC)

theorem cor_mixed_slack (ε δ : ℝ) (hε : 0 < ε) (hδ1 : δ < 1 / 1000) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ σ : Matrix (Fin n → Config3) (Fin n → Config3) ℂ, Subnormalised σ →
      smoothMinEntropyNormalised ε (marginal3 cut3AB (traceD (rhoPow n))) -
          ((n * δ : ℝ) : EReal) ≤ minEntropy (marginal3 cut3AB σ) →
      smoothMinEntropyNormalised ε (marginal3 cut3AC (traceD (rhoPow n))) -
          ((n * δ : ℝ) : EReal) ≤ minEntropy (marginal3 cut3AC σ) →
      fidelity (traceD (rhoPow n)) σ ≤ Real.exp (-(n : ℝ) / 4000000) ∧
        Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ purifiedDistance (traceD (rhoPow n)) σ ∧
        1 - Real.exp (-(n : ℝ) / 4000000) ≤ traceDistance (traceD (rhoPow n)) σ := by
  obtain ⟨N, hN⟩ := slack_cap ε δ hε hδ1
  refine ⟨N, fun n hn σ hσ hAB hAC => ?_⟩
  obtain ⟨σ', hσ'1, hσ'2, hσ'3⟩ := exists_lift (threePartyFactor n) hσ.1 (0 : Fin n → Fin 2)
  have hσ'' := hσ'1.submatrix (wordEquiv n).symm
  have htr'' : (σ'.submatrix (wordEquiv n).symm (wordEquiv n).symm).trace.re ≤ 1 := by
    rw [trace_submatrix_equiv]
    have h : σ'.trace = σ.trace := by
      rw [Matrix.trace, Fintype.sum_prod_type, Matrix.trace]
      exact Finset.sum_congr rfl fun x _ => congrFun (congrFun hσ'2 x) x
    rw [h]
    exact hσ.2
  have hbound : ∀ (e₃ : Pair → Fin 2 → Config3) (e : Pair → Pair → Word), (e = cutAB ∨ e = cutAC) →
      (∀ (a : Pair) (q : Pair), e a q = ((e₃ a q.1).1, (e₃ a q.1).2.1, (e₃ a q.1).2.2, q.2)) →
      smoothMinEntropyNormalised ε (marginal3 e₃ (traceD (rhoPow n))) - ((n * δ : ℝ) : EReal) ≤
        minEntropy (marginal3 e₃ σ) →
      (Real.exp (-(n * rate)) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
        pairMarginal e (σ'.submatrix (wordEquiv n).symm (wordEquiv n).symm)).PosSemidef := by
    intro e₃ e he hrel h
    rw [marginal3_traceD e₃ e hrel,
      ← marginal3_eq_pairMarginal e₃ e hrel hσ'2] at h
    exact hN n hn e he _ (posSemidef_pairMarginal e he hσ'').1 h
  have hO := no_simultaneous_smoothing n _ hσ'' htr''
    (Or.inr ⟨hbound cut3AB cutAB (Or.inl rfl) (fun _ _ => rfl) hAB,
      hbound cut3AC cutAC (Or.inr rfl) (fun _ _ => rfl) hAC⟩)
  have hov : star (statePow n) ⬝ᵥ
      ((σ'.submatrix (wordEquiv n).symm (wordEquiv n).symm) *ᵥ statePow n) =
      star (fun p : (Fin n → Config3) × (Fin n → Fin 2) => threePartyFactor n p.1 p.2) ⬝ᵥ
        (σ' *ᵥ fun p => threePartyFactor n p.1 p.2) := by
    rw [← star_comp_dotProduct_submatrix_mulVec (wordEquiv n) (statePow n)]
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    rfl
  rw [hov] at hO
  have hτ3 := posSemidef_self_mul_conjTranspose (threePartyFactor n)
  have htrD : (threePartyFactor n * (threePartyFactor n)ᴴ).trace.re = 1 := by
    rw [← traceD_rhoPow, trace_traceD, trace_rhoPow, Complex.one_re]
  have hF2 := hσ'3.trans hO.2.2
  have hfid : fidelity (traceD (rhoPow n)) σ =
      traceNorm (hτ3.1.cfc Real.sqrt * hσ.1.1.cfc Real.sqrt) := by
    rw [traceD_rhoPow, fidelity_eq hτ3 hσ.1, htrD, sub_self, zero_mul, Real.sqrt_zero, add_zero]
  have hE : Real.exp (-(n : ℝ) / 2000000) = Real.exp (-(n : ℝ) / 4000000) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hFle : fidelity (traceD (rhoPow n)) σ ≤ Real.exp (-(n : ℝ) / 4000000) := by
    rw [hfid]
    have hF2' : traceNorm (hτ3.1.cfc Real.sqrt * hσ.1.1.cfc Real.sqrt) ^ 2 ≤
        Real.exp (-(n : ℝ) / 4000000) ^ 2 := by
      rw [← hE]
      exact hF2
    exact (pow_le_pow_iff_left₀ (traceNorm_nonneg _) (Real.exp_pos _).le (by norm_num)).mp hF2'
  have hτsub : Subnormalised (traceD (rhoPow n)) := by
    rw [traceD_rhoPow]
    exact ⟨hτ3, htrD.le⟩
  have hΔ := (distance_comparison _ _ σ hτsub hσ).2.2
  refine ⟨hFle, ?_, by linarith⟩
  unfold purifiedDistance
  apply Real.sqrt_le_sqrt
  have hsq : fidelity (traceD (rhoPow n)) σ ^ 2 ≤ Real.exp (-(n : ℝ) / 2000000) := by
    rw [hfid]
    exact hF2
  linarith

end P0009Marginal
