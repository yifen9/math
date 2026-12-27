module

public import P0028Entropy.Metric
public import P0028Entropy.Rank

@[expose] public section

namespace P0028Entropy

open MeasureTheory Finset Real ProbabilityTheory B0116

noncomputable section

section Conditional

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem jointEntropy_const (p : Ω → ℕ) :
    jointEntropy μ p (fun _ => (0 : ℕ)) = entropy μ p := by
  have hinj : Function.Injective fun k : ℕ => (k, (0 : ℕ)) := fun a b h => (Prod.mk.inj h).1
  have hsupp : Function.support (fun r : ℕ × ℕ =>
      negMulLog (μ.real ((fun ω => (p ω, (0 : ℕ))) ⁻¹' {r}))) ⊆
        Set.range fun k : ℕ => (k, (0 : ℕ)) := by
    intro r hr
    by_cases h2 : r.2 = 0
    · exact ⟨r.1, Prod.ext rfl h2.symm⟩
    · have he : (fun ω => (p ω, (0 : ℕ))) ⁻¹' {r} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        apply h2
        rw [← h]
      exact absurd (by simp only [he, measureReal_empty, negMulLog_zero])
        (Function.mem_support.1 hr)
  rw [jointEntropy_eq_tsum, entropy_eq_tsum]
  congr 1
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun k => ?_
  congr 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, and_true]

theorem entropy_nonneg (p : Ω → ℕ) : 0 ≤ entropy μ p := by
  unfold entropy
  exact tsum_nonneg fun k => div_nonneg (negMulLog_nonneg measureReal_nonneg measureReal_le_one)
    (Real.log_nonneg one_le_two)

theorem entropy_le_jointEntropy {p q : Ω → ℕ} (hp : Measurable p) (hq : Measurable q)
    (hfp : FiniteEntropy μ p) (hfq : FiniteEntropy μ q) :
    entropy μ p ≤ jointEntropy μ p q := by
  have hc : Measurable fun _ : Ω => (0 : ℕ) := measurable_const
  have h := maxCondEntropy_triangle μ hp hq hc hfp hfq (finiteEntropy_const μ)
  have e1 : maxCondEntropy μ p (fun _ => (0 : ℕ)) = entropy μ p := by
    unfold maxCondEntropy
    rw [jointEntropy_const, entropy_const, min_eq_right (entropy_nonneg μ p), sub_zero]
  have e2 : maxCondEntropy μ q (fun _ => (0 : ℕ)) = entropy μ q := by
    unfold maxCondEntropy
    rw [jointEntropy_const, entropy_const, min_eq_right (entropy_nonneg μ q), sub_zero]
  rw [e1, e2] at h
  unfold maxCondEntropy at h
  rcases le_total (entropy μ p) (entropy μ q) with hle | hle
  · rw [min_eq_left hle] at h
    have h0 := (cor_pseudometric μ hp hq hq hfp hfq hfq).1
    unfold maxCondEntropy at h0
    rw [min_eq_left hle] at h0
    linarith
  · rw [min_eq_right hle] at h
    linarith

theorem cor_condEntropy_sum_bounds {p q : Ω → ℕ} (hp : Measurable p) (hq : Measurable q)
    (hfp : FiniteEntropy μ p) (hfq : FiniteEntropy μ q) :
    maxCondEntropy μ p q ≤
        (jointEntropy μ p q - entropy μ q) + (jointEntropy μ q p - entropy μ p) ∧
      (jointEntropy μ p q - entropy μ q) + (jointEntropy μ q p - entropy μ p) ≤
        2 * maxCondEntropy μ p q := by
  have h1 := entropy_le_jointEntropy μ hp hq hfp hfq
  have h2 := entropy_le_jointEntropy μ hq hp hfq hfp
  rw [jointEntropy_comm μ q p] at h2 ⊢
  unfold maxCondEntropy
  constructor
  · rcases le_total (entropy μ p) (entropy μ q) with hle | hle
    · rw [min_eq_left hle]
      linarith
    · rw [min_eq_right hle]
      linarith
  · have := min_le_left (entropy μ p) (entropy μ q)
    have := min_le_right (entropy μ p) (entropy μ q)
    linarith

end Conditional

section Height

theorem logb_matrixHeight_sub_six_nonpos {d p : ℕ} [Fact p.Prime] (hp : p < 4096)
    (g : Matrix.SpecialLinearGroup (Fin d) (ZMod p)) :
    Real.logb 2 (matrixHeight p d g) - 6 ≤ 0 := by
  have hs : Nat.sqrt p < 64 := Nat.sqrt_lt.2 (by omega)
  have hm : matrixHeight p d g ≤ 64 := by
    unfold matrixHeight
    refine Finset.sup_le fun ij _ => max_le ?_ ?_
    · have := rationalHeight_le_sqrt_add_one
        ((g : Matrix (Fin d) (Fin d) (ZMod p)) ij.1 ij.2)
      omega
    · have := rationalHeight_le_sqrt_add_one
        (((g⁻¹ : Matrix.SpecialLinearGroup (Fin d) (ZMod p)) :
          Matrix (Fin d) (Fin d) (ZMod p)) ij.1 ij.2)
      omega
  rcases Nat.eq_zero_or_pos (matrixHeight p d g) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero]
    norm_num
  · have h1 : Real.logb 2 (matrixHeight p d g) ≤ Real.logb 2 (64 : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) (by exact_mod_cast hm)
    have e : Real.logb 2 (64 : ℝ) = 6 := by
      rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
    linarith

end Height

section RankInterval

theorem cor_rank_isometry_unitInterval (n : ℕ) :
    ∃ P : Matrix (Fin n) (Fin n) (ZMod 2) → unitInterval → ℕ,
      (∀ A, Measurable (P A) ∧ (Set.range (P A)).Finite) ∧
        ∀ A B, maxCondEntropy volume (P A) (P B) = (A - B).rank := by
  have hinj : Function.Injective fun v : Fin n → ZMod 2 => (Fintype.equivFin _ v : ℕ) :=
    fun v w h => (Fintype.equivFin _).injective (Fin.val_injective h)
  obtain ⟨θ, hθ, hmap⟩ :=
    exists_measurable_map_volume_eq_uniformOn ((Fin n → ZMod 2) × (Fin n → ZMod 2))
  refine ⟨fun A x => rankLabel (fun v => (Fintype.equivFin _ v : ℕ)) A (θ x), fun A =>
    ⟨(measurable_of_finite (rankLabel (fun v => (Fintype.equivFin _ v : ℕ)) A)).comp hθ,
      (Set.finite_range (rankLabel (fun v => (Fintype.equivFin _ v : ℕ)) A)).subset
        (by rintro _ ⟨x, rfl⟩; exact ⟨θ x, rfl⟩)⟩, fun A B => ?_⟩
  have h := maxCondEntropy_map (volume : Measure unitInterval) hθ
    (measurable_of_finite (rankLabel (fun v => (Fintype.equivFin _ v : ℕ)) A))
    (measurable_of_finite (rankLabel (fun v => (Fintype.equivFin _ v : ℕ)) B))
  rw [hmap] at h
  exact h.symm.trans (cor_rank_entropy hinj A B).2.2.2.2

end RankInterval

section HeightConstant

theorem displacement_sq_lower {K h D1 D2 C ℓ e : ℝ} (hK1 : 1 ≤ K)
    (h1 : K⁻¹ * h ≤ D1) (h3 : ℓ / e - 6 ≤ h) (h5 : 0 ≤ D2) (hC6 : 6 ≤ C) :
    (K * e)⁻¹ * ℓ - C ≤ D1 + D2 := by
  have hK0 : 0 ≤ K⁻¹ := inv_nonneg.2 (by linarith)
  have hK1' : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
  have e1 : (K * e)⁻¹ * ℓ = K⁻¹ * (ℓ / e) := by
    rw [mul_inv, div_eq_mul_inv]
    ring
  have e2 : K⁻¹ * (ℓ / e - 6) = K⁻¹ * (ℓ / e) - K⁻¹ * 6 := by ring
  have t1 : K⁻¹ * (ℓ / e - 6) ≤ K⁻¹ * h := mul_le_mul_of_nonneg_left h3 hK0
  have t2 : K⁻¹ * 6 ≤ 6 := by linarith
  rw [e1]
  linarith

theorem height_of_embedding {K : ℝ} (hK1 : 1 ≤ K) {δ : Measure (ℕ × ℕ) → ℝ}
    (hA : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∃ (X : B0039.HadamardSpace) (x : (Ω → ℕ) → X),
        (∀ p q : Ω → ℕ, Measurable p → Measurable q → FiniteEntropy μ p → FiniteEntropy μ q →
          K⁻¹ * maxCondEntropy μ p q ≤ dist (x p) (x q) ^ 2 ∧
            dist (x p) (x q) ^ 2 ≤ maxCondEntropy μ p q) ∧
        (∀ p q : Ω → ℕ, Measurable p → Measurable q → FiniteEntropy μ p → FiniteEntropy μ q →
          dist (x p) (x q) ^ 2 = δ (μ.map fun ω => (p ω, q ω))) ∧
        ∀ (Γ : Type) [Group Γ] [MulAction Γ Ω],
          (∀ γ : Γ, MeasurePreserving (fun ω : Ω => γ • ω) μ μ) →
          ∃ ρ : Γ →* (X ≃ᵢ X), ∀ (γ : Γ) (p : Ω → ℕ), Measurable p → FiniteEntropy μ p →
            ρ γ (x p) = x fun ω => p (γ⁻¹ • ω))
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], ∃ (X : B0039.HadamardSpace)
      (ρ : Matrix.SpecialLinearGroup (Fin d) (ZMod p) →* (X ≃ᵢ X)) (o : X),
      Function.Injective (fun g => ρ g o) ∧
      ∀ g, (K * Real.log 2)⁻¹ * Real.log (matrixHeight p d g) - C ≤ dist o (ρ g o) ^ 2 ∧
        dist o (ρ g o) ^ 2 ≤ C * (1 + Real.log (matrixHeight p d g)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  refine ⟨max (max (|boxEntropyConstant d| + 1) (d * (d + 1) / Real.log 2)) 6,
    lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun p _ => ?_⟩
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  obtain ⟨X, x, hb, -, hact⟩ :=
    hA (Fin d → ZMod p) (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p)))
  let : MulAction (Matrix.SpecialLinearGroup (Fin d) (ZMod p)) (Fin d → ZMod p) :=
    specialLinearAction
  obtain ⟨ρ, hρ⟩ := hact (Matrix.SpecialLinearGroup (Fin d) (ZMod p))
    fun γ => ⟨measurable_of_countable _, uniformOn_map_equiv (mulVecEquiv γ)⟩
  have hfin : ∀ g : Matrix.SpecialLinearGroup (Fin d) (ZMod p),
      FiniteEntropy (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p)))
        fun U => Encodable.encode (boxIndex p d g U) := fun g =>
    finiteEntropy_of_le _ _ (univ.sup fun U => Encodable.encode (boxIndex p d g U))
      fun U => le_sup (f := fun U => Encodable.encode (boxIndex p d g U)) (mem_univ U)
  have hrot : ∀ g : Matrix.SpecialLinearGroup (Fin d) (ZMod p),
      ρ g (x fun U => Encodable.encode (boxIndex p d 1 U)) =
        x fun U => Encodable.encode (boxIndex p d g U) := by
    intro g
    rw [hρ g _ (measurable_of_countable _) (hfin 1)]
    congr 1
    funext U
    show Encodable.encode (boxIndex p d 1 (((g⁻¹ : Matrix.SpecialLinearGroup (Fin d) (ZMod p)) :
      Matrix (Fin d) (Fin d) (ZMod p)).mulVec U)) = Encodable.encode (boxIndex p d g U)
    rw [boxIndex_one_eq]
    rfl
  refine ⟨pairSpace X (l2Space (Matrix.SpecialLinearGroup (Fin d) (ZMod p))),
    pairHom (Y := l2Space (Matrix.SpecialLinearGroup (Fin d) (ZMod p))) ρ leftHom,
    pairPoint (x fun U => Encodable.encode (boxIndex p d 1 U)) (diracOne _), ?_, fun g => ?_⟩
  · intro g g' h
    exact leftHom_diracOne_injective
      (congrArg (fun F : PairCarrier X (l2Space (Matrix.SpecialLinearGroup (Fin d) (ZMod p))) =>
        (F.val false : B0039.L2Fin (Matrix.SpecialLinearGroup (Fin d) (ZMod p)) ℝ)) h)
  have e : dist (pairPoint (Y := l2Space (Matrix.SpecialLinearGroup (Fin d) (ZMod p)))
      (x fun U => Encodable.encode (boxIndex p d 1 U)) (diracOne _))
      (pairPoint (Y := l2Space (Matrix.SpecialLinearGroup (Fin d) (ZMod p)))
        (ρ g (x fun U => Encodable.encode (boxIndex p d 1 U))) (leftHom g (diracOne _))) ^ 2 =
      dist (x fun U => Encodable.encode (boxIndex p d 1 U))
          (x fun U => Encodable.encode (boxIndex p d g U)) ^ 2 +
        dist (diracOne _) (leftHom g (diracOne _)) ^ 2 := by
    rw [dist_pairPoint_sq, hrot g]
  have hB1 : (1 : ℝ) ≤ matrixHeight p d g := by exact_mod_cast one_le_matrixHeight g hd
  have hbnd := hb _ _ (measurable_of_countable _) (measurable_of_countable _) (hfin 1) (hfin g)
  have hlow := logb_matrixHeight_sub_le g hd
  have hup := (maxCondEntropy_boxIndex_le g).trans
    (logb_boxCountBound_le d _ (one_le_matrixHeight g hd))
  unfold Real.logb at hlow hup
  have hD2 := dist_diracOne_sq_le (G := Matrix.SpecialLinearGroup (Fin d) (ZMod p)) g
  obtain ⟨-, u⟩ := displacement_sq_bounds (C' := (d : ℝ) * (d + 1)) hK1
    (Real.log_nonneg hB1) hl2 hl2' hbnd.1 hbnd.2 hlow hup
    (sq_nonneg _) hD2 (le_max_right _ _) ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _))
  have l := displacement_sq_lower
    (C := max (max (|boxEntropyConstant d| + 1) (d * (d + 1) / Real.log 2)) 6) hK1
    hbnd.1 hlow (sq_nonneg (dist (diracOne _) (leftHom g (diracOne _)))) (le_max_right _ _)
  exact ⟨l.trans_eq e.symm, e.le.trans u⟩

theorem cor_height_constant : B0039.NoHadamardExpanders → ∃ K : ℝ, 1 ≤ K ∧
    ∃ δ : Measure (ℕ × ℕ) → ℝ,
      (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
        ∃ (X : B0039.HadamardSpace) (x : (Ω → ℕ) → X),
          (∀ p q : Ω → ℕ, Measurable p → Measurable q → FiniteEntropy μ p →
            FiniteEntropy μ q → K⁻¹ * maxCondEntropy μ p q ≤ dist (x p) (x q) ^ 2 ∧
              dist (x p) (x q) ^ 2 ≤ maxCondEntropy μ p q) ∧
          (∀ p q : Ω → ℕ, Measurable p → Measurable q → FiniteEntropy μ p →
            FiniteEntropy μ q → dist (x p) (x q) ^ 2 = δ (μ.map fun ω => (p ω, q ω))) ∧
          ∀ (Γ : Type) [Group Γ] [MulAction Γ Ω],
            (∀ γ : Γ, MeasurePreserving (fun ω : Ω => γ • ω) μ μ) →
            ∃ ρ : Γ →* (X ≃ᵢ X), ∀ (γ : Γ) (p : Ω → ℕ), Measurable p → FiniteEntropy μ p →
              ρ γ (x p) = x fun ω => p (γ⁻¹ • ω)) ∧
      ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], ∃ (X : B0039.HadamardSpace)
        (ρ : Matrix.SpecialLinearGroup (Fin d) (ZMod p) →* (X ≃ᵢ X)) (o : X),
        Function.Injective (fun g => ρ g o) ∧
        ∀ g, (K * Real.log 2)⁻¹ * Real.log (matrixHeight p d g) - C ≤ dist o (ρ g o) ^ 2 ∧
          dist o (ρ g o) ^ 2 ≤ C * (1 + Real.log (matrixHeight p d g)) := by
  intro hH
  obtain ⟨K, hK, δ, hA⟩ := thm_embedding hH
  exact ⟨K, hK, δ, hA, fun d hd => height_of_embedding hK hA d hd⟩

end HeightConstant

end

end P0028Entropy
