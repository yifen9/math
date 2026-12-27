module

public import P0041.Characters
public import P0041.GaussComplex

public section

namespace P0041

open Module Matrix MeasureTheory B0120

theorem sum_ite_eq_sub {n : Type*} [Fintype n] [DecidableEq n] (T : n → n → ℝ) :
    ∑ i, ∑ j, (if i = j then 0 else T i j) = ∑ i, ∑ j, T i j - ∑ i, T i i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Finset.sum_ite_eq Finset.univ i (T i)
  rw [ite_eq_left (Finset.mem_univ i)] at h
  rw [← h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j <;> simp [hij]

theorem le_integral_rank_offdiag {ι a b c e Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype a]
    [Fintype b] [Fintype c] [Fintype e] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : ι → Matrix a b ℂ) (A : ι → Matrix c e ℂ) (d : ι → Ω → ℂ)
    (η μ : ℝ) (hd : ∀ i, Measurable (d i)) (hb : ∀ i ω, ‖d i ω‖ ≤ 1)
    (hη : ∀ i, 1 - η ≤ ∫ ω, ‖d i ω‖ ^ 2 ∂P)
    (hμ : ∀ i j, i ≠ j → ‖∫ ω, d i ω * star (d j ω) ∂P‖ ≤ μ)
    (hA : ∀ x : ι → ℂ, (∀ i, ‖x i‖ ≤ 1) →
      frobeniusSq (∑ i, x i • A i) ≤ (∑ i, x i • M i).rank) :
    (1 - η) * ∑ i, frobeniusSq (A i) -
        μ * ∑ i, ∑ j, (if i = j then 0 else ‖(A i * (A j)ᴴ).trace‖) ≤
      ∫ ω, ((∑ i, d i ω • M i).rank : ℝ) ∂P := by
  have hg : ∀ ω, ∑ i, ∑ j, (d i ω * star (d j ω) * (A i * (A j)ᴴ).trace).re ≤
      ((∑ i, d i ω • M i).rank : ℝ) := fun ω => by
    rw [← frobeniusSq_sum_smul A fun i => d i ω]
    exact hA _ fun i => hb i ω
  have hg_int : Integrable (fun ω => ∑ i, ∑ j,
      (d i ω * star (d j ω) * (A i * (A j)ᴴ).trace).re) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_re_mul_star_mul hd hb i j _
  have hr_int : Integrable (fun ω => ((∑ i, d i ω • M i).rank : ℝ)) P := by
    refine Integrable.mono' (integrable_const (Fintype.card b : ℝ))
      (measurable_rank_sum_smul M hd).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_natCast]
    exact_mod_cast rank_le_card_width _
  have h1 := integral_mono hg_int hr_int hg
  have h2 : ∫ ω, ∑ i, ∑ j, (d i ω * star (d j ω) * (A i * (A j)ᴴ).trace).re ∂P =
      ∑ i, ∑ j, ((∫ ω, d i ω * star (d j ω) ∂P) * (A i * (A j)ᴴ).trace).re := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_re_mul_star_mul hd hb i j _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_re_mul_star_mul hd hb i j _]
    exact Finset.sum_congr rfl fun j _ => integral_re_mul_star_mul hd hb i j _
  rw [h2] at h1
  have h3 : ∀ i j, (if i = j then (1 - η) * frobeniusSq (A i) else 0) -
      μ * (if i = j then 0 else ‖(A i * (A j)ᴴ).trace‖) ≤
      ((∫ ω, d i ω * star (d j ω) ∂P) * (A i * (A j)ᴴ).trace).re := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have e1 : ∫ ω, d i ω * star (d i ω) ∂P = ((∫ ω, ‖d i ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        show d i ω * (starRingEnd ℂ) (d i ω) = ((‖d i ω‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [e1, trace_mul_conjTranspose, ite_eq_left rfl, ite_eq_left rfl, mul_zero, sub_zero,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right (hη i) (frobeniusSq_nonneg (A i))
    · rw [ite_eq_right hij, ite_eq_right hij, zero_sub]
      have h4 := (abs_le.1 (Complex.abs_re_le_norm ((∫ ω, d i ω * star (d j ω) ∂P) *
        (A i * (A j)ᴴ).trace))).1
      rw [norm_mul] at h4
      have h5 := mul_le_mul_of_nonneg_right (hμ i j hij) (norm_nonneg ((A i * (A j)ᴴ).trace))
      linarith
  have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 i j
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum] at h6
  linarith

theorem rankUncertaintyIncoherent_sharp (k l m : ℕ) (M : Fin m → Matrix (Fin l) (Fin k) ℂ)
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d : Fin m → Ω → ℂ) (η μ : ℝ) (hμ0 : 0 ≤ μ) (hd : ∀ i, Measurable (d i))
    (hb : ∀ i ω, ‖d i ω‖ ≤ 1) (hη : ∀ i, 1 - η ≤ ∫ ω, ‖d i ω‖ ^ 2 ∂P)
    (hμ : ∀ i j, i ≠ j → ‖∫ ω, d i ω * star (d j ω) ∂P‖ ≤ μ) :
    (1 - η + μ) * (ncRank (fun i => (M i).mulVecLin) : ℝ) ^ 2 / (∑ i, ((M i).rank : ℝ)) -
        μ * ncRank (fun i => (M i).mulVecLin) ≤
      ∫ ω, ((∑ i, d i ω • M i).rank : ℝ) ∂P := by
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = ncRank fun i => (M i).mulVecLin := ⟨_, rfl⟩
  rw [← hνd]
  have hint0 : 0 ≤ ∫ ω, ((∑ i, d i ω • M i).rank : ℝ) ∂P :=
    integral_nonneg fun ω => Nat.cast_nonneg _
  have hS0 : 0 ≤ ∑ i, ((M i).rank : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hμν := mul_nonneg hμ0 hν0
  by_cases htriv : 1 - η + μ < 0 ∨ ∑ i, ((M i).rank : ℝ) = 0 ∨ ν = 0
  · have h : (1 - η + μ) * (ν : ℝ) ^ 2 / ∑ i, ((M i).rank : ℝ) ≤ 0 := by
      rcases htriv with h | h | h
      · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (ν : ℝ)]) hS0
      · rw [h, div_zero]
      · rw [h, Nat.cast_zero]
        simp
    linarith
  rw [not_or, not_or, not_lt] at htriv
  obtain ⟨hc0, hS, hν1⟩ := htriv
  have hSpos : 0 < ∑ i, ((M i).rank : ℝ) := lt_of_le_of_ne hS0 (Ne.symm hS)
  have hνk : ν ≤ k := by
    have h := ncRank_le (fun i => (M i).mulVecLin) ⊥
    have hc : (⨆ i, Submodule.map (M i).mulVecLin (⊥ : Submodule ℂ (Fin k → ℂ))) = ⊥ :=
      iSup_eq_bot.2 fun i => Submodule.map_bot _
    beta_reduce at h
    rw [hc] at h
    simp only [finrank_bot, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, tsub_zero,
      add_zero] at h
    omega
  have hνl : ν ≤ l := by
    have h := ncRank_le_finrank_iSup (fun i => (M i).mulVecLin)
    have h2 := Submodule.finrank_le (⨆ i, LinearMap.range (M i).mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
    omega
  have hν' : ∀ U : Submodule ℂ (Fin k → ℂ), ν + finrank ℂ U ≤
      Fintype.card (Fin k) + finrank ℂ ↥(⨆ i, U.map (M i).mulVecLin) := by
    intro U
    have h := ncRank_le (fun i => (M i).mulVecLin) U
    have h2 := Submodule.finrank_le U
    rw [Module.finrank_fintype_fun_eq_card] at h h2
    omega
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨X, Y, hX1, hY1, hbal, hrank, hκ⟩ :=
    exists_balanced_extension (α := Fin (l - ν)) (β := Fin (k - ν)) M hν'
      (by simp only [Fintype.card_fin]; omega) (by simp only [Fintype.card_fin]; omega)
  have hpt : ∀ x : Fin m → ℂ, (∀ i, ‖x i‖ ≤ 1) →
      frobeniusSq (∑ i, x i • (X (Sum.inl i) * (Y (Sum.inl i))ᴴ)) ≤
        (∑ i, x i • M i).rank := by
    intro x hx
    have h := frobeniusSq_le_rank_of_sum_eq_one X Y hX1 hY1 (Sum.elim x 0) fun j => by
      rcases j with i | j
      · exact hx i
      · simp
    have e : ∑ j, Sum.elim x 0 j • (X j * (Y j)ᴴ) =
        ∑ i, x i • (X (Sum.inl i) * (Y (Sum.inl i))ᴴ) := by
      rw [Fintype.sum_sum_type]
      simp
    rw [e] at h
    exact h.trans (by exact_mod_cast hrank x)
  have hmain := le_integral_rank_offdiag (P := P) M (fun i => X (Sum.inl i) * (Y (Sum.inl i))ᴴ)
    d η μ hd hb hη hμ hpt
  beta_reduce at hmain
  have hcross := sum_norm_trace_le X Y hX1 hY1 hbal
  have hsq := sq_sum_frobeniusSq_le (fun i => X (Sum.inl i)) (fun i => Y (Sum.inl i))
    fun i => hbal (Sum.inl i)
  have hrk : ∑ i, ((X (Sum.inl i) * (Y (Sum.inl i))ᴴ).rank : ℝ) ≤ ∑ i, ((M i).rank : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := hrank fun j => if j = i then 1 else 0
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h
    exact_mod_cast h
  rw [hκ] at hcross hsq
  have hF0 : 0 ≤ ∑ i, frobeniusSq (X (Sum.inl i) * (Y (Sum.inl i))ᴴ) :=
    Finset.sum_nonneg fun i _ => frobeniusSq_nonneg _
  have hF : (ν : ℝ) ^ 2 ≤ (∑ i, ((M i).rank : ℝ)) *
      ∑ i, frobeniusSq (X (Sum.inl i) * (Y (Sum.inl i))ᴴ) :=
    hsq.trans (mul_le_mul_of_nonneg_right hrk hF0)
  have hdiag : ∑ i, ‖(X (Sum.inl i) * (Y (Sum.inl i))ᴴ *
      (X (Sum.inl i) * (Y (Sum.inl i))ᴴ)ᴴ).trace‖ =
      ∑ i, frobeniusSq (X (Sum.inl i) * (Y (Sum.inl i))ᴴ) :=
    Finset.sum_congr rfl fun i _ => by
      rw [trace_mul_conjTranspose, Complex.norm_real, Real.norm_of_nonneg (frobeniusSq_nonneg _)]
  have hoff := sum_ite_eq_sub fun i j => ‖(X (Sum.inl i) * (Y (Sum.inl i))ᴴ *
    (X (Sum.inl j) * (Y (Sum.inl j))ᴴ)ᴴ).trace‖
  beta_reduce at hoff
  rw [hdiag] at hoff
  rw [hoff] at hmain
  have h1 : (1 - η + μ) * (ν : ℝ) ^ 2 / ∑ i, ((M i).rank : ℝ) ≤
      (1 - η + μ) * ∑ i, frobeniusSq (X (Sum.inl i) * (Y (Sum.inl i))ᴴ) := by
    rw [div_le_iff₀ hSpos]
    nlinarith [mul_le_mul_of_nonneg_left hF hc0]
  have h2 := mul_le_mul_of_nonneg_left hcross hμ0
  linarith

theorem incoherent_fixed_m (k l m : ℕ) (M : Fin m → Matrix (Fin l) (Fin k) ℂ)
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d : Fin m → Ω → ℂ) (η μ : ℝ) (hμ0 : 0 ≤ μ) (hd : ∀ i, Measurable (d i))
    (hb : ∀ i ω, ‖d i ω‖ ≤ 1) (hη : ∀ i, 1 - η ≤ ∫ ω, ‖d i ω‖ ^ 2 ∂P)
    (hμ : ∀ i j, i ≠ j → ‖∫ ω, d i ω * star (d j ω) ∂P‖ ≤ μ) :
    (1 - η) * (ncRank (fun i => (M i).mulVecLin) : ℝ) ^ 2 / (∑ i, ((M i).rank : ℝ)) -
        (1 - 1 / (m : ℝ)) * μ * ncRank (fun i => (M i).mulVecLin) ≤
      ∫ ω, ((∑ i, d i ω • M i).rank : ℝ) ∂P := by
  have h := rankUncertaintyIncoherent_sharp k l m M Ω P d η μ hμ0 hd hb hη hμ
  have hint0 : 0 ≤ ∫ ω, ((∑ i, d i ω • M i).rank : ℝ) ∂P :=
    integral_nonneg fun ω => Nat.cast_nonneg _
  have hS0 : 0 ≤ ∑ i, ((M i).rank : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hν0 : (0 : ℝ) ≤ ncRank (fun i => (M i).mulVecLin) := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hS0 with hS | hS
  · have hr0 : ∀ i, (M i).rank = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        (Nat.cast_nonneg ((M i).rank) : (0 : ℝ) ≤ _)).1 hS.symm i (Finset.mem_univ i)
      exact_mod_cast this
    rw [ncRank_eq_zero_of_rank_eq_zero M hr0, ← hS]
    simpa using hint0
  · have hm : (0 : ℝ) < m := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp at hS
      · exact_mod_cast hm
    have hSm : ∑ i, ((M i).rank : ℝ) ≤ m * ncRank (fun i => (M i).mulVecLin) := by
      calc ∑ i, ((M i).rank : ℝ) ≤ ∑ _i : Fin m, (ncRank (fun i => (M i).mulVecLin) : ℝ) :=
            Finset.sum_le_sum fun i _ => by
              have := finrank_range_le_ncRank (fun i => (M i).mulVecLin) i
              exact_mod_cast this
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk : (ncRank (fun i => (M i).mulVecLin) : ℝ) / m ≤
        (ncRank (fun i => (M i).mulVecLin) : ℝ) ^ 2 / ∑ i, ((M i).rank : ℝ) := by
      rw [div_le_div_iff₀ hm hS]
      nlinarith [mul_le_mul_of_nonneg_left hSm hν0]
    have e1 : (1 - η + μ) * (ncRank (fun i => (M i).mulVecLin) : ℝ) ^ 2 /
        (∑ i, ((M i).rank : ℝ)) = (1 - η) * (ncRank (fun i => (M i).mulVecLin) : ℝ) ^ 2 /
          (∑ i, ((M i).rank : ℝ)) + μ * ((ncRank (fun i => (M i).mulVecLin) : ℝ) ^ 2 /
            ∑ i, ((M i).rank : ℝ)) := by ring
    have e2 : (1 - 1 / (m : ℝ)) * μ * ncRank (fun i => (M i).mulVecLin) =
        μ * ncRank (fun i => (M i).mulVecLin) -
          μ * ((ncRank (fun i => (M i).mulVecLin) : ℝ) / m) := by ring
    rw [e1] at h
    rw [e2]
    have := mul_le_mul_of_nonneg_left hk hμ0
    linarith

end P0041
