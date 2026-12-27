module

public import P0041.Incoherent
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace P0041

open Module Matrix MeasureTheory B0120

theorem integral_weighted {Ω E : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (f : Ω → E) :
    ∫ ω, f ω ∂(Measure.sum fun ω => ENNReal.ofReal (w ω) • Measure.dirac ω) =
      ∑ ω, w ω • f ω := by
  rw [integral_sum_dirac (fun ω => ENNReal.ofReal_ne_top), tsum_fintype]
  exact Finset.sum_congr rfl fun ω _ => by rw [ENNReal.toReal_ofReal (hw ω)]

theorem isProbabilityMeasure_weighted {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1) :
    IsProbabilityMeasure (Measure.sum fun ω => ENNReal.ofReal (w ω) • Measure.dirac ω) := by
  constructor
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => hw ω, hs, ENNReal.ofReal_one]

theorem sum_fin_succ_ite {M : Type*} [AddCommMonoid M] (n : ℕ) (A B : M) :
    ∑ k : Fin (n + 1), (if (k : ℕ) = 0 then A else B) = A + n • B := by
  rw [Fin.sum_univ_succ]
  simp

theorem sum_pow_succ_eq_neg_one (u : ℂ) (n : ℕ) (hu : u ^ (n + 1) = 1) (hu1 : u ≠ 1) :
    ∑ k : Fin n, u ^ ((k : ℕ) + 1) = -1 := by
  have h := sum_pow_root_of_unity u hu hu1
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, pow_zero, Fin.val_succ] at h
  linear_combination h

instance measurableSingletonClass_fin_sum_unit (m : ℕ) :
    MeasurableSingletonClass (Fin m ⊕ Unit) :=
  ⟨fun _ => measurableSet_sum_iff.2 ⟨trivial, trivial⟩⟩

noncomputable def fourierWeight (m : ℕ) (a μ : ℝ) : Fin m ⊕ Unit → ℝ :=
  Sum.elim (fun k => if (k : ℕ) = 0 then (a - (m - 1) * μ) / m else (a + μ) / m) fun _ => 1 - a

noncomputable def fourierRow (m : ℕ) (i : Fin m) : Fin m ⊕ Unit → ℂ :=
  Sum.elim (fun k => Complex.exp (2 * Real.pi * Complex.I / m) ^ ((k : ℕ) * (i : ℕ))) fun _ => 0

noncomputable def fourierMeasure (m : ℕ) (a μ : ℝ) : Measure (Fin m ⊕ Unit) :=
  Measure.sum fun ω => ENNReal.ofReal (fourierWeight m a μ ω) • Measure.dirac ω

theorem rank_smul_one_matrix (r : ℕ) (s : ℂ) :
    ((s • (1 : Matrix (Fin r) (Fin r) ℂ)).rank : ℝ) = if s = 0 then 0 else r := by
  split_ifs with hs
  · rw [hs, zero_smul, Matrix.rank_zero, Nat.cast_zero]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hs),
      Matrix.rank_one, Fintype.card_fin]

theorem fourierRows_eq (m r : ℕ) (hm : 2 ≤ m) (a μ : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hμ0 : 0 ≤ μ) (hμa : ((m : ℝ) - 1) * μ ≤ a) :
    IsProbabilityMeasure (fourierMeasure m a μ) ∧ (∀ i, Measurable (fourierRow m i)) ∧
    (∀ i ω, ‖fourierRow m i ω‖ ≤ 1) ∧
    (∀ i, 1 - (1 - a) ≤ ∫ ω, ‖fourierRow m i ω‖ ^ 2 ∂fourierMeasure m a μ) ∧
    (∀ i j, i ≠ j →
      ‖∫ ω, fourierRow m i ω * star (fourierRow m j ω) ∂fourierMeasure m a μ‖ ≤ μ) ∧
    ∫ ω, ((∑ i, fourierRow m i ω • (1 : Matrix (Fin r) (Fin r) ℂ)).rank : ℝ)
      ∂fourierMeasure m a μ = (a - ((m : ℝ) - 1) * μ) * r / m ∧
    (a - ((m : ℝ) - 1) * μ) * r / m =
      (1 - (1 - a) + μ) * (ncRank (fun _ : Fin m => (1 : Matrix (Fin r) (Fin r) ℂ).mulVecLin) :
        ℝ) ^ 2 / (∑ _i : Fin m, ((1 : Matrix (Fin r) (Fin r) ℂ).rank : ℝ)) -
        μ * ncRank (fun _ : Fin m => (1 : Matrix (Fin r) (Fin r) ℂ).mulVecLin) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hm1 : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  rw [hm1] at hμa ⊢
  have hM : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨ζ, hζdef⟩ : ∃ ζ, ζ = Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ)) :=
    ⟨_, rfl⟩
  have hζ : IsPrimitiveRoot ζ (n + 1) := by
    rw [hζdef]
    exact Complex.isPrimitiveRoot_exp (n + 1) (by omega)
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hstar : star ζ = ζ⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [Complex.star_def, Complex.conj_mul', hζ1]
    norm_num)
  have hrow : ∀ i k, fourierRow (n + 1) i (Sum.inl k) = ζ ^ ((k : ℕ) * (i : ℕ)) :=
    fun i k => by rw [hζdef]; rfl
  have hrow' : ∀ i u, fourierRow (n + 1) i (Sum.inr u) = 0 := fun _ _ => rfl
  have hw0 : fourierWeight (n + 1) a μ (Sum.inl 0) = (a - n * μ) / ((n + 1 : ℕ) : ℝ) := by
    simp [fourierWeight]
  have hws : ∀ k : Fin n, fourierWeight (n + 1) a μ (Sum.inl k.succ) =
      (a + μ) / ((n + 1 : ℕ) : ℝ) := fun k => by
    simp [fourierWeight]
  have hwu : ∀ u, fourierWeight (n + 1) a μ (Sum.inr u) = 1 - a := fun _ => rfl
  have hw : ∀ ω, 0 ≤ fourierWeight (n + 1) a μ ω := by
    rintro (k | u)
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · rw [hw0]
        exact div_nonneg (by linarith) hM.le
      · rw [hws]
        exact div_nonneg (by linarith) hM.le
    · rw [hwu]
      linarith
  have hsumw : ∑ k : Fin (n + 1), fourierWeight (n + 1) a μ (Sum.inl k) = a := by
    rw [Fin.sum_univ_succ, hw0]
    simp only [hws, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_assoc', ← add_div, div_eq_iff hM.ne']
    push_cast
    ring
  have hP : fourierMeasure (n + 1) a μ =
      Measure.sum fun ω => ENNReal.ofReal (fourierWeight (n + 1) a μ ω) • Measure.dirac ω := rfl
  refine ⟨?_, fun i => measurable_of_countable _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP]
    refine isProbabilityMeasure_weighted _ hw ?_
    rw [Fintype.sum_sum_type, hsumw]
    simp [hwu]
  · rintro i (k | u)
    · rw [hrow, norm_pow, hζ1, one_pow]
    · rw [hrow', norm_zero]
      exact zero_le_one
  · intro i
    rw [hP, integral_weighted _ hw, Fintype.sum_sum_type]
    simp only [hrow, hrow', norm_pow, hζ1, one_pow, smul_eq_mul, mul_one, norm_zero]
    rw [hsumw]
    simp
  · intro i j hij
    obtain ⟨u, hu⟩ : ∃ u, u = ζ ^ (i : ℕ) * ζ⁻¹ ^ (j : ℕ) := ⟨_, rfl⟩
    have hz : ∀ k : Fin (n + 1), fourierRow (n + 1) i (Sum.inl k) *
        star (fourierRow (n + 1) j (Sum.inl k)) = u ^ (k : ℕ) := fun k => by
      rw [hrow, hrow, star_pow, hstar, hu]
      ring
    have hu1 : u ^ (n + 1) = 1 := by
      have e : u ^ (n + 1) = (ζ ^ (n + 1)) ^ (i : ℕ) * ((ζ ^ (n + 1)) ^ (j : ℕ))⁻¹ := by
        rw [hu]
        ring
      rw [e, hζ.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    have hune : u ≠ 1 := by
      intro h
      rw [hu, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hζ0)] at h
      exact hij (Fin.ext (hζ.pow_inj i.2 j.2 h))
    have hAB : (a - n * μ) / ((n + 1 : ℕ) : ℝ) + (a + μ) / ((n + 1 : ℕ) : ℝ) * -1 = -μ := by
      rw [mul_neg_one, ← sub_eq_add_neg, ← sub_div, div_eq_iff hM.ne']
      push_cast
      ring
    have hI : ∫ ω, fourierRow (n + 1) i ω * star (fourierRow (n + 1) j ω)
        ∂fourierMeasure (n + 1) a μ = ((-μ : ℝ) : ℂ) := by
      rw [hP, integral_weighted _ hw, Fintype.sum_sum_type, Fin.sum_univ_succ]
      simp only [hrow', star_zero, mul_zero, smul_zero, Finset.sum_const_zero, add_zero, hz,
        hw0, hws, Fin.val_zero, pow_zero, Fin.val_succ, Complex.real_smul, mul_one]
      rw [← Finset.mul_sum, sum_pow_succ_eq_neg_one u n hu1 hune]
      exact_mod_cast hAB
    rw [hI]
    simp [abs_of_nonneg hμ0]
  · have hrk : ∀ ω, ((∑ i, fourierRow (n + 1) i ω • (1 : Matrix (Fin r) (Fin r) ℂ)).rank : ℝ) =
        if ω = Sum.inl 0 then (r : ℝ) else 0 := by
      rintro (k | u)
      · rw [← Finset.sum_smul, rank_smul_one_matrix]
        simp only [hrow]
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
        · simp [Nat.cast_add_one_ne_zero]
        · have h0 : ∑ x : Fin (n + 1), ζ ^ ((k.succ : ℕ) * (x : ℕ)) = 0 := by
            simp only [pow_mul]
            exact sum_pow_root_of_unity _
              (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
              (hζ.pow_ne_one_of_pos_of_lt (by simp) k.succ.isLt)
          rw [ite_eq_left h0]
          simp [Fin.succ_ne_zero]
      · rw [← Finset.sum_smul, rank_smul_one_matrix]
        simp [hrow']
    rw [hP, integral_weighted _ hw]
    simp only [hrk, smul_eq_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hw0]
    ring
  · rw [Matrix.mulVecLin_one, ncRank_identity ℂ (n + 1) r (by omega), Matrix.rank_one,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      push_cast
      field_simp
      ring

theorem incoherent_fixed_m_sharp (m : ℕ) (hm : 2 ≤ m) (c : ℝ) (hc : c < 1 - 1 / (m : ℝ)) :
    ∃ (P : Measure (Fin m ⊕ Unit)) (_ : IsProbabilityMeasure P) (d : Fin m → Fin m ⊕ Unit → ℂ)
      (η μ : ℝ), 0 ≤ μ ∧ (∀ i, Measurable (d i)) ∧ (∀ i ω, ‖d i ω‖ ≤ 1) ∧
      (∀ i, 1 - η ≤ ∫ ω, ‖d i ω‖ ^ 2 ∂P) ∧
      (∀ i j, i ≠ j → ‖∫ ω, d i ω * star (d j ω) ∂P‖ ≤ μ) ∧
      ∫ ω, ((∑ i, d i ω • (1 : Matrix (Fin 1) (Fin 1) ℂ)).rank : ℝ) ∂P <
        (1 - η) * (ncRank (fun _ : Fin m => (1 : Matrix (Fin 1) (Fin 1) ℂ).mulVecLin) : ℝ) ^ 2 /
          (∑ _i : Fin m, ((1 : Matrix (Fin 1) (Fin 1) ℂ).rank : ℝ)) -
          c * μ * ncRank (fun _ : Fin m => (1 : Matrix (Fin 1) (Fin 1) ℂ).mulVecLin) := by
  have hM : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (m : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have hmt : (m : ℝ) * t = 1 := by rw [ht, mul_one_div_cancel hM.ne']
  have hμa : ((m : ℝ) - 1) * t ≤ 1 := by nlinarith
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := fourierRows_eq m 1 hm 1 t zero_le_one le_rfl ht0.le hμa
  refine ⟨fourierMeasure m 1 t, h1, fourierRow m, 0, t, ht0.le, h2, h3, fun i => ?_, h5, ?_⟩
  · simpa using h4 i
  · rw [h6, Matrix.mulVecLin_one, ncRank_identity ℂ m 1 (by omega), Matrix.rank_one,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiv : ∀ x : ℝ, x / m = x * t := fun x => by rw [ht, mul_one_div]
    have key : t < 1 - c := by rw [ht]; linarith
    push_cast
    simp only [one_pow, mul_one, sub_zero, hdiv]
    have hmt2 : (m : ℝ) * t * t = t := by rw [hmt, one_mul]
    nlinarith [mul_pos ht0 (sub_pos.2 key), hmt2]

end P0041
