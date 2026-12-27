module

public import B0120

public section

namespace P0041

open MeasureTheory

theorem isProbabilityMeasure_uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] :
    IsProbabilityMeasure ((Fintype.card Ω : ENNReal)⁻¹ • Measure.count : Measure Ω) := by
  constructor
  rw [smul_apply, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

theorem integral_uniform {Ω E : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Ω → E) :
    ∫ ω, f ω ∂((Fintype.card Ω : ENNReal)⁻¹ • Measure.count : Measure Ω) =
      (Fintype.card Ω : ℝ)⁻¹ • ∑ ω, f ω := by
  rw [integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast]

theorem exists_le_of_le_integral {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) (c : ℝ)
    (h : c ≤ ∫ ω, f ω ∂P) : ∃ ω, c ≤ f ω := by
  obtain ⟨ω, -, hω⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨ω, h.trans ?_⟩
  calc ∫ ω', f ω' ∂P ≤ ∫ _, f ω ∂P :=
        integral_mono Integrable.of_finite (integrable_const _) fun ω' => hω ω' (Finset.mem_univ _)
    _ = f ω := by simp

end P0041
