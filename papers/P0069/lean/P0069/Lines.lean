module

public import P0069.Theorems
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

noncomputable section

namespace P0069

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder

def lineProjection (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 / (1 + ε ^ 2) : ℝ) : ℂ), ((ε / (1 + ε ^ 2) : ℝ) : ℂ);
    ((ε / (1 + ε ^ 2) : ℝ) : ℂ), ((ε ^ 2 / (1 + ε ^ 2) : ℝ) : ℂ)]

def secondCoordinate : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

theorem one_add_sq_ne_zero (ε : ℝ) : (1 + (ε : ℂ) ^ 2) ≠ 0 := by
  have h : (1 + (ε : ℂ) ^ 2) = ((1 + ε ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.ofReal_ne_zero]
  positivity

theorem isStarProjection_lineProjection (ε : ℝ) : IsStarProjection (lineProjection ε) := by
  have h := one_add_sq_ne_zero ε
  refine ⟨?_, ?_⟩
  · change lineProjection ε * lineProjection ε = lineProjection ε
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lineProjection, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  · change star (lineProjection ε) = lineProjection ε
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lineProjection, Matrix.star_apply]

theorem range_lineProjection (ε : ℝ) :
    LinearMap.range (Matrix.toLin' (lineProjection ε)) = ℂ ∙ ![1, (ε : ℂ)] := by
  have h := one_add_sq_ne_zero ε
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.toLin'_apply, Submodule.mem_span_singleton]
    refine ⟨(x 0 + ε * x 1) / (1 + (ε : ℂ) ^ 2), ?_⟩
    ext i
    fin_cases i <;> simp [lineProjection, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_range]
    refine ⟨![1, (ε : ℂ)], ?_⟩
    rw [Matrix.toLin'_apply]
    ext i
    fin_cases i <;> simp [lineProjection, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp

theorem sup_span_eq_top {ε : ℝ} (hε : ε ≠ 0) :
    (ℂ ∙ ![1, (ε : ℂ)]) ⊔ (ℂ ∙ ![1, -(ε : ℂ)]) = ⊤ := by
  have h : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  rw [eq_top_iff]
  intro x _
  rw [Submodule.mem_sup]
  refine ⟨((x 0 + x 1 / ε) / 2) • ![1, (ε : ℂ)],
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
    ((x 0 - x 1 / ε) / 2) • ![1, -(ε : ℂ)],
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

theorem trace_lineProjection (ε : ℝ) :
    (lineProjection ε * secondCoordinate).trace.re / 2 = ε ^ 2 / (1 + ε ^ 2) / 2 := by
  have h : (lineProjection ε * secondCoordinate).trace = ((ε ^ 2 / (1 + ε ^ 2) : ℝ) : ℂ) := by
    simp [lineProjection, secondCoordinate, Matrix.trace_fin_two]
  rw [h, Complex.ofReal_re]

theorem trace_lineProjection_neg (ε : ℝ) :
    (lineProjection (-ε) * secondCoordinate).trace.re / 2 = ε ^ 2 / (1 + ε ^ 2) / 2 := by
  rw [trace_lineProjection, neg_sq]

theorem trace_one_secondCoordinate :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) * secondCoordinate).trace.re / 2 = 1 / 2 := by
  simp [secondCoordinate, Matrix.trace_fin_two]

theorem tendsto_trace_lineProjection :
    Tendsto (fun ε : ℝ => (lineProjection ε * secondCoordinate).trace.re / 2) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ => (lineProjection (-ε) * secondCoordinate).trace.re / 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun ε : ℝ => ε ^ 2 / (1 + ε ^ 2) / 2) :=
    ((continuous_pow 2).div (continuous_const.add (continuous_pow 2))
      (fun x => (by positivity : (0 : ℝ) < 1 + x ^ 2).ne')).div_const 2
  have h : Tendsto (fun ε : ℝ => ε ^ 2 / (1 + ε ^ 2) / 2) (𝓝[>] 0)
      (𝓝 ((0 : ℝ) ^ 2 / (1 + 0 ^ 2) / 2)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [show (0 : ℝ) ^ 2 / (1 + 0 ^ 2) / 2 = 0 by norm_num] at h
  exact ⟨h.congr fun ε => (trace_lineProjection ε).symm,
    h.congr fun ε => (trace_lineProjection_neg ε).symm⟩

theorem not_one_le_add_lineProjection {ε : ℝ} (hε : ε ^ 2 < 1) :
    ¬ (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ lineProjection ε + lineProjection (-ε) := by
  intro hle
  have hd : 0 < 1 + ε ^ 2 := by positivity
  have hq : ε ^ 2 / (1 + ε ^ 2) < 1 / 2 := by
    rw [div_lt_iff₀ hd]
    linarith
  have h2 := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg ![0, 1]
  have h3 : star ![(0 : ℂ), 1] ⬝ᵥ ((lineProjection ε + lineProjection (-ε) - 1) *ᵥ ![0, 1]) =
      ((2 * (ε ^ 2 / (1 + ε ^ 2)) - 1 : ℝ) : ℂ) := by
    simp [lineProjection, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [h3, Complex.zero_le_real] at h2
  linarith

theorem cor_lines {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    IsStarProjection (lineProjection ε) ∧ IsStarProjection (lineProjection (-ε)) ∧
    LinearMap.range (Matrix.toLin' (lineProjection ε)) = ℂ ∙ ![1, (ε : ℂ)] ∧
    LinearMap.range (Matrix.toLin' (lineProjection (-ε))) = ℂ ∙ ![1, -(ε : ℂ)] ∧
    LinearMap.range (Matrix.toLin' (lineProjection ε)) ⊔
      LinearMap.range (Matrix.toLin' (lineProjection (-ε))) =
      LinearMap.range (Matrix.toLin' (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    ¬ (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ lineProjection ε + lineProjection (-ε) ∧
    (lineProjection ε * secondCoordinate).trace.re / 2 = ε ^ 2 / (1 + ε ^ 2) / 2 ∧
    (lineProjection (-ε) * secondCoordinate).trace.re / 2 = ε ^ 2 / (1 + ε ^ 2) / 2 ∧
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) * secondCoordinate).trace.re / 2 = 1 / 2 := by
  have hm : LinearMap.range (Matrix.toLin' (lineProjection (-ε))) = ℂ ∙ ![1, -(ε : ℂ)] := by
    rw [range_lineProjection, Complex.ofReal_neg]
  refine ⟨isStarProjection_lineProjection ε, isStarProjection_lineProjection (-ε),
    range_lineProjection ε, hm, ?_, not_one_le_add_lineProjection (by nlinarith),
    trace_lineProjection ε, trace_lineProjection_neg ε, trace_one_secondCoordinate⟩
  rw [range_lineProjection ε, hm, sup_span_eq_top h0.ne', Matrix.toLin'_one, LinearMap.range_id]

theorem cor_linesLimit :
    Tendsto (fun ε : ℝ => (lineProjection ε * secondCoordinate).trace.re / 2) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ => (lineProjection (-ε) * secondCoordinate).trace.re / 2)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_trace_lineProjection

end P0069
