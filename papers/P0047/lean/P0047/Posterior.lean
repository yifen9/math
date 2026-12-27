module

public import P0047.Theorems

public section

namespace P0047

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set B0142
open scoped Topology

theorem div_sqrt_le_mul_sqrt {e J c : ℝ} (hJ : 0 ≤ J) (h : e ≤ c * J) :
    e / √J ≤ c * √J := by
  rcases (Real.sqrt_nonneg J).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, mul_zero]
  · rw [div_le_iff₀ hpos]
    have e1 : c * √J * √J = c * J := by rw [mul_assoc, Real.mul_self_sqrt hJ]
    linarith

section

variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X G : Ω → EuclideanSpace ℝ (Fin d)} {V : Ω → H}

theorem cor_affine (hX : Measurable X) (hG : Measurable G) (hV : StronglyMeasurable V)
    (hV1 : ∀ ω, ‖V ω‖ ≤ 1) (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (X ω, V ω)) P) :
    ∃ L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] H,
      min (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)))
          (klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d)))) ≠ ⊤ →
      ∫ ω, ‖radialRetraction (L ((X + G) ω)) -
          P[V | MeasurableSpace.comap (X + G) inferInstance] ω‖ ^ 2 ∂P ≤
        11292 * (min (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)))
          (klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))))).toReal := by
  obtain ⟨L, hL⟩ := thm_affine d H Ω P X G V hX hG hV hV1 hGlaw hind
  refine ⟨L, fun hfin ↦ hL _ ENNReal.toReal_nonneg ?_⟩
  rcases min_choice (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)))
      (klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d)))) with h | h
  · left
    rw [h] at hfin ⊢
    exact (ENNReal.ofReal_toReal hfin).symm
  · right
    rw [h] at hfin ⊢
    exact (ENNReal.ofReal_toReal hfin).symm

end

theorem cor_affine_tendsto {ι : Type*} (l : Filter ι) (d : ι → ℕ) (H : ι → Type)
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)] [∀ k, CompleteSpace (H k)]
    [∀ k, MeasurableSpace (H k)] [∀ k, BorelSpace (H k)] (Ω : ι → Type)
    [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (X G : ∀ k, Ω k → EuclideanSpace ℝ (Fin (d k))) (V : ∀ k, Ω k → H k)
    (hX : ∀ k, Measurable (X k)) (hG : ∀ k, Measurable (G k))
    (hV : ∀ k, StronglyMeasurable (V k)) (hV1 : ∀ k ω, ‖V k ω‖ ≤ 1)
    (hGlaw : ∀ k, (P k).map (G k) = stdGaussian (EuclideanSpace ℝ (Fin (d k))))
    (hind : ∀ k, IndepFun (G k) (fun ω ↦ (X k ω, V k ω)) (P k))
    (hfin : ∀ᶠ k in l, min (klDiv (stdGaussian (EuclideanSpace ℝ (Fin (d k))))
        ((P k).map (X k + G k)))
      (klDiv ((P k).map (X k + G k)) (stdGaussian (EuclideanSpace ℝ (Fin (d k))))) ≠ ⊤)
    (hJ : Tendsto (fun k ↦ (min (klDiv (stdGaussian (EuclideanSpace ℝ (Fin (d k))))
        ((P k).map (X k + G k)))
      (klDiv ((P k).map (X k + G k)) (stdGaussian (EuclideanSpace ℝ (Fin (d k)))))).toReal)
        l (𝓝 0)) :
    ∃ L : ∀ k, EuclideanSpace ℝ (Fin (d k)) →ᵃ[ℝ] H k,
      Tendsto (fun k ↦ (∫ ω, ‖radialRetraction (L k ((X k + G k) ω)) -
          (P k)[V k | MeasurableSpace.comap (X k + G k) inferInstance] ω‖ ^ 2 ∂P k) /
        √(min (klDiv (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) ((P k).map (X k + G k)))
          (klDiv ((P k).map (X k + G k))
            (stdGaussian (EuclideanSpace ℝ (Fin (d k)))))).toReal) l (𝓝 0) := by
  choose L hL using fun k ↦ cor_affine (hX k) (hG k) (hV k) (hV1 k) (hGlaw k) (hind k)
  refine ⟨L, squeeze_zero' (g := fun k ↦ 11292 * √(min (klDiv
      (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) ((P k).map (X k + G k)))
      (klDiv ((P k).map (X k + G k)) (stdGaussian (EuclideanSpace ℝ (Fin (d k)))))).toReal)
    (Eventually.of_forall fun k ↦
      div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Real.sqrt_nonneg _)) ?_ ?_⟩
  · filter_upwards [hfin] with k hk
    exact div_sqrt_le_mul_sqrt ENNReal.toReal_nonneg (hL k hk)
  · simpa using hJ.sqrt.const_mul 11292

end P0047
