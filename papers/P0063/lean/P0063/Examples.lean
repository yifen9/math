module

public import P0063.Principal
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

noncomputable section

namespace P0063

open B0176

universe u v w

theorem valuationRing_integer {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ)) :
    ValuationRing (integer v) := by
  refine { cond' := fun a b => ?_ }
  by_cases ha : a = 0
  · exact ⟨0, Or.inr (by rw [ha, mul_zero])⟩
  by_cases hle : v (a : K) ≤ v (b : K)
  · obtain ⟨s, hs⟩ := exists_mul_eq_of_le v ha hle
    exact ⟨s, Or.inl (by rw [mul_comm, hs])⟩
  · have hb : b ≠ 0 := by
      rintro rfl
      exact hle (by simp)
    obtain ⟨s, hs⟩ := exists_mul_eq_of_le v hb (le_of_lt (not_le.mp hle))
    exact ⟨s, Or.inr (by rw [mul_comm, hs])⟩

section Lex

variable (k : Type u) [Field k]

theorem cor_bezout_counterexample :
    let v := HahnSeries.addVal (ℤ ×ₗ ℤ) k
    ValuationRing (integer v) ∧ IsBezout (integer v) ∧
      (¬ WeakDimensionLETwo (PowerSeries (integer v)) ∧
        ¬ IsRightCoherent (PowerSeries (integer v)) ∧
        ¬ IsSylvesterDomain (PowerSeries (integer v))) ∧
      (¬ WeakDimensionLETwo (Series (integer v) Unit) ∧
        ¬ IsRightCoherent (Series (integer v) Unit) ∧
        ¬ IsSylvesterDomain (Series (integer v) Unit)) ∧
      (¬ WeakDimensionLETwo (Series.degreewiseFinite (integer v) Unit) ∧
        ¬ IsRightCoherent (Series.degreewiseFinite (integer v) Unit) ∧
        ¬ IsSylvesterDomain (Series.degreewiseFinite (integer v) Unit)) := by
  intro v
  obtain ⟨hW, hC, hS⟩ := lexExample.{u} k
  have e₁ : Series (integer v) Unit ≃+* PowerSeries (integer v) := Series.toPowerSeries
  have e₂ : Series.degreewiseFinite (integer v) Unit ≃+* PowerSeries (integer v) :=
    (degreewiseEquiv (integer v) Unit).trans Series.toPowerSeries
  have hV := valuationRing_integer v
  exact ⟨hV, inferInstance, ⟨hW, hC, hS⟩,
    ⟨fun h => hW (h.of_ringEquiv e₁), fun h => hC (h.of_ringEquiv e₁),
      fun h => hS (IsSylvesterDomain.of_ringEquiv e₁ h)⟩,
    ⟨fun h => hW (h.of_ringEquiv e₂), fun h => hC (h.of_ringEquiv e₂),
      fun h => hS (IsSylvesterDomain.of_ringEquiv e₂ h)⟩⟩

end Lex

section Hahn

theorem exists_ultrafilter_singleton : ∃ U : Ultrafilter ℕ, ∀ n : ℕ, ({n} : Set ℕ) ∉ U :=
  ⟨Filter.hyperfilter ℕ, fun n => Filter.notMem_hyperfilter_of_finite (Set.finite_singleton n)⟩

theorem cor_hahn (k : Type u) [Field k] (U : Ultrafilter ℕ) (hU : ∀ n : ℕ, ({n} : Set ℕ) ∉ U) :
    let v := HahnSeries.addVal (Filter.Germ (U : Filter ℕ) ℤ) k
    ValuationRing (integer v) ∧ IsRightCoherent (integer v) ∧
      HasWeakGlobalDimension (integer v) 1 ∧ HasWeakGlobalDimension (PowerSeries (integer v)) 2 ∧
      ¬ IsRightCoherent (PowerSeries (integer v)) ∧
      ∀ (X : Type w) [Nonempty X] [Countable X],
        HasWeakGlobalDimension (Series (integer v) X) 2 ∧
          IsSylvesterDomain (Series (integer v) X) ∧ InnerRanksPreserved v X ∧
          ¬ IsRightCoherent (Series (integer v) X) ∧
          ¬ IsRightCoherent (Series (integer v) X)ᵐᵒᵖ ∧
          ¬ HasFreeRightKernels (Series (integer v) X) ∧
          ¬ HasFreeRightKernels (Series (integer v) X)ᵐᵒᵖ := by
  intro v
  obtain ⟨h1, h2, h3, h4, h5⟩ := thm_incoherence.{u, 0, w}.2 k U hU
  refine ⟨valuationRing_integer v, h1, h2, h3, h4, fun X _ _ => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := h5 X
  exact ⟨g1, g2, g3, g4, g5, fun h => g4 (isRightCoherent_of_hasFreeRightKernels h),
    fun h => g5 (isRightCoherent_of_hasFreeRightKernels h)⟩

theorem cor_hahn_explicit :
    let v := HahnSeries.addVal
      (Filter.Germ ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ℤ) ℚ
    ValuationRing (integer v) ∧ IsRightCoherent (integer v) ∧
      HasWeakGlobalDimension (integer v) 1 ∧ HasWeakGlobalDimension (PowerSeries (integer v)) 2 ∧
      ¬ IsRightCoherent (PowerSeries (integer v)) ∧
      ∀ (X : Type w) [Nonempty X] [Countable X],
        HasWeakGlobalDimension (Series (integer v) X) 2 ∧
          IsSylvesterDomain (Series (integer v) X) ∧ InnerRanksPreserved v X ∧
          ¬ IsRightCoherent (Series (integer v) X) ∧
          ¬ IsRightCoherent (Series (integer v) X)ᵐᵒᵖ ∧
          ¬ HasFreeRightKernels (Series (integer v) X) ∧
          ¬ HasFreeRightKernels (Series (integer v) X)ᵐᵒᵖ :=
  cor_hahn.{0, w} ℚ (Filter.hyperfilter ℕ)
    fun n => Filter.notMem_hyperfilter_of_finite (Set.finite_singleton n)

end Hahn

end P0063
