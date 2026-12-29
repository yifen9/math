module

public import P0061.Theorems
public import B0175.Entropy.FiniteSums
public import B0175.Entropy.HaarUniqueness
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

namespace P0061

open B0080 B0175 MeasureTheory

def shiftEquiv {G B : Type*} [Group G] [AddCommGroup B] (g : G) : (G → B) ≃+ (G → B) where
  toFun x h := x (g⁻¹ * h)
  invFun x h := x (g * h)
  left_inv x := funext fun h => congrArg x (inv_mul_cancel_left g h)
  right_inv x := funext fun h => congrArg x (mul_inv_cancel_left g h)
  map_add' _ _ := rfl

theorem map_shift_eq {G B : Type*} [Group G] [AddCommGroup B] [MeasurableSpace B]
    [MeasurableAdd₂ (G → B)] {X : AddSubgroup (G → B)} (hX : MeasurableSet (X : Set (G → B)))
    (hXs : ∀ g : G, ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X) {μ : Measure (G → B)}
    [IsProbabilityMeasure μ] (hμX : μ X = 1) (hinv : ∀ y ∈ X, μ.map (fun x => x + y) = μ)
    (g : G) : μ.map (fun x h => x (g⁻¹ * h)) = μ := by
  have hA : Measurable (shiftEquiv (B := B) g) :=
    measurable_pi_iff.mpr fun h => measurable_pi_apply (g⁻¹ * h)
  have hAX : ∀ x, shiftEquiv g x ∈ X ↔ x ∈ X := by
    intro x
    refine ⟨fun hx => ?_, fun hx => hXs g x hx⟩
    have e : (fun h => (shiftEquiv g x) (g⁻¹⁻¹ * h)) = x :=
      funext fun h => show x (g⁻¹ * (g⁻¹⁻¹ * h)) = x h by rw [inv_inv, inv_mul_cancel_left]
    rw [← e]
    exact hXs g⁻¹ _ hx
  exact map_addEquiv_eq hX hμX hinv (shiftEquiv g) hA hAX

theorem cor_haar_symmetries {p : ℕ} [Fact p.Prime] {G I : Type*} [Group G] [Countable G]
    [Countable I] (X : AddSubgroup (G → I → ZMod p)) (μ : Measure (G → I → ZMod p))
    (hXc : IsClosed (X : Set (G → I → ZMod p)))
    (hXs : ∀ g : G, ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X) [IsProbabilityMeasure μ]
    (hμX : μ X = 1) (hinv : ∀ y ∈ X, μ.map (fun x => x + y) = μ) :
    (∀ g : G, μ.map (fun x h => x (g⁻¹ * h)) = μ) ∧ ∀ r : ZMod p, ∀ x ∈ X, r • x ∈ X := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : MeasurableAdd₂ (ZMod p) := ⟨measurable_of_finite _⟩
  refine ⟨map_shift_eq hXc.measurableSet hXs hμX hinv, fun r x hx => ?_⟩
  exact (AddSubgroup.toZModSubmodule p X).smul_mem r hx

end P0061
