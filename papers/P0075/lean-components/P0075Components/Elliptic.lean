module

public import P0075Components.Corollaries
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import B0198.Ranks.MinimalRank
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

public section

namespace P0075Components

open B0198.Arithmetic B0198.Twists B0204 NumberField Filter Topology Polynomial

theorem square_of_quadratic {D : Type} [Ring D] (u : D) (t n : ℤ)
    (hu : u * u = (t : D) * u - n) :
    (2 * u - (t : D)) * (2 * u - (t : D)) = ((t ^ 2 - 4 * n : ℤ) : D) := by
  have hp : aeval u (X ^ 2 - C t * X + C n) = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, eq_intCast, map_intCast]
    rw [sq, hu]
    abel
  have hpoly : (2 * X - C t) * (2 * X - C t) =
      4 * (X ^ 2 - C t * X + C n) + (C t ^ 2 - 4 * C n) := by ring
  have h := congrArg (aeval u) hpoly
  rw [map_add, map_mul _ 4, hp] at h
  simp only [map_mul, map_sub, map_pow, aeval_X, eq_intCast, map_intCast, map_ofNat] at h
  rw [h]
  push_cast
  simp

theorem linearIndependent_quadratic {D : Type} [DivisionRing D] [Algebra ℚ D] (u : D) {t n : ℤ}
    (ht : t ^ 2 < 4 * n) (hu : u * u = (t : D) * u - n) :
    LinearIndependent ℚ ![(1 : D), u] := by
  refine (LinearIndependent.pair_iff' one_ne_zero).mpr fun q hq => ?_
  have hu' : u = algebraMap ℚ D q := by
    rw [← hq, Algebra.algebraMap_eq_smul_one]
  have hq' : algebraMap ℚ D (q * q) = algebraMap ℚ D (t * q - n) := by
    rw [map_mul, map_sub, map_mul, map_intCast, map_intCast, ← hu', hu]
  have h := (algebraMap ℚ D).injective hq'
  have ht' : (t : ℚ) ^ 2 < 4 * (n : ℚ) := by exact_mod_cast ht
  nlinarith [sq_nonneg (2 * q - t)]

theorem linearIndependent_endAction {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (A : AbelianRealization F L) (hF : Faltings A)
    (u : A.Endomorphisms) {t n : ℤ} (ht : t ^ 2 < 4 * n)
    (hu : u * u = (t : A.Endomorphisms) * u - n) :
    LinearIndependent ℚ_[2]
      ![(1 : Module.End ℚ_[2] (Space (2 * A.dimension))), A.endAction u] := by
  have := hF.2.2 2 ![1, u] (by simpa using linearIndependent_quadratic u ht hu)
  convert this using 1
  funext i
  fin_cases i <;> simp

theorem cor_split_cm (𝒜 : RealizationClass) (hE : AbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (A : AbelianRealization F L) (U : Set (SquareClass F)) (hA : A ∈ 𝒜 F L) (hF : Faltings A)
    (hD : Module.finrank ℚ A.Endomorphisms = 2) (u : A.Endomorphisms) {t n : ℤ}
    (ht : t ^ 2 < 4 * n) (hu : u * u = (t : A.Endomorphisms) * u - n)
    (hr : A.rosati (2 * u - (t : A.Endomorphisms)) ≠ 2 * u - t) (b : ℚ_[2])
    (hb : b * b = ((t ^ 2 - 4 * n : ℤ) : ℚ_[2])) (hU : PositiveLowerDensity U) :
    Vanishes U (fun a => min
      (componentRank A ((2⁻¹ : ℚ_[2]) •
        (1 + b⁻¹ • A.endAction (2 * u - (t : A.Endomorphisms)))) a)
      (componentRank A ((2⁻¹ : ℚ_[2]) •
        (1 - b⁻¹ • A.endAction (2 * u - (t : A.Endomorphisms)))) a)) ∧
    Tendsto (mass U fun a =>
      componentRank A ((2⁻¹ : ℚ_[2]) •
        (1 + b⁻¹ • A.endAction (2 * u - (t : A.Endomorphisms)))) a = 0 ∨
      componentRank A ((2⁻¹ : ℚ_[2]) •
        (1 - b⁻¹ • A.endAction (2 * u - (t : A.Endomorphisms)))) a = 0) atTop (𝓝 1) := by
  classical
  have hP := hE.polarisation F L A hA
  have hEq := hE.equivariance F L A hA
  have hvv := square_of_quadratic u t n hu
  set v : A.Endomorphisms := 2 * u - (t : A.Endomorphisms) with hv
  set W : Module.End ℚ_[2] (Space (2 * A.dimension)) := b⁻¹ • A.endAction v with hW
  set p : Module.End ℚ_[2] (Space (2 * A.dimension)) := (2⁻¹ : ℚ_[2]) • (1 + W) with hp
  set q : Module.End ℚ_[2] (Space (2 * A.dimension)) := (2⁻¹ : ℚ_[2]) • (1 - W) with hq
  have hΔ0 : ((t ^ 2 - 4 * n : ℤ) : ℚ_[2]) ≠ 0 :=
    Int.cast_ne_zero.mpr (by linarith : t ^ 2 - 4 * n < 0).ne
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hΔ0 (by rw [← hb, zero_mul])
  have hint : ∀ k : ℤ, A.endAction (k : A.Endomorphisms) =
      (k : ℚ_[2]) • (1 : Module.End ℚ_[2] (Space (2 * A.dimension))) := fun k => by
    rw [map_intCast, ← map_intCast (algebraMap ℚ_[2] (Module.End ℚ_[2] (Space (2 * A.dimension)))),
      Algebra.algebraMap_eq_smul_one]
  have hV : A.endAction v = A.endAction u + A.endAction u - (t : ℚ_[2]) • 1 := by
    rw [hv, map_sub, map_mul, map_ofNat, hint t]
    congr 1
    exact two_mul _
  have hbW : b • W = A.endAction v := by rw [hW, smul_inv_smul₀ hb0]
  have hιu : A.endAction u = (2⁻¹ : ℚ_[2]) • (b • W + (t : ℚ_[2]) • 1) := by
    rw [hbW, hV]
    module
  have hVV : A.endAction v * A.endAction v = (b * b) • 1 := by
    rw [← map_mul, hvv, hint, hb]
  have hWW : W * W = 1 := by
    rw [hW, smul_mul_smul_comm, hVV, smul_smul,
      show b⁻¹ * b⁻¹ * (b * b) = 1 by field_simp, one_smul]
  have hpp : p * p = p := by
    rw [hp, smul_mul_smul_comm]
    simp only [add_mul, mul_add, one_mul, mul_one, hWW]
    module
  have hqp : q * p = 0 := by
    rw [hp, hq, smul_mul_smul_comm]
    simp only [sub_mul, mul_add, one_mul, mul_one, hWW]
    module
  have hli := linearIndependent_endAction A hF u ht hu
  have hW1 : ∀ c : ℚ_[2], W ≠ c • 1 := fun c hc => by
    have h := LinearIndependent.pair_iff.mp hli (-(2⁻¹ * (b * c + t))) 1 (by
      rw [hιu, hc]
      module)
    exact one_ne_zero h.2
  have hp0 : p ≠ 0 := fun h0 => by
    rw [hp, smul_eq_zero] at h0
    rcases h0 with h0 | h0
    · norm_num at h0
    · have hW' : W = -1 := eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h0)
      exact hW1 (-1) (by rw [hW']; module)
  have hpq : p - q = W := by
    rw [hp, hq]
    module
  have hne : q ≠ p := fun h => hW1 0 (by rw [zero_smul, ← hpq, h, sub_self])
  have hliD := linearIndependent_quadratic u ht hu
  obtain ⟨bD, hbD⟩ : ∃ bD : Module.Basis (Fin 2) ℚ A.Endomorphisms, ⇑bD = ![1, u] :=
    ⟨_, coe_basisOfLinearIndependentOfCardEqFinrank hliD (by simp [hD])⟩
  have hrepr : ∀ x : A.Endomorphisms, ∃ c d : ℚ, x = c • 1 + d • u := fun x => by
    refine ⟨bD.repr x 0, bD.repr x 1, ?_⟩
    conv_lhs => rw [← bD.sum_repr x]
    simp [Fin.sum_univ_two, hbD]
  have hc : ∀ x y : A.Endomorphisms, x * y = y * x := fun x y => by
    obtain ⟨c, d, rfl⟩ := hrepr x
    obtain ⟨c', d', rfl⟩ := hrepr y
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]
    module
  have hrk : ∀ k : ℤ, A.rosati (k : A.Endomorphisms) = k := fun k => by
    apply endAction_injective A hF
    refine LinearMap.ext fun y => sub_eq_zero.mp (weil_eq_zero_right A hP fun x => ?_)
    rw [map_sub, ← hP.2.2.2.2, hint]
    simp
  have hrv : A.rosati v = -v := by
    have h1 : A.rosati v * A.rosati v = ((t ^ 2 - 4 * n : ℤ) : A.Endomorphisms) := by
      rw [← rosati_mul A hP hF, hvv, hrk]
    have h2 : (A.rosati v - v) * (A.rosati v + v) = 0 := by
      rw [sub_mul, mul_add, mul_add, h1, hc (A.rosati v) v, hvv]
      abel
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h) hr
    · exact eq_neg_of_add_eq_zero_left h
  have hadjV : IsWeilAdjoint A (A.endAction v) (-A.endAction v) := fun x y => by
    rw [hP.2.2.2.2, hrv, map_neg]
  have hadjW : IsWeilAdjoint A W (-W) := by
    have h := weilAdjoint_smul A b⁻¹ hadjV
    convert h using 1
    rw [hW]
    module
  have hadj1 : IsWeilAdjoint A 1 1 := fun x y => rfl
  have hadj : IsWeilAdjoint A p q := by
    rw [hp, hq, sub_eq_add_neg]
    exact weilAdjoint_smul A _ (weilAdjoint_add A hadj1 hadjW)
  have hWc : ∀ g, W * A.rep g = A.rep g * W := fun g => by
    rw [hW, smul_mul_assoc, mul_smul_comm, hEq v g]
  have hpc : IsCommutantIdempotent A p := ⟨hpp, fun g => by
    rw [hp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hWc]⟩
  have hprim : IsPrimitiveIdempotent A p := by
    refine ⟨hpc, hp0, fun f hf => ?_⟩
    have hfR := mem_endSpan_of_commute A hF f (commute_apply A hf.2)
    obtain ⟨c, hcf⟩ := endSpan_eq_sum A bD hfR
    obtain ⟨x, hx⟩ : ∃ x : ℚ_[2], x = c 0 + c 1 * (2⁻¹ * t) + c 1 * (2⁻¹ * b) := ⟨_, rfl⟩
    have hf' : f = (c 0 + c 1 * (2⁻¹ * t)) • 1 + (c 1 * (2⁻¹ * b)) • W := by
      rw [hcf, Fin.sum_univ_two, hbD]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, hιu]
      module
    have hfp : f * p = x • p := by
      rw [hf', hp, hx]
      simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hWW]
      module
    have hxx : (x * x - x) • p = 0 := by
      have h1 : f * f * p = f * p := by rw [hf.1]
      rw [mul_assoc, hfp, mul_smul_comm, hfp, smul_smul] at h1
      have h2 : (x * x - x) • p = (x * x) • p - x • p := by module
      rw [h2, h1, sub_self]
    rcases smul_eq_zero.mp hxx with h | h
    · have h' : x * (x - 1) = 0 := by rw [mul_sub, mul_one]; exact h
      rcases mul_eq_zero.mp h' with h' | h'
      · right
        rw [hfp, h', zero_smul]
      · left
        rw [hfp, sub_eq_zero.mp h', one_smul]
    · exact absurd h hp0
  let 𝒜' : RealizationClass := fun F L _ _ _ _ _ => {B | B ∈ 𝒜 F L ∧ Faltings B}
  have h𝒜' : SemisimpleAbelianHypotheses 𝒜' :=
    { continuity := fun F L _ _ _ _ _ B hB => hE.continuity F L B hB.1
      equivariance := fun F L _ _ _ _ _ B hB => hE.equivariance F L B hB.1
      mordellWeil := fun F L _ _ _ _ _ B hB => hE.mordellWeil F L B hB.1
      polarisation := fun F L _ _ _ _ _ B hB => hE.polarisation F L B hB.1
      rosatiPositive := fun F L _ _ _ _ _ B hB => hE.rosatiPositive F L B hB.1
      neronOggShafarevich := fun F L _ _ _ _ _ B hB => hE.neronOggShafarevich F L B hB.1
      weilBound := fun F L _ _ _ _ _ B hB => hE.weilBound F L B hB.1
      kummerIsotropy := fun F L _ _ _ _ _ B hB => hE.kummerIsotropy F L B hB.1
      kummerDescent := fun F L _ _ _ _ _ B hB => hE.kummerDescent F L B hB.1
      faltings := fun F L _ _ _ _ _ B hB => hB.2 }
  have hmin := (B0204.R0557 𝒜' h𝒜' F L A p U ⟨hA, hF⟩ hc hprim hU).2.2 q hadj hne
  exact ⟨hmin, by simpa only [Nat.min_eq_zero_iff] using tendsto_mass_zero_of_vanishes hU hmin⟩

end P0075Components
