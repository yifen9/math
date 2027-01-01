module

public import P0066.Theorems

@[expose] public section

namespace P0066

open Finset B0182 B0057
open scoped BigOperators ComplexConjugate Classical

theorem norm_expect_restriction_le_one_add {p q a b k : ℕ} [Fact p.Prime] [NeZero q]
    (A : AdmissibleFamily p q a b k) (hk : 1 ≤ k) (ha : 1 ≤ a)
    (hb : 1 ≤ b) {C : ℝ} (hC0 : 0 ≤ C) (hC : CubeCorrelationBound p k a b C) {M n : ℕ}
    (V : A.family.carrier n) (h : Fin M → Fin n → ZMod q) {τ : ℝ}
    (hD : ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
      |AffineInvariantFamily.patternLaw h (V : (Fin n → ZMod q) → ResidueTriple p) π -
        A.family.cubeLaw (AffineInvariantFamily.restriction h
          (V : (Fin n → ZMod q) → ResidueTriple p) 0) π| ≤ τ)
    (θ : ((Fin M → ZMod q) → ℂ) → UnitAddCircle) :
    ‖𝔼 y, expPhase (AffineInvariantFamily.restriction h
        (V : (Fin n → ZMod q) → ResidueTriple p) y) 0 *
      conj (AddCircle.toCircle (θ (expPhase (AffineInvariantFamily.restriction h
        (V : (Fin n → ZMod q) → ResidueTriple p) y))) : ℂ)‖ ≤
      τ * (1 + C) + C * 𝔼 c : Fin (k + 1 + 1) → Fin n → ZMod q,
        ‖(AddCircle.toCircle (alternatingSum (fun w => θ (expPhase w))
          (AffineInvariantFamily.pattern h (V : (Fin n → ZMod q) → ResidueTriple p) c)) : ℂ) -
            1‖ := by
  set W : (Fin n → ZMod q) → ResidueTriple p := (V : (Fin n → ZMod q) → ResidueTriple p)
    with hW
  set ρ := AffineInvariantFamily.restriction h W with hρ
  set ρ₀ := ρ 0 with hρ₀
  have hρ₀mem : ρ₀ ∈ A.family.carrier M := by
    have := A.family.restriction_zero_mem h V.2
    simpa [hρ₀, hρ] using this
  set D := ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
    |AffineInvariantFamily.patternLaw h W π - A.family.cubeLaw ρ₀ π| with hDdef
  have hD' : D ≤ τ := hD
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  set γ := ‖𝔼 x : A.family.derivSubgroup M 1,
    expPhase (ρ₀ + (x : (Fin M → ZMod q) → ResidueTriple p)) 0 *
      conj (AddCircle.toCircle (θ (expPhase (ρ₀ +
        (x : (Fin M → ZMod q) → ResidueTriple p)))) : ℂ)‖ with hγ
  have h2 : ‖𝔼 x, expPhase (ρ x) 0 * conj (AddCircle.toCircle (θ (expPhase (ρ x))) : ℂ)‖ ≤
      γ + D := by
    let G₁ : (Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p) → ℂ := fun π =>
      expPhase (π ∅) 0 * conj (AddCircle.toCircle (θ (expPhase (π ∅))) : ℂ)
    have hG₁ : ∀ π, ‖G₁ π‖ ≤ 1 := fun π => by
      simp only [G₁, norm_mul, Complex.norm_conj, expPhase, norm_toCircle, one_mul, le_refl]
    have hl := A.family.norm_expect_pattern_sub_le h W G₁ hG₁
    have e1 : 𝔼 c : Fin (k + 1 + 1) → Fin n → ZMod q,
        G₁ (AffineInvariantFamily.pattern h W c) =
          𝔼 x, expPhase (ρ x) 0 * conj (AddCircle.toCircle (θ (expPhase (ρ x))) : ℂ) := by
      simp only [G₁, AffineInvariantFamily.pattern, sum_empty, add_zero]
      exact expect_vertex_eq_complex (fun x => expPhase (ρ x) 0 *
        conj (AddCircle.toCircle (θ (expPhase (ρ x))) : ℂ))
    have e2 : 𝔼 κ : CubeParameter (A.family.filtration M) (k + 1),
        G₁ (A.family.cubePattern ρ₀ κ) = 𝔼 x : A.family.derivSubgroup M 1,
          expPhase (ρ₀ + (x : (Fin M → ZMod q) → ResidueTriple p)) 0 *
            conj (AddCircle.toCircle (θ (expPhase (ρ₀ +
              (x : (Fin M → ZMod q) → ResidueTriple p)))) : ℂ) := by
      simp only [G₁, AffineInvariantFamily.cubePattern, B0057.cubeVertex, powerset_empty,
        sum_singleton]
      exact expect_cubeParameter_empty (A.family.filtration M) (A.filtration_zero M)
        (fun x : A.family.derivSubgroup M 1 => expPhase (ρ₀ + (x : (Fin M → ZMod q) →
          ResidueTriple p)) 0 * conj (AddCircle.toCircle (θ (expPhase (ρ₀ +
            (x : (Fin M → ZMod q) → ResidueTriple p)))) : ℂ))
    rw [e1, e2, one_mul] at hl
    have := abs_norm_sub_norm_le
      (𝔼 x, expPhase (ρ x) 0 * conj (AddCircle.toCircle (θ (expPhase (ρ x))) : ℂ))
      (𝔼 x : A.family.derivSubgroup M 1,
        expPhase (ρ₀ + (x : (Fin M → ZMod q) → ResidueTriple p)) 0 *
        conj (AddCircle.toCircle (θ (expPhase (ρ₀ +
          (x : (Fin M → ZMod q) → ResidueTriple p)))) : ℂ))
    rw [abs_le] at this
    linarith [this.2, hl]
  set ξ := 𝔼 κ : CubeParameter (A.family.filtration M) (k + 1),
    ‖(AddCircle.toCircle (alternatingSum (fun w => θ (expPhase w))
      (A.family.cubePattern ρ₀ κ)) : ℂ) - 1‖ with hξ
  have h3 : γ ≤ C * ξ := A.norm_expect_le_of_cubeCorrelationBound hk ha hb hC M hρ₀mem θ
  set ξG := 𝔼 c : Fin (k + 1 + 1) → Fin n → ZMod q,
    ‖(AddCircle.toCircle (alternatingSum (fun w => θ (expPhase w))
      (AffineInvariantFamily.pattern h W c)) : ℂ) - 1‖ with hξG
  have h4 : ξ ≤ ξG + D := by
    have : Nonempty (CubeParameter (A.family.filtration M) (k + 1)) := ⟨fun _ => 0⟩
    let G₂ : (Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p) → ℂ := fun π =>
      ((‖(AddCircle.toCircle (alternatingSum (fun w => θ (expPhase w)) π) : ℂ) - 1‖ - 1 : ℝ) : ℂ)
    have hG₂ : ∀ π, ‖G₂ π‖ ≤ 1 := fun π => by
      simp only [G₂, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_le]
      constructor
      · linarith [norm_nonneg
          ((AddCircle.toCircle (alternatingSum (fun w => θ (expPhase w)) π) : ℂ) - 1)]
      · linarith [norm_toCircle_sub_one_le_two (alternatingSum (fun w => θ (expPhase w)) π)]
    have hl := A.family.norm_expect_pattern_sub_le h W G₂ hG₂
    simp only [G₂, ← Complex.ofReal_expect, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hl
    rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
      Fintype.expect_const, one_mul, abs_le] at hl
    linarith [hl.1]
  have h5 : C * ξ ≤ C * ξG + C * D := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h4 hC0
  have h6 : D * (1 + C) ≤ τ * (1 + C) := mul_le_mul_of_nonneg_right hD' (by positivity)
  nlinarith

theorem norm_expect_sub_le_of_surjective_one_add {p q a b k : ℕ} [Fact p.Prime] [NeZero q]
    (A : AdmissibleFamily p q a b k) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : CubeCorrelationBound p k a b C)
    {M n : ℕ} (V : A.family.carrier n) (h : Fin M → Fin n → ZMod q) {τ : ℝ}
    (hD : ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
      |AffineInvariantFamily.patternLaw h (V : (Fin n → ZMod q) → ResidueTriple p) π -
        A.family.cubeLaw (AffineInvariantFamily.restriction h
          (V : (Fin n → ZMod q) → ResidueTriple p) 0) π| ≤ τ)
    {G : Type*} [AddCommGroup G] [Fintype G] (π : G →+ (Fin n → ZMod q))
    (hπ : Function.Surjective π) (P : G → UnitAddCircle)
    (hP : B0057.Statements.IsNonclassicalPoly k P)
    (F : ((Fin M → ZMod q) → ℂ) → ℂ) :
    ‖𝔼 x, (AddCircle.toCircle (phase p ((V : (Fin n → ZMod q) → ResidueTriple p) (π x))) : ℂ) *
        conj (AddCircle.toCircle (P x) : ℂ)‖ - τ * (1 + C) ≤
      (2 + C * 2 ^ (k + 2)) * 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
        F (fun a => (AddCircle.toCircle (phase p
          ((V : (Fin n → ZMod q) → ResidueTriple p) (π x + ∑ i, a i • h i))) : ℂ))‖ := by
  have hQ := norm_expect_restriction_le_one_add A hk ha hb hC0 hC V h hD
  set W : (Fin n → ZMod q) → ResidueTriple p := (V : (Fin n → ZMod q) → ResidueTriple p)
    with hW
  choose θ hθ using fun o : (Fin M → ZMod q) → ℂ => exists_toCircle_near (F o)
  set ρ := AffineInvariantFamily.restriction h W with hρ
  have htab : ∀ y a, (AddCircle.toCircle (phase p (W (y + ∑ i, a i • h i))) : ℂ) =
      expPhase (ρ y) a := by
    intro y a
    simp only [expPhase, hρ, AffineInvariantFamily.restriction,
      AffineInvariantFamily.combination_apply]
  have hf : ∀ y, (AddCircle.toCircle (phase p (W y)) : ℂ) = expPhase (ρ y) 0 := by
    intro y
    simp [expPhase, hρ, AffineInvariantFamily.restriction]
  simp only [htab]
  simp only [hf]
  set ε := 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (expPhase (ρ (π x)))‖ with hε
  set U : G → ℂ := fun x => (AddCircle.toCircle (θ (expPhase (ρ (π x)))) : ℂ) with hU
  have hε0 : 0 ≤ ε := Finset.expect_nonneg fun _ _ => norm_nonneg _
  have hPU : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - U x‖ ≤ 2 * ε := by
    rw [hε, Finset.mul_expect]
    exact Finset.expect_le_expect fun x _ => hθ _ _ (norm_toCircle _)
  have h1 : ‖𝔼 x, expPhase (ρ (π x)) 0 * conj (AddCircle.toCircle (P x) : ℂ)‖ ≤
      ‖𝔼 x, expPhase (ρ (π x)) 0 * conj (U x)‖ + 2 * ε := by
    have e : 𝔼 x, expPhase (ρ (π x)) 0 * conj (AddCircle.toCircle (P x) : ℂ) =
        𝔼 x, expPhase (ρ (π x)) 0 * conj (U x) +
          𝔼 x, expPhase (ρ (π x)) 0 * conj ((AddCircle.toCircle (P x) : ℂ) - U x) := by
      rw [← Finset.expect_add_distrib]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [map_sub]
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine norm_expect_le.trans ((Finset.expect_le_expect fun x _ => ?_).trans hPU)
    rw [norm_mul, Complex.norm_conj, expPhase, norm_toCircle, one_mul]
  have h2 : 𝔼 x, expPhase (ρ (π x)) 0 * conj (U x) =
      𝔼 y, expPhase (ρ y) 0 * conj (AddCircle.toCircle (θ (expPhase (ρ y))) : ℂ) :=
    B0182.expect_comp_surjective π hπ
      (fun y => expPhase (ρ y) 0 * conj (AddCircle.toCircle (θ (expPhase (ρ y))) : ℂ))
  have hsurjc : Function.Surjective (AddMonoidHom.compLeft π (Fin (k + 1 + 1))) := fun c => by
    choose s hs using hπ
    exact ⟨fun i => s (c i), funext fun i => hs (c i)⟩
  have h3 : 𝔼 c : Fin (k + 1 + 1) → Fin n → ZMod q,
      ‖(AddCircle.toCircle (alternatingSum (fun w => θ (expPhase w))
        (AffineInvariantFamily.pattern h W c)) : ℂ) - 1‖ =
      𝔼 c : Fin (k + 1 + 1) → G,
      ‖(AddCircle.toCircle (alternatingSum (fun w => θ (expPhase w))
        (AffineInvariantFamily.pattern h W fun i => π (c i))) : ℂ) - 1‖ :=
    (B0182.expect_comp_surjective (AddMonoidHom.compLeft π (Fin (k + 1 + 1))) hsurjc
      (fun c => ‖(AddCircle.toCircle (alternatingSum (fun w => θ (expPhase w))
        (AffineInvariantFamily.pattern h W c)) : ℂ) - 1‖)).symm
  have h4 := (expect_alternatingSum_pattern_comp_le h W (fun w => θ (expPhase w)) π P hP).trans
    (mul_le_mul_of_nonneg_left hPU (by positivity))
  have hQ' := hQ θ
  rw [← h2, h3] at hQ'
  have h5 := mul_le_mul_of_nonneg_left h4 hC0
  have hpow : (2 : ℝ) ^ (k + 2) = 2 ^ (k + 1) * 2 := by ring
  rw [hpow]
  nlinarith

end P0066
