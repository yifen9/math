module

public import P0027Minors.Models
public import Mathlib.Algebra.Field.ULift

@[expose] public section

namespace P0027Minors

open B0062.Statements

universe v

theorem cor_rankModels_int (k : Type*) [Field k] [CharZero k]
    (F : Finset (EL 4 (MonoidAlgebra ℤ V))) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (θ : EL 4 (MonoidAlgebra ℤ V) → GL (Fin (4 * m)) k), 0 < m ∧ θ 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin (4 * m)) (Fin (4 * m)) k) -
        (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) *
          (θ h : Matrix (Fin (4 * m)) (Fin (4 * m)) k)).rank : ℝ) ≤ ε * ((4 * m : ℕ) : ℝ)) ∧
      (∀ g ∈ F, g ≠ 1 → sepWeight g * ((4 * m : ℕ) : ℝ) ≤
        (((θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) - 1).rank : ℝ)) ∧
      ∀ g ∈ B0139.Statements.elementaryGenerators ℤ,
        B0034.Statements.minorCount (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) = 20 ^ m ∧
        ∀ I J, B0034.Statements.minor (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) I J ≠ 0 →
          B0034.Statements.minor (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) I J = 1 ∨
            B0034.Statements.minor (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) I J = -1 :=
  rankModels_generatorMinors (Int.castRingHom k) (Int.castRingHom k).injective_int F ε hε

theorem cor_rankModels_zmod (ℓ : ℕ) (hℓ : ℓ.Prime) (k : Type*) [Field k] [CharP k ℓ]
    (F : Finset (EL 4 (MonoidAlgebra (ZMod ℓ) V))) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (θ : EL 4 (MonoidAlgebra (ZMod ℓ) V) → GL (Fin (4 * m)) k), 0 < m ∧ θ 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin (4 * m)) (Fin (4 * m)) k) -
        (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) *
          (θ h : Matrix (Fin (4 * m)) (Fin (4 * m)) k)).rank : ℝ) ≤ ε * ((4 * m : ℕ) : ℝ)) ∧
      (∀ g ∈ F, g ≠ 1 → sepWeight g * ((4 * m : ℕ) : ℝ) ≤
        (((θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) - 1).rank : ℝ)) ∧
      ∀ g ∈ B0139.Statements.elementaryGenerators (ZMod ℓ),
        B0034.Statements.minorCount (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) = 20 ^ m ∧
        ∀ I J, B0034.Statements.minor (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) I J ≠ 0 →
          B0034.Statements.minor (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) I J = 1 ∨
            B0034.Statements.minor (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) I J = -1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  exact rankModels_generatorMinors (ZMod.castHom (dvd_refl ℓ) k) (ZMod.castHom_injective k) F ε hε

theorem logb_two_twenty_div_four_gt_one : 1 < Real.logb 2 20 / 4 := by
  have h16 : Real.logb 2 16 = 4 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have h := Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 16)
    (by norm_num : (16 : ℝ) < 20)
  linarith

theorem cor_exponent (k : Type*) [Field k] (m : ℕ) (hm : 0 < m) (σ : V → Equiv.Perm (Fin m))
    (hσ : σ 1 = 1) (g : EL 4 (MonoidAlgebra ℤ V))
    (hg : g ∈ B0139.Statements.elementaryGenerators ℤ) :
    Real.logb 2 (B0034.Statements.minorCount (B0139.Statements.blockSubstitution k σ
        ((g : GL (Fin 4) (MonoidAlgebra ℤ V)) : Matrix (Fin 4) (Fin 4) (MonoidAlgebra ℤ V)))) /
        (4 * (m : ℝ)) = Real.logb 2 20 / 4 ∧ 1 < Real.logb 2 20 / 4 := by
  refine ⟨?_, logb_two_twenty_div_four_gt_one⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [(B0139.elementaryGenerators_minors k m σ hσ g hg).1]
  push_cast
  rw [Real.logb_pow, mul_comm 4 (m : ℝ), mul_div_mul_left _ _ hm']

theorem tolerance_le {R : Type*} [CommRing R] [Nontrivial R] (k : Type v) [Field k]
    (f : R →+* k) (hf : Function.Injective f) (F : Finset (EL 4 (MonoidAlgebra R V))) (η : ℝ)
    (hη : 0 < η)
    (hF : ∀ (k : Type v) [Field k] (n : ℕ) (θ : EL 4 (MonoidAlgebra R V) → GL (Fin n) k),
      0 < n → θ 1 = 1 →
      (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
        (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤ η * n) →
      (∀ g ∈ F, g ≠ 1 → sepWeight g * n ≤ (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ)) →
      ∃ s ∈ B0139.Statements.elementaryGenerators R, (1 + η) * n ≤
        Real.logb 2 (B0034.Statements.minorCount (θ s : Matrix (Fin n) (Fin n) k))) :
    η ≤ Real.logb 2 20 / 4 - 1 := by
  obtain ⟨m, θ, hm, hθ1, hdef, hsep, hgen⟩ := rankModels_generatorMinors f hf F η hη
  obtain ⟨s, hs, hlog⟩ := hF k (4 * m) θ (by omega) hθ1 hdef hsep
  rw [(hgen s hs).1] at hlog
  push_cast at hlog
  rw [Real.logb_pow] at hlog
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_contra hc
  have h1 := mul_lt_mul_of_pos_right (not_le.mp hc) hm'
  linarith

theorem cor_tolerance_int (F : Finset (EL 4 (MonoidAlgebra ℤ V))) (η : ℝ) (hη : 0 < η)
    (hF : ∀ (k : Type v) [Field k] (n : ℕ) (θ : EL 4 (MonoidAlgebra ℤ V) → GL (Fin n) k),
      0 < n → θ 1 = 1 →
      (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
        (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤ η * n) →
      (∀ g ∈ F, g ≠ 1 → sepWeight g * n ≤ (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ)) →
      ∃ s ∈ B0139.Statements.elementaryGenerators ℤ, (1 + η) * n ≤
        Real.logb 2 (B0034.Statements.minorCount (θ s : Matrix (Fin n) (Fin n) k))) :
    0 < η ∧ η ≤ Real.logb 2 20 / 4 - 1 := by
  let f : ℤ →+* ULift.{v} ℚ := (ULift.ringEquiv.symm : ℚ ≃+* ULift.{v} ℚ).toRingHom.comp
    (Int.castRingHom ℚ)
  have hf : Function.Injective f :=
    (ULift.ringEquiv.symm : ℚ ≃+* ULift.{v} ℚ).injective.comp (Int.castRingHom ℚ).injective_int
  exact ⟨hη, tolerance_le (ULift.{v} ℚ) f hf F η hη hF⟩

theorem cor_tolerance_zmod (ℓ : ℕ) (hℓ : ℓ.Prime) (F : Finset (EL 4 (MonoidAlgebra (ZMod ℓ) V)))
    (η : ℝ) (hη : 0 < η)
    (hF : ∀ (k : Type v) [Field k] (n : ℕ)
      (θ : EL 4 (MonoidAlgebra (ZMod ℓ) V) → GL (Fin n) k), 0 < n → θ 1 = 1 →
      (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
        (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤ η * n) →
      (∀ g ∈ F, g ≠ 1 → sepWeight g * n ≤ (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ)) →
      ∃ s ∈ B0139.Statements.elementaryGenerators (ZMod ℓ), (1 + η) * n ≤
        Real.logb 2 (B0034.Statements.minorCount (θ s : Matrix (Fin n) (Fin n) k))) :
    0 < η ∧ η ≤ Real.logb 2 20 / 4 - 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let f : ZMod ℓ →+* ULift.{v} (ZMod ℓ) :=
    (ULift.ringEquiv.symm : ZMod ℓ ≃+* ULift.{v} (ZMod ℓ)).toRingHom
  have hf : Function.Injective f := (ULift.ringEquiv.symm : ZMod ℓ ≃+* ULift.{v} (ZMod ℓ)).injective
  exact ⟨hη, tolerance_le (ULift.{v} (ZMod ℓ)) f hf F η hη hF⟩

end P0027Minors
