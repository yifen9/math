module

public import P0052.Basic

@[expose] public section

namespace P0052

open B0163.Statements Matrix Module

theorem mulVec_injective_units {k : Type*} [Field k] {d : ℕ} (A : GL (Fin d) k)
    {u w : Fin d → k}
    (h : (A : Matrix (Fin d) (Fin d) k) *ᵥ u = (A : Matrix (Fin d) (Fin d) k) *ᵥ w) : u = w := by
  have e : ∀ t : Fin d → k,
      ((A⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *ᵥ ((A : Matrix (Fin d) (Fin d) k) *ᵥ t)
        = t := fun t => by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rw [← e u, h, e w]

theorem cor_finite_group (k : Type*) [Field k] (G : Type*) [Group G] [Finite G] :
    LinearRankStable k G (Nat.card G ^ 2) := by
  classical
  intro d r f hf
  have : Fintype G := Fintype.ofFinite G
  let E : G × G → (Fin d → k) →ₗ[k] (Fin d → k) := fun p =>
    ((f (p.1 * p.2) : Matrix (Fin d) (Fin d) k) - f p.1 * f p.2).mulVecLin
  let K : Submodule k (Fin d → k) := LinearMap.ker (LinearMap.pi E)
  have hK : ∀ v, v ∈ K ↔ ∀ x y, (f (x * y) : Matrix (Fin d) (Fin d) k) *ᵥ v =
      (f x : Matrix (Fin d) (Fin d) k) *ᵥ ((f y : Matrix (Fin d) (Fin d) k) *ᵥ v) := by
    intro v
    simp only [K, E, LinearMap.mem_ker, funext_iff, LinearMap.pi_apply, Pi.zero_apply,
      Matrix.mulVecLin_apply, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero,
      Prod.forall]
  have hinv : ∀ z, ∀ v ∈ K, (f z : Matrix (Fin d) (Fin d) k) *ᵥ v ∈ K := by
    intro z v hv
    rw [hK] at hv ⊢
    intro x y
    rw [← hv (x * y) z, ← hv y z, ← hv x (y * z), mul_assoc]
  have hone : ∀ v ∈ K, (f 1 : Matrix (Fin d) (Fin d) k) *ᵥ v = v := fun v hv =>
    mulVec_injective_units (f 1) (by rw [← (hK v).1 hv 1 1, one_mul])
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K
  let φ : G → (K →ₗ[k] (Fin d → k)) := fun x =>
    (f x : Matrix (Fin d) (Fin d) k).mulVecLin ∘ₗ K.subtype
  let ρ' : G → Module.End k (Fin d → k) := fun x => LinearMap.ofIsCompl hC (φ x) C.subtype
  have hρK : ∀ x, ∀ v ∈ K, ρ' x v = (f x : Matrix (Fin d) (Fin d) k) *ᵥ v := fun x v hv =>
    LinearMap.ofIsCompl_apply_left hC (u := ⟨v, hv⟩)
  have hρC : ∀ x, ∀ v ∈ C, ρ' x v = v := fun x v hv =>
    LinearMap.ofIsCompl_apply_right hC (v := ⟨v, hv⟩)
  let ρ : G →* Module.End k (Fin d → k) :=
    { toFun := ρ'
      map_one' := LinearMap.ofIsCompl_eq hC
        (fun u => by
          show (f 1 : Matrix (Fin d) (Fin d) k) *ᵥ (u : Fin d → k) = u
          exact hone u u.2)
        fun _ => rfl
      map_mul' := fun x y => LinearMap.ofIsCompl_eq hC
        (fun u => by
          show (f (x * y) : Matrix (Fin d) (Fin d) k) *ᵥ (u : Fin d → k) = ρ' x (ρ' y u)
          rw [hρK y u u.2, hρK x _ (hinv y u u.2)]
          exact (hK u).1 u.2 x y)
        fun u => by
          show (u : Fin d → k) = ρ' x (ρ' y u)
          rw [hρC y u u.2, hρC x u u.2] }
  refine ⟨endHomToGL ρ, fun x => ?_⟩
  rw [rank_sub_endHomToGL]
  have h := B0163.finrank_range_le_of_eq_zero (ρ x - (f x : Matrix (Fin d) (Fin d) k).mulVecLin) K
    fun v hv => by
      rw [LinearMap.sub_apply, sub_eq_zero, Matrix.mulVecLin_apply]
      exact hρK x v hv
  rw [Module.finrank_fin_fun] at h
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi E)
  have h2 := B0163.finrank_range_pi_le E
  have h3 : ∑ p : G × G, finrank k (LinearMap.range (E p)) ≤ ∑ _p : G × G, r :=
    Finset.sum_le_sum fun p _ => hf p.1 p.2
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
    ← Nat.card_eq_fintype_card] at h3
  rw [Module.finrank_fin_fun] at h1
  have h4 : finrank k K = finrank k (LinearMap.ker (LinearMap.pi E)) := rfl
  rw [sq]
  generalize Nat.card G * Nat.card G * r = X at h3 ⊢
  omega

end P0052
