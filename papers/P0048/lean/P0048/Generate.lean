module

public import P0048.Kazhdan
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

namespace P0048

open GroupApproximation

universe u

noncomputable section

section Permute

variable {α : Type u}

theorem memℓp_comp_equiv (e : α ≃ α) (f : lp (fun _ : α => ℝ) 2) :
    Memℓp (fun i => f (e i)) 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  have hf := (memℓp_gen_iff hp).1 (lp.memℓp f)
  exact (e.summable_iff (f := fun i => ‖f i‖ ^ (2 : ENNReal).toReal)).2 hf

def lpPermute (e : α ≃ α) : lp (fun _ : α => ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : α => ℝ) 2 :=
  LinearEquiv.isometryOfInner
    { toFun := fun f => ⟨fun i => f (e i), memℓp_comp_equiv e f⟩
      invFun := fun f => ⟨fun i => f (e.symm i), memℓp_comp_equiv e.symm f⟩
      map_add' := fun f g => lp.ext rfl
      map_smul' := fun c f => lp.ext rfl
      left_inv := fun f => lp.ext (funext fun i => congrArg (⇑f) (e.apply_symm_apply i))
      right_inv := fun f => lp.ext (funext fun i => congrArg (⇑f) (e.symm_apply_apply i)) }
    (fun f g => by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      exact e.tsum_eq (fun i => inner ℝ (f i) (g i)))

theorem lpPermute_apply (e : α ≃ α) (f : lp (fun _ : α => ℝ) 2) (i : α) :
    lpPermute e f i = f (e i) := rfl

end Permute

section Quotient

variable {G : Type u} [Group G]

def quotientRep (H : Subgroup G) :
    G →* (lp (fun _ : G ⧸ H => ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : G ⧸ H => ℝ) 2) where
  toFun g := lpPermute (MulAction.toPerm g⁻¹)
  map_one' := by
    refine LinearIsometryEquiv.ext fun f => lp.ext (funext fun c => ?_)
    show f ((1 : G)⁻¹ • c) = f c
    rw [inv_one, one_smul]
  map_mul' a b := by
    refine LinearIsometryEquiv.ext fun f => lp.ext (funext fun c => ?_)
    show f ((a * b)⁻¹ • c) = f (b⁻¹ • a⁻¹ • c)
    rw [mul_inv_rev, mul_smul]

theorem quotientRep_apply (H : Subgroup G) (g : G) (f : lp (fun _ : G ⧸ H => ℝ) 2)
    (c : G ⧸ H) : quotientRep H g f c = f (g⁻¹ • c) := rfl

theorem smul_coe_one_eq_iff (H : Subgroup G) (g : G) :
    g • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H := by
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one,
    inv_mem_iff]

theorem closure_eq_top_of_isKazhdanPair {Q : Finset G} {α : ℝ}
    (hQ : GroupApproximation.IsKazhdanPair.{u, u} G Q α) :
    Subgroup.closure (Q : Set G) = ⊤ := by
  classical
  have hx : ∀ q ∈ Q, quotientRep (Subgroup.closure (Q : Set G)) q
      (lp.single 2 ((1 : G) : G ⧸ Subgroup.closure (Q : Set G)) 1) =
      lp.single 2 ((1 : G) : G ⧸ Subgroup.closure (Q : Set G)) 1 := by
    intro q hq
    have hqH : q ∈ Subgroup.closure (Q : Set G) := Subgroup.subset_closure hq
    have key : ∀ c : G ⧸ Subgroup.closure (Q : Set G),
        q⁻¹ • c = ((1 : G) : G ⧸ Subgroup.closure (Q : Set G)) ↔
          c = ((1 : G) : G ⧸ Subgroup.closure (Q : Set G)) := by
      intro c
      constructor
      · intro hc
        calc c = q • q⁻¹ • c := (smul_inv_smul q c).symm
          _ = ((1 : G) : G ⧸ Subgroup.closure (Q : Set G)) := by
            rw [hc]
            exact (smul_coe_one_eq_iff _ q).2 hqH
      · rintro rfl
        exact (smul_coe_one_eq_iff _ q⁻¹).2 (Subgroup.inv_mem _ hqH)
    refine lp.ext (funext fun c => ?_)
    rw [quotientRep_apply, lp.single_apply, lp.single_apply]
    by_cases hc : c = ((1 : G) : G ⧸ Subgroup.closure (Q : Set G))
    · rw [hc, (key _).2 rfl]
    · rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne (fun h => hc ((key c).1 h))]
  have hfix := fixed_of_kazhdan hQ (quotientRep (Subgroup.closure (Q : Set G))) _ hx
  rw [eq_top_iff]
  intro g _
  have e : quotientRep (Subgroup.closure (Q : Set G)) g⁻¹
      (lp.single 2 ((1 : G) : G ⧸ Subgroup.closure (Q : Set G)) 1)
        ((1 : G) : G ⧸ Subgroup.closure (Q : Set G)) =
      lp.single (E := fun _ : G ⧸ Subgroup.closure (Q : Set G) => ℝ) 2
        ((1 : G) : G ⧸ Subgroup.closure (Q : Set G)) 1
        ((1 : G) : G ⧸ Subgroup.closure (Q : Set G)) := by
    rw [hfix g⁻¹]
  rw [quotientRep_apply, inv_inv, lp.single_apply, lp.single_apply, Pi.single_eq_same] at e
  by_contra hg
  rw [Pi.single_eq_of_ne (fun h => hg ((smul_coe_one_eq_iff _ g).1 h))] at e
  exact zero_ne_one e

end Quotient

end

end P0048
