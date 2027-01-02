module

public import P0076.Theorems

@[expose] public section

noncomputable section

namespace P0076

open B0199 B0199.Cyclic B0198.Arithmetic B0198.Twists NumberField Filter Topology

structure ReducedCurve (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] where
  jacobian : CyclicRealization p F L
  Pts : Type
  [ptsAction : MulAction Gal(L/F) Pts]
  Pic₁ : Type
  [torsor₁ : AddTorsor jacobian.Geo Pic₁]
  [action₁ : MulAction Gal(L/F) Pic₁]
  abel : Pts → Pic₁

attribute [instance] ReducedCurve.ptsAction ReducedCurve.torsor₁ ReducedCurve.action₁

namespace ReducedCurve

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L] (X : ReducedCurve p F L)

def AbelJacobi : Prop :=
  Function.Injective X.abel ∧ (∀ (g : Gal(L/F)) x, X.abel (g • x) = g • X.abel x) ∧
  (∀ (g : Gal(L/F)) (a : X.jacobian.Geo) (y : X.Pic₁), g • (a +ᵥ y) = (g • a) +ᵥ g • y) ∧
  ∀ x : X.Pts, IsOpen (MulAction.stabilizer Gal(L/F) x : Set Gal(L/F))

def base (p : ℕ) [Fact p.Prime] : Fin p := ⟨0, (Fact.out : p.Prime).pos⟩

def single (a : X.jacobian.Geo) : Fin p → X.jacobian.Geo := Pi.single (base p) a

def sigma (b : X.Pic₁) (y : Fin p → X.Pic₁) : X.jacobian.Geo := ∑ i, (y i -ᵥ b)

theorem sum_vsub_eq (b : X.Pic₁) (y z : Fin p → X.Pic₁) :
    ∑ i, (y i -ᵥ z i) = X.sigma b y - X.sigma b z := by
  unfold sigma
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (vsub_sub_vsub_cancel_right _ _ _).symm

theorem rel_iff (b : X.Pic₁) (y z : Fin p → X.Pic₁) :
    ∑ i, (y i -ᵥ z i) = 0 ↔ X.sigma b y = X.sigma b z := by
  rw [X.sum_vsub_eq b, sub_eq_zero]

theorem sigma_vadd (b : X.Pic₁) (c : Fin p → X.jacobian.Geo) (y : Fin p → X.Pic₁) :
    X.sigma b (fun i => c i +ᵥ y i) = ∑ i, c i + X.sigma b y := by
  unfold sigma
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => vadd_vsub_assoc _ _ _

theorem sum_single (a : X.jacobian.Geo) : ∑ i, X.single a i = a := by
  simp [single, Pi.single_apply]

theorem sigma_single (b : X.Pic₁) (a : X.jacobian.Geo) (y : Fin p → X.Pic₁) :
    X.sigma b (fun i => X.single a i +ᵥ y i) = a + X.sigma b y := by
  rw [X.sigma_vadd, X.sum_single]

def sumSetoid : Setoid (Fin p → X.Pic₁) where
  r y z := ∑ i, (y i -ᵥ z i) = 0
  iseqv := by
    refine ⟨fun y => ?_, fun {y z} h => ?_, fun {y z w} h1 h2 => ?_⟩
    · show ∑ i, (y i -ᵥ y i) = 0
      simp
    · have h' : ∑ i, (y i -ᵥ z i) = 0 := h
      show ∑ i, (z i -ᵥ y i) = 0
      rw [X.rel_iff (Classical.arbitrary _)] at h' ⊢
      exact h'.symm
    · have h1' : ∑ i, (y i -ᵥ z i) = 0 := h1
      have h2' : ∑ i, (z i -ᵥ w i) = 0 := h2
      show ∑ i, (y i -ᵥ w i) = 0
      rw [X.rel_iff (Classical.arbitrary _)] at h1' h2' ⊢
      exact h1'.trans h2'

def PicP : Type := Quotient X.sumSetoid

theorem mk_eq_mk (b : X.Pic₁) {y z : Fin p → X.Pic₁} (h : X.sigma b y = X.sigma b z) :
    (Quotient.mk X.sumSetoid y : X.PicP) = Quotient.mk X.sumSetoid z :=
  Quotient.sound ((X.rel_iff b y z).mpr h)

def vaddP (a : X.jacobian.Geo) : X.PicP → X.PicP :=
  Quotient.map (fun y i => X.single a i +ᵥ y i) fun y z h => by
    have h' : ∑ i, (y i -ᵥ z i) = 0 := h
    show ∑ i, ((X.single a i +ᵥ y i) -ᵥ (X.single a i +ᵥ z i)) = 0
    simp only [vadd_vsub_vadd_cancel_left]
    exact h'

def vsubP : X.PicP → X.PicP → X.jacobian.Geo :=
  Quotient.lift₂ (fun y z => ∑ i, (y i -ᵥ z i)) fun y₁ z₁ y₂ z₂ h₁ h₂ => by
    have e₁ := (X.rel_iff (Classical.arbitrary _) y₁ y₂).mp h₁
    have e₂ := (X.rel_iff (Classical.arbitrary _) z₁ z₂).mp h₂
    show ∑ i, (y₁ i -ᵥ z₁ i) = ∑ i, (y₂ i -ᵥ z₂ i)
    rw [X.sum_vsub_eq (Classical.arbitrary _), X.sum_vsub_eq (Classical.arbitrary _), e₁, e₂]

instance instAddTorsorPicP : AddTorsor X.jacobian.Geo X.PicP where
  vadd := X.vaddP
  zero_vadd q := Quotient.inductionOn q fun y =>
    X.mk_eq_mk (y (base p)) (y := fun i => X.single 0 i +ᵥ y i) (z := y)
      (by rw [X.sigma_single, zero_add])
  add_vadd a b q := Quotient.inductionOn q fun y =>
    X.mk_eq_mk (y (base p)) (y := fun i => X.single (a + b) i +ᵥ y i)
      (z := fun i => X.single a i +ᵥ (X.single b i +ᵥ y i))
      (by rw [X.sigma_single, X.sigma_single, X.sigma_single, add_assoc])
  vsub := X.vsubP
  nonempty := ⟨Quotient.mk X.sumSetoid fun _ => Classical.arbitrary _⟩
  vsub_vadd' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun y z =>
    X.mk_eq_mk (z (base p)) (y := fun i => X.single (∑ j, (y j -ᵥ z j)) i +ᵥ z i)
      (z := y) (by rw [X.sigma_single, X.sum_vsub_eq (z (base p)), sub_add_cancel])
  vadd_vsub' a q := Quotient.inductionOn q fun y => by
    show ∑ i, ((X.single a i +ᵥ y i) -ᵥ y i) = a
    simp only [vadd_vsub]
    exact X.sum_single a

theorem smul_vsub_of (hX : X.AbelJacobi) (g : Gal(L/F)) (y z : X.Pic₁) :
    g • (y -ᵥ z) = g • y -ᵥ g • z := by
  have h := hX.2.2.1 g (y -ᵥ z) z
  rw [vsub_vadd] at h
  rw [h, vadd_vsub]

def smulP (hX : X.AbelJacobi) (g : Gal(L/F)) : X.PicP → X.PicP :=
  Quotient.map (fun y i => g • y i) fun y z h => by
    have h' : ∑ i, (y i -ᵥ z i) = 0 := h
    show ∑ i, (g • y i -ᵥ g • z i) = 0
    rw [Finset.sum_congr rfl fun i _ => (X.smul_vsub_of hX g (y i) (z i)).symm, ← Finset.smul_sum,
      h', smul_zero]

@[instance_reducible] def mulActionPicP (hX : X.AbelJacobi) : MulAction Gal(L/F) X.PicP where
  smul := X.smulP hX
  one_smul q := Quotient.inductionOn q fun y => by
    show Quotient.mk X.sumSetoid (fun i => (1 : Gal(L/F)) • y i) = Quotient.mk X.sumSetoid y
    simp only [one_smul]
  mul_smul g h q := Quotient.inductionOn q fun y => by
    show Quotient.mk X.sumSetoid (fun i => (g * h) • y i) =
      Quotient.mk X.sumSetoid (fun i => g • h • y i)
    simp only [mul_smul]

def complete (hX : X.AbelJacobi) : CurveRealization p F L where
  jacobian := X.jacobian
  Pts := X.Pts
  ptsAction := X.ptsAction
  Pic₁ := X.Pic₁
  Picₚ := X.PicP
  torsor₁ := X.torsor₁
  torsorₚ := X.instAddTorsorPicP
  action₁ := X.action₁
  actionₚ := X.mulActionPicP hX
  abel := X.abel
  sum := fun y => Quotient.mk X.sumSetoid y

theorem smul_single (g : Gal(L/F)) (a : X.jacobian.Geo) (i : Fin p) :
    g • X.single a i = X.single (g • a) i := by
  unfold single
  rcases eq_or_ne i (base p) with rfl | hi
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, smul_zero]

theorem abelJacobi_complete (hX : X.AbelJacobi) : AbelJacobiP (X.complete hX) := by
  refine ⟨hX.1, hX.2.1, hX.2.2.1, fun (g : Gal(L/F)) (a : X.jacobian.Geo) q => ?_, fun g y => rfl,
    fun σ (y : Fin p → X.Pic₁) => ?_, fun (a : Fin p → X.jacobian.Geo) (y : Fin p → X.Pic₁) => ?_,
    hX.2.2.2⟩
  · refine Quotient.inductionOn (s := X.sumSetoid) q fun y => ?_
    show Quotient.mk X.sumSetoid (fun i => g • (X.single a i +ᵥ y i)) =
      Quotient.mk X.sumSetoid (fun i => X.single (g • a) i +ᵥ g • y i)
    congr 1
    funext i
    rw [hX.2.2.1, X.smul_single]
  · exact X.mk_eq_mk (y (base p)) (y := y ∘ σ) (z := y)
      (Equiv.sum_comp σ (fun i => y i -ᵥ y (base p)))
  · exact X.mk_eq_mk (y (base p)) (y := fun i => a i +ᵥ y i)
      (z := fun i => X.single (∑ i, a i) i +ᵥ y i) (by rw [X.sigma_single, X.sigma_vadd])

end ReducedCurve

theorem reduced_stability_self_dual (𝒜 : CyclicRealizationClass) (𝒞 : CurveRealizationClass)
    (hE : StabilityHypotheses 𝒜 𝒞) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (F L : Type) [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L] (k l : ℕ)
    (A : Fin k → CyclicRealization p F L) (X : Fin l → ReducedCurve p F L)
    (hA : ∀ i, A i ∈ 𝒜 p F L) (hS : ∀ i, (A i).SelfDualConstituents)
    (hX : ∀ j, (X j).jacobian ∈ 𝒜 p F L ∧ (X j).AbelJacobi)
    (hSX : ∀ j, (X j).jacobian.SelfDualConstituents) :
    Tendsto (fieldMass p F L fun B => (∀ i, (A i).pointsOver B = (A i).pointsOver ⊥ ∧
      (A i).corank B = (A i).corank ⊥) ∧
      ∀ j, {x : (X j).Pts | ∀ g ∈ B.fixingSubgroup, g • x = x} = {x | ∀ g : Gal(L/F), g • x = x})
      atTop (𝓝 1) := by
  have hE' : StabilityHypotheses 𝒜 (fun p _ F L _ _ _ _ _ =>
      {Y : CurveRealization p F L | Y.jacobian ∈ 𝒜 p F L ∧ AbelJacobiP Y}) :=
    { hE with abelJacobi := fun _ _ _ _ _ _ _ _ _ _ hY => hY }
  exact thm_diophantine_stability.1 𝒜 _ hE' p hp2 F L k l A (fun j => (X j).complete (hX j).2)
    hA hS (fun j => ⟨(hX j).1, (X j).abelJacobi_complete (hX j).2⟩) hSX

theorem reduced_stability_general (𝒜 : CyclicRealizationClass) (𝒞 : CurveRealizationClass)
    (hE : GeneralStabilityHypotheses 𝒜 𝒞) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (F L : Type)
    [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L] (k l : ℕ)
    (A : Fin k → CyclicRealization p F L) (X : Fin l → ReducedCurve p F L)
    (hA : ∀ i, A i ∈ 𝒜 p F L) (hX : ∀ j, (X j).jacobian ∈ 𝒜 p F L ∧ (X j).AbelJacobi) :
    Tendsto (fieldMass p F L fun B => (∀ i, (A i).pointsOver B = (A i).pointsOver ⊥ ∧
      (A i).corank B = (A i).corank ⊥) ∧
      ∀ j, {x : (X j).Pts | ∀ g ∈ B.fixingSubgroup, g • x = x} = {x | ∀ g : Gal(L/F), g • x = x})
      atTop (𝓝 1) := by
  have hE' : GeneralStabilityHypotheses 𝒜 (fun p _ F L _ _ _ _ _ =>
      {Y : CurveRealization p F L | Y.jacobian ∈ 𝒜 p F L ∧ AbelJacobiP Y}) :=
    { hE with abelJacobi := fun _ _ _ _ _ _ _ _ _ _ hY => hY }
  exact thm_diophantine_stability.2 𝒜 _ hE' p hp2 F L k l A (fun j => (X j).complete (hX j).2)
    hA (fun j => ⟨(hX j).1, (X j).abelJacobi_complete (hX j).2⟩)

end P0076
