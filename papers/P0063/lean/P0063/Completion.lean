module

public import P0063.Examples
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs

@[expose] public section

noncomputable section

namespace P0063

open B0176

universe u w

section Free

variable {B : Type u} [CommRing B] {X : Type w}

def freeCoeff (p : FreeAlgebra B X) (w : List X) : B :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).coeff (FreeMonoid.ofList w)

theorem freeCoeff_add (p q : FreeAlgebra B X) (w : List X) :
    freeCoeff (p + q) w = freeCoeff p w + freeCoeff q w := by
  simp [freeCoeff, MonoidAlgebra.coeff_add]

theorem freeCoeff_zero (w : List X) : freeCoeff (0 : FreeAlgebra B X) w = 0 := by
  simp [freeCoeff]

theorem freeCoeff_one (w : List X) :
    freeCoeff (1 : FreeAlgebra B X) w = if w.length = 0 then 1 else 0 := by
  classical
  rw [freeCoeff, map_one, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hiff : (1 : FreeMonoid X) = FreeMonoid.ofList w ↔ w.length = 0 := by
    rw [List.length_eq_zero_iff]
    constructor
    · intro h1
      have h2 := congrArg FreeMonoid.toList h1
      rw [FreeMonoid.toList_one, FreeMonoid.toList_ofList] at h2
      exact h2.symm
    · rintro rfl
      rfl
  simp only [hiff]

theorem freeCoeff_mul (p q : FreeAlgebra B X) (w : List X) :
    freeCoeff (p * q) w = ∑ i ∈ Finset.range (w.length + 1),
      freeCoeff p (w.take i) * freeCoeff q (w.drop i) := by
  classical
  unfold freeCoeff
  rw [map_mul, MonoidAlgebra.coeff_mul_antidiag _ _ _
    ((Finset.range (w.length + 1)).image fun i =>
      (FreeMonoid.ofList (w.take i), FreeMonoid.ofList (w.drop i))) ?_]
  · rw [Finset.sum_image]
    intro i hi j hj hij
    have h := congrArg (fun pr : FreeMonoid X × FreeMonoid X => (FreeMonoid.toList pr.1).length)
      hij
    simp only [List.length_take] at h
    have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    omega
  · intro pr
    constructor
    · intro h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      show FreeMonoid.ofList (w.take i) * FreeMonoid.ofList (w.drop i) = FreeMonoid.ofList w
      rw [← FreeMonoid.ofList_append, List.take_append_drop]
    · intro h
      have hw : FreeMonoid.toList pr.1 ++ FreeMonoid.toList pr.2 = w := by
        rw [← FreeMonoid.toList_mul, h]
      refine Finset.mem_image.mpr ⟨(FreeMonoid.toList pr.1).length, Finset.mem_range.mpr ?_, ?_⟩
      · rw [← hw, List.length_append]
        omega
      · rw [← hw, List.take_left, List.drop_left]

def toSeries : FreeAlgebra B X →+* Series B X where
  toFun p := ⟨freeCoeff p⟩
  map_one' := Series.ext fun w => (freeCoeff_one w).trans (Series.coeff_one w).symm
  map_mul' p q := Series.ext fun w => (freeCoeff_mul p q w).trans
    (Series.coeff_mul (⟨freeCoeff p⟩ : Series B X) ⟨freeCoeff q⟩ w).symm
  map_zero' := Series.ext fun w => freeCoeff_zero w
  map_add' p q := Series.ext fun w => freeCoeff_add p q w

theorem coeff_toSeries (p : FreeAlgebra B X) (w : List X) :
    (toSeries p).coeff w = freeCoeff p w := rfl

theorem freeCoeff_sub (p q : FreeAlgebra B X) (w : List X) :
    freeCoeff (p - q) w = freeCoeff p w - freeCoeff q w := by
  rw [← coeff_toSeries, map_sub, Series.coeff_sub]
  rfl

theorem freeCoeff_nil (p : FreeAlgebra B X) :
    freeCoeff p [] = FreeAlgebra.algebraMapInv (R := B) (X := X) p := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, freeCoeff, AlgEquiv.commutes,
      MonoidAlgebra.coe_algebraMap]
    simp [MonoidAlgebra.coeff_single]
  | grade1 x =>
    classical
    show (FreeAlgebra.lift B (fun x => MonoidAlgebra.of B (FreeMonoid X) (FreeMonoid.of x))
      (FreeAlgebra.ι B x)).coeff 1 = FreeAlgebra.lift B (0 : X → B) (FreeAlgebra.ι B x)
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    show (MonoidAlgebra.single (FreeMonoid.of x) (1 : B)).coeff 1 = 0
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [FreeMonoid.of_ne_one]
  | mul a b ha hb =>
    rw [freeCoeff_mul, map_mul, ← ha, ← hb]
    simp
  | add a b ha hb =>
    rw [freeCoeff_add, map_add, ha, hb]

variable (B X) in
def augmentationIdeal : Ideal (FreeAlgebra B X) :=
  RingHom.ker (FreeAlgebra.algebraMapInv (R := B) (X := X))

instance : (augmentationIdeal B X).IsTwoSided :=
  inferInstanceAs (RingHom.ker (FreeAlgebra.algebraMapInv (R := B) (X := X))).IsTwoSided

theorem mem_augmentationIdeal (p : FreeAlgebra B X) :
    p ∈ augmentationIdeal B X ↔ freeCoeff p [] = 0 := by
  rw [freeCoeff_nil]
  exact RingHom.mem_ker

def lowIdeal (n : ℕ) : Ideal (FreeAlgebra B X) where
  carrier := {p | ∀ w : List X, w.length < n → freeCoeff p w = 0}
  add_mem' := by
    intro p q hp hq w hw
    rw [freeCoeff_add, hp w hw, hq w hw, add_zero]
  zero_mem' := fun w _ => freeCoeff_zero w
  smul_mem' := by
    intro c p hp w hw
    rw [smul_eq_mul, freeCoeff_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hp _ (by rw [List.length_drop]; omega), mul_zero]

theorem mem_lowIdeal {n : ℕ} {p : FreeAlgebra B X} :
    p ∈ lowIdeal n ↔ ∀ w : List X, w.length < n → freeCoeff p w = 0 := Iff.rfl

theorem pow_le_lowIdeal (n : ℕ) : augmentationIdeal B X ^ n ≤ lowIdeal n := by
  induction n with
  | zero => exact fun p _ => mem_lowIdeal.mpr fun w hw => absurd hw (Nat.not_lt_zero _)
  | succ n ih =>
    rw [Submodule.pow_succ]
    refine Ideal.mul_le.mpr fun r hr s hs => mem_lowIdeal.mpr fun w hw => ?_
    rw [freeCoeff_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    by_cases hin : i < n
    · rw [mem_lowIdeal.mp (ih hr) _ (by rw [List.length_take]; omega), zero_mul]
    · have hd : w.drop i = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd, (mem_augmentationIdeal s).mp hs, mul_zero]

theorem prod_mem_pow (l : List X) {n : ℕ} (hn : n ≤ l.length) :
    (l.map (FreeAlgebra.ι B)).prod ∈ augmentationIdeal B X ^ n := by
  induction l generalizing n with
  | nil =>
    rw [Nat.le_zero.mp hn, Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | cons x l ih =>
    rcases n with _ | n
    · rw [Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    · rw [List.map_cons, List.prod_cons, Ideal.IsTwoSided.pow_succ]
      refine Ideal.mul_mem_mul ?_ (ih (by simp only [List.length_cons] at hn; omega))
      show FreeAlgebra.lift B (0 : X → B) (FreeAlgebra.ι B x) = 0
      rw [FreeAlgebra.lift_ι_apply]
      rfl

theorem symm_single (m : FreeMonoid X) (c : B) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single m c) =
      c • FreeMonoid.lift (FreeAlgebra.ι B) m := by
  show MonoidAlgebra.lift B (FreeAlgebra B X) (FreeMonoid X) (FreeMonoid.lift (FreeAlgebra.ι B))
    (MonoidAlgebra.single m c) = _
  rw [MonoidAlgebra.lift_single]

theorem mem_pow_of_mem_lowIdeal {n : ℕ} {p : FreeAlgebra B X} (hp : p ∈ lowIdeal n) :
    p ∈ augmentationIdeal B X ^ n := by
  set e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := B) (X := X)
  have hsum : p = ∑ m ∈ (e p).coeff.support, e.symm (MonoidAlgebra.single m ((e p).coeff m)) := by
    conv_lhs => rw [← e.symm_apply_apply p, ← MonoidAlgebra.sum_coeff_single (e p)]
    rw [Finsupp.sum, map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [symm_single, Algebra.smul_def, FreeMonoid.lift_apply]
  refine Ideal.mul_mem_left _ _ (prod_mem_pow _ ?_)
  by_contra hlt
  push Not at hlt
  have h0 := mem_lowIdeal.mp hp (FreeMonoid.toList m) hlt
  exact Finsupp.mem_support_iff.mp hm h0

theorem pow_eq_lowIdeal (n : ℕ) : augmentationIdeal B X ^ n = lowIdeal n :=
  le_antisymm (pow_le_lowIdeal n) fun _ hp => mem_pow_of_mem_lowIdeal hp

theorem mk_eq_mk_iff (n : ℕ) (p q : FreeAlgebra B X) :
    Ideal.Quotient.mk (augmentationIdeal B X ^ n) p = Ideal.Quotient.mk _ q ↔
      ∀ w : List X, w.length < n → freeCoeff p w = freeCoeff q w := by
  rw [Ideal.Quotient.eq, pow_eq_lowIdeal, mem_lowIdeal]
  refine forall_congr' fun w => imp_congr_right fun _ => ?_
  rw [freeCoeff_sub, sub_eq_zero]

def truncCoeff (f : Series B X) (n : ℕ) (m : FreeMonoid X) : B :=
  if (FreeMonoid.toList m).length < n then f.coeff (FreeMonoid.toList m) else 0

theorem truncCoeff_support_finite (f : Series.degreewiseFinite B X) (n : ℕ) :
    (Function.support (truncCoeff f.1 n)).Finite := by
  have hf : ∀ k, {w : List X | w.length = k ∧ f.1.coeff w ≠ 0}.Finite := f.2
  refine ((Set.Finite.biUnion (Finset.range n).finite_toSet fun k _ => hf k).image
    FreeMonoid.ofList).subset ?_
  intro m hm
  rw [Function.mem_support, truncCoeff] at hm
  split_ifs at hm with hlt
  · exact ⟨FreeMonoid.toList m, Set.mem_iUnion₂.mpr
      ⟨_, Finset.mem_coe.mpr (Finset.mem_range.mpr hlt), rfl, hm⟩, rfl⟩
  · exact absurd rfl hm

def truncPoly (f : Series.degreewiseFinite B X) (n : ℕ) : FreeAlgebra B X :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
    (MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (truncCoeff f.1 n)
      (truncCoeff_support_finite f n)))

theorem freeCoeff_truncPoly (f : Series.degreewiseFinite B X) (n : ℕ) (w : List X) :
    freeCoeff (truncPoly f n) w = if w.length < n then f.1.coeff w else 0 := by
  rw [freeCoeff, truncPoly, AlgEquiv.apply_symm_apply]
  rfl

theorem freeCoeff_truncPoly_of_lt (f : Series.degreewiseFinite B X) {n : ℕ} {w : List X}
    (hw : w.length < n) : freeCoeff (truncPoly f n) w = f.1.coeff w := by
  rw [freeCoeff_truncPoly, ite_eq_left hw]

variable (B X) in
def augmentationCompletion :
    Subring ((n : ℕ) → FreeAlgebra B X ⧸ augmentationIdeal B X ^ n) where
  carrier := {x | ∀ n, Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))
    (x (n + 1)) = x n}
  mul_mem' := by
    intro a b ha hb n
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, ha n, hb n]
  one_mem' := by
    intro n
    rw [Pi.one_apply, Pi.one_apply, map_one]
  add_mem' := by
    intro a b ha hb n
    rw [Pi.add_apply, Pi.add_apply, map_add, ha n, hb n]
  zero_mem' := by
    intro n
    rw [Pi.zero_apply, Pi.zero_apply, map_zero]
  neg_mem' := by
    intro a ha n
    rw [Pi.neg_apply, Pi.neg_apply, map_neg, ha n]

theorem truncPoly_mem (f : Series.degreewiseFinite B X) :
    (fun n => Ideal.Quotient.mk (augmentationIdeal B X ^ n) (truncPoly f n)) ∈
      augmentationCompletion B X := by
  intro n
  show Ideal.Quotient.factor _ (Ideal.Quotient.mk _ (truncPoly f (n + 1))) =
    Ideal.Quotient.mk _ (truncPoly f n)
  rw [Ideal.Quotient.factor_mk, mk_eq_mk_iff]
  intro w hw
  rw [freeCoeff_truncPoly_of_lt f (by omega : w.length < n + 1), freeCoeff_truncPoly_of_lt f hw]

def toCompletion : Series.degreewiseFinite B X →+* augmentationCompletion B X where
  toFun f := ⟨_, truncPoly_mem f⟩
  map_one' := by
    refine Subtype.ext (funext fun n => ?_)
    show Ideal.Quotient.mk (augmentationIdeal B X ^ n) (truncPoly 1 n) =
      Ideal.Quotient.mk (augmentationIdeal B X ^ n) 1
    rw [mk_eq_mk_iff]
    intro w hw
    rw [freeCoeff_truncPoly_of_lt _ hw, freeCoeff_one]
    exact Series.coeff_one w
  map_mul' f g := by
    refine Subtype.ext (funext fun n => ?_)
    show Ideal.Quotient.mk (augmentationIdeal B X ^ n) (truncPoly (f * g) n) =
      Ideal.Quotient.mk (augmentationIdeal B X ^ n) (truncPoly f n) *
        Ideal.Quotient.mk (augmentationIdeal B X ^ n) (truncPoly g n)
    rw [← map_mul, mk_eq_mk_iff]
    intro w hw
    rw [freeCoeff_truncPoly_of_lt _ hw, freeCoeff_mul]
    refine (Series.coeff_mul f.1 g.1 w).trans (Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    rw [freeCoeff_truncPoly_of_lt f (by rw [List.length_take]; omega),
      freeCoeff_truncPoly_of_lt g (by rw [List.length_drop]; omega)]
  map_zero' := by
    refine Subtype.ext (funext fun n => ?_)
    show Ideal.Quotient.mk (augmentationIdeal B X ^ n) (truncPoly 0 n) =
      Ideal.Quotient.mk (augmentationIdeal B X ^ n) 0
    rw [mk_eq_mk_iff]
    intro w hw
    rw [freeCoeff_truncPoly_of_lt _ hw, freeCoeff_zero]
    rfl
  map_add' f g := by
    refine Subtype.ext (funext fun n => ?_)
    show Ideal.Quotient.mk (augmentationIdeal B X ^ n) (truncPoly (f + g) n) =
      Ideal.Quotient.mk (augmentationIdeal B X ^ n) (truncPoly f n) +
        Ideal.Quotient.mk (augmentationIdeal B X ^ n) (truncPoly g n)
    rw [← map_add, mk_eq_mk_iff]
    intro w hw
    rw [freeCoeff_truncPoly_of_lt _ hw, freeCoeff_add, freeCoeff_truncPoly_of_lt _ hw,
      freeCoeff_truncPoly_of_lt _ hw]
    rfl

theorem toCompletion_apply (f : Series.degreewiseFinite B X) (n : ℕ) :
    (toCompletion f).1 n = Ideal.Quotient.mk (augmentationIdeal B X ^ n) (truncPoly f n) := rfl

theorem toCompletion_injective :
    Function.Injective (toCompletion : Series.degreewiseFinite B X → _) := by
  intro f g h
  refine Subtype.ext (Series.ext fun w => ?_)
  have h1 := congrArg (fun x : augmentationCompletion B X => x.1 (w.length + 1)) h
  simp only [toCompletion_apply] at h1
  have h2 := (mk_eq_mk_iff _ _ _).mp h1 w (Nat.lt_succ_self _)
  rwa [freeCoeff_truncPoly_of_lt f (Nat.lt_succ_self _),
    freeCoeff_truncPoly_of_lt g (Nat.lt_succ_self _)] at h2

theorem toCompletion_surjective :
    Function.Surjective (toCompletion : Series.degreewiseFinite B X → _) := by
  intro x
  choose p hp using fun n => Ideal.Quotient.mk_surjective (x.1 n)
  have hstep : ∀ n, ∀ w : List X, w.length < n → freeCoeff (p (n + 1)) w = freeCoeff (p n) w := by
    intro n
    refine (mk_eq_mk_iff n _ _).mp ?_
    rw [hp n, ← x.2 n, ← hp (n + 1), Ideal.Quotient.factor_mk]
  have hall : ∀ n k, ∀ w : List X, w.length < n → freeCoeff (p (n + k)) w = freeCoeff (p n) w := by
    intro n k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro w hw
      rw [← add_assoc, hstep (n + k) w (by omega), ih w hw]
  let c : Series B X := ⟨fun w => freeCoeff (p (w.length + 1)) w⟩
  have hc : c ∈ Series.degreewiseFinite B X := by
    intro k
    refine (((FreeAlgebra.equivMonoidAlgebraFreeMonoid (p (k + 1))).coeff.support.finite_toSet
      ).image FreeMonoid.toList).subset ?_
    intro w hw
    have h2 : freeCoeff (p (w.length + 1)) w ≠ 0 := hw.2
    rw [hw.1] at h2
    exact ⟨FreeMonoid.ofList w, Finsupp.mem_support_iff.mpr h2, rfl⟩
  refine ⟨⟨c, hc⟩, Subtype.ext (funext fun n => ?_)⟩
  rw [toCompletion_apply, ← hp n, mk_eq_mk_iff]
  intro w hw
  rw [freeCoeff_truncPoly_of_lt _ hw]
  have h3 := hall (w.length + 1) (n - (w.length + 1)) w (Nat.lt_succ_self _)
  rw [show w.length + 1 + (n - (w.length + 1)) = n by omega] at h3
  exact h3.symm

variable (B X) in
def completionEquiv : Series.degreewiseFinite B X ≃+* augmentationCompletion B X :=
  RingEquiv.ofBijective toCompletion ⟨toCompletion_injective, toCompletion_surjective⟩

theorem cor_augmentation_completion (f : Series.degreewiseFinite B X) (n : ℕ)
    (p : FreeAlgebra B X) :
    Ideal.Quotient.mk (augmentationIdeal B X ^ n) p = (completionEquiv B X f).1 n ↔
      ∀ w : List X, w.length < n →
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).coeff (FreeMonoid.ofList w) = f.1.coeff w := by
  show Ideal.Quotient.mk (augmentationIdeal B X ^ n) p =
    Ideal.Quotient.mk (augmentationIdeal B X ^ n) (truncPoly f n) ↔ _
  rw [mk_eq_mk_iff]
  exact forall_congr' fun w => imp_congr_right fun hw => by
    rw [freeCoeff_truncPoly_of_lt f hw]
    rfl

end Free

section Answers

open scoped Classical in
theorem cor_completion_principal (B : Type u) [CommRing B] [IsDomain B] [IsPrincipalIdealRing B]
    (X : Type w) :
    IsSylvesterDomain (augmentationCompletion B X) ∧
      HasFreeRightKernels (augmentationCompletion B X) ∧
      HasFreeRightKernels (augmentationCompletion B X)ᵐᵒᵖ ∧
      IsRightCoherent (augmentationCompletion B X) ∧
      IsRightCoherent (augmentationCompletion B X)ᵐᵒᵖ ∧
      HasWeakGlobalDimension (augmentationCompletion B X)
        ((if IsField B then 0 else 1) + (if Nonempty X then 1 else 0)) := by
  have h := (thm_principal.{u, u, w, u} B (FractionRing B) (FractionRing B) (RingHom.id _) X).2.1
  have hR : HasFreeRightKernels (augmentationCompletion B X) :=
    HasFreeRightKernels.of_ringEquiv (completionEquiv B X) h.2.1
  have hL : HasFreeRightKernels (augmentationCompletion B X)ᵐᵒᵖ :=
    HasFreeRightKernels.of_ringEquiv (RingEquiv.op (completionEquiv B X)) h.2.2.1
  exact ⟨IsSylvesterDomain.of_ringEquiv (completionEquiv B X) h.1, hR, hL,
    isRightCoherent_of_hasFreeRightKernels hR, isRightCoherent_of_hasFreeRightKernels hL,
    HasWeakGlobalDimension.of_ringEquiv (completionEquiv B X) h.2.2.2.1⟩

theorem cor_completion_bezout (k : Type u) [Field k] :
    let v := HahnSeries.addVal (ℤ ×ₗ ℤ) k
    ValuationRing (integer v) ∧ IsBezout (integer v) ∧
      ¬ IsSylvesterDomain (augmentationCompletion (integer v) Unit) ∧
      ¬ WeakDimensionLETwo (augmentationCompletion (integer v) Unit) ∧
      ¬ IsRightCoherent (augmentationCompletion (integer v) Unit) := by
  intro v
  obtain ⟨hV, hB, -, -, hW, hC, hS⟩ := cor_bezout_counterexample k
  exact ⟨hV, hB, fun h => hS (IsSylvesterDomain.of_ringEquiv (completionEquiv _ Unit).symm h),
    fun h => hW (h.of_ringEquiv (completionEquiv _ Unit).symm),
    fun h => hC (h.of_ringEquiv (completionEquiv _ Unit).symm)⟩

end Answers

end P0063
