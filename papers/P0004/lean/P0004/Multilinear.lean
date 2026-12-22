module

public import B0014.Anf
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

namespace P0004

open B0014 B0014.Statements MvPolynomial

variable {n : ℕ}

noncomputable def evalHom : MvPolynomial (Fin n) (ZMod 2) →+* BoolFun n :=
  RingHom.pi fun x => MvPolynomial.eval fun i => if x i then 1 else 0

def IsMultilinear (P : MvPolynomial (Fin n) (ZMod 2)) : Prop := ∀ s ∈ P.support, ∀ i, s i ≤ 1

noncomputable def indic (A : Finset (Fin n)) : Fin n →₀ ℕ := ∑ i ∈ A, Finsupp.single i 1

noncomputable def monoPoly (A : Finset (Fin n)) : MvPolynomial (Fin n) (ZMod 2) := ∏ i ∈ A, X i

noncomputable def polyOf (c : Finset (Fin n) → ZMod 2) : MvPolynomial (Fin n) (ZMod 2) :=
  ∑ A, C (c A) * monoPoly A

noncomputable def anfPoly (f : BoolFun n) : MvPolynomial (Fin n) (ZMod 2) := polyOf (anfCoeff f)

theorem evalHom_apply (P : MvPolynomial (Fin n) (ZMod 2)) (x : Point n) :
    evalHom P x = MvPolynomial.eval (fun i => if x i then 1 else 0) P := rfl

theorem evalHom_monoPoly (A : Finset (Fin n)) : evalHom (monoPoly A) = mono A := by
  funext x
  rw [evalHom_apply, monoPoly, map_prod]
  simp only [MvPolynomial.eval_X]
  unfold mono
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => by simp [h i hi]
  · obtain ⟨i, hi, hx⟩ : ∃ i ∈ A, ¬ x i = true := by
      by_contra h'
      exact h fun i hi => by_contra fun hn => h' ⟨i, hi, hn⟩
    exact Finset.prod_eq_zero hi (by simp [hx])

theorem evalHom_C_mul (a : ZMod 2) (P : MvPolynomial (Fin n) (ZMod 2)) :
    evalHom (C a * P) = a • evalHom P := by
  funext x
  rw [evalHom_apply, map_mul, MvPolynomial.eval_C, Pi.smul_apply, smul_eq_mul, evalHom_apply]

theorem evalHom_polyOf (c : Finset (Fin n) → ZMod 2) :
    evalHom (polyOf c) = ∑ A, c A • mono A := by
  rw [polyOf, map_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [evalHom_C_mul, evalHom_monoPoly]

theorem indic_apply (A : Finset (Fin n)) (j : Fin n) : indic A j = if j ∈ A then 1 else 0 := by
  unfold indic
  rw [Finset.sum_apply']
  simp [Finsupp.single_apply]

theorem indic_injective : Function.Injective (indic (n := n)) := by
  intro A B h
  ext j
  have h1 := congrArg (fun s => s j) h
  simp only [indic_apply] at h1
  by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> simp_all

theorem indic_support (A : Finset (Fin n)) : (indic A).support = A := by
  ext j
  rw [Finsupp.mem_support_iff, indic_apply]
  split_ifs with h <;> simp [h]

theorem indic_sum (A : Finset (Fin n)) : ((indic A).sum fun _ e => e) = A.card := by
  rw [Finsupp.sum, indic_support, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun j hj => by rw [indic_apply, ite_eq_left hj]

theorem monoPoly_eq (A : Finset (Fin n)) : monoPoly A = monomial (indic A) 1 := by
  unfold monoPoly indic
  rw [MvPolynomial.monomial_sum_one]
  rfl

theorem coeff_polyOf (c : Finset (Fin n) → ZMod 2) (s : Fin n →₀ ℕ) :
    (polyOf c).coeff s = ∑ A, if indic A = s then c A else 0 := by
  unfold polyOf
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [MvPolynomial.coeff_C_mul, monoPoly_eq, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

theorem coeff_polyOf_indic (c : Finset (Fin n) → ZMod 2) (B : Finset (Fin n)) :
    (polyOf c).coeff (indic B) = c B := by
  rw [coeff_polyOf]
  have h : ∀ A, (if indic A = indic B then c A else 0) = if A = B then c A else 0 := by
    intro A
    simp only [indic_injective.eq_iff]
  rw [Finset.sum_congr rfl fun A _ => h A, Finset.sum_ite_eq' Finset.univ B]
  simp

theorem exists_indic_of_mem_support {c : Finset (Fin n) → ZMod 2} {s : Fin n →₀ ℕ}
    (hs : s ∈ (polyOf c).support) : ∃ A, indic A = s ∧ c A ≠ 0 := by
  rw [MvPolynomial.mem_support_iff, coeff_polyOf] at hs
  by_contra h
  apply hs
  refine Finset.sum_eq_zero fun A _ => ?_
  split_ifs with hA
  · by_contra hc
    exact h ⟨A, hA, hc⟩
  · rfl

theorem isMultilinear_polyOf (c : Finset (Fin n) → ZMod 2) : IsMultilinear (polyOf c) := by
  intro s hs i
  obtain ⟨A, rfl, -⟩ := exists_indic_of_mem_support hs
  rw [indic_apply]
  split_ifs <;> omega

theorem eq_indic_of_le_one {s : Fin n →₀ ℕ} (hs : ∀ i, s i ≤ 1) : s = indic s.support := by
  ext i
  rw [indic_apply]
  have h1 := hs i
  by_cases h : i ∈ s.support
  · rw [ite_eq_left h]
    have h2 := Finsupp.mem_support_iff.1 h
    omega
  · rw [ite_eq_right h]
    exact Finsupp.notMem_support_iff.1 h

theorem eq_polyOf_of_multilinear {P : MvPolynomial (Fin n) (ZMod 2)} (hP : IsMultilinear P) :
    P = polyOf fun A => P.coeff (indic A) := by
  ext s
  rw [coeff_polyOf]
  by_cases hs : s ∈ P.support
  · have e := eq_indic_of_le_one (hP s hs)
    have h : ∀ A, (if indic A = s then P.coeff (indic A) else 0) =
        if A = s.support then P.coeff s else 0 := by
      intro A
      by_cases hA : A = s.support
      · rw [ite_eq_left hA, ite_eq_left (show indic A = s by rw [hA, ← e]), hA, ← e]
      · rw [ite_eq_right hA, ite_eq_right]
        intro h'
        apply hA
        apply indic_injective
        rw [h', ← e]
    rw [Finset.sum_congr rfl fun A _ => h A, Finset.sum_ite_eq' Finset.univ s.support]
    simp
  · rw [MvPolynomial.notMem_support_iff.1 hs]
    symm
    refine Finset.sum_eq_zero fun A _ => ?_
    split_ifs with hA
    · rw [hA]
      exact MvPolynomial.notMem_support_iff.1 hs
    · rfl

theorem multilinear_unique {P : MvPolynomial (Fin n) (ZMod 2)} (hP : IsMultilinear P)
    {f : BoolFun n} (hf : evalHom P = f) : P = anfPoly f := by
  have e := eq_polyOf_of_multilinear hP
  have h1 := congrArg evalHom e
  rw [evalHom_polyOf] at h1
  have hc : ∀ A, P.coeff (indic A) = anfCoeff f A := by
    intro A
    rw [← hf, h1, anfCoeff_sum_smul_mono]
  rw [e, anfPoly]
  congr 1
  funext A
  exact hc A

theorem totalDegree_polyOf (c : Finset (Fin n) → ZMod 2) :
    (polyOf c).totalDegree =
      ((Finset.univ : Finset (Finset (Fin n))).filter fun A => c A ≠ 0).sup Finset.card := by
  apply le_antisymm
  · unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun s hs => ?_
    obtain ⟨A, rfl, hA⟩ := exists_indic_of_mem_support hs
    show ((indic A).sum fun _ e => e) ≤ _
    rw [indic_sum]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ A, hA⟩)
  · refine Finset.sup_le fun A hA => ?_
    have hs : indic A ∈ (polyOf c).support := by
      rw [MvPolynomial.mem_support_iff, coeff_polyOf_indic]
      exact (Finset.mem_filter.1 hA).2
    have h := MvPolynomial.le_totalDegree hs
    rwa [indic_sum] at h

theorem prop_depth4 :
    (∀ f : BoolFun n, IsMultilinear (anfPoly f) ∧ evalHom (anfPoly f) = f ∧
      ∀ P, IsMultilinear P → evalHom P = f → P = anfPoly f) ∧
    (∀ (f : BoolFun n) (A : Finset (Fin n)), (anfPoly f).coeff (indic A) = anfCoeff f A) ∧
    (∀ f : BoolFun n, (anfPoly f).totalDegree = degree f) ∧
    (∀ (d : ℕ) (T : BoolFun n), IsProduct d T →
      ∃ Ps : List (MvPolynomial (Fin n) (ZMod 2)),
        (∀ P ∈ Ps, P.totalDegree ≤ d) ∧ T = evalHom Ps.prod) ∧
    (∀ (d : ℕ) (core : Finset (BoolFun n)), (∀ T ∈ core, IsProduct d T) →
      ∀ f, ScalarSpan core f →
        ∃ (z : BoolFun n → ZMod 2) (Ps : BoolFun n → List (MvPolynomial (Fin n) (ZMod 2))),
          (∀ T ∈ core, (∀ P ∈ Ps T, P.totalDegree ≤ d) ∧ T = evalHom (Ps T).prod) ∧
            f = evalHom (∑ T ∈ core, C (z T) * (Ps T).prod)) := by
  have hev : ∀ f : BoolFun n, evalHom (anfPoly f) = f := by
    intro f
    rw [anfPoly, evalHom_polyOf]
    exact (eq_sum_anfCoeff f).symm
  have hdeg : ∀ f : BoolFun n, (anfPoly f).totalDegree = degree f := fun f => by
    rw [anfPoly, totalDegree_polyOf]
    rfl
  have hprod : ∀ (d : ℕ) (T : BoolFun n), IsProduct d T →
      ∃ Ps : List (MvPolynomial (Fin n) (ZMod 2)),
        (∀ P ∈ Ps, P.totalDegree ≤ d) ∧ T = evalHom Ps.prod := by
    rintro d T ⟨gs, hgs, rfl⟩
    refine ⟨gs.map anfPoly, fun P hP => ?_, ?_⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hP
      rw [hdeg]
      exact hgs g hg
    · rw [map_list_prod, List.map_map]
      congr 1
      conv_lhs => rw [← List.map_id gs]
      refine List.map_congr_left fun g _ => ?_
      exact (hev g).symm
  refine ⟨fun f => ⟨isMultilinear_polyOf _, hev f, fun P hP hf => multilinear_unique hP hf⟩,
    fun f A => coeff_polyOf_indic _ A, hdeg, hprod, ?_⟩
  rintro d core hcore f ⟨z, hz⟩
  have hc : ∀ T, ∃ Ps : List (MvPolynomial (Fin n) (ZMod 2)),
      T ∈ core → (∀ P ∈ Ps, P.totalDegree ≤ d) ∧ T = evalHom Ps.prod := by
    intro T
    by_cases hT : T ∈ core
    · obtain ⟨Ps, h1, h2⟩ := hprod d T (hcore T hT)
      exact ⟨Ps, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h => absurd h hT⟩
  choose Ps hPs using hc
  refine ⟨z, Ps, fun T hT => hPs T hT, ?_⟩
  rw [hz, map_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [evalHom_C_mul, ← (hPs T hT).2]

end P0004
