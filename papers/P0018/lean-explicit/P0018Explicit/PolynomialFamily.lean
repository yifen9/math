module

public import B0057.PrimeField
public import B0057.Difference
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

namespace P0018Explicit

open B0057 B0057.Statements Finset
open scoped BigOperators

theorem hasPadicDegree_mono {p s s' : ℕ} {V : Type*} [AddCommGroup V] {R : V → ℤ}
    (hR : HasPadicDegree p s R) (hs : s ≤ s') : HasPadicDegree p s' R :=
  fun j t h x ht => hR j t h x (by omega)

theorem toCircle_sq_intCast_eq {p : ℕ} [Fact p.Prime] (m : ℤ) :
    toCircleHom (p ^ 2) (m : ZMod (p ^ 2)) = circleDiv p (1 + 1) m :=
  toCircle_sq_intCast m

namespace PrimeField

open B0057.PrimeField

def affineProductSet (p b r : ℕ) : Set ((Fin r → ZMod p) → ZMod p) :=
  {g | ∃ e ≤ b, ∃ A : Fin e → ((Fin r → ZMod p) →+ ZMod p), ∃ c : Fin e → ZMod p,
    g = fun x => ∏ l, (A l x + c l)}

def polynomialSubgroup (p b r : ℕ) : AddSubgroup ((Fin r → ZMod p) → ZMod p) :=
  AddSubgroup.closure (affineProductSet p b r)

theorem polynomialSubgroup_comp (p b : ℕ) {r r' : ℕ} (φ : (Fin r → ZMod p) →+ (Fin r' → ZMod p))
    (c : Fin r' → ZMod p) {Q : (Fin r' → ZMod p) → ZMod p} (hQ : Q ∈ polynomialSubgroup p b r') :
    (fun t => Q (φ t + c)) ∈ polynomialSubgroup p b r := by
  let Φ : ((Fin r' → ZMod p) → ZMod p) →+ ((Fin r → ZMod p) → ZMod p) :=
    { toFun := fun Q t => Q (φ t + c)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hle : polynomialSubgroup p b r' ≤ (polynomialSubgroup p b r).comap Φ := by
    refine (AddSubgroup.closure_le _).2 ?_
    intro g hg
    obtain ⟨e, he, A, c', rfl⟩ := hg
    show (fun t => ∏ l, (A l (φ t + c) + c' l)) ∈ polynomialSubgroup p b r
    refine AddSubgroup.subset_closure ⟨e, he, fun l => (A l).comp φ, fun l => A l c + c' l, ?_⟩
    funext t
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [AddMonoidHom.comp_apply, map_add, add_assoc]
  exact hle hQ

variable {p : ℕ} [hp : Fact p.Prime]

theorem polynomialSubgroup_le_liftSubgroup (b r : ℕ) :
    polynomialSubgroup p b r ≤ liftSubgroup p b r := by
  refine (AddSubgroup.closure_le _).2 ?_
  intro g hg
  obtain ⟨e, he, A, c, rfl⟩ := hg
  refine mem_liftSubgroup.2 ⟨fun x => ∏ l, ((A l x + c l).val : ℤ), ?_, fun x => ?_⟩
  · have h := hasPadicDegree_prod_choose (p := p)
      (R := fun l (x : Fin r → ZMod p) => ((A l x + c l).val : ℤ)) (s := fun _ => 1)
      (m := fun _ => 1) (fun l => hasPadicDegree_val.comp_add (A l) (c l)) (fun _ => le_rfl)
    have h2 : HasPadicDegree p b
        (fun y => ∏ l : Fin e, Ring.choose (((A l y + c l).val : ℤ)) 1) :=
      hasPadicDegree_mono h (by simpa using he)
    simpa only [Ring.choose_one_right] using h2
  · push_cast
    simp

theorem prod_mem_polynomialSubgroup {M j : ℕ} :
    (fun w : Fin (M + j) → ZMod p => ∏ i : Fin j, w (Fin.natAdd M i)) ∈
      polynomialSubgroup p j (M + j) := by
  refine AddSubgroup.subset_closure ⟨j, le_rfl,
    fun i => Pi.evalAddMonoidHom (fun _ => ZMod p) (Fin.natAdd M i), fun _ => 0, ?_⟩
  funext w
  simp

noncomputable def polynomialFamily (p k : ℕ) [Fact p.Prime] :
    AffineInvariantFamily p (ResidueTriple p) :=
  tripleFamily (fstSubgroup p) (polynomialSubgroup p (k - p - 1)) (thdSubgroup p k)
    (fstSubgroup_comp p) (polynomialSubgroup_comp p (k - p - 1)) (thdSubgroup_comp p k)

theorem mem_polynomialFamily {k r : ℕ} {V : (Fin r → ZMod p) → ResidueTriple p} :
    V ∈ (polynomialFamily p k).carrier r ↔ (fun t => (V t).1) ∈ fstSubgroup p r ∧
      (fun t => (V t).2.1) ∈ polynomialSubgroup p (k - p - 1) r ∧
      (fun t => (V t).2.2) ∈ thdSubgroup p k r :=
  Iff.rfl

noncomputable def polynomialAdmissible (k : ℕ) (hk : p + 3 ≤ k) :
    AdmissibleFamily p p 2 (k - p - 1) k where
  family := polynomialFamily p k
  const_fst_mem M := by
    have hQ := prod_val_mem_degree (p := p) (M := M) (j := 2)
    rw [show 2 + 1 * (p - 1) = 2 + (p - 1) by ring] at hQ
    have e : (fun _ => ((1, 0, 0) : ResidueTriple p)) = fun t =>
        ((AffineInvariantFamily.unitDerivative (fun w : Fin (M + 2) → ZMod p =>
          (((∏ i : Fin 2, ((w (Fin.natAdd M i)).val : ℤ) : ℤ) : ZMod (p ^ 2)))) t, 0, 0) :
            ResidueTriple p) := by
      funext t
      rw [unitDerivative_prod_val]
    rw [e]
    exact fst_mem_derivSubgroup (h₁ := fstSubgroup_comp p)
      (h₂ := polynomialSubgroup_comp p (k - p - 1))
      (h₃ := thdSubgroup_comp p k) hQ
  const_snd_mem M := by
    have e : (fun _ => ((0, 1, 0) : ResidueTriple p)) = fun t =>
        ((0, AffineInvariantFamily.unitDerivative (fun w : Fin (M + (k - p - 1)) → ZMod p =>
          ∏ i : Fin (k - p - 1), w (Fin.natAdd M i)) t, 0) : ResidueTriple p) := by
      funext t
      rw [unitDerivative_prod_id]
    rw [e]
    exact snd_mem_derivSubgroup (h₁ := fstSubgroup_comp p)
      (h₂ := polynomialSubgroup_comp p (k - p - 1))
      (h₃ := thdSubgroup_comp p k)
      (prod_mem_polynomialSubgroup (p := p) (M := M) (j := k - p - 1))
  const_thd_mem M := by
    have hQ : (fun w : Fin (M + k) → ZMod p => (p : ZMod (p ^ 2)) *
        (((∏ i : Fin k, ((w (Fin.natAdd M i)).val : ℤ) : ℤ) : ZMod (p ^ 2)))) ∈
        degreeSubgroup (toCircleHom (p ^ 2)) k := by
      rw [mem_degreeSubgroup]
      have e : ∀ w : Fin (M + k) → ZMod p, toCircleHom (p ^ 2) ((p : ZMod (p ^ 2)) *
          (((∏ i : Fin k, ((w (Fin.natAdd M i)).val : ℤ) : ℤ) : ZMod (p ^ 2)))) =
          circleDiv p (0 + 1) (∏ i : Fin k, ((w (Fin.natAdd M i)).val : ℤ)) := by
        intro w
        rw [toCircleHom_apply, toCircle_sq_mul, map_intCast, zero_add,
          circleDiv_one_eq]
      simp only [e]
      simpa using (hasPadicDegree_prod_val M k).isNonclassicalPoly hp.out.pos 0
    have hu : ∀ t : Fin M → ZMod p, AffineInvariantFamily.unitDerivative
        (fun w : Fin (M + k) → ZMod p => (p : ZMod (p ^ 2)) *
          (((∏ i : Fin k, ((w (Fin.natAdd M i)).val : ℤ) : ℤ) : ZMod (p ^ 2)))) t = p := by
      intro t
      have := unitDerivative_comp_hom (AddMonoidHom.mulLeft (p : ZMod (p ^ 2)))
        (fun w : Fin (M + k) → ZMod p =>
          (((∏ i : Fin k, ((w (Fin.natAdd M i)).val : ℤ) : ℤ) : ZMod (p ^ 2)))) t
      simp only [AddMonoidHom.coe_mulLeft, unitDerivative_prod_val, mul_one] at this
      exact this
    have e : (fun _ => ((0, 0, p) : ResidueTriple p)) = fun t =>
        ((0, 0, AffineInvariantFamily.unitDerivative (fun w : Fin (M + k) → ZMod p =>
          (p : ZMod (p ^ 2)) * (((∏ i : Fin k, ((w (Fin.natAdd M i)).val : ℤ) : ℤ) :
            ZMod (p ^ 2)))) t) : ResidueTriple p) := by
      funext t
      rw [hu]
    rw [e]
    exact thd_mem_derivSubgroup (h₁ := fstSubgroup_comp p)
      (h₂ := polynomialSubgroup_comp p (k - p - 1))
      (h₃ := thdSubgroup_comp p k) hQ
  exists_lift M w hw := by
    obtain ⟨-, hY', -⟩ := mem_polynomialFamily.1 hw
    have hY := polynomialSubgroup_le_liftSubgroup (p := p) (k - p - 1) M hY'
    have hc : (fun _ : Fin M → ZMod p => (w 0).2.1) ∈ liftSubgroup p (k - p - 1) M :=
      mem_liftSubgroup.2 ⟨fun _ => ((w 0).2.1.val : ℤ), hasPadicDegree_const _,
        fun t => by simp⟩
    obtain ⟨Ψ, hΨ, he⟩ := mem_liftSubgroup.1 ((liftSubgroup p (k - p - 1) M).sub_mem hY hc)
    set Q : (Fin (M + 2) → ZMod p) → ZMod (p ^ 2) := fun w' =>
      ((((∏ i : Fin 2, ((w' (Fin.natAdd M i)).val : ℤ)) *
        Ψ (AffineInvariantFamily.projLeft M 2 w') : ℤ) : ZMod (p ^ 2))) with hQdef
    have hdeg : HasPadicDegree p (2 + (k - p - 1)) (fun w' : Fin (M + 2) → ZMod p =>
        (∏ i : Fin 2, ((w' (Fin.natAdd M i)).val : ℤ)) *
          Ψ (AffineInvariantFamily.projLeft M 2 w')) := by
      have hΨ' : HasPadicDegree p (k - p - 1)
          (fun w' : Fin (M + 2) → ZMod p => Ψ (AffineInvariantFamily.projLeft M 2 w')) := by
        simpa using hΨ.comp_add (AffineInvariantFamily.projLeft M 2) 0
      have h := hasPadicDegree_prod_choose (p := p)
        (R := ![fun w' : Fin (M + 2) → ZMod p => ∏ i : Fin 2, ((w' (Fin.natAdd M i)).val : ℤ),
          fun w' => Ψ (AffineInvariantFamily.projLeft M 2 w')])
        (s := ![2, k - p - 1]) (m := fun _ => 1)
        (fun i => by
          fin_cases i
          · exact hasPadicDegree_prod_val M 2
          · exact hΨ')
        (fun i => by
          fin_cases i
          · exact (by norm_num : 1 ≤ 2)
          · exact (by omega : 1 ≤ k - p - 1))
      simpa [Fin.sum_univ_two, Fin.prod_univ_two, Ring.choose_one_right] using h
    have hQ : Q ∈ degreeSubgroup (toCircleHom (p ^ 2)) k := by
      rw [mem_degreeSubgroup]
      have := hdeg.isNonclassicalPoly hp.out.pos 1
      have hp1 := hp.out.one_lt
      rw [show 2 + (k - p - 1) + 1 * (p - 1) = k by omega] at this
      simpa only [hQdef, toCircle_sq_intCast_eq] using this
    have hu : ∀ t, AffineInvariantFamily.unitDerivative Q t = (Ψ t : ZMod (p ^ 2)) := by
      intro t
      have e1 : (fun u : Fin 2 → ZMod p => Q (Fin.append t u)) = fun u =>
          AddMonoidHom.mulRight ((Ψ t : ZMod (p ^ 2)))
            (∏ i : Fin 2, ((((u i).val : ℤ)) : ZMod (p ^ 2))) := by
        funext u
        have hl : AffineInvariantFamily.projLeft M 2 (Fin.append t u) = t :=
          funext fun i => Fin.append_left t u i
        simp only [hQdef, hl, Fin.append_right, AddMonoidHom.coe_mulRight]
        push_cast
        rfl
      rw [AffineInvariantFamily.unitDerivative, e1, cubeDiff_eq_mixedDiff, mixedDiff_comp_hom,
        ← cubeDiff_eq_mixedDiff, cubeDiff_prod_unit (fun (_ : Fin 2) (x : ZMod p) =>
          (((x.val : ℤ)) : ZMod (p ^ 2)))]
      simp [ZMod.val_one]
    refine ⟨fun t => (Ψ t : ZMod (p ^ 2)), ?_, fun t => ?_⟩
    · have e : (fun t => ((0, 0, (Ψ t : ZMod (p ^ 2))) : ResidueTriple p)) = fun t =>
          ((0, 0, AffineInvariantFamily.unitDerivative Q t) : ResidueTriple p) := by
        funext t
        rw [hu]
      rw [e]
      exact thd_mem_derivSubgroup (h₁ := fstSubgroup_comp p)
        (h₂ := polynomialSubgroup_comp p (k - p - 1))
        (h₃ := thdSubgroup_comp p k) hQ
    · rw [map_intCast, he t]
      rfl
  isNonclassicalPoly n V hV := by
    obtain ⟨h1, h2', h3⟩ := mem_polynomialFamily.1 hV
    have h2 := polynomialSubgroup_le_liftSubgroup (p := p) (k - p - 1) n h2'
    refine ⟨(mem_degreeSubgroup.1 h1).mono (by omega), ?_, mem_degreeSubgroup.1 h3⟩
    obtain ⟨Ψ, hΨ, he⟩ := mem_liftSubgroup.1 h2
    have e : (fun x => toCircle p (V x).2.1) = fun x => circleDiv p (0 + 1) (Ψ x) := by
      funext x
      rw [← he x, zero_add, circleDiv_one_eq]
    rw [e]
    exact ((hΨ.isNonclassicalPoly hp.out.pos 0).mono (by omega))

end PrimeField

theorem isNonclassicalPoly_comp_add {V V' G : Type*} [AddCommGroup V] [AddCommGroup V']
    [AddCommGroup G] {D : ℕ} {P : V' → G} (hP : IsNonclassicalPoly D P) (L : V →+ V') (c : V') :
    IsNonclassicalPoly D (fun y => P (L y + c)) := fun h x => by
  rw [cubeDiff_eq_mixedDiff, mixedDiff_comp_add, ← cubeDiff_eq_mixedDiff]
  exact hP _ _

theorem isNonclassicalPoly_fwdDiff {V G : Type*} [AddCommGroup V] [AddCommGroup G] {D : ℕ}
    {P : V → G} (hP : IsNonclassicalPoly D P) (v : V) :
    IsNonclassicalPoly (D - 1) (fwdDiff v P) := by
  cases D with
  | zero =>
    have e : fwdDiff v P = fun _ => (0 : G) := by
      funext x
      rw [fwdDiff, eq_of_isNonclassicalPoly_zero hP (x + v) x, sub_self]
    rw [e]
    exact isNonclassicalPoly_const _ _
  | succ D => exact (isNonclassicalPoly_succ_iff P).1 hP v

theorem isNonclassicalPoly_fwdDiff_iter {V G : Type*} [AddCommGroup V] [AddCommGroup G]
    {D : ℕ} {P : V → G} (hP : IsNonclassicalPoly D P) (v : V) (j : ℕ) :
    IsNonclassicalPoly (D - j) ((fwdDiff v)^[j] P) := by
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := isNonclassicalPoly_fwdDiff ih v
    rwa [show D - j - 1 = D - (j + 1) by omega] at h

theorem fwdDiff_iter_eq_zero {V G : Type*} [AddCommGroup V] [AddCommGroup G] {D : ℕ}
    {P : V → G} (hP : IsNonclassicalPoly D P) (v : V) {j : ℕ} (hj : D < j) :
    (fwdDiff v)^[j] P = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + (D + 1) := ⟨j - (D + 1), by omega⟩
  rw [Function.iterate_add_apply]
  have h0 : IsNonclassicalPoly 0 ((fwdDiff v)^[D] P) := by
    simpa using isNonclassicalPoly_fwdDiff_iter hP v D
  have h1 : (fwdDiff v)^[D + 1] P = 0 := by
    rw [Function.iterate_succ_apply']
    funext x
    show fwdDiff v ((fwdDiff v)^[D] P) x = 0
    rw [fwdDiff, eq_of_isNonclassicalPoly_zero h0 (x + v) x, sub_self]
  rw [h1]
  exact Function.iterate_fixed (by funext x; simp [fwdDiff]) m

def consZeroHom (p r : ℕ) : (Fin r → ZMod p) →+ (Fin (r + 1) → ZMod p) where
  toFun y := Fin.cons 0 y
  map_zero' := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_add' a b := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

def tailHom (p r : ℕ) : (Fin (r + 1) → ZMod p) →+ (Fin r → ZMod p) where
  toFun x := Fin.tail x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem eq_consZeroHom_add {p r : ℕ} [NeZero p] (x : Fin (r + 1) → ZMod p) :
    x = consZeroHom p r (tailHom p r x) + (x 0).val • (Pi.single 0 1 : Fin (r + 1) → ZMod p) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · show x 0 = consZeroHom p r (tailHom p r x) 0 +
      ((x 0).val • (Pi.single 0 1 : Fin (r + 1) → ZMod p)) 0
    rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    show x 0 = Fin.cons (0 : ZMod p) (Fin.tail x) 0 + x 0
    rw [Fin.cons_zero, zero_add]
  · show x i.succ = consZeroHom p r (tailHom p r x) i.succ +
      ((x 0).val • (Pi.single 0 1 : Fin (r + 1) → ZMod p)) i.succ
    rw [Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), smul_zero, add_zero]
    show x i.succ = Fin.cons (0 : ZMod p) (Fin.tail x) i.succ
    rw [Fin.cons_succ]
    rfl

namespace PrimeField

open B0057.PrimeField

theorem polynomialSubgroup_mono {p b b' r : ℕ} (h : b ≤ b') :
    polynomialSubgroup p b r ≤ polynomialSubgroup p b' r :=
  AddSubgroup.closure_mono fun _ ⟨e, he, A, c, hg⟩ => ⟨e, he.trans h, A, c, hg⟩

theorem mul_val_mem_polynomialSubgroup {p b r : ℕ} [NeZero p] (c : ZMod p)
    {g : (Fin r → ZMod p) → ZMod p} (hg : g ∈ polynomialSubgroup p b r) :
    (fun x => c * g x) ∈ polynomialSubgroup p b r := by
  have e : (fun x => c * g x) = c.val • g := by
    funext x
    simp [nsmul_eq_mul]
  rw [e]
  exact nsmul_mem hg _

theorem const_mem_polynomialSubgroup {p r : ℕ} [NeZero p] (c : ZMod p) :
    (fun _ : Fin r → ZMod p => c) ∈ polynomialSubgroup p 0 r := by
  have h1 : (fun _ : Fin r → ZMod p => (1 : ZMod p)) ∈ polynomialSubgroup p 0 r :=
    AddSubgroup.subset_closure ⟨0, le_rfl, fun l => l.elim0, fun l => l.elim0, by funext x; simp⟩
  have h2 := mul_val_mem_polynomialSubgroup c h1
  simpa using h2

theorem mul_mem_polynomialSubgroup {p b b' r : ℕ} {g h : (Fin r → ZMod p) → ZMod p}
    (hg : g ∈ polynomialSubgroup p b r) (hh : h ∈ polynomialSubgroup p b' r) :
    g * h ∈ polynomialSubgroup p (b + b') r := by
  have gen : ∀ g' ∈ affineProductSet p b r, ∀ h' ∈ affineProductSet p b' r,
      g' * h' ∈ polynomialSubgroup p (b + b') r := by
    rintro _ ⟨e, he, A, c, rfl⟩ _ ⟨e', he', A', c', rfl⟩
    refine AddSubgroup.subset_closure
      ⟨e + e', add_le_add he he', Fin.append A A', Fin.append c c', ?_⟩
    funext x
    rw [Fin.prod_univ_add]
    simp only [Pi.mul_apply, Fin.append_left, Fin.append_right]
  have step : ∀ h' ∈ affineProductSet p b' r, ∀ g' ∈ polynomialSubgroup p b r,
      g' * h' ∈ polynomialSubgroup p (b + b') r := by
    intro h' hh' g' hg'
    have hle : polynomialSubgroup p b r ≤
        (polynomialSubgroup p (b + b') r).comap (AddMonoidHom.mulRight h') :=
      (AddSubgroup.closure_le _).2 fun g'' hg'' => gen g'' hg'' h' hh'
    exact hle hg'
  have hle : polynomialSubgroup p b' r ≤
      (polynomialSubgroup p (b + b') r).comap (AddMonoidHom.mulLeft g) :=
    (AddSubgroup.closure_le _).2 fun h' hh' => step h' hh' g hg
  exact hle hh

theorem choose_val_mem_polynomialSubgroup {p r : ℕ} [hp : Fact p.Prime] (i : Fin r) {j : ℕ}
    (hj : j < p) :
    (fun x : Fin r → ZMod p => ((Nat.choose (x i).val j : ℕ) : ZMod p)) ∈
      polynomialSubgroup p j r := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hfac : ((j.factorial : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := (hp.out.dvd_factorial).1 h
    omega
  have hprod : (fun x : Fin r → ZMod p => ∏ l : Fin j, (x i + -((l : ℕ) : ZMod p))) ∈
      polynomialSubgroup p j r :=
    AddSubgroup.subset_closure ⟨j, le_rfl, fun _ => Pi.evalAddMonoidHom (fun _ => ZMod p) i,
      fun l => -((l : ℕ) : ZMod p), by funext x; simp⟩
  have e : (fun x : Fin r → ZMod p => ((Nat.choose (x i).val j : ℕ) : ZMod p)) = fun x =>
      ((j.factorial : ℕ) : ZMod p)⁻¹ * ∏ l : Fin j, (x i + -((l : ℕ) : ZMod p)) := by
    funext x
    rw [eq_inv_mul_iff_mul_eq₀ hfac, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      ← descPochhammer_eval_eq_descFactorial (ZMod p), descPochhammer_eval_eq_prod_range,
      Fin.prod_univ_eq_prod_range (fun l : ℕ => x i + -(l : ZMod p)) j]
    refine prod_congr rfl fun l _ => ?_
    rw [ZMod.natCast_zmod_val, sub_eq_add_neg]
  rw [e]
  exact mul_val_mem_polynomialSubgroup _ hprod

theorem mem_polynomialSubgroup_of_isNonclassicalPoly {p : ℕ} [hp : Fact p.Prime] :
    ∀ (r D : ℕ) (g : (Fin r → ZMod p) → ZMod p), IsNonclassicalPoly D g →
      g ∈ polynomialSubgroup p D r := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  intro r
  induction r with
  | zero =>
    intro D g _
    have e : g = fun _ => g 0 := by
      funext x
      show g x = g 0
      congr 1
      exact Subsingleton.elim x 0
    rw [e]
    exact polynomialSubgroup_mono (Nat.zero_le D) (const_mem_polynomialSubgroup _)
  | succ r ih =>
    intro D g hg
    obtain ⟨e₀, he₀⟩ : ∃ e₀ : Fin (r + 1) → ZMod p, e₀ = Pi.single 0 1 := ⟨_, rfl⟩
    obtain ⟨G, hGdef⟩ : ∃ G : ℕ → (Fin r → ZMod p) → ZMod p,
        G = fun j y => ((fwdDiff e₀)^[j] g) (consZeroHom p r y) := ⟨_, rfl⟩
    have hG : ∀ j, IsNonclassicalPoly (D - j) (G j) := by
      intro j
      have h := isNonclassicalPoly_comp_add (isNonclassicalPoly_fwdDiff_iter hg e₀ j)
        (consZeroHom p r) 0
      simp only [add_zero] at h
      rw [hGdef]
      exact h
    have hG0 : ∀ j, D < j → G j = 0 := by
      intro j hj
      rw [hGdef]
      funext y
      simp only [fwdDiff_iter_eq_zero hg e₀ hj, Pi.zero_apply]
    have hsum : g = ∑ j ∈ range p, (fun x : Fin (r + 1) → ZMod p =>
        ((Nat.choose (x 0).val j : ℕ) : ZMod p)) * fun x => G j (tailHom p r x) := by
      funext x
      rw [Finset.sum_apply]
      simp only [Pi.mul_apply]
      conv_lhs => rw [eq_consZeroHom_add x, ← he₀]
      rw [shift_eq_sum_fwdDiff_iter e₀ g (x 0).val (consZeroHom p r (tailHom p r x))]
      have hlt := ZMod.val_lt (x 0)
      have hsub := sum_subset (range_subset_range.2 (by omega : (x 0).val + 1 ≤ p))
        (f := fun j => (x 0).val.choose j •
          (fwdDiff e₀)^[j] g (consZeroHom p r (tailHom p r x)))
        fun j _ hj => by
          show (x 0).val.choose j • _ = 0
          rw [Nat.choose_eq_zero_of_lt (by have := mem_range.not.1 hj; omega), zero_smul]
      rw [hsub]
      refine sum_congr rfl fun j _ => ?_
      rw [hGdef, nsmul_eq_mul]
    rw [hsum]
    refine sum_mem fun j hj => ?_
    by_cases hjD : j ≤ D
    · have h1 := choose_val_mem_polynomialSubgroup (p := p) (r := r + 1) 0 (mem_range.1 hj)
      have h2 : (fun x => G j (tailHom p r x)) ∈ polynomialSubgroup p (D - j) (r + 1) := by
        have h := polynomialSubgroup_comp p (D - j) (tailHom p r) 0 (ih (D - j) (G j) (hG j))
        simpa using h
      have h3 := mul_mem_polynomialSubgroup h1 h2
      rwa [show j + (D - j) = D by omega] at h3
    · rw [hG0 j (by omega)]
      have e : ((fun x : Fin (r + 1) → ZMod p => ((Nat.choose (x 0).val j : ℕ) : ZMod p)) *
          fun x => (0 : (Fin r → ZMod p) → ZMod p) (tailHom p r x)) = 0 := by
        funext x
        simp
      rw [e]
      exact zero_mem _

theorem polynomialSubgroup_eq_liftSubgroup {p : ℕ} [hp : Fact p.Prime] (b r : ℕ) :
    polynomialSubgroup p b r = liftSubgroup p b r := by
  refine le_antisymm (polynomialSubgroup_le_liftSubgroup b r) fun g hg => ?_
  obtain ⟨Ψ, hΨ, he⟩ := mem_liftSubgroup.1 hg
  refine mem_polynomialSubgroup_of_isNonclassicalPoly r b g fun h x => ?_
  have e : g = fun y => ((Ψ y : ℤ) : ZMod p) := funext fun y => (he y).symm
  rw [e, ← cubeDiff_intCast p Ψ h x]
  have hdvd := hΨ 0 (b + 1) h x (by omega)
  rw [zero_add, pow_one] at hdvd
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd

theorem cor_polynomialFamily_eq_family {p : ℕ} [Fact p.Prime] (k : ℕ) :
    polynomialFamily p k = B0057.PrimeField.family p k := by
  have key : ∀ (R₂ : ∀ r, AddSubgroup ((Fin r → ZMod p) → ZMod p))
      (h₂ : ∀ {r r' : ℕ} (φ : (Fin r → ZMod p) →+ (Fin r' → ZMod p)) (c : Fin r' → ZMod p)
        {Q : (Fin r' → ZMod p) → ZMod p}, Q ∈ R₂ r' → (fun t => Q (φ t + c)) ∈ R₂ r),
      R₂ = sndSubgroup p k →
        tripleFamily (fstSubgroup p) R₂ (thdSubgroup p k) (fstSubgroup_comp p) h₂
          (thdSubgroup_comp p k) = B0057.PrimeField.family p k := by
    intro R₂ h₂ hR
    subst hR
    rfl
  unfold polynomialFamily
  exact key _ (polynomialSubgroup_comp p (k - p - 1))
    (funext fun r => polynomialSubgroup_eq_liftSubgroup (k - p - 1) r)

end PrimeField

end P0018Explicit
