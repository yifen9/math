module

public import B0115.PrimeFieldPolynomial
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

namespace P0018Dimension

open B0115 B0115.PrimeField MvPolynomial Finset
open scoped BigOperators

theorem affineForm_eq {p r : ℕ} (A : (Fin r → ZMod p) →+ ZMod p) (x : Fin r → ZMod p) :
    A x = ∑ i, A (Pi.single i 1) * x i := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (Pi.single i (x i) : Fin r → ZMod p) = x i • (Pi.single i 1 : Fin r → ZMod p) := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [hs, mul_comm, ← smul_eq_mul]
  exact ZMod.map_smul A (x i) _

theorem eval_affine {p r : ℕ} (A : (Fin r → ZMod p) →+ ZMod p) (c : ZMod p)
    (x : Fin r → ZMod p) :
    eval x (∑ i, C (A (Pi.single i 1)) * X i + C c : MvPolynomial (Fin r) (ZMod p)) =
      A x + c := by
  rw [affineForm_eq A x]
  simp only [map_add, map_sum, map_mul, eval_C, eval_X]

theorem totalDegree_affine_le {p r : ℕ} (A : (Fin r → ZMod p) →+ ZMod p) (c : ZMod p) :
    (∑ i, C (A (Pi.single i 1)) * X i + C c : MvPolynomial (Fin r) (ZMod p)).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine totalDegree_finsetSum_le fun i _ => ?_
    rw [C_mul_X_eq_monomial]
    refine (totalDegree_monomial_le _ _).trans ?_
    simp
  · rw [totalDegree_C]
    exact Nat.zero_le 1

def polyFunctionSubgroup (p b r : ℕ) : AddSubgroup ((Fin r → ZMod p) → ZMod p) where
  carrier := {g | ∃ P : MvPolynomial (Fin r) (ZMod p), P.totalDegree ≤ b ∧ g = fun x => eval x P}
  zero_mem' := ⟨0, by rw [totalDegree_zero]; exact Nat.zero_le _,
    by funext x; exact (map_zero (eval x)).symm⟩
  add_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P + Q, (totalDegree_add P Q).trans (max_le hP hQ),
      by funext x; exact (map_add (eval x) P Q).symm⟩
  neg_mem' := by
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨-P, by rw [totalDegree_neg]; exact hP, by funext x; exact (map_neg (eval x) P).symm⟩

theorem mem_polyFunctionSubgroup {p b r : ℕ} {g : (Fin r → ZMod p) → ZMod p} :
    g ∈ polyFunctionSubgroup p b r ↔
      ∃ P : MvPolynomial (Fin r) (ZMod p), P.totalDegree ≤ b ∧ g = fun x => eval x P :=
  Iff.rfl

theorem polynomialSubgroup_le_polyFunctionSubgroup (p b r : ℕ) :
    polynomialSubgroup p b r ≤ polyFunctionSubgroup p b r := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨e, he, A, c, rfl⟩
  rw [SetLike.mem_coe, mem_polyFunctionSubgroup]
  refine ⟨∏ l, (∑ i, C (A l (Pi.single i 1)) * X i + C (c l)), ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => totalDegree_affine_le (A l) (c l)).trans ?_
    simpa using he
  · funext x
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => (eval_affine (A l) (c l) x).symm

theorem polynomialSubgroup_mono {p r b b' : ℕ} (h : b ≤ b') :
    polynomialSubgroup p b r ≤ polynomialSubgroup p b' r :=
  AddSubgroup.closure_mono fun _ ⟨e, he, A, c, hg⟩ => ⟨e, he.trans h, A, c, hg⟩

theorem one_mem_polynomialSubgroup {p r : ℕ} :
    (fun _ : Fin r → ZMod p => (1 : ZMod p)) ∈ polynomialSubgroup p 0 r :=
  AddSubgroup.subset_closure ⟨0, le_rfl, fun l => l.elim0, fun l => l.elim0, by funext x; simp⟩

theorem coord_mem_polynomialSubgroup {p r : ℕ} (i : Fin r) :
    (fun x : Fin r → ZMod p => x i) ∈ polynomialSubgroup p 1 r :=
  AddSubgroup.subset_closure ⟨1, le_rfl, fun _ => Pi.evalAddMonoidHom (fun _ => ZMod p) i,
    fun _ => 0, by funext x; simp⟩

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

theorem pow_mem_polynomialSubgroup {p r : ℕ} (i : Fin r) (n : ℕ) :
    (fun x : Fin r → ZMod p => x i ^ n) ∈ polynomialSubgroup p n r := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact one_mem_polynomialSubgroup
  | succ n ih =>
    have h := mul_mem_polynomialSubgroup ih (coord_mem_polynomialSubgroup i)
    have e : ((fun x : Fin r → ZMod p => x i ^ n) * fun x => x i) =
        fun x => x i ^ (n + 1) := by
      funext x
      rw [Pi.mul_apply, pow_succ]
    rwa [e] at h

theorem prod_pow_mem_polynomialSubgroup {p r : ℕ} (m : Fin r → ℕ) (s : Finset (Fin r)) :
    (fun x : Fin r → ZMod p => ∏ i ∈ s, x i ^ m i) ∈ polynomialSubgroup p (∑ i ∈ s, m i) r := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_polynomialSubgroup
  | insert a s ha ih =>
    have h := mul_mem_polynomialSubgroup (pow_mem_polynomialSubgroup a (m a)) ih
    rw [Finset.sum_insert ha]
    have e : ((fun x : Fin r → ZMod p => x a ^ m a) * fun x => ∏ i ∈ s, x i ^ m i) =
        fun x => ∏ i ∈ insert a s, x i ^ m i := by
      funext x
      rw [Pi.mul_apply, Finset.prod_insert ha]
    rwa [e] at h

theorem cor_polynomialSubgroup_iff {p b r : ℕ} {g : (Fin r → ZMod p) → ZMod p} :
    g ∈ polynomialSubgroup p b r ↔
      ∃ P : MvPolynomial (Fin r) (ZMod p), P.totalDegree ≤ b ∧ ∀ x, g x = eval x P := by
  constructor
  · intro hg
    obtain ⟨P, hP, hgP⟩ := mem_polyFunctionSubgroup.1
      (polynomialSubgroup_le_polyFunctionSubgroup p b r hg)
    exact ⟨P, hP, fun x => congrFun hgP x⟩
  · rintro ⟨P, hP, hg⟩
    have e : g = ∑ v ∈ P.support, fun x : Fin r → ZMod p =>
        P.coeff v * ∏ i ∈ v.support, x i ^ v i := by
      funext x
      rw [hg x, Finset.sum_apply]
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun v _ => eval_monomial
    rw [e]
    refine sum_mem fun v hv => ?_
    have hm := polynomialSubgroup_mono ((le_totalDegree hv).trans hP)
      (prod_pow_mem_polynomialSubgroup (p := p) (⇑v) v.support)
    have e2 : (fun x : Fin r → ZMod p => P.coeff v * ∏ i ∈ v.support, x i ^ v i) =
        ((P.coeff v).cast : ℤ) • fun x : Fin r → ZMod p => ∏ i ∈ v.support, x i ^ v i := by
      funext x
      rw [Pi.smul_apply, zsmul_eq_mul, ZMod.intCast_zmod_cast]
    rw [e2]
    exact zsmul_mem hm _

end P0018Dimension
