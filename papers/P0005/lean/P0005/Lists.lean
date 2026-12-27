module

public import P0005.Explicit

@[expose] public section

namespace P0005

open B0021 B0021.Statements Finset

open MvPolynomial (X monomial)

theorem card_PQ (j : ℕ) :
    Multiset.card (Pj j) = 3 * Multiset.card (Lplus (3 * j)) + 40 ∧
      Multiset.card (Qj j) = 3 * Multiset.card (Lplus (3 * j)) + 40 := by
  have h : Multiset.card (Pj j) = 3 * Multiset.card (Lplus (3 * j)) + 40 := by
    simp [Pj, Yj, Zj, spare_eq, spareQ, quad, ← card_lists]
    omega
  exact ⟨h, (card_Q j).trans h⟩

theorem index_card (j : ℕ) (hj : 0 < j) :
    (∀ g ∈ Pj j + Qj j, ∀ e, g e ≤ Dj j) ∧
      Fintype.card (Fin (Nj j) × (Fin 6 × Fin (Dj j) → Slot (sj j))) =
        Nj j * ((sj j) ^ 2) ^ (6 * Dj j) := by
  refine ⟨(twoThirds j hj).le_bound, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card, sq]

theorem combine_cons (a : Graph) (p q : Multiset Graph) :
    combine (a ::ₘ p) q = q.map (a + ·) + combine p q := by
  simp [combine, Multiset.cons_product, Multiset.map_map]

theorem combine_map_add (a : Graph) (q r : Multiset Graph) :
    combine (q.map (a + ·)) r = (combine q r).map (a + ·) := by
  induction q using Multiset.induction_on with
  | empty => simp [combine]
  | cons b q ih => simp [combine_cons, ih, Multiset.map_map, add_assoc]

theorem combine_assoc (p q r : Multiset Graph) :
    combine (combine p q) r = combine p (combine q r) := by
  induction p using Multiset.induction_on with
  | empty => simp [combine]
  | cons a p ih => rw [combine_cons, combine_add_left, combine_map_add, ih, combine_cons]

theorem card_combine (p q : Multiset Graph) :
    Multiset.card (combine p q) = Multiset.card p * Multiset.card q := by
  simp [combine, Multiset.card_product]

theorem combine_laws :
    (∀ p q : Multiset Graph, combine p q = combine q p) ∧
      (∀ p q r : Multiset Graph, combine (combine p q) r = combine p (combine q r)) ∧
      (∀ p q r : Multiset Graph, combine (p + q) r = combine p r + combine q r) ∧
      (∀ p q r : Multiset Graph, combine p (q + r) = combine p q + combine p r) ∧
      (∀ p q r s : Multiset Graph, p ≤ r → q ≤ s → combine p q ≤ combine r s) ∧
      ∀ p q : Multiset Graph, Multiset.card (combine p q) = Multiset.card p * Multiset.card q :=
  ⟨combine_comm, combine_assoc, combine_add_left, combine_add_right,
    fun _ _ _ _ h g => combine_le_combine h g, card_combine⟩

private theorem degrees_eq (g : Graph) (v : Fin 4) :
    degrees g v = ∑ e, if touches e v then g e else 0 := by
  fin_cases v <;> simp [degrees, Fin.sum_univ_six, touches, ends]

theorem relabel_graph (π : Equiv.Perm (Fin 4)) (g : Graph) (n : ℕ) :
    (∀ v, degrees (mapGraph π g) v = degrees g (π.symm v)) ∧
      ∀ v, mapGraph π (triangle n v) = triangle n (π v) := by
  refine ⟨fun v => ?_, mapGraph_triangle n π⟩
  rw [degrees_eq, degrees_eq]
  let E : Fin 6 ≃ Fin 6 := ⟨edgeMap π, edgeMap π.symm, edgeMap_symm_edgeMap π,
    fun e => by simpa using edgeMap_symm_edgeMap π.symm e⟩
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  have ht := touches_edgeMap π e (π.symm v)
  rw [Equiv.apply_symm_apply] at ht
  simp only [E, Equiv.coe_fn_mk, mapGraph, edgeMap_symm_edgeMap, ht]

noncomputable def mono (g : Graph) : MvPolynomial (Fin 6) ℤ :=
  monomial (Finsupp.equivFunOnFinite.symm g) 1

noncomputable def monoOf (L : Multiset Graph) : MvPolynomial (Fin 6) ℤ := (L.map mono).sum

theorem mono_add (g h : Graph) : mono (g + h) = mono g * mono h := by
  have e : Finsupp.equivFunOnFinite.symm (g + h) =
      Finsupp.equivFunOnFinite.symm g + Finsupp.equivFunOnFinite.symm h :=
    Finsupp.ext fun i => by simp
  rw [mono, mono, mono, e, MvPolynomial.monomial_mul_monomial, mul_one]

theorem monoOf_add (L L' : Multiset Graph) : monoOf (L + L') = monoOf L + monoOf L' := by
  simp [monoOf]

theorem monoOf_combine (L L' : Multiset Graph) :
    monoOf (combine L L') = monoOf L * monoOf L' := by
  induction L using Multiset.induction_on with
  | empty => simp [monoOf, combine]
  | cons a L ih =>
    rw [combine_cons, monoOf_add, ih]
    have h : monoOf (L'.map (a + ·)) = mono a * monoOf L' := by
      simp only [monoOf, Multiset.map_map, Function.comp_def, mono_add,
        Multiset.sum_map_mul_left]
    rw [h, show monoOf (a ::ₘ L) = mono a + monoOf L by simp [monoOf], add_mul]

theorem monoOf_laws :
    (∀ L L' : Multiset Graph, monoOf (L + L') = monoOf L + monoOf L') ∧
      ∀ L L' : Multiset Graph, monoOf (combine L L') = monoOf L * monoOf L' :=
  ⟨monoOf_add, monoOf_combine⟩

theorem monoOf_replicate (k : ℕ) (g : Graph) : monoOf (Multiset.replicate k g) = k • mono g := by
  simp [monoOf, Multiset.map_replicate, Multiset.sum_replicate]

theorem monoOf_sum (s : Finset (Fin 6 →₀ ℕ)) (F : (Fin 6 →₀ ℕ) → Multiset Graph) :
    monoOf (∑ m ∈ s, F m) = ∑ m ∈ s, monoOf (F m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monoOf]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, monoOf_add, ih]

theorem mono_coe (m : Fin 6 →₀ ℕ) : mono ⇑m = monomial m 1 := by
  rw [mono, Finsupp.equivFunOnFinite_symm_coe]

theorem lists_identity (n : ℕ) :
    monoOf (Lplus n) - monoOf (Lminus n) = Phi n ∧ ∀ g ∈ Lplus n, g ∉ Lminus n := by
  refine ⟨?_, ?_⟩
  · rw [Lplus, Lminus, monoOf_sum, monoOf_sum, ← Finset.sum_sub_distrib]
    conv_rhs => rw [(Phi n).as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monoOf_replicate, monoOf_replicate, mono_coe, ← natCast_zsmul, ← natCast_zsmul,
      ← sub_smul, Int.toNat_sub_toNat_neg, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  · intro g hp hm
    obtain ⟨m, -, hm1⟩ := Multiset.mem_sum.mp hp
    obtain ⟨m', -, hm2⟩ := Multiset.mem_sum.mp hm
    obtain ⟨h1, rfl⟩ := Multiset.mem_replicate.mp hm1
    obtain ⟨h2, e⟩ := Multiset.mem_replicate.mp hm2
    have em : m = m' := DFunLike.coe_injective e
    subst em
    rw [Ne, Int.toNat_eq_zero, not_le] at h1 h2
    omega

noncomputable def psiTable : Fin 6 → Fin 6 → MvPolynomial (Fin 3) ℤ :=
  ![![1, X 0, X 1, X 0, X 1, X 2], ![X 0, 1, X 2, X 0, X 1, X 2],
    ![X 0, X 2, 1, X 1, X 0, X 2], ![X 0, X 0, X 1, 1, X 2, X 2],
    ![X 0, X 1, X 0, X 2, 1, X 2], ![X 0, X 1, X 1, X 2, X 2, 1]]

noncomputable def psi (e : Fin 6) : MvPolynomial (Fin 6) ℤ →ₐ[ℤ] MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.aeval (psiTable e)

noncomputable def mono3 (x : Fin 3 → ℕ) : MvPolynomial (Fin 3) ℤ :=
  monomial (Finsupp.equivFunOnFinite.symm x) 1

private theorem monomial_prod {σ : Type*} [Fintype σ] (g : σ → ℕ) :
    monomial (Finsupp.equivFunOnFinite.symm g) (1 : ℤ) = ∏ v, X v ^ g v := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp

theorem psi_mono (e : Fin 6) (g : Graph) : psi e (mono g) = mono3 (profile e g) := by
  rw [mono, mono3, monomial_prod, monomial_prod, map_prod]
  simp only [map_pow, psi, MvPolynomial.aeval_X]
  fin_cases e <;> simp [Fin.prod_univ_six, Fin.prod_univ_three, psiTable, profile, pow_add] <;>
    ring

theorem psi_monoOf (e : Fin 6) (L : Multiset Graph) :
    psi e (monoOf L) = ((L.map (profile e)).map mono3).sum := by
  simp [monoOf, map_multiset_sum, Multiset.map_map, psi_mono]

theorem coeff_sum_mono3 (M : Multiset (Fin 3 → ℕ)) (x : Fin 3 → ℕ) :
    ((M.map mono3).sum).coeff (Finsupp.equivFunOnFinite.symm x) = (M.count x : ℤ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      Multiset.count_cons,
      mono3, MvPolynomial.coeff_monomial]
    by_cases h : a = x
    · subst h
      simp [add_comm]
    · have h' : Finsupp.equivFunOnFinite.symm a ≠ Finsupp.equivFunOnFinite.symm x :=
        fun e => h (Finsupp.equivFunOnFinite.symm.injective e)
      simp [h', Ne.symm h]

theorem merge_criterion (L L' : Multiset Graph) :
    (∀ e g, psi e (mono g) = mono3 (profile e g)) ∧
      (MergeEquivalent L L' ↔ ∀ e : Fin 6, psi e (monoOf L) = psi e (monoOf L')) := by
  refine ⟨psi_mono, fun h e => by rw [psi_monoOf, psi_monoOf, h e], fun h e => ?_⟩
  refine Multiset.ext.mpr fun x => ?_
  have hx : (psi e (monoOf L)).coeff (Finsupp.equivFunOnFinite.symm x) =
      (psi e (monoOf L')).coeff (Finsupp.equivFunOnFinite.symm x) := by
    rw [h e]
  rw [psi_monoOf, psi_monoOf, coeff_sum_mono3, coeff_sum_mono3] at hx
  exact_mod_cast hx

def IsMatchingProduct (g : Graph) : Prop := ∃ x y z : ℕ, g = ![x, y, z, z, y, x]

theorem not_isMatchingProduct (n : ℕ) (hn : 0 < n) :
    (∀ v, ¬ IsMatchingProduct (triangle n v)) ∧ ¬ IsMatchingProduct (anchor n) := by
  have key : ∀ g : Graph, IsMatchingProduct g → g 0 = g 5 := by
    rintro g ⟨x, y, z, rfl⟩
    rfl
  refine ⟨fun v h => ?_, fun h => ?_⟩
  · have e := key _ h
    fin_cases v <;> simp [triangle] at e <;> omega
  · have e := key _ h
    simp [anchor] at e
    omega

end P0005
