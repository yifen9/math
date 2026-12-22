module

public import P0004.Theorems
public import P0004.Multilinear

@[expose] public section

namespace P0004

open B0014 B0014.Statements MvPolynomial

variable {n m : ℕ}

theorem evalHom_monomial (s : Fin n →₀ ℕ) (a : ZMod 2) :
    evalHom (monomial s a) = a • evalHom (monoPoly s.support) := by
  funext x
  rw [Pi.smul_apply, smul_eq_mul, evalHom_apply, evalHom_apply, MvPolynomial.eval_monomial,
    monoPoly, map_prod, Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [MvPolynomial.eval_X]
  have h := Finsupp.mem_support_iff.1 hi
  by_cases hx : x i = true <;> simp [hx, h]

theorem degree_evalHom_le (P : MvPolynomial (Fin n) (ZMod 2)) :
    degree (evalHom P) ≤ P.totalDegree := by
  have h : (∑ s ∈ P.support, evalHom (monomial s (P.coeff s))) ∈ degLE n P.totalDegree :=
    Submodule.sum_mem _ fun s hs => by
      rw [evalHom_monomial, evalHom_monoPoly]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨s.support, ?_, rfl⟩)
      have hc : s.support.card ≤ s.sum fun _ e => e := by
        rw [Finsupp.sum, Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun i hi =>
          Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
      exact hc.trans (le_totalDegree hs)
  rwa [← map_sum, ← P.as_sum, mem_degLE] at h

theorem refutes_of_lines (ax : Fin m → BoolFun n) (Rep : BoolFun n → Prop)
    (ls : List (BoolFun n)) (hne : ls ≠ []) (hlast : ls.getLast hne = 1)
    (h : ∀ j (hj : j < ls.length), (∃ i, ls[j] = ax i) ∨ (Rep ls[j] ∧ ∃ P : Finset ℕ,
      P.card ≤ 2 ∧ (∀ p ∈ P, p < j) ∧
        ∀ x, (∀ p ∈ P, ∀ hp : p < ls.length, ls[p] x = 0) → ls[j] x = 0)) :
    Refutes ax 2 0 Rep := by
  have hlen : 0 < ls.length := List.length_pos_iff.2 hne
  refine ⟨ls.length - 1, fun l => ls[(l : ℕ)]'(by have := l.isLt; omega), ?_, fun l => ?_⟩
  · rw [List.getLast_eq_getElem] at hlast
    exact hlast
  · have hl := l.isLt
    rcases h l (by omega) with h1 | ⟨hR, P, hP, hlt, himp⟩
    · exact Or.inl h1
    · refine Or.inr ⟨hR, Finset.univ.filter fun p : Fin (ls.length - 1 + 1) => (p : ℕ) ∈ P, ∅,
        ?_, by simp, fun p hp => Fin.lt_def.2 (hlt _ (Finset.mem_filter.1 hp).2),
        fun x hx _ => himp x fun p hp hpl => hx ⟨p, by omega⟩
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)⟩
      exact (Finset.card_le_card_of_injOn Fin.val (fun p hp => by simpa using hp)
        Fin.val_injective.injOn).trans hP

noncomputable def lineEval (ℓ : List (List (MvPolynomial (Fin n) (ZMod 2)))) : BoolFun n :=
  (ℓ.map fun Ps => evalHom Ps.prod).sum

def SemanticSPSPRefutation (ax : Fin m → BoolFun n) (d : ℕ)
    (π : List (List (List (MvPolynomial (Fin n) (ZMod 2))))) : Prop :=
  ∃ h : π ≠ [], lineEval (π.getLast h) = 1 ∧ ∀ j (hj : j < π.length),
    (∀ Ps ∈ π[j], ∀ P ∈ Ps, P.totalDegree ≤ d) ∧
      ((∃ i, lineEval π[j] = ax i) ∨ ∃ P : Finset ℕ, P.card ≤ 2 ∧ (∀ p ∈ P, p < j) ∧
        ∀ x, (∀ p ∈ P, ∀ hp : p < π.length, lineEval π[p] x = 0) → lineEval π[j] x = 0)

noncomputable def pr (π : List (List (List (MvPolynomial (Fin n) (ZMod 2))))) : ℕ :=
  ((π.flatten.map List.prod).toFinset.filter fun P => P ≠ 0).card

theorem scalarSpan_list_sum {core : Finset (BoolFun n)} :
    ∀ l : List (BoolFun n), (∀ T ∈ l, T ∈ core) → ScalarSpan core l.sum
  | [], _ => ⟨0, by simp⟩
  | T :: l, hl => by
    rw [List.sum_cons]
    exact scalarSpan_add (scalarSpan_of_mem (hl T (by simp)))
      (scalarSpan_list_sum l fun T' hT' => hl T' (List.mem_cons_of_mem _ hT'))

theorem exists_binaryScalarRefutation_of_semanticSPSP {ax : Fin m → BoolFun n} {d : ℕ}
    {π : List (List (List (MvPolynomial (Fin n) (ZMod 2))))}
    (h : SemanticSPSPRefutation ax d π) :
    ∃ core : Finset (BoolFun n),
      BinaryScalarRefutation ax d core ∧ productCount core ≤ pr π + 1 := by
  obtain ⟨hne, hlast, hπ⟩ := h
  set core : Finset (BoolFun n) := insert 1 (π.flatten.toFinset.image fun Ps => evalHom Ps.prod)
  have hmem : ∀ j (hj : j < π.length), ∀ Ps ∈ π[j], evalHom Ps.prod ∈ core :=
    fun j hj Ps hPs => Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨Ps, List.mem_toFinset.2
      (List.mem_flatten.2 ⟨_, List.getElem_mem hj, hPs⟩), rfl⟩)
  have hspan : ∀ j (hj : j < π.length), ScalarSpan core (lineEval π[j]) := by
    intro j hj
    unfold lineEval
    refine scalarSpan_list_sum _ fun T hT => ?_
    obtain ⟨Ps, hPs, rfl⟩ := List.mem_map.1 hT
    exact hmem j hj Ps hPs
  have hprod : ∀ T ∈ core, IsProduct d T := by
    intro T hT
    rcases Finset.mem_insert.1 hT with rfl | hT
    · exact ⟨[], by simp, List.prod_nil.symm⟩
    · obtain ⟨Ps, hPs, rfl⟩ := Finset.mem_image.1 hT
      obtain ⟨l, hl, hPl⟩ := List.mem_flatten.1 (List.mem_toFinset.1 hPs)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      refine ⟨Ps.map evalHom, fun g hg => ?_, map_list_prod evalHom Ps⟩
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hg
      exact (degree_evalHom_le P).trans ((hπ j hj).1 Ps hPl P hP)
  have hlast' : (π.map lineEval).getLast (by simpa using hne) = 1 := by
    rw [List.getLast_map]
    exact hlast
  have href : Refutes ax 2 0 (ScalarSpan core) := by
    refine refutes_of_lines _ _ (π.map lineEval) _ hlast' fun j hj => ?_
    have hj' : j < π.length := by simpa using hj
    rw [List.getElem_map]
    rcases (hπ j hj').2 with hax | ⟨P, hP, hlt, himp⟩
    · exact Or.inl hax
    · refine Or.inr ⟨hspan j hj', P, hP, hlt, fun x hx => himp x fun p hp hpl => ?_⟩
      have h1 := hx p hp (by simpa using hpl)
      rwa [List.getElem_map] at h1
  have hsub : core.filter (fun T => T ≠ 0) ⊆
      insert 1 (((π.flatten.map List.prod).toFinset.filter fun P => P ≠ 0).image evalHom) := by
    intro T hT
    obtain ⟨hT, h0⟩ := Finset.mem_filter.1 hT
    rcases Finset.mem_insert.1 hT with rfl | hT
    · exact Finset.mem_insert_self _ _
    · obtain ⟨Ps, hPs, rfl⟩ := Finset.mem_image.1 hT
      refine Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨Ps.prod, Finset.mem_filter.2 ⟨List.mem_toFinset.2
          (List.mem_map.2 ⟨Ps, List.mem_toFinset.1 hPs, rfl⟩), fun h => h0 ?_⟩, rfl⟩)
      rw [h, map_zero]
  have hcard : productCount core ≤ pr π + 1 :=
    (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le 1))
  exact ⟨core, ⟨hprod, href⟩, hcard⟩

noncomputable def clauseFactors (s : Finset (Fin n)) (w : Point n) :
    List (MvPolynomial (Fin n) (ZMod 2)) :=
  s.toList.map fun v => X v + C ((if w v then 1 else 0) + 1)

noncomputable def orFactors (ax : Fin m → BoolFun n) (k : ℕ) :
    List (MvPolynomial (Fin n) (ZMod 2)) :=
  (List.range (k + 1)).map fun i => 1 + anfPoly (axN ax i)

theorem evalHom_prod_clauseFactors (s : Finset (Fin n)) (w : Point n) :
    evalHom (clauseFactors s w).prod = clauseAxiom s w := by
  have key : ∀ a c : Bool,
      ((if a = true then 1 else 0 : ZMod 2) + ((if c = true then 1 else 0) + 1)) =
        if a = c then 1 else 0 := by decide
  funext x
  rw [evalHom_apply, map_list_prod, clauseFactors, List.map_map, Finset.prod_map_toList]
  simp only [Function.comp_apply, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, key,
    clauseAxiom]
  split_ifs with h
  · exact Finset.prod_eq_one fun v hv => ite_eq_left (h v hv)
  · obtain ⟨v, hv, hne⟩ : ∃ v ∈ s, ¬ x v = w v := by
      by_contra hc
      exact h fun v hv => by_contra fun hn => hc ⟨v, hv, hn⟩
    exact Finset.prod_eq_zero hv (ite_eq_right hne)

theorem evalHom_prod_orFactors (ax : Fin m → BoolFun n) (k : ℕ) (x : Point n) :
    evalHom (orFactors ax k).prod x =
      ((List.range (k + 1)).map fun i => 1 + axN ax i x).prod := by
  rw [evalHom_apply, map_list_prod, orFactors, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, map_add, map_one]
  rw [← evalHom_apply, ((prop_depth4 (n := n)).1 _).2.1]

theorem exists_semanticSPSP_of_unsatisfiable {b : ℕ} (S : Scopes n b m) (σ : Signing n m)
    (hU : Unsatisfiable (axioms S σ)) (d : ℕ) (hd : b ≤ d) :
    ∃ π, SemanticSPSPRefutation (axioms S σ) d π ∧ pr π ≤ 2 * m + 1 := by
  obtain ⟨i₀, -⟩ := hU fun _ => false
  have hm := i₀.pos
  let line : Fin (m + m) → List (List (MvPolynomial (Fin n) (ZMod 2))) := fun j =>
    if h : (j : ℕ) < m then [clauseFactors (S ⟨j, h⟩).1 (σ ⟨j, h⟩)]
    else [[], orFactors (axioms S σ) (j - m)]
  have hor : ∀ k x, lineEval [[], orFactors (axioms S σ) k] x =
      1 + ((List.range (k + 1)).map fun i => 1 + axN (axioms S σ) i x).prod := by
    intro k x
    simp only [lineEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil,
      map_one, add_zero, Pi.add_apply, Pi.one_apply, evalHom_prod_orFactors]
  have hE : ∀ (j : ℕ) (hj : j < (List.ofFn line).length) (x : Point n),
      lineEval (List.ofFn line)[j] x = if h : j < m then axioms S σ ⟨j, h⟩ x
        else 1 + ((List.range (j - m + 1)).map fun i => 1 + axN (axioms S σ) i x).prod := by
    intro j hj x
    simp only [List.getElem_ofFn, line]
    split_ifs with h
    · simp only [lineEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        evalHom_prod_clauseFactors]
      rfl
    · exact hor _ x
  have hlen : (List.ofFn line).length = m + m := List.length_ofFn
  have hdeg1 : ∀ v (w : Point n) (s : Finset (Fin n)), v ∈ s → s.card ≤ d →
      (X v + C ((if w v then 1 else 0) + 1) : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ d := by
    intro v w s hv hs
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
      exact (Finset.card_pos.2 ⟨v, hv⟩).trans_le hs
    · rw [totalDegree_C]
      exact Nat.zero_le d
  refine ⟨List.ofFn line, ⟨fun h => ?_, ?_, ?_⟩, ?_⟩
  · have := congrArg List.length h
    rw [hlen, List.length_nil] at this
    omega
  · funext x
    rw [List.getLast_eq_getElem, hE, dite_eq_right (by rw [hlen]; omega), Pi.one_apply, hlen,
      show m + m - 1 - m + 1 = m by omega]
    obtain ⟨i, hi⟩ := hU x
    have h1 : axN (axioms S σ) i x = 1 := by
      rw [axN_of_lt _ i.isLt]
      exact zmod_two_eq_one_of_ne_zero _ hi
    rw [List.prod_eq_zero (List.mem_map.2 ⟨(i : ℕ), List.mem_range.2 i.isLt,
      by simp only [h1]; decide⟩),
      add_zero]
  · intro j hj
    have hj' : j < m + m := hlen ▸ hj
    refine ⟨?_, ?_⟩
    · simp only [List.getElem_ofFn, line]
      split_ifs with h
      · intro Ps hPs P hP
        rw [List.mem_singleton] at hPs
        subst hPs
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hP
        exact hdeg1 v _ _ (Finset.mem_toList.1 hv) ((S ⟨j, h⟩).2.trans_le hd)
      · intro Ps hPs P hP
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hPs
        rcases hPs with rfl | rfl
        · simp at hP
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hP
          refine (totalDegree_add _ _).trans
            (max_le (by rw [totalDegree_one]; exact Nat.zero_le d) ?_)
          rw [(prop_depth4 (n := n)).2.2.1 _]
          exact (degree_axN _ (fun i => (clause_axiom_semantics S σ).2.2.2.1 i) i).trans hd
    · by_cases h : j < m
      · left
        refine ⟨⟨j, h⟩, funext fun x => ?_⟩
        rw [hE, dite_eq_left h]
      · right
        refine ⟨{j - m, j - 1}, Finset.card_le_two, ?_, fun x hx => ?_⟩
        · intro p hp
          rw [Finset.mem_insert, Finset.mem_singleton] at hp
          omega
        · have h0 := hx (j - m) (by simp) (by rw [hlen]; omega)
          rw [hE, dite_eq_left (by omega)] at h0
          rw [hE, dite_eq_right h]
          rw [← axN_of_lt (axioms S σ) (show j - m < m by omega)] at h0
          rcases Nat.eq_zero_or_pos (j - m) with h1 | h1
          · rw [h1, zero_add, List.range_one]
            rw [h1] at h0
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h0, add_zero,
              mul_one]
            decide
          · have h2 := hx (j - 1) (by simp) (by rw [hlen]; omega)
            rw [hE, dite_eq_right (by omega), show j - 1 - m + 1 = j - m by omega] at h2
            rw [List.range_succ (n := j - m), List.map_append, List.prod_append]
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h0, add_zero,
              mul_one]
            exact h2
  · unfold pr
    rw [show ∀ l : List (List (MvPolynomial (Fin n) (ZMod 2))),
      (l.map List.prod).toFinset = l.toFinset.image List.prod from
        fun _ => Finset.ext fun _ => by simp]
    refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ((Finset.card_le_card (t :=
      (Finset.univ.image fun i : Fin m => clauseFactors (S i).1 (σ i)) ∪
        insert [] ((Finset.range m).image (orFactors (axioms S σ)))) ?_).trans ?_))
    · intro Ps hPs
      obtain ⟨l, hl, hPs⟩ := List.mem_flatten.1 (List.mem_toFinset.1 hPs)
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
      have hj := j.isLt
      simp only [line] at hPs
      split_ifs at hPs with h
      · rw [List.mem_singleton] at hPs
        subst hPs
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hPs
        rcases hPs with rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))
    · refine (Finset.card_union_le _ _).trans ?_
      have h1 : (Finset.univ.image fun i : Fin m => clauseFactors (S i).1 (σ i)).card ≤ m :=
        Finset.card_image_le.trans (by simp)
      have h2 : ((Finset.range m).image (orFactors (axioms S σ))).card ≤ m :=
        Finset.card_image_le.trans (by simp)
      have h3 := Finset.card_insert_le ([] : List (MvPolynomial (Fin n) (ZMod 2)))
        ((Finset.range m).image (orFactors (axioms S σ)))
      omega

theorem prop_pr (d : ℕ) :
    (∀ (ax : Fin m → BoolFun n) (π : List (List (List (MvPolynomial (Fin n) (ZMod 2))))),
      SemanticSPSPRefutation ax d π →
        ∃ core : Finset (BoolFun n),
          BinaryScalarRefutation ax d core ∧ productCount core ≤ pr π + 1) ∧
    ∀ {b : ℕ} (S : Scopes n b m) (σ : Signing n m), Unsatisfiable (axioms S σ) → b ≤ d →
      ∃ π, SemanticSPSPRefutation (axioms S σ) d π ∧ pr π ≤ 2 * m + 1 :=
  ⟨fun _ _ h => exists_binaryScalarRefutation_of_semanticSPSP h,
    fun S σ hU hd => exists_semanticSPSP_of_unsatisfiable S σ hU d hd⟩

theorem pr_lower (b : ℕ) (hb : 3 ≤ b) (α : ℝ) (hα : 0 < α) :
    0 < cLower b α ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        ∀ (σ : Signing n (clauseCount α n)) (w : ℕ), w ≤ b - 1 →
          ∀ π, SemanticSPSPRefutation (axioms S σ) w π →
            Real.exp (cLower b α * n) ≤ pr π + 1 := by
  obtain ⟨hc, h⟩ := thm_lower_explicit b hb α hα
  refine ⟨hc, WithHighProb.mono h (Filter.Eventually.of_forall
    fun n S hS σ w hw π hπ => ?_)⟩
  obtain ⟨core, hcore, hcard⟩ := exists_binaryScalarRefutation_of_semanticSPSP hπ
  exact (hS σ core ((lem_degmono hw).2.1 _ _ _ hcore)).trans (by exact_mod_cast hcard)

noncomputable def resLineFun (ℓ : List (MvPolynomial (Fin n) (ZMod 2) × ZMod 2)) : BoolFun n :=
  (ℓ.map fun gc => evalHom gc.1 + fun _ => gc.2).prod

theorem resLineFun_eq_zero_iff (ℓ : List (MvPolynomial (Fin n) (ZMod 2) × ZMod 2))
    (x : Point n) : resLineFun ℓ x = 0 ↔ ∃ gc ∈ ℓ, evalHom gc.1 x = gc.2 := by
  have h : resLineFun ℓ x = (ℓ.map fun gc => evalHom gc.1 x + gc.2).prod := by
    induction ℓ with
    | nil => simp [resLineFun]
    | cons gc ℓ ih =>
      simp only [resLineFun, List.map_cons, List.prod_cons] at ih ⊢
      rw [Pi.mul_apply, ih]
      rfl
  rw [h, List.prod_eq_zero_iff, List.mem_map]
  refine exists_congr fun gc => and_congr_right fun _ => ?_
  rw [add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two]

def SemanticResPCRefutation (ax : Fin m → BoolFun n) (d : ℕ)
    (π : List (List (MvPolynomial (Fin n) (ZMod 2) × ZMod 2))) : Prop :=
  ∃ h : π ≠ [], π.getLast h = [] ∧ ∀ j (hj : j < π.length),
    (∀ gc ∈ π[j], gc.1.totalDegree ≤ d) ∧
      ((∃ i, resLineFun π[j] = ax i) ∨ ∃ P : Finset ℕ, P.card ≤ 2 ∧ (∀ p ∈ P, p < j) ∧
        ∀ x, (∀ p ∈ P, ∀ hp : p < π.length, resLineFun π[p] x = 0) → resLineFun π[j] x = 0)

theorem exists_binaryScalarRefutation_of_semanticResPC {ax : Fin m → BoolFun n} {d : ℕ}
    {π : List (List (MvPolynomial (Fin n) (ZMod 2) × ZMod 2))}
    (h : SemanticResPCRefutation ax d π) :
    ∃ core : Finset (BoolFun n),
      BinaryScalarRefutation ax d core ∧ productCount core ≤ π.length := by
  obtain ⟨hne, hlast, hπ⟩ := h
  refine ⟨(π.map resLineFun).toFinset, ⟨fun T hT => ?_, ?_⟩, ?_⟩
  · obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hT)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hℓ
    refine ⟨π[j].map fun gc => evalHom gc.1 + fun _ => gc.2, fun g hg => ?_, rfl⟩
    obtain ⟨gc, hgc, rfl⟩ := List.mem_map.1 hg
    refine (degree_add_le _ _).trans (max_le ?_ (by rw [degree_const]; exact Nat.zero_le d))
    exact (degree_evalHom_le _).trans ((hπ j hj).1 gc hgc)
  · refine refutes_of_lines _ _ (π.map resLineFun) (by simpa using hne)
      (by rw [List.getLast_map, hlast]; simp [resLineFun]) fun j hj => ?_
    rw [List.length_map] at hj
    simp only [List.getElem_map]
    rcases (hπ j hj).2 with hax | ⟨P, hP, hlt, himp⟩
    · exact Or.inl hax
    · exact Or.inr ⟨scalarSpan_of_mem (List.mem_toFinset.2 (List.mem_map.2
        ⟨_, List.getElem_mem _, rfl⟩)), P, hP, hlt,
        fun x hx => himp x fun p hp hpl => by simpa using hx p hp (by simpa using hpl)⟩
  · exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans (by simp))

theorem resPC_lower (b : ℕ) (hb : 3 ≤ b) (α : ℝ) (hα : 0 < α) :
    0 < cLower b α ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        ∀ (σ : Signing n (clauseCount α n)) (d : ℕ), d ≤ b - 1 →
          ∀ π, SemanticResPCRefutation (axioms S σ) d π →
            Real.exp (cLower b α * n) ≤ π.length := by
  obtain ⟨hc, h⟩ := thm_lower_explicit b hb α hα
  refine ⟨hc, WithHighProb.mono h (Filter.Eventually.of_forall
    fun n S hS σ d hd π hπ => ?_)⟩
  obtain ⟨core, hcore, hcard⟩ := exists_binaryScalarRefutation_of_semanticResPC hπ
  exact (hS σ core ((lem_degmono hd).2.1 _ _ _ hcore)).trans (by exact_mod_cast hcard)

end P0004
