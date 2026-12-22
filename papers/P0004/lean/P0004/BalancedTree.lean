module

public import B0014.Completeness

@[expose] public section

namespace P0004

open B0014 B0014.Statements

variable {n m : ℕ}

def lineAt (ls : List (BoolFun n)) (j : ℕ) : BoolFun n := (ls[j]?).getD 0

def IsLine (ax : Fin m → BoolFun n) (Rep : BoolFun n → Prop) (ls : List (BoolFun n))
    (j : ℕ) : Prop :=
  (∃ i, lineAt ls j = ax i) ∨ (Rep (lineAt ls j) ∧ ∃ p q, p < j ∧ q < j ∧
    ∀ x, lineAt ls p x = 0 → lineAt ls q x = 0 → lineAt ls j x = 0)

theorem refutes_of_list (ax : Fin m → BoolFun n) (Rep : BoolFun n → Prop)
    (ls : List (BoolFun n)) (hlen : 0 < ls.length) (hlast : lineAt ls (ls.length - 1) = 1)
    (h : ∀ j < ls.length, IsLine ax Rep ls j) : Refutes ax 2 0 Rep := by
  refine ⟨ls.length - 1, fun l => lineAt ls l, ?_, fun l => ?_⟩
  · simpa using hlast
  · have hl := l.isLt
    rcases h l (by omega) with h1 | ⟨hR, p, q, hp, hq, himp⟩
    · exact Or.inl h1
    · refine Or.inr ⟨hR, {⟨p, by omega⟩, ⟨q, by omega⟩}, ∅, Finset.card_le_two, by simp, ?_, ?_⟩
      · intro r hr
        rw [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact hp
        · exact hq
      · intro x hx _
        exact himp x (hx _ (Finset.mem_insert_self _ _))
          (hx _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

theorem lineAt_append_left {l1 : List (BoolFun n)} (l2 : List (BoolFun n)) {j : ℕ}
    (h : j < l1.length) : lineAt (l1 ++ l2) j = lineAt l1 j := by
  rw [lineAt, lineAt, List.getElem?_append_left h]

theorem lineAt_append_right (l1 l2 : List (BoolFun n)) (j : ℕ) :
    lineAt (l1 ++ l2) (l1.length + j) = lineAt l2 j := by
  rw [lineAt, lineAt, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem isLine_append_left {ax : Fin m → BoolFun n} {Rep : BoolFun n → Prop}
    {l1 : List (BoolFun n)} (l2 : List (BoolFun n)) {j : ℕ} (hj : j < l1.length)
    (h : IsLine ax Rep l1 j) : IsLine ax Rep (l1 ++ l2) j := by
  unfold IsLine at h ⊢
  rw [lineAt_append_left l2 hj]
  exact h.imp id fun ⟨hR, p, q, hp, hq, himp⟩ => ⟨hR, p, q, hp, hq, by
    rwa [lineAt_append_left (j := p) l2 (by omega), lineAt_append_left (j := q) l2 (by omega)]⟩

theorem isLine_append_right {ax : Fin m → BoolFun n} {Rep : BoolFun n → Prop}
    (l1 : List (BoolFun n)) {l2 : List (BoolFun n)} {j : ℕ}
    (h : IsLine ax Rep l2 j) : IsLine ax Rep (l1 ++ l2) (l1.length + j) := by
  unfold IsLine at h ⊢
  rw [lineAt_append_right]
  exact h.imp id fun ⟨hR, p, q, hp, hq, himp⟩ =>
    ⟨hR, l1.length + p, l1.length + q, by omega, by omega, by rwa [lineAt_append_right,
      lineAt_append_right]⟩

def blockProd (ax : Fin m → BoolFun n) (lo len : ℕ) : BoolFun n :=
  ∏ i ∈ Finset.range len, (1 + axN ax (lo + i))

def treeLines (ax : Fin m → BoolFun n) : ℕ → ℕ → List (BoolFun n)
  | _, 0 => []
  | lo, 1 => [axN ax lo]
  | lo, len + 2 => treeLines ax lo ((len + 2) / 2) ++
      treeLines ax (lo + (len + 2) / 2) (len + 2 - (len + 2) / 2) ++ [1 + blockProd ax lo (len + 2)]
termination_by _ len => len
decreasing_by all_goals omega

def internalNodes : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | _, 1 => []
  | lo, len + 2 => internalNodes lo ((len + 2) / 2) ++
      internalNodes (lo + (len + 2) / 2) (len + 2 - (len + 2) / 2) ++ [(lo, len + 2)]
termination_by _ len => len
decreasing_by all_goals omega

theorem blockProd_add (ax : Fin m → BoolFun n) (lo h r : ℕ) :
    blockProd ax lo (h + r) = blockProd ax lo h * blockProd ax (lo + h) r := by
  unfold blockProd
  rw [Finset.prod_range_add]
  congr 1
  exact Finset.prod_congr rfl fun x _ => by rw [add_assoc]

theorem length_internalNodes : ∀ len lo, 1 ≤ len → (internalNodes lo len).length = len - 1 := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo hlen
    rcases Nat.lt_or_ge len 2 with hl2 | hl2
    · obtain rfl : len = 1 := by omega
      simp [internalNodes]
    · obtain ⟨k, rfl⟩ : ∃ k, len = k + 2 := ⟨len - 2, by omega⟩
      rw [internalNodes, List.length_append, List.length_append,
        ih ((k + 2) / 2) (by omega) lo (by omega),
        ih (k + 2 - (k + 2) / 2) (by omega) (lo + (k + 2) / 2) (by omega)]
      simp only [List.length_singleton]
      omega

theorem isLine_treeLines (ax : Fin m → BoolFun n) (Rep : BoolFun n → Prop) :
    ∀ len lo, 1 ≤ len → lo + len ≤ m →
      (∀ x ∈ internalNodes lo len, Rep (1 + blockProd ax x.1 x.2)) →
      (∀ j < (treeLines ax lo len).length, IsLine ax Rep (treeLines ax lo len) j) ∧
      0 < (treeLines ax lo len).length ∧
      lineAt (treeLines ax lo len) ((treeLines ax lo len).length - 1) =
        1 + blockProd ax lo len := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo hlen hm hRep
    rcases Nat.lt_or_ge len 2 with hl2 | hl2
    · obtain rfl : len = 1 := by omega
      have e : treeLines ax lo 1 = [axN ax lo] := by rw [treeLines]
      rw [e]
      have hl : lineAt [axN ax lo] 0 = axN ax lo := by simp [lineAt]
      refine ⟨fun j hj => ?_, by simp, ?_⟩
      · have hj0 : j = 0 := by simpa using hj
        subst hj0
        exact Or.inl ⟨⟨lo, by omega⟩, hl.trans (axN_of_lt ax (by omega))⟩
      · simp only [List.length_singleton, Nat.sub_self]
        rw [hl, blockProd, Finset.prod_range_one, add_zero]
        funext x
        show _ = (1 : ZMod 2) + (1 + _)
        rw [← add_assoc, zmod_two_add_self, zero_add]
    · obtain ⟨k, rfl⟩ : ∃ k, len = k + 2 := ⟨len - 2, by omega⟩
      set h := (k + 2) / 2 with hh
      set r := k + 2 - (k + 2) / 2 with hr
      have e : treeLines ax lo (k + 2) =
          treeLines ax lo h ++ treeLines ax (lo + h) r ++ [1 + blockProd ax lo (k + 2)] := by
        rw [treeLines]
      have eN : internalNodes lo (k + 2) =
          internalNodes lo h ++ internalNodes (lo + h) r ++ [(lo, k + 2)] := by
        rw [internalNodes]
      rw [e]
      have hRA : ∀ x ∈ internalNodes lo h, Rep (1 + blockProd ax x.1 x.2) := fun x hx =>
        hRep x (by rw [eN]; simp [hx])
      have hRB : ∀ x ∈ internalNodes (lo + h) r, Rep (1 + blockProd ax x.1 x.2) := fun x hx =>
        hRep x (by rw [eN]; simp [hx])
      have hRv : Rep (1 + blockProd ax lo (k + 2)) := hRep (lo, k + 2) (by rw [eN]; simp)
      obtain ⟨hA, hA0, hAl⟩ := ih h (by omega) lo (by omega) (by omega) hRA
      obtain ⟨hB, hB0, hBl⟩ := ih r (by omega) (lo + h) (by omega) (by omega) hRB
      set A := treeLines ax lo h
      set B := treeLines ax (lo + h) r
      set v := 1 + blockProd ax lo (k + 2) with hv
      have hlenAB : (A ++ B).length = A.length + B.length := List.length_append
      have hlast : lineAt (A ++ B ++ [v]) ((A ++ B).length + 0) = v := by
        rw [lineAt_append_right]
        simp [lineAt]
      refine ⟨fun j hj => ?_, by simp, ?_⟩
      · simp only [List.length_append, List.length_singleton] at hj
        rcases lt_or_ge j A.length with hjA | hjA
        · exact isLine_append_left [v] (by omega) (isLine_append_left B hjA (hA j hjA))
        rcases lt_or_ge j (A.length + B.length) with hjB | hjB
        · obtain ⟨j', rfl⟩ : ∃ j', j = A.length + j' := ⟨j - A.length, by omega⟩
          exact isLine_append_left [v] (by omega)
            (isLine_append_right A (hB j' (by omega)))
        · have hj' : j = (A ++ B).length + 0 := by omega
          rw [hj']
          refine Or.inr ⟨by rw [hlast]; exact hRv, A.length - 1, A.length + (B.length - 1),
            by omega, by omega, fun x hx1 hx2 => ?_⟩
          rw [lineAt_append_left (l1 := A ++ B) (j := A.length - 1) [v] (by omega),
            lineAt_append_left (l1 := A) (j := A.length - 1) B (by omega), hAl] at hx1
          rw [lineAt_append_left (l1 := A ++ B) (j := A.length + (B.length - 1)) [v]
            (by omega), lineAt_append_right A B (B.length - 1), hBl] at hx2
          rw [hlast, hv]
          have hs : blockProd ax lo (k + 2) = blockProd ax lo h * blockProd ax (lo + h) r := by
            rw [← blockProd_add]
            congr 1
            omega
          have h1 : blockProd ax lo h x = 1 := zmod_two_eq_one_of_one_add _ hx1
          have h2 : blockProd ax (lo + h) r x = 1 := zmod_two_eq_one_of_one_add _ hx2
          show 1 + blockProd ax lo (k + 2) x = 0
          rw [hs, Pi.mul_apply, h1, h2]
          decide
      · have hl : (A ++ B ++ [v]).length - 1 = (A ++ B).length + 0 := by simp
        rw [hl, hlast]

theorem isProduct_blockProd {d : ℕ} (ax : Fin m → BoolFun n) (hd : ∀ i, degree (ax i) ≤ d)
    (lo len : ℕ) : IsProduct d (blockProd ax lo len) := by
  refine ⟨(Finset.range len).toList.map fun i => 1 + axN ax (lo + i), ?_,
    (Finset.prod_map_toList _ _).symm⟩
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hg
  exact (degree_add_le _ _).trans (max_le ((show degree (1 : BoolFun n) = 0 from
    degree_const 1).trans_le (Nat.zero_le d)) (degree_axN ax hd _))

theorem blockProd_eq_zero (ax : Fin m → BoolFun n) (hU : Unsatisfiable ax) :
    blockProd ax 0 m = 0 := by
  funext x
  obtain ⟨i, hi⟩ := hU x
  unfold blockProd
  rw [Finset.prod_apply]
  refine Finset.prod_eq_zero (i := (i : ℕ)) (Finset.mem_range.2 i.isLt) ?_
  rw [Pi.add_apply, zero_add, axN_of_lt ax i.isLt, zmod_two_eq_one_of_ne_zero _ hi]
  show (1 : ZMod 2) + 1 = 0
  decide

noncomputable def treeCore (ax : Fin m → BoolFun n) : Finset (BoolFun n) :=
  insert 1 (((internalNodes 0 m).dropLast.map fun x => blockProd ax x.1 x.2).toFinset)

theorem balanced_tree_core (ax : Fin m → BoolFun n) (hU : Unsatisfiable ax) (d : ℕ)
    (hd : ∀ i, degree (ax i) ≤ d) :
    BinaryScalarRefutation ax d (treeCore ax) ∧
      (treeCore ax).card ≤ m ∧ productCount (treeCore ax) ≤ m := by
  have hm : 0 < m := by
    rcases m with _ | m
    · obtain ⟨i, _⟩ := hU fun _ => false
      exact i.elim0
    · exact Nat.succ_pos m
  have hz := blockProd_eq_zero ax hU
  have hRep : ∀ x ∈ internalNodes 0 m, ScalarSpan (treeCore ax) (1 + blockProd ax x.1 x.2) := by
    intro x hx
    have h1 : ScalarSpan (treeCore ax) 1 := scalarSpan_of_mem (Finset.mem_insert_self _ _)
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · obtain rfl : m = 1 := by omega
      simp [internalNodes] at hx
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have eN : internalNodes 0 m = (internalNodes 0 ((k + 2) / 2) ++
          internalNodes (0 + (k + 2) / 2) (k + 2 - (k + 2) / 2)) ++ [(0, m)] := by
        subst hk
        rw [internalNodes]
      rw [eN, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · refine scalarSpan_add h1 (scalarSpan_of_mem (Finset.mem_insert_of_mem ?_))
        rw [List.mem_toFinset, eN, List.dropLast_concat]
        exact List.mem_map.2 ⟨x, hx, rfl⟩
      · show ScalarSpan (treeCore ax) (1 + blockProd ax 0 m)
        rw [hz, add_zero]
        exact h1
  obtain ⟨hv, hpos, hlast⟩ := isLine_treeLines ax (ScalarSpan (treeCore ax)) m 0 hm (by omega) hRep
  have hcard : (treeCore ax).card ≤ m := by
    have hc := Finset.card_insert_le (1 : BoolFun n)
      (((internalNodes 0 m).dropLast.map fun x => blockProd ax x.1 x.2).toFinset)
    have h2 :=
      List.toFinset_card_le ((internalNodes 0 m).dropLast.map fun x => blockProd ax x.1 x.2)
    rw [List.length_map, List.length_dropLast, length_internalNodes m 0 hm] at h2
    unfold treeCore
    omega
  refine ⟨⟨fun T hT => ?_, refutes_of_list ax _ _ hpos ?_ hv⟩, hcard,
    (Finset.card_filter_le _ _).trans hcard⟩
  · rcases Finset.mem_insert.1 hT with rfl | hT
    · exact ⟨[], by simp, by simp⟩
    · obtain ⟨x, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hT)
      exact isProduct_blockProd ax hd x.1 x.2
  · rw [hlast, hz, add_zero]

theorem upper_balanced_tree {b : ℕ} (S : Scopes n b m) (σ : Signing n m)
    (hU : Unsatisfiable (axioms S σ)) :
    BinaryScalarRefutation (axioms S σ) b (treeCore (axioms S σ)) ∧
      (treeCore (axioms S σ)).card ≤ m ∧ productCount (treeCore (axioms S σ)) ≤ m :=
  balanced_tree_core _ hU b fun i => (degree_clauseAxiom _ _).trans_eq (S i).2

end P0004
