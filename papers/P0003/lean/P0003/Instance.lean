import P0003.Operator

namespace P0003

open B0010 B0010.Statements

variable {n : ℕ}

structure Constraint (n : ℕ) where
  arity : ℕ
  scope : Fin arity → Fin n
  relation : (Fin arity → Bool) → Prop

def PartialHom (I : List (Constraint n)) (U : Finset (Fin n)) (s : Partial U) : Prop :=
  ∀ c ∈ I, ∀ hc : ∀ i, c.scope i ∈ U, c.relation fun i => s ⟨c.scope i, hc i⟩

def clauseConstraint (c : Clause n) : Constraint n :=
  ⟨c.length, fun i => (c.get i).1, fun v => ∃ i, v i = (c.get i).2⟩

def cnfInstance (F : CNF n) : List (Constraint n) :=
  F.map clauseConstraint

def localHoms (I : List (Constraint n)) (k : ℕ) : Family n :=
  fun U s => U.card ≤ k ∧ PartialHom I U s

theorem localHoms_cnfInstance (F : CNF n) (k : ℕ) : localHoms (cnfInstance F) k = localHom F k := by
  refine family_ext (fun U s ⟨hk, hs⟩ => ⟨hk, fun c hc hU => ?_⟩) fun U s ⟨hk, hs⟩ =>
    ⟨hk, fun c' hc' hU => ?_⟩
  · obtain ⟨i, hi⟩ := hs (clauseConstraint c) (List.mem_map_of_mem hc) fun i =>
      hU _ (List.get_mem c i)
    exact ⟨c.get i, List.get_mem c i, hi⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨l, hl, e⟩ := hs c hc fun l hl => by
      obtain ⟨i, rfl⟩ := List.get_of_mem hl
      exact hU i
    obtain ⟨i, rfl⟩ := List.get_of_mem hl
    exact ⟨i, e⟩

def ZExtendable (k : ℕ) (S : Family n) (C : Finset (Fin n)) (s : Partial C) : Prop :=
  ∃ hC : C.card ≤ k, ∃ r : (U : Finset (Fin n)) → U.card ≤ k → Partial U → ℤ,
    (∀ U hU t, r U hU t ≠ 0 → S U t) ∧
    (∀ t, r C hC t = if t = s then 1 else 0) ∧
    ∀ (U W : Finset (Fin n)) (hU : U.card ≤ k) (hW : W.card ≤ k),
      marginal (Finset.inter_subset_left : U ∩ W ⊆ U) (r U hU) =
        marginal (Finset.inter_subset_right : U ∩ W ⊆ W) (r W hW)

def conghaileOperator (k : ℕ) (S : Family n) : Family n :=
  fun C s => S C s ∧
    (C.card < k → ∀ x : Fin n, ∃ s' : Partial (insert x C),
      S (insert x C) s' ∧ restrict (Finset.subset_insert x C) s' = s) ∧
    ZExtendable k S C s

def conghaileFixpoint (F : CNF n) (k : ℕ) : Family n :=
  fun U s => ∃ T : Family n, Subfamily T (localHoms (cnfInstance F) k) ∧ DownwardClosed T ∧
    conghaileOperator k T = T ∧ T U s

theorem zExtendable_iff {k : ℕ} {S : Family n} (hS : ∀ U s, S U s → U.card ≤ k)
    {C : Finset (Fin n)} {s : Partial C} : ZExtendable k S C s ↔ IntegerExtendable k S C s := by
  constructor
  · rintro ⟨hC, r, hsupp, hpin, hc⟩
    refine ⟨fun U => if h : U.card ≤ k then r U h else 0, fun U t ht => ?_, fun t => ?_,
      fun U W hU hW => ?_⟩
    · dsimp only at ht
      by_cases h : U.card ≤ k
      · rw [dite_eq_left h] at ht
        exact hsupp U h t ht
      · rw [dite_eq_right h] at ht
        exact absurd rfl ht
    · dsimp only
      rw [dite_eq_left hC]
      exact hpin t
    · dsimp only
      rw [dite_eq_left hU, dite_eq_left hW]
      exact hc U W hU hW
  · rintro ⟨r, hsupp, hpin, hc⟩
    have hs : S C s := hsupp C s (by rw [hpin, ite_eq_left rfl]; exact one_ne_zero)
    exact ⟨hS C s hs, fun U _ => r U, fun U _ t => hsupp U t, hpin, hc⟩

theorem conghaileOperator_eq {k : ℕ} {S : Family n} (hS : ∀ U s, S U s → U.card ≤ k) :
    conghaileOperator k S = operator k S :=
  funext fun _ => funext fun _ => propext (and_congr_right' (and_congr_right' (zExtendable_iff hS)))

theorem conghaileFixpoint_eq (F : CNF n) (k : ℕ) :
    conghaileFixpoint F k = greatestFixpoint F k ∧
      ((∃ U s, conghaileFixpoint F k U s) ↔ CohomologicallyConsistent F k) := by
  obtain ⟨-, -, hfix, hL, hmax, -⟩ := prop_operator F k
  refine eq_greatestFixpoint_and (family_ext (fun U s ⟨T, hT, _, hT', hs⟩ => ?_) fun U s hs =>
    ⟨greatestFixpoint F k, by rw [localHoms_cnfInstance]; exact hL,
      downwardClosed_of_fixpoint hL fun _ _ h => by rwa [hfix],
      (conghaileOperator_eq fun V w hw => (hL V w hw).1).trans hfix, hs⟩)
  rw [localHoms_cnfInstance] at hT
  exact hmax T hT ((conghaileOperator_eq fun V w hw => (hT V w hw).1).symm.trans hT') U s hs

theorem conghaileOperator_iterate_eq (F : CNF n) (k : ℕ) :
    ∀ m, (conghaileOperator k)^[m] (localHom F k) = (operator k)^[m] (localHom F k)
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      conghaileOperator_iterate_eq F k m]
    exact conghaileOperator_eq fun U s h =>
      (show localHom F k U s from iterate_anti k _ (Nat.zero_le m) U s h).1

theorem integerExtendable_zero_and_not_zExtendable {S : Family n} {C : Finset (Fin n)}
    {s : Partial C} (hs : S C s) (hC : C.Nonempty) :
    IntegerExtendable 0 S C s ∧ ¬ ZExtendable 0 S C s := by
  classical
  refine ⟨⟨fun U u => if (⟨U, u⟩ : Σ U : Finset (Fin n), Partial U) = ⟨C, s⟩ then 1 else 0,
    fun U u hu => ?_, fun u => by by_cases hu : u = s <;> simp [hu], fun U W hU hW => ?_⟩, ?_⟩
  · have e : (⟨U, u⟩ : Σ U : Finset (Fin n), Partial U) = ⟨C, s⟩ := by
      by_contra hn
      exact hu (ite_eq_right hn)
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 e
    rw [eq_of_heq h]
    exact hs
  · obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hU)
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hW)
    rfl
  · rintro ⟨h, -⟩
    exact hC.card_pos.ne' (Nat.le_zero.1 h)

end P0003
