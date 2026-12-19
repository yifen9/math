import B0010.Verify

namespace P0003

open B0010 B0010.Statements

variable {n : ℕ}

def operator (k : ℕ) (S : Family n) : Family n :=
  fun C s => S C s ∧
    (C.card < k → ∀ x : Fin n, ∃ s' : Partial (insert x C),
      S (insert x C) s' ∧ restrict (Finset.subset_insert x C) s' = s) ∧
    IntegerExtendable k S C s

def greatestFixpoint (F : CNF n) (k : ℕ) : Family n :=
  fun U s => ∀ m, (operator k)^[m] (localHom F k) U s

theorem family_ext {S T : Family n} (h : Subfamily S T) (h' : Subfamily T S) : S = T :=
  funext fun U => funext fun s => propext ⟨h U s, h' U s⟩

theorem operator_sub (k : ℕ) (S : Family n) : Subfamily (operator k S) S :=
  fun _ _ h => h.1

theorem operator_mono {k : ℕ} {S S' : Family n} (h : Subfamily S S') :
    Subfamily (operator k S) (operator k S') := by
  rintro C s ⟨hs, hf, he⟩
  refine ⟨h C s hs, fun hC x => ?_, integerExtendable_mono h he⟩
  obtain ⟨s', hs', hr⟩ := hf hC x
  exact ⟨s', h _ s' hs', hr⟩

theorem iterate_antitone (k : ℕ) (S : Family n) (m : ℕ) :
    Subfamily ((operator k)^[m + 1] S) ((operator k)^[m] S) := by
  rw [Function.iterate_succ_apply']
  exact operator_sub k _

theorem iterate_anti (k : ℕ) (S : Family n) {m m' : ℕ} (h : m ≤ m') :
    Subfamily ((operator k)^[m'] S) ((operator k)^[m] S) := by
  induction h with
  | refl => exact fun _ _ hs => hs
  | step _ ih => exact fun U s hs => ih U s (iterate_antitone k S _ U s hs)

theorem rounds_sub_operator (F : CNF n) (k r : ℕ) :
    Subfamily (rounds F k (r + 1)) (operator k (rounds F k r)) := by
  intro C s hs
  refine ⟨rounds_antitone F k r C s hs, fun hC x => ?_, ?_⟩
  · obtain ⟨s', hs', hr⟩ := (rounds_consistent F k (r + 1)).2 C s hs hC x
    exact ⟨s', rounds_antitone F k r _ s' hs', hr⟩
  · rw [rounds_succ] at hs
    exact (closure_sub k _ C s hs).2

theorem rounds_sub_iterate (F : CNF n) (k : ℕ) :
    ∀ r, Subfamily (rounds F k r) ((operator k)^[r] (localHom F k))
  | 0 => rounds_sub_localHom F k 0
  | r + 1 => by
    rw [Function.iterate_succ_apply']
    exact fun C s hs =>
      operator_mono (rounds_sub_iterate F k r) C s (rounds_sub_operator F k r C s hs)

theorem sub_operator_of_consistent {k : ℕ} {S : Family n} (hc : Consistent k S)
    (he : ∀ U s, S U s → IntegerExtendable k S U s) : Subfamily S (operator k S) :=
  fun C s hs => ⟨hs, fun hC x => hc.2 C s hs hC x, he C s hs⟩

theorem sub_iterate {k : ℕ} {S T : Family n} (hT : Subfamily S T)
    (hS : Subfamily S (operator k S)) : ∀ m, Subfamily S ((operator k)^[m] T)
  | 0 => hT
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact fun C s hs => operator_mono (sub_iterate hT hS m) C s (hS C s hs)

theorem exists_iterate_stable (k : ℕ) (S : Family n) :
    ∃ m, Subfamily ((operator k)^[m] S) ((operator k)^[m + 1] S) := by
  by_contra hne
  have key : ∀ m, (sectionSet ((operator k)^[m] S)).card + m ≤ (sectionSet S).card := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsub := sectionSet_mono (iterate_antitone k S m)
      have hne' : sectionSet ((operator k)^[m + 1] S) ≠ sectionSet ((operator k)^[m] S) := by
        intro e
        apply hne
        refine ⟨m, fun U s hs => ?_⟩
        have hm : (⟨U, s⟩ : Σ U : Finset (Fin n), Partial U) ∈
            sectionSet ((operator k)^[m + 1] S) := by
          rw [e]
          exact mem_sectionSet.2 hs
        exact mem_sectionSet.1 hm
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne'⟩)
      omega
  have h := key ((sectionSet S).card + 1)
  omega

theorem iterate_eq_of_stable {k : ℕ} {S : Family n} {m : ℕ}
    (hm : Subfamily ((operator k)^[m] S) ((operator k)^[m + 1] S)) :
    ∀ j, (operator k)^[m + j] S = (operator k)^[m] S
  | 0 => rfl
  | j + 1 => by
    have e := family_ext (iterate_antitone k S m) hm
    rw [Function.iterate_succ_apply'] at e
    rw [show m + (j + 1) = m + j + 1 by omega, Function.iterate_succ_apply',
      iterate_eq_of_stable hm j]
    exact e

theorem greatestFixpoint_eq {F : CNF n} {k m : ℕ}
    (hm : Subfamily ((operator k)^[m] (localHom F k)) ((operator k)^[m + 1] (localHom F k))) :
    greatestFixpoint F k = (operator k)^[m] (localHom F k) := by
  refine family_ext (fun U s h => h m) fun U s h j => ?_
  rcases le_total j m with hj | hj
  · exact iterate_anti k _ hj U s h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [iterate_eq_of_stable hm i]
    exact h

theorem downwardClosed_of_fixpoint {F : CNF n} {k : ℕ} {S : Family n}
    (hL : Subfamily S (localHom F k)) (hS : Subfamily S (operator k S)) : DownwardClosed S := by
  intro U W h s hs
  obtain ⟨r, hsupp, hpin, hc⟩ := exists_compatible_of_integerExtendable (hS W s hs).2.2
  apply hsupp U
  rw [← hc U W h (hL W s hs).1]
  unfold marginal
  rw [Finset.sum_eq_single s]
  · simp [hpin]
  · intro b _ hb
    simp [hpin, hb]
  · simp

theorem consistent_of_fixpoint {F : CNF n} {k : ℕ} {S : Family n}
    (hL : Subfamily S (localHom F k)) (hS : Subfamily S (operator k S))
    (hne : ∃ U s, S U s) : CohomologicallyConsistent F k :=
  ⟨S, hL, hne, ⟨downwardClosed_of_fixpoint hL hS, fun U s hs hU x => (hS U s hs).2.1 hU x⟩,
    fun U s hs => (hS U s hs).2.2⟩

theorem iterate_nonempty {F : CNF n} {k r : ℕ} (h : ¬ RejectsWithin F k r) :
    ∃ U s, (operator k)^[r] (localHom F k) U s := by
  by_contra hc
  exact h fun U s hs => hc ⟨U, s, rounds_sub_iterate F k r U s hs⟩

theorem prop_operator (F : CNF n) (k : ℕ) :
    (∀ S S' : Family n, Subfamily S S' → Subfamily (operator k S) (operator k S')) ∧
    (∀ r, Subfamily (rounds F k (r + 1)) (operator k (rounds F k r)) ∧
      Subfamily (rounds F k r) ((operator k)^[r] (localHom F k)) ∧
      ((∃ U s, rounds F k r U s) → ∃ U s, (operator k)^[r] (localHom F k) U s)) ∧
    (operator k (greatestFixpoint F k) = greatestFixpoint F k ∧
      Subfamily (greatestFixpoint F k) (localHom F k) ∧
      (∀ S, Subfamily S (localHom F k) → operator k S = S →
        Subfamily S (greatestFixpoint F k)) ∧
      ((∃ U s, greatestFixpoint F k U s) ↔ CohomologicallyConsistent F k) ∧
      (CohomologicallyConsistent F k ↔ ∀ r, ∃ U s, rounds F k r U s)) := by
  obtain ⟨m, hm⟩ := exists_iterate_stable k (localHom F k)
  have hfix : operator k (greatestFixpoint F k) = greatestFixpoint F k := by
    have e := family_ext (iterate_antitone k (localHom F k) m) hm
    rw [Function.iterate_succ_apply'] at e
    rw [greatestFixpoint_eq hm]
    exact e
  have hpost : Subfamily (greatestFixpoint F k) (operator k (greatestFixpoint F k)) := by
    intro U s h
    rw [hfix]
    exact h
  have hL : Subfamily (greatestFixpoint F k) (localHom F k) := fun _ _ h => h 0
  refine ⟨fun S S' h => operator_mono h, fun r => ⟨rounds_sub_operator F k r,
    rounds_sub_iterate F k r, fun ⟨U, s, h⟩ => ⟨U, s, rounds_sub_iterate F k r U s h⟩⟩,
    hfix, hL, ?_, ⟨fun h => consistent_of_fixpoint hL hpost h, ?_⟩, ⟨fun h r => ?_, fun h => ?_⟩⟩
  · intro S hS e U s hs j
    refine sub_iterate hS (fun U s h => ?_) j U s hs
    rw [e]
    exact h
  · rintro ⟨S, hS, ⟨U, s, hs⟩, hc, he⟩
    exact ⟨U, s, fun j => sub_iterate hS (sub_operator_of_consistent hc he) j U s hs⟩
  · by_contra hr
    exact (R0034 n F k).1 ⟨r, fun U s hs => hr ⟨U, s, hs⟩⟩ h
  · by_contra hc
    obtain ⟨r, hr⟩ := (R0034 n F k).2 hc
    obtain ⟨U, s, hs⟩ := h r
    exact hr U s hs

theorem pullSystem_pin {n' : ℕ} (e : Fin n ↪ Fin n') {r : System n'} {U : Finset (Fin n)}
    {s' : Partial (U.map e)} (hp : ∀ t, r (U.map e) t = if t = s' then 1 else 0)
    (t : Partial U) : pullSystem e r U t = if t = pull e U s' then 1 else 0 := by
  unfold pullSystem push
  simp only [hp]
  rw [Finset.sum_eq_single s']
  · by_cases h : t = pull e U s'
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · intro b _ hb
    simp [hb]
  · simp

theorem pullback_rounds_succ {n' : ℕ} (e : Fin n ↪ Fin n') {F : CNF n} {F' : CNF n'}
    {k r : ℕ} (ih : Subfamily (pullback e (rounds F' k r)) (rounds F k r)) :
    Subfamily (pullback e (rounds F' k (r + 1))) (rounds F k (r + 1)) := by
  refine sub_rounds_succ (fun U s hs => ih U s (pullback_mono e (rounds_antitone F' k r) U s hs))
    (pullback_consistent e (rounds_consistent F' k (r + 1))) ?_
  rintro U s ⟨s', hs', rfl⟩
  rw [rounds_succ] at hs'
  obtain ⟨-, he⟩ := closure_sub k _ _ s' hs'
  obtain ⟨ρ, hsupp, hpin, hc⟩ := exists_compatible_of_integerExtendable he
  exact integerExtendable_of_inclusions (pullSystem e ρ)
    (fun V t h => ih V t (pullSystem_supported e hsupp V t h)) (pullSystem_pin e hpin)
    (pullSystem_compatible e hc)

theorem prop_monotone {n' : ℕ} (e : Fin n ↪ Fin n') (F : CNF n) (F' : CNF n')
    (hF : ∀ c ∈ F, c.map (fun l => (e l.1, l.2)) ∈ F') :
    (∀ k r, Subfamily (pullback e (rounds F' k r)) (rounds F k r)) ∧
    ∀ k r, RejectsWithin F k r → RejectsWithin F' k r := by
  have h : ∀ k r, Subfamily (pullback e (rounds F' k r)) (rounds F k r) := by
    intro k r
    induction r with
    | zero => exact pullback_rounds e hF
    | succ r ih => exact pullback_rounds_succ e ih
  refine ⟨h, fun k r hr U s hs => ?_⟩
  have hsub : (∅ : Finset (Fin n)).map e ⊆ U := by simp
  exact hr ∅ _ (h k r ∅ _ ⟨_, (rounds_consistent F' k r).1 _ _ hsub s hs, rfl⟩)

theorem cor_exact {k t N : ℕ} (hk : 5 ≤ k) (ht : 2 ≤ t) (hN : 1200 * k ≤ N)
    (G : TwoCycle N) (hG : Robust G (N / 100)) :
    (∀ (m : ℕ) (G' : CNF (numVars t G + m)), RejectsWithin (extend (formula t G) G') k t) ∧
    (∀ (m : ℕ) (G' : CNF (numVars t G + m)),
      BoundedDefinitions (numVars t G) m (N / (1200 * k)) G' →
        RejectsInExactly (extend (formula t G) G') k t) ∧
    (∃ U s, (operator k)^[t - 1] (localHom (formula t G) k) U s) ∧
    ∀ (m : ℕ) (G' : CNF (numVars t G + m)),
      BoundedDefinitions (numVars t G) m (N / (1200 * k)) G' →
        ∃ U s, (operator k)^[t - 1] (localHom (extend (formula t G) G') k) U s := by
  have h1 : ∀ (m : ℕ) (G' : CNF (numVars t G + m)),
      RejectsWithin (extend (formula t G) G') k t := by
    intro m G'
    let e : Fin (numVars t G) ↪ Fin (numVars t G + m) :=
      ⟨Fin.castAdd m, Fin.castAdd_injective _ _⟩
    have hF : ∀ c ∈ formula t G, c.map (fun l => (e l.1, l.2)) ∈ extend (formula t G) G' := by
      intro c hc
      have he : embedClause m c = c.map (fun l => (e l.1, l.2)) := rfl
      rw [← he]
      exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    exact (prop_monotone e _ _ hF).2 k t (Upper.rejectsWithin_formula (by omega))
  refine ⟨h1, fun m G' hd => ⟨lowerBound G (by omega) hN hG (by omega) G' hd, h1 m G'⟩,
    iterate_nonempty (not_rejectsWithin_formula G (by omega) hN hG (by omega)),
    fun m G' hd => iterate_nonempty (lowerBound G (by omega) hN hG (by omega) G' hd)⟩

end P0003
