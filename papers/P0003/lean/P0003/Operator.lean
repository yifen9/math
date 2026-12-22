import B0010.Verify

namespace P0003

open B0010 B0010.Statements

variable {n : ℕ}

theorem thm_fixpoint : SynchronousRoundsAgree := R0034

def operator (k : ℕ) (S : Family n) : Family n :=
  fun C s => S C s ∧
    (C.card < k → ∀ x : Fin n, ∃ s' : Partial (insert x C),
      S (insert x C) s' ∧ restrict (Finset.subset_insert x C) s' = s) ∧
    IntegerExtendable k S C s

def greatestFixpoint (F : CNF n) (k : ℕ) : Family n :=
  fun U s => ∀ m, (operator k)^[m] (localHom F k) U s

theorem family_ext {S T : Family n} (h : Subfamily S T) (h' : Subfamily T S) : S = T :=
  funext fun U => funext fun s => propext ⟨h U s, h' U s⟩

theorem operator_mono {k : ℕ} {S S' : Family n} (h : Subfamily S S') :
    Subfamily (operator k S) (operator k S') := by
  rintro C s ⟨hs, hf, he⟩
  refine ⟨h C s hs, fun hC x => ?_, integerExtendable_mono h he⟩
  obtain ⟨s', hs', hr⟩ := hf hC x
  exact ⟨s', h _ s' hs', hr⟩

theorem iterate_anti (k : ℕ) (S : Family n) {m m' : ℕ} (h : m ≤ m') :
    Subfamily ((operator k)^[m'] S) ((operator k)^[m] S) := by
  induction h with
  | refl => exact fun _ _ hs => hs
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact fun U s hs => ih U s hs.1

theorem exists_stable_le (A : ℕ → Family n) (hA : ∀ m, Subfamily (A (m + 1)) (A m)) :
    ∃ m ≤ (sectionSet (A 0)).card, Subfamily (A m) (A (m + 1)) := by
  by_contra hne
  have key : ∀ m, m ≤ (sectionSet (A 0)).card + 1 →
      (sectionSet (A m)).card + m ≤ (sectionSet (A 0)).card := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hne' : sectionSet (A (m + 1)) ≠ sectionSet (A m) := by
        intro e
        refine hne ⟨m, by omega, fun U s hs => ?_⟩
        have hU : (⟨U, s⟩ : Σ U : Finset (Fin n), Partial U) ∈ sectionSet (A (m + 1)) := by
          rw [e]
          exact mem_sectionSet.2 hs
        exact mem_sectionSet.1 hU
      have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.2 ⟨sectionSet_mono (hA m), hne'⟩)
      have := ih (by omega)
      omega
  have := key _ le_rfl
  omega

theorem exists_iterate_stable (F : CNF n) (k : ℕ) :
    ∃ m, Subfamily ((operator k)^[m] (localHom F k)) ((operator k)^[m + 1] (localHom F k)) :=
  let ⟨m, _, hm⟩ := exists_stable_le (fun m => (operator k)^[m] (localHom F k)) fun m =>
    iterate_anti k _ m.le_succ
  ⟨m, hm⟩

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

theorem sub_iterate {k : ℕ} {S T : Family n} (hT : Subfamily S T)
    (hS : Subfamily S (operator k S)) : ∀ m, Subfamily S ((operator k)^[m] T)
  | 0 => hT
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact fun C s hs => operator_mono (sub_iterate hT hS m) C s (hS C s hs)

theorem operator_iterate_eq {k m : ℕ} {S : Family n}
    (hm : Subfamily ((operator k)^[m] S) ((operator k)^[m + 1] S)) :
    operator k ((operator k)^[m] S) = (operator k)^[m] S := by
  have e := family_ext (iterate_anti k S m.le_succ) hm
  rwa [Function.iterate_succ_apply'] at e

theorem operator_downwardClosed {k : ℕ} {S : Family n} (hS : ∀ U s, S U s → U.card ≤ k) :
    DownwardClosed (operator k S) := by
  intro U C h s hs
  obtain ⟨ρ, hsupp, hpin, hc⟩ := exists_compatible_of_integerExtendable hs.2.2
  have hCk := hS C s hs.1
  have hU : ∀ u, ρ U u = if u = restrict h s then 1 else 0 := by
    intro u
    rw [← hc U C h hCk]
    unfold marginal
    rw [Finset.sum_eq_single s]
    · rw [hpin, ite_eq_left rfl]
      by_cases hu : u = restrict h s
      · rw [ite_eq_left hu.symm, ite_eq_left hu]
      · rw [ite_eq_right (Ne.symm hu), ite_eq_right hu]
    · intro b _ hb
      simp [hpin, hb]
    · simp
  have hmem : S U (restrict h s) := hsupp U _ (by rw [hU, ite_eq_left rfl]; exact one_ne_zero)
  refine ⟨hmem, fun hlt x => ?_, integerExtendable_of_inclusions ρ hsupp hU hc⟩
  have hW : (insert x U).card ≤ k := (Finset.card_insert_le x U).trans (by omega)
  have hsum : marginal (Finset.subset_insert x U) (ρ (insert x U)) (restrict h s) ≠ 0 := by
    rw [hc U (insert x U) (Finset.subset_insert x U) hW, hU, ite_eq_left rfl]
    exact one_ne_zero
  unfold marginal at hsum
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  by_cases hr : restrict (Finset.subset_insert x U) w = restrict h s
  · rw [ite_eq_left hr] at hw
    exact ⟨w, hsupp _ _ hw, hr⟩
  · rw [ite_eq_right hr] at hw
    exact absurd rfl hw

theorem downwardClosed_of_fixpoint {F : CNF n} {k : ℕ} {S : Family n}
    (hL : Subfamily S (localHom F k)) (hS : Subfamily S (operator k S)) : DownwardClosed S :=
  fun U W h s hs =>
    (operator_downwardClosed (fun V w hw => (hL V w hw).1) U W h s (hS W s hs)).1

theorem cohomologicallyConsistent_of_sub_operator {F : CNF n} {k : ℕ} {S : Family n}
    (hL : Subfamily S (localHom F k)) (hS : Subfamily S (operator k S)) (h : ∃ U s, S U s) :
    CohomologicallyConsistent F k :=
  ⟨S, hL, h, ⟨downwardClosed_of_fixpoint hL hS, fun U s hs hU x => (hS U s hs).2.1 hU x⟩,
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
  obtain ⟨m, hm⟩ := exists_iterate_stable F k
  have hg : greatestFixpoint F k = (operator k)^[m] (localHom F k) :=
    family_ext (fun U s h => h m) fun U s h j => by
      rcases le_total j m with hj | hj
      · exact iterate_anti k _ hj U s h
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
        rwa [Function.iterate_add_apply, Function.iterate_fixed (operator_iterate_eq hm)]
  have hfix : operator k (greatestFixpoint F k) = greatestFixpoint F k :=
    hg ▸ operator_iterate_eq hm
  have hL : Subfamily (greatestFixpoint F k) (localHom F k) := fun _ _ h => h 0
  have hS : Subfamily (greatestFixpoint F k) (operator k (greatestFixpoint F k)) :=
    fun _ _ h => by rwa [hfix]
  refine ⟨fun S S' h => operator_mono h, fun r => ⟨rounds_sub_operator F k r,
    rounds_sub_iterate F k r, fun ⟨U, s, h⟩ => ⟨U, s, rounds_sub_iterate F k r U s h⟩⟩,
    hfix, hL, fun S hS e U s hs j => sub_iterate hS (fun _ _ h => by rwa [e]) j U s hs,
    ⟨cohomologicallyConsistent_of_sub_operator hL hS, ?_⟩,
    ⟨fun h r => Classical.byContradiction fun hr =>
      (thm_fixpoint n F k).1 ⟨r, fun U s hs => hr ⟨U, s, hs⟩⟩ h, fun h => ?_⟩⟩
  · rintro ⟨S, hS, ⟨U, s, hs⟩, hc, he⟩
    exact ⟨U, s, fun j => sub_iterate hS
      (fun C s hs => ⟨hs, fun hC x => hc.2 C s hs hC x, he C s hs⟩) j U s hs⟩
  · by_contra hc
    obtain ⟨r, hr⟩ := (thm_fixpoint n F k).2 hc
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

theorem prop_monotone {n' : ℕ} (e : Fin n ↪ Fin n') (F : CNF n) (F' : CNF n')
    (hF : ∀ c ∈ F, c.map (fun l => (e l.1, l.2)) ∈ F') :
    (∀ k r, Subfamily (pullback e (rounds F' k r)) (rounds F k r)) ∧
    ∀ k r, RejectsWithin F k r → RejectsWithin F' k r := by
  have h : ∀ k r, Subfamily (pullback e (rounds F' k r)) (rounds F k r) := by
    intro k r
    induction r with
    | zero => exact pullback_rounds e hF
    | succ r ih =>
      refine sub_rounds_succ
        (fun U s hs => ih U s (pullback_mono e (rounds_antitone F' k r) U s hs))
        (pullback_consistent e (rounds_consistent F' k (r + 1))) ?_
      rintro U s ⟨s', hs', rfl⟩
      rw [rounds_succ] at hs'
      obtain ⟨ρ, hsupp, hpin, hc⟩ :=
        exists_compatible_of_integerExtendable (closure_sub k _ _ s' hs').2
      exact integerExtendable_of_inclusions (pullSystem e ρ)
        (fun V t h => ih V t (pullSystem_supported e hsupp V t h)) (pullSystem_pin e hpin)
        (pullSystem_compatible e hc)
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
      RejectsWithin (extend (formula t G) G') k t := fun m G' =>
    (prop_monotone ⟨Fin.castAdd m, Fin.castAdd_injective _ _⟩ (formula t G)
      (extend (formula t G) G') fun c hc => List.mem_append_left _
        (List.mem_map.2 ⟨c, hc, rfl⟩)).2 k t (Upper.rejectsWithin_formula (by omega))
  refine ⟨h1, fun m G' hd => ⟨lowerBound G (by omega) hN hG (by omega) G' hd, h1 m G'⟩,
    iterate_nonempty (not_rejectsWithin_formula G (by omega) hN hG (by omega)),
    fun m G' hd => iterate_nonempty (lowerBound G (by omega) hN hG (by omega) G' hd)⟩

theorem operator_reaches {F : CNF n} {k t : ℕ} (h0 : ¬ RejectsWithin F k (t - 1))
    (h1 : RejectsWithin F k t) :
    (∃ m, Vanishes ((operator k)^[m] (localHom F k))) ∧
      ∀ m, Vanishes ((operator k)^[m] (localHom F k)) → t ≤ m := by
  refine ⟨?_, fun m hm => ?_⟩
  · obtain ⟨m, hm⟩ := exists_iterate_stable F k
    exact ⟨m, fun U s hs => not_consistent_of_rejects h1
      (cohomologicallyConsistent_of_sub_operator (S := (operator k)^[m] (localHom F k))
        (iterate_anti k _ m.zero_le)
        (fun _ _ h => by rwa [operator_iterate_eq hm]) ⟨U, s, hs⟩)⟩
  · by_contra hlt
    obtain ⟨U, s, hs⟩ := iterate_nonempty h0
    exact hm U s (iterate_anti k _ (by omega : m ≤ t - 1) U s hs)

theorem cor_exact_operator {k t N : ℕ} (hk : 5 ≤ k) (ht : 2 ≤ t) (hN : 1200 * k ≤ N)
    (G : TwoCycle N) (hG : Robust G (N / 100)) :
    ((∃ m, Vanishes ((operator k)^[m] (localHom (formula t G) k))) ∧
      ∀ m, Vanishes ((operator k)^[m] (localHom (formula t G) k)) → t ≤ m) ∧
    ∀ (m : ℕ) (G' : CNF (numVars t G + m)),
      BoundedDefinitions (numVars t G) m (N / (1200 * k)) G' →
        (∃ m', Vanishes ((operator k)^[m'] (localHom (extend (formula t G) G') k))) ∧
          ∀ m', Vanishes ((operator k)^[m'] (localHom (extend (formula t G) G') k)) → t ≤ m' :=
  ⟨operator_reaches (not_rejectsWithin_formula G (by omega) hN hG (by omega))
      (Upper.rejectsWithin_formula (by omega)),
    fun m G' hd => operator_reaches (lowerBound G (by omega) hN hG (by omega) G' hd)
      ((cor_exact hk ht hN G hG).1 m G')⟩

theorem rounds_bound (F : CNF n) (k : ℕ) (h : ∃ r, RejectsWithin F k r) :
    RejectsWithin F k (sectionSet (localHom F k)).card ∧
      RejectsWithin F k
        (sectionSet fun (U : Finset (Fin n)) (_ : Partial U) => U.card ≤ k).card := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨m, hm, hsub⟩ := exists_stable_le (rounds F k) (rounds_antitone F k)
  have hm' : RejectsWithin F k m := fun U s hs => not_consistent_of_rejects hr
    ⟨rounds F k m, rounds_sub_localHom F k m, ⟨U, s, hs⟩, rounds_consistent F k m,
      fun V w hw => by
        have h1 := hsub V w hw
        rw [rounds_succ] at h1
        exact (closure_sub k _ V w h1).2⟩
  have hL : RejectsWithin F k (sectionSet (localHom F k)).card := fun U s hs => hm' U s
    (rounds_anti F k
      (hm.trans (Finset.card_le_card (sectionSet_mono (rounds_sub_localHom F k 0)))) U s hs)
  exact ⟨hL, fun U s hs => hL U s (rounds_anti F k
    (Finset.card_le_card (sectionSet_mono fun _ _ hw => hw.1)) U s hs)⟩

end P0003
