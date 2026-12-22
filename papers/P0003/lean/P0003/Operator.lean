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

theorem iterate_mono (k : ℕ) {S T : Family n} (h : Subfamily S T) :
    ∀ m, Subfamily ((operator k)^[m] S) ((operator k)^[m] T)
  | 0 => h
  | m + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact operator_mono (iterate_mono k h m)

theorem rounds_sub_iterate_rounds (F : CNF n) (k : ℕ) :
    ∀ r, Subfamily (rounds F k r) ((operator k)^[r] (rounds F k 0))
  | 0 => fun _ _ h => h
  | r + 1 => by
    rw [Function.iterate_succ_apply']
    exact fun C s hs =>
      operator_mono (rounds_sub_iterate_rounds F k r) C s (rounds_sub_operator F k r C s hs)

theorem rounds_sub_iterate (F : CNF n) (k : ℕ) :
    ∀ r, Subfamily (rounds F k r) ((operator k)^[r] (localHom F k)) := fun r U s hs =>
  iterate_mono k (rounds_sub_localHom F k 0) r U s (rounds_sub_iterate_rounds F k r U s hs)

theorem rounds_sandwich (F : CNF n) (k r : ℕ) :
    Subfamily (rounds F k r) ((operator k)^[r] (rounds F k 0)) ∧
      Subfamily ((operator k)^[r] (rounds F k 0)) ((operator k)^[r] (localHom F k)) :=
  ⟨rounds_sub_iterate_rounds F k r, iterate_mono k (rounds_sub_localHom F k 0) r⟩

theorem rounds_sandwich_strict :
    Vanishes (rounds ([[(0, true)], [(0, false)]] : CNF 1) 1 0) ∧
      (∃ s, localHom ([[(0, true)], [(0, false)]] : CNF 1) 1 ∅ s) ∧
      Vanishes (operator 1 (localHom ([[(0, true)], [(0, false)]] : CNF 1) 1)) := by
  have key : ∀ U (s : Partial U), localHom ([[(0, true)], [(0, false)]] : CNF 1) 1 U s →
      U = ∅ := by
    rintro U s ⟨-, hs⟩
    by_contra hU
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hU
    rw [Subsingleton.elim x 0] at hx
    obtain ⟨l, hl, e⟩ := hs [(0, true)] (by simp) (by simp [hx])
    obtain ⟨l', hl', e'⟩ := hs [(0, false)] (by simp) (by simp [hx])
    rw [List.mem_singleton] at hl hl'
    subst hl hl'
    exact absurd (e.symm.trans e') (by decide)
  refine ⟨fun U s hs => ?_, ⟨fun _ => true, by simp, fun c hc hcov => ?_⟩, ?_⟩
  · rw [rounds_zero] at hs
    obtain ⟨T, hT, ⟨-, hf⟩, hs⟩ := hs
    obtain rfl := key U s (hT U s hs)
    obtain ⟨s', hs', -⟩ := hf ∅ s hs (by simp) 0
    exact Finset.insert_ne_empty _ _ (key _ _ (hT _ _ hs'))
  · simp at hc
    rcases hc with rfl | rfl <;> simp at hcov
  · rintro C s ⟨hs, hf, -⟩
    obtain rfl := key C s hs
    obtain ⟨s', hs', -⟩ := hf (by simp) 0
    exact Finset.insert_ne_empty _ _ (key _ _ hs')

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

theorem marginal_delta {n : ℕ} {U W : Finset (Fin n)} (h : U ⊆ W) (b : Partial W) :
    marginal h (fun w => if w = b then 1 else 0) = fun u => if restrict h b = u then 1 else 0 := by
  funext u
  unfold marginal
  rw [Finset.sum_eq_single b (fun w _ hw => by simp [hw]) (by simp)]
  simp

theorem operator_eq_integerFilter (k : ℕ) (S : Family n) : operator k S = integerFilter k S := by
  refine family_ext (fun C s h => ⟨h.1, h.2.2⟩) fun C s ⟨hs, he⟩ => ⟨hs, fun hC x => ?_, he⟩
  obtain ⟨ρ, hsupp, hpin, hc⟩ := exists_compatible_of_integerExtendable he
  have hsum : marginal (Finset.subset_insert x C) (ρ (insert x C)) s ≠ 0 := by
    rw [hc C (insert x C) (Finset.subset_insert x C)
      ((Finset.card_insert_le x C).trans (by omega)), hpin, ite_eq_left rfl]
    exact one_ne_zero
  unfold marginal at hsum
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  by_cases hr : restrict (Finset.subset_insert x C) w = s
  · rw [ite_eq_left hr] at hw
    exact ⟨w, hsupp _ _ hw, hr⟩
  · rw [ite_eq_right hr] at hw
    exact absurd rfl hw

theorem integerExtendable_restrict {k : ℕ} {S : Family n} {U W : Finset (Fin n)} (h : U ⊆ W)
    (hW : W.card ≤ k) {s : Partial W} (he : IntegerExtendable k S W s) :
    IntegerExtendable k S U (restrict h s) := by
  obtain ⟨ρ, hsupp, hpin, hc⟩ := exists_compatible_of_integerExtendable he
  refine integerExtendable_of_inclusions ρ hsupp (fun u => ?_) hc
  rw [← hc U W h hW, show ρ W = _ from funext hpin, marginal_delta]
  exact if_congr eq_comm rfl rfl

theorem operator_downwardClosed {k : ℕ} {S : Family n} (hS : ∀ U s, S U s → U.card ≤ k) :
    DownwardClosed (operator k S) := by
  intro U C h s hs
  have he := integerExtendable_restrict h (hS C s hs.1) hs.2.2
  obtain ⟨ρ, hsupp, hpin, -⟩ := id he
  rw [operator_eq_integerFilter]
  exact ⟨hsupp U _ (by rw [hpin, ite_eq_left rfl]; exact one_ne_zero), he⟩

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

theorem eq_greatestFixpoint_and {F : CNF n} {k : ℕ} {T : Family n} (e : T = greatestFixpoint F k) :
    T = greatestFixpoint F k ∧ ((∃ U s, T U s) ↔ CohomologicallyConsistent F k) :=
  ⟨e, e ▸ (prop_operator F k).2.2.2.2.2.1⟩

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

theorem cor_exact {k t N : ℕ} (hk : 4 ≤ k) (ht : 2 ≤ t) (hN : 1200 * k ≤ N)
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

theorem cor_exact_operator {k t N : ℕ} (hk : 4 ≤ k) (ht : 2 ≤ t) (hN : 1200 * k ≤ N)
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

def maximalIntegerFilter (k : ℕ) (S : Family n) : Family n :=
  fun U s => S U s ∧ (U.card = k → IntegerExtendable k S U s)

def maximalRounds (F : CNF n) (k : ℕ) : ℕ → Family n
  | 0 => consistencyClosure k (localHom F k)
  | r + 1 => consistencyClosure k (maximalIntegerFilter k (maximalRounds F k r))

theorem closure_maximalIntegerFilter {k : ℕ} (hk : k ≤ n) {S : Family n}
    (hS : ∀ U s, S U s → U.card ≤ k) :
    consistencyClosure k (maximalIntegerFilter k S) = consistencyClosure k (integerFilter k S) := by
  refine family_ext ?_ fun U s ⟨T, hT, hc, hs⟩ =>
    ⟨T, fun V v hv => ⟨(hT V v hv).1, fun _ => (hT V v hv).2⟩, hc, hs⟩
  rintro U s ⟨T, hT, hc, hs⟩
  refine closure_greatest (fun V v hv => ⟨(hT V v hv).1, ?_⟩) hc U s hs
  obtain ⟨W, hVW, hW⟩ := Finset.exists_superset_card_eq (hS V v (hT V v hv).1) (by simpa using hk)
  obtain ⟨w, hw, rfl⟩ := exists_extension hc.2 hVW hW.le hv
  exact integerExtendable_restrict hVW hW.le ((hT W w hw).2 hW)

theorem maximalRounds_eq_rounds (F : CNF n) {k : ℕ} (hk : k ≤ n) :
    ∀ r, maximalRounds F k r = rounds F k r
  | 0 => rfl
  | r + 1 => by
    show consistencyClosure k (maximalIntegerFilter k (maximalRounds F k r)) = _
    rw [rounds_succ, ← closure_maximalIntegerFilter hk fun U s h =>
      (rounds_sub_localHom F k r U s h).1, maximalRounds_eq_rounds F hk r]

end P0003
