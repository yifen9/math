import B0010.Verify

namespace P0003

open B0010 B0010.Statements B0010.Encoding

theorem twoCycle_two_le {N : ℕ} (G : TwoCycle N) : 2 ≤ N := by
  obtain ⟨x, hx, -⟩ := G.cyc₂.1
  by_contra h
  apply hx
  exact Fin.ext (by have := x.isLt; have := (G.next₂ x).isLt; omega)

theorem tableHolds_congr {t N : ℕ} (G : TwoCycle N) (τ : Table t N) {a b : NativeAssignment t N}
    (h : ∀ x ∈ tableScope G τ, a x = b x) : TableHolds G τ a ↔ TableHolds G τ b := by
  have hin : flagValue a τ.1.castSucc τ.2.2 = flagValue b τ.1.castSucc τ.2.2 :=
    h _ (Finset.mem_insert_self _ _)
  have hdiv : divergence G (flow a τ.1 τ.2.1) τ.2.2 = divergence G (flow b τ.1 τ.2.1) τ.2.2 :=
    Upper.divergence_congr G _ _ _ fun e he => h _ (by simp [tableScope, incident, he])
  unfold TableHolds
  rw [hin, hdiv]
  by_cases hv : τ.2.2 = root G
  · have hout : flagValue a τ.1.succ τ.2.1 = flagValue b τ.1.succ τ.2.1 :=
      h _ (by simp [tableScope, hv])
    rw [hout]
  · rw [ite_eq_right hv, ite_eq_right hv]

theorem native_unsat {t N : ℕ} (G : TwoCycle N) :
    ¬ ∃ a : NativeAssignment t N, UnitsHold G a ∧ ∀ τ, TableHolds G τ a := by
  rintro ⟨a, hu, ht⟩
  refine Upper.unsatisfiable_formula (t := t) (G := G) (lift G a) fun c hc => ?_
  by_contra hv
  rcases lift_sat_local G a c hc hv with h | ⟨τ, hτ, -⟩
  · exact h hu
  · exact hτ (ht τ)

theorem native_layer {t N : ℕ} (G : TwoCycle N) (a : NativeAssignment t N) (i : Fin t) (j : Fin N)
    (hf : ∀ v, flagValue a i.castSucc v = true) (h0 : flagValue a i.succ j = false) :
    ¬ ∀ v, TableHolds G (i, j, v) a := by
  intro ht
  have hv : ∀ v, divergence G (flow a i j) v =
      if v = root G then (if flagValue a i.succ j = true then 0 else 1) else 0 :=
    fun v => ht v (hf v)
  have h := Upper.sum_divergence G (flow a i j)
  rw [Finset.sum_congr rfl fun v _ => hv v] at h
  simp [h0] at h

theorem prop_balance {t N k : ℕ} {G : TwoCycle N} {R T : Family (numVars t G)}
    {y : Core t N → Fin (numVars t G)} {ρ : System (numVars t G)}
    (h : Upper.Frame k R T y) (hw : Upper.Witness 3 T ρ) (i : Fin t)
    (hg : ∀ v, Upper.Forced T y (.flag i.castSucc v) true) (j : Fin N) :
    ((moment ρ (y (.flag i.succ j)) : ℤ) : ZMod (modulus i.val)) = 1 ∧
      moment ρ (y (.flag i.succ j)) ≠ 0 := by
  have htot := Upper.sum_divergence G (Upper.meanFlow ρ y i j)
  rw [Finset.sum_congr rfl fun v _ => Upper.table_balance h hw i j v (hg v),
    Finset.sum_ite_eq'] at htot
  simp only [Finset.mem_univ, ↓reduceIte] at htot
  have h1 : ((moment ρ (y (.flag i.succ j)) : ℤ) : ZMod (modulus i.val)) = 1 :=
    (sub_eq_zero.1 htot).symm
  refine ⟨h1, fun hM => ?_⟩
  rw [hM, Int.cast_zero] at h1
  exact zero_ne_one h1

theorem prop_collapse {t N : ℕ} (G : TwoCycle N) {k : ℕ} (hk : 5 ≤ k) :
    RejectsWithin (extend (formula t G) (andFormula (k - 4) t G)) k 1 :=
  rejects_one hk G (Upper.momentStep (by omega)) (Upper.unitsForced (by omega))

theorem lem_not_ext {t N k : ℕ} (hk : 5 ≤ k) (G : TwoCycle N) (i : Fin t) (j : Fin N)
    {x : Fin (numVars t G)} (hx : representative t G i.succ j = some x)
    (α : Partial (pinScope (k - 4) G i x))
    (hα : ∀ y (hy : y ∈ tops (k - 4) G i), α ⟨y, Finset.mem_insert_of_mem hy⟩ = true)
    (hα0 : α ⟨baseVar t G x, Finset.mem_insert_self _ _⟩ = false) :
    (pinScope (k - 4) G i x).card ≤ k - 4 + 1 ∧
      ¬ IntegerExtendable k (rounds (extend (formula t G) (andFormula (k - 4) t G)) k 0)
        (pinScope (k - 4) G i x) α :=
  ⟨card_pinScope_le (k - 4) G i x,
    not_extendable (by omega) (by omega) (Upper.momentStep (by omega)) i j hx α hα hα0⟩

def RoundHierarchyWithCollapseConst (c : ℕ) : Prop :=
  ∀ k t N : ℕ, 5 ≤ k → 2 ≤ t → 1200 * k ≤ N →
    ∃ (n : ℕ) (F : CNF n),
      Unsatisfiable F ∧ WidthAtMost F 3 ∧ OccurrencesAtMost F 5 ∧
      t * N ^ 2 ≤ c * n ∧ n ≤ c * (t * N ^ 2) ∧
      t * N ^ 2 ≤ c * F.length ∧ F.length ≤ c * (t * N ^ 2) ∧
      RejectsInExactly F k t ∧
      (∀ (m : ℕ) (G : CNF (n + m)), BoundedDefinitions n m (N / (1200 * k)) G →
        ¬ RejectsWithin (extend F G) k (t - 1)) ∧
      ∃ (m : ℕ) (G : CNF (n + m)),
        BoundedDefinitions n m ((N + (k - 4) - 1) / (k - 4)) G ∧
          RejectsWithin (extend F G) k 1

theorem thm_main : RoundHierarchyWithCollapse := R0035

theorem roundHierarchyWithCollapse_iff :
    RoundHierarchyWithCollapse ↔ ∃ c, RoundHierarchyWithCollapseConst c :=
  Iff.rfl

theorem exists_rejectsInExactly {k t N : ℕ} (hk : 4 ≤ k) (ht : 1 ≤ t) (hN : 1200 * k ≤ N)
    (P : ∀ n, CNF n → Prop) (hP : ∀ G : TwoCycle N, Robust G (N / 100) → P _ (formula t G)) :
    ∃ (n : ℕ) (F : CNF n),
      Unsatisfiable F ∧ WidthAtMost F 3 ∧ OccurrencesAtMost F 5 ∧
      t * N ^ 2 ≤ 2 ^ 22 * n ∧ n ≤ 2 ^ 22 * (t * N ^ 2) ∧
      t * N ^ 2 ≤ 2 ^ 22 * F.length ∧ F.length ≤ 2 ^ 22 * (t * N ^ 2) ∧
      RejectsInExactly F k t ∧ P n F := by
  obtain ⟨G, hG⟩ := exists_robust (N := N) (by omega)
  have hv := card_vars_bounds t G ht
  have hc := card_clauses_bounds t G ht
  exact ⟨numVars t G, formula t G, Upper.unsatisfiable_formula, width_le_three t G,
    occurrences_le_five t G, hv.1, hv.2, hc.1, hc.2,
    ⟨not_rejectsWithin_formula G (by omega) hN hG ht, Upper.rejectsWithin_formula hk⟩, hP G hG⟩

theorem thm_main_const : RoundHierarchyWithCollapseConst (2 ^ 22) := fun k t N hk ht hN =>
  exists_rejectsInExactly (by omega) (by omega) hN _ fun G hG =>
    ⟨fun _ G' hdef => lowerBound G (by omega) hN hG (by omega) G' hdef,
      collapse t G hk (Upper.momentStep (by omega)) (Upper.unitsForced (by omega))⟩

def RoundHierarchyRanges (c : ℕ) : Prop :=
  ∀ k t N : ℕ, 4 ≤ k → 1 ≤ t → 1200 * k ≤ N →
    ∃ (n : ℕ) (F : CNF n),
      Unsatisfiable F ∧ WidthAtMost F 3 ∧ OccurrencesAtMost F 5 ∧
      t * N ^ 2 ≤ c * n ∧ n ≤ c * (t * N ^ 2) ∧
      t * N ^ 2 ≤ c * F.length ∧ F.length ≤ c * (t * N ^ 2) ∧
      RejectsInExactly F k t ∧
      ∀ (m : ℕ) (G : CNF (n + m)), BoundedDefinitions n m (N / (1200 * k)) G →
        ¬ RejectsWithin (extend F G) k (t - 1)

theorem prop_ranges : RoundHierarchyRanges (2 ^ 22) := fun k t N hk ht hN =>
  exists_rejectsInExactly hk ht hN _ fun G hG _ G' hdef => lowerBound G (by omega) hN hG ht G' hdef

theorem rounds_unbounded (k : ℕ) (hk : 4 ≤ k) (t : ℕ) (ht : 1 ≤ t) :
    ∃ (n : ℕ) (F : CNF n), Unsatisfiable F ∧ WidthAtMost F 3 ∧ RejectsInExactly F k t := by
  obtain ⟨n, F, hu, hw, -, -, -, -, -, he, -⟩ := prop_ranges k t (1200 * k) hk ht le_rfl
  exact ⟨n, F, hu, hw, he⟩

theorem linear_rounds (k : ℕ) (hk : 4 ≤ k) (t : ℕ) (ht : 2 ≤ t) :
    ∃ (n : ℕ) (F : CNF n), Unsatisfiable F ∧ RejectsInExactly F k t ∧
      n ≤ 2 ^ 22 * 1200 ^ 2 * k ^ 2 * t ∧ t * (1200 * k) ^ 2 ≤ 2 ^ 22 * n := by
  obtain ⟨n, F, hu, -, -, h, hn, -, -, he, -⟩ := prop_ranges k t (1200 * k) hk (by omega) le_rfl
  refine ⟨n, F, hu, he, hn.trans (le_of_eq ?_), h⟩
  ring

theorem length_edgeConstraints_eq {t N : ℕ} (i : Fin t) (j : Fin N) (e : Fin (2 * N)) :
    (edgeConstraints i j e).length = if i.val % 2 = 0 then 2 else 4 := by
  unfold edgeConstraints modulus
  split_ifs <;> simp [List.range_succ]

theorem pull_bijective {n n' : ℕ} (e : Fin n ↪ Fin n') (U : Finset (Fin n)) :
    Function.Bijective (pull e U) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun s s' h => ?_, by simp⟩
  ext ⟨y, hy⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
  exact congrFun h ⟨x, hx⟩

end P0003
