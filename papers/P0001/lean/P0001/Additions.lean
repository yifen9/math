import P0001.Theorems
import P0001.Statements

namespace P0001

section

open B0007.Statements

theorem thm_or_order (f : CNF) (V Y : Finset ℕ) (d : ℕ) (w : Width f d)
    (enc : ∀ a : Assignment, Completes f V a ↔ ∃ i ∈ Y, a i = true) :
    Y.card ≤ d * (V.card + 1) ^ (d - 1) :=
  le_trans (B0007.R0024 f V Y d w enc) (B0012.count_order V.card d)

theorem rem_projection (f : CNF) (V : Finset ℕ) (d : ℕ) (w : Width f d) :
    ∃ g : CNF, Width g (radius V.card d) ∧
      (∀ c ∈ g, ∀ l ∈ c, l.1 ∉ V ∧ ∃ c' ∈ f, ∃ l' ∈ c', l'.1 = l.1) ∧
      ∀ a : Assignment, eval g a = true ↔ Completes f V a := by
  classical
  let U : Finset ℕ := (f.flatten.map Prod.fst).toFinset
  let clause : Finset ℕ → Finset ℕ → List Literal :=
    fun I σ => I.toList.map fun i => (i, !decide (i ∈ σ))
  let Good : Finset ℕ → Finset ℕ → Prop :=
    fun I σ => ∀ b : Assignment, (∀ i ∈ I, b i = decide (i ∈ σ)) → ¬ Completes f V b
  let S : Finset (List Literal) :=
    (U.powerset.filter fun I => I.card ≤ radius V.card d ∧ Disjoint I V).biUnion
      fun I => (I.powerset.filter (Good I)).image (clause I)
  have mem : ∀ c, c ∈ S.toList ↔ ∃ I, (I ⊆ U ∧ I.card ≤ radius V.card d ∧ Disjoint I V) ∧
      ∃ σ, (σ ⊆ I ∧ Good I σ) ∧ clause I σ = c := by
    intro c
    simp only [S, Finset.mem_toList, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_image]
  have falsified : ∀ (a : Assignment) (I σ : Finset ℕ),
      (clause I σ).any (fun l => a l.1 == l.2) = false → ∀ i ∈ I, a i = decide (i ∈ σ) := by
    intro a I σ h i hi
    have h' := List.any_eq_false.1 h (i, !decide (i ∈ σ))
      (List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩)
    revert h'
    cases a i <;> cases decide (i ∈ σ) <;> simp
  refine ⟨S.toList, ?_, ?_, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · intro c hc
    obtain ⟨I, ⟨-, sz, -⟩, σ, -, rfl⟩ := (mem c).1 hc
    simpa [clause] using sz
  · intro c hc l hl
    obtain ⟨I, ⟨sub, -, dis⟩, σ, -, rfl⟩ := (mem c).1 hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    have hi' := Finset.mem_toList.1 hi
    obtain ⟨l', hl', e⟩ := List.mem_map.1 (List.mem_toFinset.1 (sub hi'))
    obtain ⟨c', hc', hl''⟩ := List.mem_flatten.1 hl'
    exact ⟨Finset.disjoint_left.1 dis hi', c', hc', l', hl'', e⟩
  · by_contra hc
    obtain ⟨I, sz, dis, occ, keep⟩ := B0007.R0022 f V d a w hc
    let σ := I.filter fun i => a i = true
    have agree : ∀ i ∈ I, a i = decide (i ∈ σ) := by
      intro i hi
      cases e : a i <;> simp [σ, hi, e]
    have inS : clause I σ ∈ S.toList := by
      refine (mem _).2 ⟨I, ⟨fun i hi => ?_, sz, dis⟩, σ, ⟨Finset.filter_subset _ _, ?_⟩, rfl⟩
      · obtain ⟨c', hc', l', hl', e⟩ := occ i hi
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨l', List.mem_flatten.2 ⟨c', hc', hl'⟩, e⟩)
      · intro b hb
        exact keep b fun i hi => (hb i hi).trans (agree i hi).symm
    obtain ⟨l, hl, sat⟩ := List.any_eq_true.1 (List.all_eq_true.1 h _ inS)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    have := agree i (Finset.mem_toList.1 hi)
    revert sat
    rw [this]
    cases decide (i ∈ σ) <;> simp
  · refine List.all_eq_true.2 fun c hc => ?_
    obtain ⟨I, -, σ, ⟨-, good⟩, rfl⟩ := (mem c).1 hc
    by_contra hn
    exact good a (falsified a I σ (Bool.eq_false_iff.2 hn)) h

end

section

open B0012.Statements

theorem cor_or_upper (f : CNF) (Y X : Finset ℕ) (q : Block) (d k : ℕ) (w : Width f d)
    (two : 2 ≤ d) (cap : (X ∪ q.2).card ≤ k)
    (enc : ∀ a : Assignment, ¬ Fails X q f.toFinset a ↔ ∃ i ∈ Y, a i = true) :
    Y.card ≤ (1 + 2 * (2 * d + 3) ^ (d - 2)) * d * (k + 1) ^ (1 + (d - 1) * (d - 2)) := by
  have zero : Fails X q f.toFinset fun _ => false := by
    by_contra h
    obtain ⟨i, -, hi⟩ := (enc _).1 h
    exact Bool.false_ne_true hi
  obtain ⟨I, -, -, sz, keep⟩ := B0012.R0039.1 f X q d k _ w two cap zero
  refine le_trans (Finset.card_le_card fun i hi => ?_) sz
  by_contra hI
  refine (enc fun j => decide (j = i)).2 ⟨i, hi, by simp⟩ (keep _ fun j hj => ?_)
  have : j ≠ i := fun e => hI (e ▸ hj)
  simp [this]

end

section

open B0013.Statements

theorem cor_width_three_upper_sum (k : ℕ) : Budget 3 k (57 * (k + 1) ^ 3) := by
  have c : B0013.coefficient 3 = 57 := rfl
  have e : B0013.exponent 3 = 3 := rfl
  simpa only [c, e] using B0013.Wide.ceiling 3 k le_rfl

theorem rem_width_three :
    (∀ k s, 20 ≤ k → 40 ^ 3 * s < k ^ 3 → ¬ Budget 3 k s) ∧
    ∀ m : ℕ, ∃ (f : CNF) (Y X : Finset ℕ) (q : Block),
      Width f 3 ∧ Ordered Y X q ∧ vars f.toFinset ⊆ Y ∪ remaining X q ∧
        Y.card = m ^ 3 ∧ X.card + q.2.card = 11 * m + 9 ∧
        ∀ a : Assignment, ¬ Fails X q f.toFinset a ↔ ∃ i ∈ Y, a i = true := by
  refine ⟨fun k s hk hs => (B0013.R0041 3 k le_rfl (by norm_num; omega)).2 s ?_, fun m => ?_⟩
  · norm_num at hs ⊢
    exact hs
  · obtain ⟨f, Y, X, q, w, o, sc, hY, hX, enc⟩ := B0013.R0042 1 m le_rfl
    refine ⟨f, Y, X, q, w, o, sc, by simpa using hY, ?_, enc⟩
    norm_num at hX
    omega

end

end P0001

namespace P0001

theorem cor_minimal_pair (F G : Finset (List B0013.Statements.Literal)) (V : Finset ℕ) (r : ℕ)
    (m : P0001.Statements.MinimalPair F G) (h : ∀ c ∈ F, c.length ≤ r ∧ ∀ l ∈ c, l.1 ∈ V) :
    F.card ≤ ∑ j ∈ Finset.range (r + 1), V.card.choose j := by
  refine B0013.private_rows_bound V r F h (fun c hc => ?_)
  obtain ⟨a, ha⟩ := m.2 (F.erase c) (Finset.erase_ssubset hc)
  refine ⟨a, fun hca => m.1 ⟨a, fun c' hc' => ?_⟩, fun c' hc' ne =>
    ha c' (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne, hc'⟩))⟩
  rcases Finset.mem_union.mp hc' with h1 | h1
  · by_cases e : c' = c
    · exact e ▸ hca
    · exact ha c' (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, h1⟩))
  · exact ha c' (Finset.mem_union_right _ h1)

end P0001
