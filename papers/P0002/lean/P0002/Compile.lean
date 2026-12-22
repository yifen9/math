module

public import P0002.Rules
public import P0002.Constants

@[expose] public section

namespace P0002

section Simulation

open Finset B0006 B0006.Statements

inductive ResWeak (D : Family) : Formula → Prop
  | cut {x : Literal} {B C : Clause} (left : asDNF (insert x B) ∈ D)
      (right : asDNF (insert (opposite x) C) ∈ D) : ResWeak D (asDNF (B ∪ C))
  | weaken {A B : Clause} (src : asDNF A ∈ D) (sub : A ⊆ B) : ResWeak D (asDNF B)

variable {Q : BlockCNF} {D H : Family} {k w s l d n : ℕ} {C : Clause}

theorem ResWeak.syntactic {X : Formula} (h : ResWeak D X) : Syntactic D X := by
  cases h with
  | @cut x B C left right =>
    have hl : insert ({x} : Term) (asDNF B) ∈ D := by
      rw [show insert ({x} : Term) (asDNF B) = asDNF (insert x B) by simp [asDNF]]
      exact left
    have hr : asDNF (({x} : Term).image opposite) ∪ asDNF C ∈ D := by
      rw [show asDNF (({x} : Term).image opposite) ∪ asDNF C = asDNF (insert (opposite x) C) by
        simp [asDNF]]
      exact right
    have := Syntactic.cut hl hr
    rwa [show asDNF B ∪ asDNF C = asDNF (B ∪ C) from (image_union _ _).symm] at this
  | weaken src sub => exact Syntactic.weaken src (image_subset_image sub)

theorem resWeak_sound {X : Formula} (h : ResWeak D X) : Semantic D X :=
  syntactic_sound h.syntactic

theorem resWeak_lines {E : Family} (h : Source Q k s ResWeak ∅ E d l) :
    ∀ X ∈ E, ∃ C : Clause, X = asDNF C := by
  have keep : ∀ {D E : Family} {d l : ℕ}, Source Q k s ResWeak D E d l →
      (∀ X ∈ D, ∃ C : Clause, X = asDNF C) → ∀ X ∈ E, ∃ C : Clause, X = asDNF C := by
    intro D E d l h
    induction h with
    | idle => exact id
    | next _ mv _ ih =>
      intro start
      have old := ih start
      cases mv with
      | load src =>
        intro X hX
        rcases mem_insert.mp hX with rfl | hX
        · obtain ⟨A, _, rfl⟩ := mem_image.mp src
          exact ⟨A, rfl⟩
        · exact old X hX
      | infer reason =>
        intro X hX
        rcases mem_insert.mp hX with rfl | hX
        · cases reason with
          | cut => exact ⟨_, rfl⟩
          | weaken => exact ⟨_, rfl⟩
        · exact old X hX
      | drop _ => exact fun X hX => old X (mem_of_mem_erase hX)
  exact keep h (by simp)

theorem resWeak_syntactic_refutes (h : Refutes Q k s ResWeak d l) :
    Refutes Q k s Syntactic d l := by
  obtain ⟨F, path, done⟩ := h
  exact ⟨F, trace_mono (fun _ _ h => ResWeak.syntactic h) (fun _ w => w) path, done⟩

theorem line_resWeak (prev : Built Q 1 s H l ResWeak)
    (room : (insert (asDNF C) H).card ≤ s)
    (why : asDNF C ∈ Q.image asDNF ∨ ResWeak H (asDNF C)) :
    Built Q 1 s (insert (asDNF C) H) (l+1) ResWeak := by
  obtain ⟨a, b, path, price⟩ := prev
  have good : Within 1 s (insert (asDNF C) H) := by
    refine ⟨room, ?_⟩
    intro X hx t ht
    rcases mem_insert.mp hx with rfl | old
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      exact (card_singleton _).le
    · exact path.last.2 X old t ht
  rcases why with load | infer
  · exact ⟨_, _, path.next (.load load) good, Nat.succ_le_succ price⟩
  · exact ⟨_, _, path.next (.infer infer) good, Nat.succ_le_succ price⟩

theorem binary_cut_resWeak (i : ℕ)
    (pos : asDNF (insert (i, true) C) ∈ H)
    (neg : asDNF (insert (i, false) C) ∈ H) : ResWeak H (asDNF C) := by
  have := ResWeak.cut (x := (i, true)) pos (by simpa [opposite] using neg)
  rwa [union_self] at this

theorem base_case_resWeak (entails : Semantic D (asDNF C)) (clean : ProperClause C)
    (scope : Scoped D (C.image Prod.fst)) (sub : D ⊆ H) : ResWeak H (asDNF C) := by
  obtain ⟨a, off⟩ := (proper_iff _).mp clean
  have miss : ¬ Models D a := by
    intro ok
    obtain ⟨x, hx, on⟩ := (clause_iff C a).mp (entails a ok)
    exact off x hx on
  unfold Models at miss
  push Not at miss
  obtain ⟨X, hx, fail⟩ := miss
  obtain ⟨U, rfl, use⟩ := scope X hx
  refine ResWeak.weaken (sub hx) ?_
  intro x mem
  obtain ⟨y, hy, eq⟩ := mem_image.mp (use x mem)
  have no : a x.1 ≠ x.2 := fun on => fail ((clause_iff U a).mpr ⟨x, mem, on⟩)
  have same : x = y := by
    apply Prod.ext eq.symm
    have := off y hy
    rw [eq] at this
    exact Bool.eq_iff_iff.mpr (by cases h : a x.1 <;> simp_all)
  exact same ▸ hy

theorem resolve_local_resWeak (n : ℕ) (V : Finset ℕ) (size : V.card ≤ n)
    (entails : Semantic D (asDNF C)) (clean : ProperClause C)
    (scope : Scoped D (V ∪ C.image Prod.fst)) (sub : D ⊆ H)
    (prev : Built Q 1 s H l ResWeak) (room : H.card + 2*n + 1 ≤ s) :
    Built Q 1 s (insert (asDNF C) H) (l + nodes n) ResWeak := by
  induction n generalizing V C H l with
  | zero =>
    have hv := card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    rw [hv, empty_union] at scope
    exact line_resWeak prev ((card_insert_le ..).trans (by omega))
      (.inr (base_case_resWeak entails clean scope sub))
  | succ n ih =>
    by_cases empty : V = ∅
    · rw [empty, empty_union] at scope
      have h := line_resWeak (C := C) prev ((card_insert_le ..).trans (by omega))
        (.inr (base_case_resWeak entails clean scope sub))
      exact h.mono (by have := nodes_pos (n+1); omega)
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr empty
    have fewer : (V.erase i).card ≤ n := by rw [card_erase_of_mem hi]; omega
    by_cases used : i ∈ C.image Prod.fst
    · have h := ih _ fewer entails clean (scope.mono (by grind)) sub prev (by omega)
      exact h.mono (by rw [nodes]; omega)
    have branch (b : Bool) {G : Family} {t : ℕ} (inc : D ⊆ G)
        (hp : Built Q 1 s G t ResWeak) (le : G.card + 2*n + 1 ≤ s) :
        Built Q 1 s (insert (asDNF (insert (i, b) C)) G) (t + nodes n) ResWeak := by
      refine ih _ fewer ?_ ?_ (scope.mono ?_) inc hp le
      · intro a ha
        obtain ⟨u, hu, fit⟩ := entails a ha
        exact ⟨u, image_mono _ (subset_insert _ _) hu, fit⟩
      · intro x hx ho
        rcases mem_insert.mp hx with rfl | old
        · rcases mem_insert.mp ho with eq | hc
          · simp [opposite] at eq
          · exact used (mem_image_of_mem Prod.fst hc)
        · rcases mem_insert.mp ho with eq | other
          · have e := congrArg Prod.fst eq
            exact used (mem_image.mpr ⟨x, old, e⟩)
          · exact clean x old other
      · rw [image_insert]
        simp only
        grind
    have yes := branch true sub prev (by omega)
    have sz := card_insert_le (asDNF (insert (i, true) C)) H
    have no := branch false (sub.trans (subset_insert ..)) yes (by omega)
    have sz' := card_insert_le (asDNF (insert (i, false) C))
      (insert (asDNF (insert (i, true) C)) H)
    have last := line_resWeak (C := C) no ((card_insert_le ..).trans (by omega))
      (.inr (binary_cut_resWeak i (mem_insert_of_mem (mem_insert_self ..)) (mem_insert_self ..)))
    have keep := last.erase (E := insert (asDNF C) H) (by grind)
    exact keep.mono (by rw [nodes]; omega)

theorem compile_resWeak (width : ∀ A ∈ Q, ProperClause A ∧ A.card ≤ w)
    (path : Source Q k s (Clausal w) ∅ D d l) :
    (∀ X ∈ D, Short w X) ∧ Built Q 1 (syntaxSpace s w) D (l * nodes (s*w)) ResWeak := by
  induction path with
  | idle => exact ⟨by simp, by rw [Nat.zero_mul]; exact Built.empty⟩
  | next prev mv valid ih =>
    obtain ⟨hold, built⟩ := ih
    cases mv with
    | load src =>
      obtain ⟨A, ha, rfl⟩ := mem_image.mp src
      refine ⟨?_, ?_⟩
      · intro X hx
        rcases mem_insert.mp hx with rfl | old
        · exact ⟨A, (width A ha).1, (width A ha).2, rfl⟩
        · exact hold X old
      · have result := line_resWeak (C := A) built
          (valid.1.trans (by unfold syntaxSpace; omega)) (.inl (mem_image_of_mem _ ha))
        exact result.mono (by rw [Nat.add_mul, Nat.one_mul]; have := nodes_pos (s*w); omega)
    | infer reason =>
      obtain ⟨sem, info⟩ := reason
      refine ⟨?_, ?_⟩
      · intro X hx
        rcases mem_insert.mp hx with rfl | old
        · exact info
        · exact hold X old
      · obtain ⟨C, clean, _, rfl⟩ := info
        obtain ⟨V, cap, scope⟩ := small_scope prev.last.1 hold
        rw [Nat.add_mul, Nat.one_mul]
        exact resolve_local_resWeak _ _ cap sem clean (scope.mono subset_union_left) (Subset.refl _)
          built (by have := prev.last.1; unfold syntaxSpace; omega)
    | drop _ =>
      exact ⟨fun _ h => hold _ (mem_erase.mp h).2, built.erase (erase_subset ..)⟩

theorem replay_resWeak (width : ∀ A ∈ Q, ProperClause A ∧ A.card ≤ w)
    (source : Refutes Q k s (Clausal w) d l) :
    ∃ a b, Refutes Q 1 (syntaxSpace s w) ResWeak a b ∧ b ≤ l * nodes (s*w) := by
  obtain ⟨D, path, done⟩ := source
  exact (compile_resWeak width path).2.refute done

end Simulation

section GapConstants

def gapKappa1 (k : ℕ) := 2 ^ (k + 1)
def gapKappa3 (k : ℕ) := 2 ^ (3 * (k + 1))
def gapKappa (k : ℕ) := gapKappa1 k + gapKappa3 k
def gapWidth (k : ℕ) := 3 * (k + 1)
def gapRoom (k m : ℕ) := m * gapKappa1 k + gapKappa k
def gapBeta (k s : ℕ) := (1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * s ^ k
def gapPi (k s : ℕ) := 2 * gapBeta k s + 1
def gapR (k s : ℕ) := 2 * gapPi k s + 1
def gapS0 (k : ℕ) := (2 * gapWidth k + 1) * gapRoom k 2 + 1
def gapLarge (k s : ℕ) := (2 * gapWidth k + 1) * gapRoom k (gapR k s + 1) + 1
def gapC1 (k s : ℕ) := (gapR k s + gapR k s ^ 2 + 1) * gapKappa3 k
def gapC2 (k s : ℕ) := (2 * gapR k s ^ 2 + 1) * gapKappa k * B0006.nodes (gapWidth k * gapRoom k 2)
def gapC3 (k s : ℕ) :=
  (gapR k s + gapR k s ^ 2 + 1) * gapKappa k * B0006.nodes (gapWidth k * gapRoom k (gapR k s + 1))

end GapConstants

section Gap

open Finset B0006 B0006.Statements

theorem gap_threshold_eq (k : ℕ) : syntaxThreshold k = gapS0 k := by
  simp only [syntaxThreshold, syntaxSpace, space, roomFor, cost, bundleCost, axiomCost, lineWidth,
    gapS0, gapRoom, gapKappa, gapKappa1, gapKappa3, gapWidth]
  ring

theorem gap_pi_eq (k s : ℕ) : budget k s = gapPi k s := by
  simp only [budget, supportBound, fanout, gapPi, gapBeta]

theorem gap_large_eq (k s : ℕ) : largerSpace k s = gapLarge k s := by
  simp only [largerSpace, syntaxSpace, cacheSpace, roomFor, cost, bundleCost, axiomCost, lineWidth,
    gapLarge, gapRoom, gapKappa, gapKappa1, gapKappa3, gapWidth, gapR, gap_pi_eq]
  ring

theorem gap_c1_eq (k s : ℕ) : linearFactor k s = gapC1 k s := by
  simp only [linearFactor, axiomCost, gapC1, gapKappa3, gapR, gap_pi_eq]
  ring

theorem gap_c2_eq (k s : ℕ) : slowFactor k s = gapC2 k s := by
  simp only [slowFactor, quadraticFactor, space, roomFor, cost, bundleCost, axiomCost, lineWidth,
    gapC2, gapRoom, gapKappa, gapKappa1, gapKappa3, gapWidth, gapR, gap_pi_eq]
  ring_nf

theorem gap_c3_eq (k s : ℕ) : fastFactor k s = gapC3 k s := by
  simp only [fastFactor, cacheFactor, cacheSpace, roomFor, cost, bundleCost, axiomCost, lineWidth,
    gapC3, gapRoom, gapKappa, gapKappa1, gapKappa3, gapWidth, gapR, gap_pi_eq]
  ring_nf

theorem rem_constants (k : ℕ) (hk : 0 < k) : ∀ s ≥ gapS0 k, s < gapLarge k s ∧
    ∀ n : ℕ, ((instanceAt (gapPi k s) n).r = gapR k s ∧ (instanceAt (gapPi k s) n).b = n + 1 ∧
      (instanceAt (gapPi k s) n).h = 2 * gapPi k s * n + 1) ∧
    let Q := problem (instanceAt (gapPi k s) n).graph k
    (n + 1 ≤ Q.card * (3 * (k + 1)) ∧ Q.card ≤ gapC1 k s * (n + 1)) ∧
    (∀ C ∈ Q, ProperClause C ∧ C.card ≤ 3 * (k + 1)) ∧
    (∀ d l, Refutes Q k s Semantic d l → n * n < 4 * d ∧ d ≤ l) ∧
    (∃ d l, Refutes Q 1 s ResWeak d l ∧ l ≤ gapC2 k s * (n + 1) ^ 2) ∧
    (∀ t d l, Refutes Q k t Semantic d l → n + 1 ≤ 4 * d ∧ d ≤ l) ∧
    (∃ d l, Refutes Q 1 (gapLarge k s) ResWeak d l ∧ l ≤ gapC3 k s * (n + 1)) := by
  intro s room
  rw [← gap_threshold_eq] at room
  have hard_eq : ∀ n, hard k s n = problem (instanceAt (gapPi k s) n).graph k := by
    intro n
    unfold hard
    rw [gap_pi_eq]
  refine ⟨?_, fun n => ⟨⟨rfl, rfl, ?_⟩, ?_⟩⟩
  · have := cache_larger hk s
    rw [← gap_large_eq]
    unfold largerSpace syntaxSpace
    omega
  · show n * (2 * gapPi k s) + 1 = 2 * gapPi k s * n + 1
    ring
  · rw [← hard_eq n]
    intro Q
    obtain ⟨lo, hi, width⟩ := sizes hk s n
    refine ⟨⟨lo, gap_c1_eq k s ▸ hi⟩, width, fun _ _ h => length_lower hk h, ?_,
      fun _ _ _ h => any_space_lower hk h, ?_⟩
    · obtain ⟨_, _, path, len⟩ := length_upper_clausal hk (le_refl (space k)) s n
      obtain ⟨d, l, run, cost⟩ := replay_resWeak width path
      refine ⟨d, l, refutes_mono le_rfl room run, cost.trans ?_⟩
      rw [← gap_c2_eq, slowFactor, Nat.mul_right_comm (quadraticFactor k s)]
      exact Nat.mul_le_mul_right _ len
    · obtain ⟨_, _, path, len⟩ := cached_length_clausal hk s n
      obtain ⟨d, l, run, cost⟩ := replay_resWeak width path
      refine ⟨d, l, gap_large_eq k s ▸ run, cost.trans ?_⟩
      rw [← gap_c3_eq, fastFactor, Nat.mul_right_comm (cacheFactor k s)]
      exact Nat.mul_le_mul_right _ len

end Gap

end P0002
