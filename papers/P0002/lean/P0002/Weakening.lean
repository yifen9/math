module

public import P0002.Gain

@[expose] public section

namespace P0002

section Conversion

open Finset
open B0006.Statements (asDNF opposite)
open B0009.Statements (Move Syntax Source Volume Refutes Cumulative Within Family Formula BlockCNF)

variable {Q : BlockCNF} {s d l z : ℕ}

theorem syntax_syntactic {D : Family} {φ : Formula} (h : Syntax D φ) :
    B0006.Statements.Syntactic D φ := by
  cases h with
  | cut left right => exact .cut left right
  | introAnd left right => exact .introAnd left right
  | elimAnd src sub => exact .elimAnd src sub
  | weaken src sub => exact .weaken src sub

theorem eq_asDNF_of_card_le_one {φ : Formula} (h : ∀ t ∈ φ, t.card ≤ 1) (e : ∅ ∉ φ) :
    ∃ C, φ = asDNF C :=
  ⟨_, singletons_eq fun t ht => card_eq_one.mp (le_antisymm (h t ht)
    (card_pos.mpr (nonempty_iff_ne_empty.mpr fun h0 => e (h0 ▸ ht))))⟩

theorem within_filter {k : ℕ} {E : Family} (p : Formula → Prop) [DecidablePred p]
    (h : Within k s E) : Within k s (E.filter p) :=
  ⟨(card_filter_le _ _).trans h.1, fun φ hφ => h.2 φ (mem_filter.mp hφ).1⟩

theorem syntax_move_resWeak {D E : Family} {a b : ℕ}
    (mv : Move (Q.image B0009.Statements.asDNF) Syntax D E a b)
    (hD : ∀ φ ∈ D, ∀ t ∈ φ, t.card ≤ 1) (hE : ∀ φ ∈ E, ∀ t ∈ φ, t.card ≤ 1) :
    (E.filter (∅ ∉ ·) = D.filter (∅ ∉ ·) ∧ a = 0) ∨
      Move (Q.image B0009.Statements.asDNF) ResWeak (D.filter (∅ ∉ ·)) (E.filter (∅ ∉ ·)) a b := by
  cases mv with
  | @load A src =>
    have e : ∅ ∉ A := by
      obtain ⟨C, -, rfl⟩ := mem_image.mp src
      simp [B0009.Statements.asDNF]
    rw [filter_insert, ite_eq_left_of_eq_true _ _ (eq_true e)]
    exact .inr (.load src)
  | @infer A reason =>
    by_cases z : ∅ ∈ A
    · rw [filter_insert, ite_eq_right_of_eq_false _ _ (eq_false (not_not_intro z))]
      exact .inl ⟨rfl, rfl⟩
    · rw [filter_insert, ite_eq_left_of_eq_true _ _ (eq_true z)]
      refine .inr (.infer ?_)
      have wide := hE A (mem_insert_self _ _)
      rcases res1_rule_cases (syntax_syntactic reason) hD wide with
        ⟨x, B, C, left, right, rfl⟩ | ⟨P, hP, sub⟩ | z'
      · obtain ⟨B', rfl⟩ := eq_asDNF_of_card_le_one (fun t ht => wide t (mem_union_left _ ht))
          (fun h => z (mem_union_left _ h))
        obtain ⟨C', rfl⟩ := eq_asDNF_of_card_le_one (fun t ht => wide t (mem_union_right _ ht))
          (fun h => z (mem_union_right _ h))
        have hl : asDNF (insert x B') = insert {x} (asDNF B') := by simp [asDNF]
        have hr : asDNF (insert (opposite x) C') = asDNF {opposite x} ∪ asDNF C' := by
          simp [asDNF]
        have := ResWeak.cut (D := D.filter (∅ ∉ ·)) (x := x) (B := B') (C := C')
          (mem_filter.mpr ⟨hl ▸ left, by simp [asDNF]⟩)
          (mem_filter.mpr ⟨hr ▸ right, by simp [asDNF]⟩)
        rwa [show asDNF (B' ∪ C') = asDNF B' ∪ asDNF C' from image_union _ _] at this
      · obtain ⟨A', rfl⟩ := eq_asDNF_of_card_le_one wide z
        obtain ⟨P', rfl⟩ := eq_asDNF_of_card_le_one (hD P hP) (fun h => z (sub h))
        exact .weaken (mem_filter.mpr ⟨hP, fun h => z (sub h)⟩) fun y hy => by
          simpa [asDNF] using sub (mem_image_of_mem (fun m => ({m} : Finset _)) hy)
      · exact absurd z' z
  | @drop A present =>
    rw [filter_erase]
    by_cases e : ∅ ∈ A
    · exact .inl ⟨erase_eq_of_notMem fun h => (mem_filter.mp h).2 e, rfl⟩
    · exact .inr (.drop (mem_filter.mpr ⟨present, e⟩))

theorem syntax_source_resWeak {D E : Family} (h : Source Q 1 s Syntax D E d l) :
    ∃ l' ≤ l, Source Q 1 s ResWeak (D.filter (∅ ∉ ·)) (E.filter (∅ ∉ ·)) d l' := by
  induction h with
  | idle space => exact ⟨0, le_rfl, .idle (within_filter _ space)⟩
  | next before mv space ih =>
    obtain ⟨l', le, path⟩ := ih
    rcases syntax_move_resWeak mv
      (B0006.Statements.Trace.last (trace_b0009_to_b0006 (fun _ _ h => h) before)).2 space.2 with
      ⟨eq, rfl⟩ | mv'
    · exact ⟨l', by omega, by rw [eq]; exact path⟩
    · exact ⟨_, by omega, .next path mv' (within_filter _ space)⟩

theorem syntax_volume_resWeak {E : Family} (h : Volume Q 1 s Syntax E d l z) :
    ∃ l' ≤ l, ∃ z' ≤ z, Volume Q 1 s ResWeak (E.filter (∅ ∉ ·)) d l' z' := by
  suffices key : (∀ φ ∈ E, ∀ t ∈ φ, t.card ≤ 1) ∧
      ∃ l' ≤ l, ∃ z' ≤ z, Volume Q 1 s ResWeak (E.filter (∅ ∉ ·)) d l' z' by exact key.2
  induction h with
  | start => exact ⟨by simp, 0, le_rfl, 0, le_rfl, by rw [filter_empty]; exact .start⟩
  | @next D E d l z a b prev act ok ih =>
    obtain ⟨wide, l', le, z', lz, path⟩ := ih
    refine ⟨ok.2, ?_⟩
    rcases syntax_move_resWeak act wide ok.2 with ⟨eq, rfl⟩ | mv
    · exact ⟨l', by omega, z', le_add_right lz, by rw [eq]; exact path⟩
    · exact ⟨_, by omega, _, Nat.add_le_add lz (card_filter_le _ _),
        .next path mv (within_filter _ ok)⟩

theorem syntax_resWeak_refutes (h : Refutes Q 1 s Syntax d l) :
    ∃ l' ≤ l, Refutes Q 1 s ResWeak d l' := by
  obtain ⟨F, path, done⟩ := h
  obtain ⟨l', le, path'⟩ := syntax_source_resWeak path
  rw [filter_empty] at path'
  exact ⟨l', le, _, path', mem_filter.mpr ⟨done, notMem_empty _⟩⟩

theorem syntax_resWeak_cumulative (h : Cumulative Q 1 s Syntax d l z) :
    ∃ l' ≤ l, ∃ z' ≤ z, Cumulative Q 1 s ResWeak d l' z' := by
  obtain ⟨F, path, done⟩ := h
  obtain ⟨l', le, z', lz, path'⟩ := syntax_volume_resWeak path
  exact ⟨l', le, z', lz, _, path', mem_filter.mpr ⟨done, notMem_empty _⟩⟩

theorem syntactic_resWeak_refutes
    (h : B0006.Statements.Refutes Q 1 s B0006.Statements.Syntactic d l) :
    ∃ l' ≤ l, B0006.Statements.Refutes Q 1 s ResWeak d l' := by
  obtain ⟨F, path, done⟩ := h
  obtain ⟨l', le, F', path', done'⟩ :=
    syntax_resWeak_refutes ⟨F, trace_b0006_to_b0009 (fun _ _ => syntactic_to_syntax) path, done⟩
  exact ⟨l', le, F', trace_b0009_to_b0006 (fun _ _ h => h) path', done'⟩

end Conversion

section Explicit

open B0009.Statements B0009.Pebbling B0009.Pebbling.Repeated

theorem thm_curve_resWeak : ∀ r n : ℕ, 0 < r → r ≤ n → ∃ Q : BlockCNF,
    (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1) * 64) ∧
    (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
    (∀ s d l, Refutes Q 1 s Semantic d l → 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
    (∀ s, 549 ≤ s → 12*s ≤ r →
      (∀ d l, Refutes Q 1 s Semantic d l → r*n*n ≤ 192*s*d ∧ d ≤ l) ∧
      (∃ d l, Refutes Q 1 s ResWeak d l ∧ s*l ≤ 257933902720 * (r*n*n))) ∧
    (∃ d l, Refutes Q 1 (549*r) ResWeak d l ∧ l ≤ 257933902720 * (2*r*n+1)) := by
  intro r n hr tall
  obtain ⟨Q, i1, i2, i3, i4, d, l, h, bound⟩ := thm_curve_explicit r n hr tall
  obtain ⟨l', le, h'⟩ := syntax_resWeak_refutes h
  refine ⟨Q, i1, i2, i3, fun s room wide => ?_, d, l', h', le.trans bound⟩
  obtain ⟨lower, d, l, h, bound⟩ := i4 s room wide
  obtain ⟨l', le, h'⟩ := syntax_resWeak_refutes h
  exact ⟨lower, d, l', h', (Nat.mul_le_mul_left s le).trans bound⟩

theorem cor_range_resWeak : ∀ r n : ℕ, 0 < r → r ≤ n → 3 ≤ r * n →
    ∃ Q : BlockCNF,
      (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1) * 64) ∧
      (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
      (∀ s d l, Refutes Q 1 s Semantic d l → 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
      (∀ s, 549 ≤ s → 12*s ≤ r →
        (∀ d l, Refutes Q 1 s Semantic d l → r*n*n ≤ 192*s*d ∧ d ≤ l) ∧
        (∃ d l, Refutes Q 1 s ResWeak d l ∧ s*l ≤ 626430080640 * (r*n*n))) ∧
      (∃ d l, Refutes Q 1 (549*r) ResWeak d l ∧ l ≤ 626430080640 * (2*r*n+1)) ∧
      (∀ s d l z, Cumulative Q 1 s Semantic d l z →
        r*r*n ≤ 32*z ∧ 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
      (∀ s, 549 ≤ s → 4*s ≤ r →
        (∀ d l z, Cumulative Q 1 s Semantic d l z →
          r*n*n ≤ 8*z ∧ r*n*n ≤ 8*(s*d) ∧ d ≤ l) ∧
        (∃ d l z, Cumulative Q 1 s ResWeak d l z ∧
          s*l ≤ 626430080640 * (r*n*n) ∧ z ≤ 626430080640 * (r*n*n))) ∧
      (∃ d l z, Cumulative Q 1 (549*r) ResWeak d l z ∧
        l ≤ 626430080640 * (r*n) ∧ z ≤ 626430080640 * (r*r*n)) ∧
      (∀ s, 4*s ≤ r →
        (∀ d l z, Cumulative Q 1 s Semantic d l z → r*n*n ≤ 8*(s*d) ∧ d ≤ l) ∧
        (∀ d l, Refutes Q 1 s Semantic d l → r*n*n ≤ 8*(s*d) ∧ d ≤ l)) := by
  intro r n hr tall large
  obtain ⟨Q, i1, i2, i3, i4, ⟨d, l, h, bound⟩, i6, i7, ⟨d₁, l₁, z₁, h₁, bl₁, bz₁⟩, i9⟩ :=
    cor_range_explicit r n hr tall large
  obtain ⟨l', le, h'⟩ := syntax_resWeak_refutes h
  obtain ⟨l₁', le₁, z₁', lz₁, h₁'⟩ := syntax_resWeak_cumulative h₁
  refine ⟨Q, i1, i2, i3, fun s room wide => ?_, ⟨d, l', h', le.trans bound⟩, i6,
    fun s room small => ?_, ⟨d₁, l₁', z₁', h₁', le₁.trans bl₁, lz₁.trans bz₁⟩, i9⟩
  · obtain ⟨lower, d, l, h, bound⟩ := i4 s room wide
    obtain ⟨l', le, h'⟩ := syntax_resWeak_refutes h
    exact ⟨lower, d, l', h', (Nat.mul_le_mul_left s le).trans bound⟩
  · obtain ⟨lower, d, l, z, h, bl, bz⟩ := i7 s room small
    obtain ⟨l', le, z', lz, h'⟩ := syntax_resWeak_cumulative h
    exact ⟨lower, d, l', z', h', (Nat.mul_le_mul_left s le).trans bl, lz.trans bz⟩

theorem thm_cumulative_resWeak : ∀ r n : ℕ, 0 < r → r ≤ n → 3 ≤ r*n → ∃ Q : BlockCNF,
    (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1)*64) ∧
    (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
    (∀ s d l z, Cumulative Q 1 s Semantic d l z →
      r*r*n ≤ 32*z ∧ 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
    (∀ s, 549 ≤ s → 4*s ≤ r →
      (∀ d l z, Cumulative Q 1 s Semantic d l z →
        r*n*n ≤ 8*z ∧ r*n*n ≤ 8*(s*d) ∧ d ≤ l) ∧
      (∃ d l z, Cumulative Q 1 s ResWeak d l z ∧
        s*l ≤ 626430080640 * (r*n*n) ∧ z ≤ 626430080640 * (r*n*n))) ∧
    (∃ d l z, Cumulative Q 1 (549*r) ResWeak d l z ∧
      l ≤ 626430080640 * (r*n) ∧ z ≤ 626430080640 * (r*r*n)) := by
  intro r n hr tall large
  obtain ⟨Q, i1, i2, -, -, -, i6, i7, i8, -⟩ := cor_range_resWeak r n hr tall large
  exact ⟨Q, i1, i2, i6, i7, i8⟩

theorem cor_gain_resWeak : ∀ s ≥ 549, ∀ gain floor : ℕ, ∃ Q : BlockCNF,
    floor < Q.card ∧ (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
    (∃ d l z, Cumulative Q 1 s ResWeak d l z) ∧
    (∃ d l z, Cumulative Q 1 (4*549*s) ResWeak d l z ∧
      ∀ d' l' z', Cumulative Q 1 s Semantic d' l' z' →
        gain*l < d' ∧ d' ≤ l' ∧ gain*z < z') := by
  intro s hs gain floor
  obtain ⟨Q, count, width, ⟨d₀, l₀, z₀, slow⟩, d, l, z, fast, lower⟩ :=
    cor_gain_explicit s hs gain floor
  obtain ⟨l₀', -, z₀', -, slow'⟩ := syntax_resWeak_cumulative slow
  obtain ⟨l', le, z', lz, fast'⟩ := syntax_resWeak_cumulative fast
  refine ⟨Q, count, width, ⟨d₀, l₀', z₀', slow'⟩, d, l', z', fast', fun a b c h => ?_⟩
  obtain ⟨hl, hd, hz⟩ := lower a b c h
  exact ⟨(Nat.mul_le_mul_left gain le).trans_lt hl, hd, (Nat.mul_le_mul_left gain lz).trans_lt hz⟩

theorem ladder_refutation_bounds_resWeak (r n : ℕ) (hr : 0 < r) (tall : r ≤ n) :
    let Q := Replay.problem (Bounds.shape r n hr (hr.trans_le tall)).graph 1
    (∀ s d l, Refutes Q 1 s Semantic d l → 2*r*n+1 ≤ 4*d) ∧
    (∀ s, 549 ≤ min s n →
      ∃ d l, Refutes Q 1 s ResWeak d l ∧ min s n * l ≤ 257900348160 * (r*n*n)) ∧
    Batch.capacity 1 (r+1) = 64*r+357 ∧
    (∀ s, 64*r+357 ≤ s → ∃ d l, Refutes Q 1 s ResWeak d l ∧ l ≤ 33554560 * (2*r*n+1)) := by
  obtain ⟨base, mid, cap, fast⟩ := ladder_refutation_bounds r n hr tall
  refine ⟨base, fun s room => ?_, cap, fun s room => ?_⟩
  · obtain ⟨d, l, h, bound⟩ := mid s room
    obtain ⟨l', le, h'⟩ := syntax_resWeak_refutes h
    exact ⟨d, l', h', (Nat.mul_le_mul_left _ le).trans bound⟩
  · obtain ⟨d, l, h, bound⟩ := fast s room
    obtain ⟨l', le, h'⟩ := syntax_resWeak_refutes h
    exact ⟨d, l', h', le.trans bound⟩

end Explicit

section Extension

open Finset B0006 B0006.Statements

variable {Q : BlockCNF} {D H H₀ : Family} {s l : ℕ} {C : Clause}

theorem source_erase {k a t : ℕ} {rule : Family → Formula → Prop} {G E : Family}
    (h : Source Q k s rule H₀ G a t) (sub : E ⊆ G) : Source Q k s rule H₀ E a t := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases same : E = G
    · exact same.symm ▸ h
    obtain ⟨v, hv, miss⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub, same⟩)
    exact ih _ (erase_ssubset hv) (h.next (.drop hv) (Within.subset h.last (erase_subset ..)))
      (fun _ hx => mem_erase.mpr ⟨fun e => miss (e ▸ hx), sub hx⟩)

theorem source_line_resWeak {a : ℕ} (prev : ∃ t, Source Q 1 s ResWeak H₀ H a t ∧ t ≤ l)
    (room : (insert (asDNF C) H).card ≤ s) (why : ResWeak H (asDNF C)) :
    ∃ t, Source Q 1 s ResWeak H₀ (insert (asDNF C) H) a t ∧ t ≤ l + 1 := by
  obtain ⟨b, path, price⟩ := prev
  refine ⟨_, path.next (.infer why) ⟨room, ?_⟩, Nat.succ_le_succ price⟩
  intro X hx t ht
  rcases mem_insert.mp hx with rfl | old
  · obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact (card_singleton _).le
  · exact path.last.2 X old t ht

theorem resolve_local_source {a : ℕ} (n : ℕ) (V : Finset ℕ) (size : V.card ≤ n)
    (entails : Semantic D (asDNF C)) (clean : ProperClause C)
    (scope : Scoped D (V ∪ C.image Prod.fst)) (sub : D ⊆ H)
    (prev : ∃ t, Source Q 1 s ResWeak H₀ H a t ∧ t ≤ l) (room : H.card + 2*n + 1 ≤ s) :
    ∃ t, Source Q 1 s ResWeak H₀ (insert (asDNF C) H) a t ∧ t ≤ l + nodes n := by
  induction n generalizing V C H l with
  | zero =>
    have hv := card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    rw [hv, empty_union] at scope
    exact source_line_resWeak prev ((card_insert_le ..).trans (by omega))
      (base_case_resWeak entails clean scope sub)
  | succ n ih =>
    by_cases empty : V = ∅
    · rw [empty, empty_union] at scope
      obtain ⟨t, path, le⟩ := source_line_resWeak (C := C) prev
        ((card_insert_le ..).trans (by omega)) (base_case_resWeak entails clean scope sub)
      exact ⟨t, path, le.trans (by have := nodes_pos (n+1); omega)⟩
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr empty
    have fewer : (V.erase i).card ≤ n := by rw [card_erase_of_mem hi]; omega
    by_cases used : i ∈ C.image Prod.fst
    · obtain ⟨t, path, le⟩ :=
        ih _ fewer entails clean (scope.mono (by grind)) sub prev (by omega)
      exact ⟨t, path, le.trans (by rw [nodes]; omega)⟩
    have branch (b : Bool) {G : Family} {t : ℕ} (inc : D ⊆ G)
        (hp : ∃ u, Source Q 1 s ResWeak H₀ G a u ∧ u ≤ t) (le : G.card + 2*n + 1 ≤ s) :
        ∃ u, Source Q 1 s ResWeak H₀ (insert (asDNF (insert (i, b) C)) G) a u ∧
          u ≤ t + nodes n := by
      refine ih _ fewer ?_ ?_ (scope.mono ?_) inc hp le
      · intro x hx
        obtain ⟨u, hu, fit⟩ := entails x hx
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
    obtain ⟨t, path, le⟩ := source_line_resWeak (C := C) no
      ((card_insert_le ..).trans (by omega))
      (binary_cut_resWeak i (mem_insert_of_mem (mem_insert_self ..)) (mem_insert_self ..))
    exact ⟨t, source_erase path (by grind), le.trans (by rw [nodes]; omega)⟩

theorem resolve_local_extend (n : ℕ) (V : Finset ℕ) (size : V.card ≤ n)
    (entails : Semantic D (asDNF C)) (clean : ProperClause C)
    (scope : Scoped D (V ∪ C.image Prod.fst)) (sub : D ⊆ H) (narrow : Within 1 s H)
    (room : H.card + 2*n + 1 ≤ s) :
    ∃ b, b ≤ nodes n ∧ Source Q 1 s ResWeak H (insert (asDNF C) H) 0 b := by
  obtain ⟨b, path, le⟩ :=
    resolve_local_source n V size entails clean scope sub ⟨0, .idle narrow, le_rfl⟩ room
  exact ⟨b, by omega, path⟩

theorem resolve_local_extend_syntactic {d : ℕ} (n : ℕ) (V : Finset ℕ) (size : V.card ≤ n)
    (entails : Semantic D (asDNF C)) (clean : ProperClause C)
    (scope : Scoped D (V ∪ C.image Prod.fst)) (sub : D ⊆ H)
    (pre : Source Q 1 s Syntactic ∅ H d l) (room : H.card + 2*n + 1 ≤ s) :
    ∃ b, b ≤ nodes n ∧ Source Q 1 s ResWeak H (insert (asDNF C) H) 0 b ∧
      Source Q 1 s Syntactic ∅ (insert (asDNF C) H) d (l + b) := by
  obtain ⟨b, le, ext⟩ := resolve_local_extend n V size entails clean scope sub pre.last room
  exact ⟨b, le, ext, pre.append (trace_mono (fun _ _ h => h.syntactic) (fun _ w => w) ext)⟩

end Extension

end P0002
