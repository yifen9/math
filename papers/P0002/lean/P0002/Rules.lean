module

public import P0002.Corollaries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace P0002

section Systems

open Finset B0006.Statements

variable {Q : BlockCNF} {k k' s s' d l : ℕ} {D E : Family} {rule : Family → Formula → Prop}

theorem source_mono (hk : k ≤ k') (hs : s ≤ s') (h : Source Q k s rule D E d l) :
    Source Q k' s' rule D E d l :=
  trace_mono (fun _ _ h => h)
    (fun _ w => ⟨w.1.trans hs, fun e he t ht => (w.2 e he t ht).trans hk⟩) h

theorem refutes_mono (hk : k ≤ k') (hs : s ≤ s') (h : Refutes Q k s rule d l) :
    Refutes Q k' s' rule d l := by
  obtain ⟨F, path, done⟩ := h
  exact ⟨F, source_mono hk hs path, done⟩

theorem source_subsystem (hr : ∀ D φ, rule D φ → Semantic D φ) (h : Source Q k s rule D E d l) :
    Source Q k s Semantic D E d l :=
  trace_mono hr (fun _ w => w) h

theorem refutes_subsystem (hr : ∀ D φ, rule D φ → Semantic D φ) (h : Refutes Q k s rule d l) :
    Refutes Q k s Semantic d l := by
  obtain ⟨F, path, done⟩ := h
  exact ⟨F, source_subsystem hr path, done⟩

theorem rem_r1_derivations (hk : k ≤ k') :
    (Source Q k s Syntactic D E d l → Source Q k s Semantic D E d l) ∧
    (Source Q k s Semantic D E d l → Source Q k' s Semantic D E d l) ∧
    (Source Q k s Syntactic D E d l → Source Q k' s Syntactic D E d l) :=
  ⟨source_subsystem (fun _ _ => syntactic_sound), source_mono hk le_rfl,
    source_mono hk le_rfl⟩

theorem rem_r1_refutations (hk : k ≤ k') :
    (Refutes Q k s Syntactic d l → Refutes Q k s Semantic d l) ∧
    (Refutes Q k s Semantic d l → Refutes Q k' s Semantic d l) ∧
    (Refutes Q k s Syntactic d l → Refutes Q k' s Syntactic d l) :=
  ⟨refutes_subsystem (fun _ _ => syntactic_sound), refutes_mono hk le_rfl,
    refutes_mono hk le_rfl⟩

def TwoPremise (D : Family) (φ : Formula) : Prop := ∃ A ∈ D, ∃ B ∈ D, Semantic {A, B} φ

theorem twoPremise_semantic {φ : Formula} (h : TwoPremise D φ) : Semantic D φ := by
  obtain ⟨A, hA, B, hB, sem⟩ := h
  intro a ha
  exact sem a (fun X hX => by
    rcases mem_insert.mp hX with rfl | hX
    · exact ha _ hA
    · rw [mem_singleton.mp hX]; exact ha _ hB)

theorem singletons_eq {φ : Formula} (h : ∀ t ∈ φ, ∃ x : Literal, t = {x}) :
    φ = asDNF (φ.biUnion id) := by
  ext t
  simp only [asDNF, mem_image, mem_biUnion, id]
  constructor
  · intro ht
    obtain ⟨x, rfl⟩ := h t ht
    exact ⟨x, ⟨{x}, ht, mem_singleton_self x⟩, rfl⟩
  · rintro ⟨x, ⟨u, hu, hx⟩, rfl⟩
    obtain ⟨y, rfl⟩ := h u hu
    rw [mem_singleton.mp hx]
    exact hu

theorem res1_line_eq_asDNF {φ : Formula} (h : ∀ t ∈ φ, t.card ≤ 1) :
    ∃ C : Clause, φ = asDNF C ∨ φ = insert ∅ (asDNF C) := by
  have single : ∀ t ∈ φ.erase ∅, ∃ x : Literal, t = {x} := by
    intro t ht
    obtain ⟨ne, ht⟩ := mem_erase.mp ht
    exact card_eq_one.mp (le_antisymm (h t ht) (card_pos.mpr (nonempty_iff_ne_empty.mpr ne)))
  refine ⟨(φ.erase ∅).biUnion id, ?_⟩
  rw [← singletons_eq single]
  by_cases e : ∅ ∈ φ
  · exact .inr (insert_erase e).symm
  · exact .inl (erase_eq_of_notMem e).symm

theorem res1_lines_eq_asDNF (h : Within 1 s D) :
    ∀ φ ∈ D, ∃ C : Clause, φ = asDNF C ∨ φ = insert ∅ (asDNF C) :=
  fun φ hφ => res1_line_eq_asDNF (h.2 φ hφ)

theorem res1_rule_cases {φ : Formula} (h : Syntactic D φ) (narrow : ∀ A ∈ D, ∀ t ∈ A, t.card ≤ 1)
    (wide : ∀ t ∈ φ, t.card ≤ 1) :
    (∃ (x : Literal) (B C : Formula), insert {x} B ∈ D ∧ asDNF {opposite x} ∪ C ∈ D ∧
      φ = B ∪ C) ∨ (∃ A ∈ D, A ⊆ φ) ∨ ∅ ∈ φ := by
  cases h with
  | @cut T B C left right =>
    rcases card_le_one_iff_subset_singleton.mp (narrow _ left T (mem_insert_self _ _)) with
      ⟨x, hx⟩
    rcases subset_singleton_iff.mp hx with rfl | rfl
    · refine .inr (.inl ⟨_, right, ?_⟩)
      simp [asDNF]
    · exact .inl ⟨x, B, C, left, by simpa [asDNF] using right, rfl⟩
  | @introAnd A T U left right =>
    have one : (T ∪ U).card ≤ 1 := wide _ (mem_insert_self _ _)
    by_cases hT : T = ∅
    · subst hT
      exact .inr (.inl ⟨_, right, by simp⟩)
    · have eq : T ∪ U = T := (eq_of_subset_of_card_le subset_union_left
        (one.trans (card_pos.mpr (nonempty_iff_ne_empty.mpr hT)))).symm
      exact .inr (.inl ⟨_, left, subset_of_eq (by rw [eq])⟩)
  | @elimAnd A T U src sub =>
    by_cases hU : U = ∅
    · subst hU
      exact .inr (.inr (mem_insert_self _ _))
    · have eq : U = T := eq_of_subset_of_card_le sub
        ((narrow _ src T (mem_insert_self _ _)).trans
          (card_pos.mpr (nonempty_iff_ne_empty.mpr hU)))
      subst eq
      exact .inr (.inl ⟨_, src, subset_refl _⟩)
  | weaken src sub => exact .inr (.inl ⟨_, src, sub⟩)

theorem res1_cut_eq_resolvent {x : Literal} {B C : Formula} {A A' : Clause}
    (left : insert {x} B = asDNF A) (right : asDNF {opposite x} ∪ C = asDNF A') :
    ∃ X : Clause, B ∪ C = asDNF X ∧ A.erase x ∪ A'.erase (opposite x) ⊆ X ∧
      X ⊆ insert x (insert (opposite x) (A.erase x ∪ A'.erase (opposite x))) := by
  have inA : ∀ y, {y} ∈ asDNF A ↔ y ∈ A := fun y => by simp [asDNF]
  have inA' : ∀ y, {y} ∈ asDNF A' ↔ y ∈ A' := fun y => by simp [asDNF]
  have single : ∀ t ∈ B ∪ C, ∃ y : Literal, t = {y} := by
    intro t ht
    rcases mem_union.mp ht with hB | hC
    · have : t ∈ asDNF A := left ▸ mem_insert_of_mem hB
      obtain ⟨y, _, rfl⟩ := mem_image.mp this
      exact ⟨y, rfl⟩
    · have : t ∈ asDNF A' := right ▸ mem_union_right _ hC
      obtain ⟨y, _, rfl⟩ := mem_image.mp this
      exact ⟨y, rfl⟩
  refine ⟨(B ∪ C).biUnion id, singletons_eq single, ?_, ?_⟩
  · intro y hy
    simp only [mem_biUnion, id]
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨ne, hy⟩ := mem_erase.mp hy
      have : {y} ∈ insert {x} B := left ▸ (inA y).mpr hy
      rcases mem_insert.mp this with e | hB
      · exact (ne (singleton_injective e)).elim
      · exact ⟨{y}, mem_union_left _ hB, mem_singleton_self y⟩
    · obtain ⟨ne, hy⟩ := mem_erase.mp hy
      have : {y} ∈ asDNF {opposite x} ∪ C := right ▸ (inA' y).mpr hy
      rcases mem_union.mp this with e | hC
      · simp [asDNF] at e
        exact (ne e).elim
      · exact ⟨{y}, mem_union_right _ hC, mem_singleton_self y⟩
  · intro y hy
    obtain ⟨t, ht, hy⟩ := mem_biUnion.mp hy
    obtain ⟨z, rfl⟩ := single t ht
    obtain rfl : z = y := (mem_singleton.mp hy).symm
    rcases mem_union.mp ht with hB | hC
    · have : z ∈ A := (inA z).mp (left ▸ mem_insert_of_mem hB)
      by_cases e : z = x
      · exact e ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨e, this⟩)))
    · have : z ∈ A' := (inA' z).mp (right ▸ mem_union_right _ hC)
      by_cases e : z = opposite x
      · exact e ▸ mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨e, this⟩)))

inductive Krajicek (D : Family) : Formula → Prop
  | cut {T : Term} {B C : Formula} (left : insert T B ∈ D)
      (right : asDNF (T.image opposite) ∪ C ∈ D) : Krajicek D (B ∪ C)
  | introAnd {A B : Formula} {T U : Term} (left : insert T A ∈ D) (right : insert U B ∈ D) :
      Krajicek D (insert (T ∪ U) (A ∪ B))
  | elimAnd {A : Formula} {T U : Term} (src : insert T A ∈ D) (sub : U ⊆ T) :
      Krajicek D (insert U A)
  | weaken {A B : Formula} (src : A ∈ D) (sub : A ⊆ B) : Krajicek D B

theorem syntactic_krajicek {φ : Formula} (h : Syntactic D φ) : Krajicek D φ := by
  cases h with
  | cut left right => exact .cut left right
  | @introAnd A T U left right =>
    have := Krajicek.introAnd left right
    rwa [union_self] at this
  | elimAnd src sub => exact .elimAnd src sub
  | weaken src sub => exact .weaken src sub

theorem krajicek_syntactic {φ : Formula} (h : Krajicek D φ) :
    Syntactic D φ ∨ ∃ X Y : Formula, Syntactic D X ∧ Syntactic D Y ∧
      Syntactic (insert X (insert Y D)) φ := by
  cases h with
  | cut left right => exact .inl (.cut left right)
  | @introAnd A B T U left right =>
    refine .inr ⟨insert T (A ∪ B), insert U (A ∪ B), .weaken left ?_, .weaken right ?_,
      .introAnd (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))⟩
    · exact insert_subset_insert _ subset_union_left
    · exact insert_subset_insert _ subset_union_right
  | elimAnd src sub => exact .inl (.elimAnd src sub)
  | weaken src sub => exact .inl (.weaken src sub)

theorem satisfiable_no_refutation {a : B0006.Statements.Assignment}
    (sat : ∀ C ∈ Q, Hit raw a C) (hr : ∀ D φ, rule D φ → Semantic D φ) :
    ¬ Refutes Q k s rule d l := by
  rintro ⟨F, path, done⟩
  have keep : ∀ {D E : Family} {d l : ℕ}, Source Q k s rule D E d l →
      (∀ φ ∈ D, Holds a φ) → ∀ φ ∈ E, Holds a φ := by
    intro D E d l h
    induction h with
    | idle => exact id
    | next _ mv _ ih =>
      intro start
      have old := ih start
      cases mv with
      | load src =>
        intro φ hφ
        rcases mem_insert.mp hφ with rfl | hφ
        · obtain ⟨A, hA, rfl⟩ := mem_image.mp src
          exact (B0006.clause_iff A a).mpr (sat A hA)
        · exact old φ hφ
      | infer reason =>
        intro φ hφ
        rcases mem_insert.mp hφ with rfl | hφ
        · exact hr _ _ reason a old
        · exact old φ hφ
      | drop _ => exact fun φ hφ => old φ (mem_of_mem_erase hφ)
  obtain ⟨t, ht, _⟩ := keep path (by simp) _ done
  exact notMem_empty t ht

def twoCycle : Graph where
  vertices := {0, 1}
  target := 0
  parents := fun v => if v = 0 then {1} else if v = 1 then {0} else ∅
  goal := by simp
  closed := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv <;> simp_all
  loopless := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv <;> simp_all

theorem twoCycle_satisfiable : ∀ C ∈ formula twoCycle, Hit raw (fun _ => false) C := by
  intro C hC
  rcases mem_insert.mp hC with rfl | hC
  · exact ⟨_, mem_singleton_self _, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp hC
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨(1, false), by simp [axiomAt, twoCycle], rfl⟩
    · rw [mem_singleton.mp hv]
      exact ⟨(0, false), by simp [axiomAt, twoCycle], rfl⟩

theorem twoCycle_no_refutation : ∀ k s d l, ¬ Refutes (formula twoCycle) k s Semantic d l :=
  fun _ _ _ _ => satisfiable_no_refutation twoCycle_satisfiable (fun _ _ h => h)

theorem formula_satisfiable_of_cycle (g : Graph) (S : Finset ℕ) (hz : g.target ∈ S)
    (hS : ∀ v ∈ S, ∃ u ∈ g.parents v, u ∈ S) :
    ∀ C ∈ formula g, Hit raw (fun x => decide (x ∉ S)) C := by
  intro C hC
  rcases mem_insert.mp hC with rfl | hC
  · exact ⟨_, mem_singleton_self _, by simp [raw, hz]⟩
  · obtain ⟨v, -, rfl⟩ := mem_image.mp hC
    by_cases hv : v ∈ S
    · obtain ⟨u, hu, huS⟩ := hS v hv
      exact ⟨(u, false), by simp [axiomAt, hu], by simp [raw, huS]⟩
    · exact ⟨(v, true), by simp [axiomAt], by simp [raw, hv]⟩

noncomputable def bwPriceRoundTrip (g : Graph) : ℕ∞ :=
  ⨅ (s : ℕ) (_ : ∃ t, ∃ c : ℕ → Finset ℕ × Finset ℕ, c 0 = (∅, ∅) ∧ c t = (∅, ∅) ∧
    (∀ i < t, Step g s (c i) (c (i + 1))) ∧ ∃ i ≤ t, g.target ∈ (c i).1), (s : ℕ∞)

theorem bwPriceRoundTrip_le (g : Graph) : bwPriceRoundTrip g ≤ bwPrice g :=
  le_iInf₂ fun s ⟨t, h⟩ => iInf₂_le s ⟨t + 1, exists_step_seq_of_complete h⟩

theorem cor_bwpeb_roundTrip (k s d l : ℕ) (g : Graph) (B : Blocks) (hk : 0 < k)
    (disjoint : (blocks (formula g) : Set ℕ).PairwiseDisjoint B)
    (size : ∀ i ∈ blocks (formula g), (B i).card = k + 1)
    (h : Refutes (xorSubstitute (formula g) B) k s Semantic d l) :
    bwPriceRoundTrip g ≤ ((2 * ((1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * s ^ k) + 1 : ℕ) : ℕ∞) :=
  (bwPriceRoundTrip_le g).trans (cor_bwpeb k s d l g B hk disjoint size h)

theorem precise_tautologies (k : ℕ) (J : Finset ℕ) (B : Blocks)
    (size : ∀ i ∈ J, (B i).card = k + 1) :
    Precise ∅ (xorRead B) (J.image fun i => {(i, true), (i, false)}) := by
  constructor
  · intro a _ C hC
    obtain ⟨i, _, rfl⟩ := mem_image.mp hC
    cases h : xorRead B i a
    · exact ⟨(i, false), by simp, h⟩
    · exact ⟨(i, true), by simp, h⟩
  · intro C hC x hx imp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hC
    obtain ⟨v, hv⟩ : (B i).Nonempty := card_pos.mp (by rw [size i hi]; omega)
    rcases mem_insert.mp hx with rfl | hx
    · obtain ⟨m, hm, hit⟩ := imp (fun y => decide (y = v)) (by simp [Models]) _
        (mem_insert_self _ _)
      obtain ⟨ne, mem⟩ := mem_erase.mp hm
      rcases mem_insert.mp mem with rfl | mem
      · exact ne rfl
      rw [mem_singleton.mp mem] at hit
      simp [xorRead, parity, filter_eq', hv] at hit
    · rw [mem_singleton.mp hx] at imp
      obtain ⟨m, hm, hit⟩ := imp (fun _ => false) (by simp [Models]) _ (mem_insert_self _ _)
      obtain ⟨ne, mem⟩ := mem_erase.mp hm
      rcases mem_insert.mp mem with rfl | mem
      · simp [xorRead, parity] at hit
      · exact ne (mem_singleton.mp mem)

theorem not_forall_card_xorVars_le : ¬ ∀ (k : ℕ) (D : Family) (G : BlockCNF) (B : Blocks), 0 < k →
    (∀ d ∈ D, ∀ t ∈ d, t.card ≤ k) →
    (blocks G : Set ℕ).PairwiseDisjoint B →
    (∀ i ∈ blocks G, (B i).card = k + 1) →
    Precise D (xorRead B) G →
    (xorVars B G).card ≤ (k + 1) * (1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * D.card ^ k := by
  intro h
  let B : Blocks := fun i => {2 * i, 2 * i + 1}
  let G : BlockCNF := ({0} : Finset ℕ).image fun i => {(i, true), (i, false)}
  have hb : blocks G = {0} := by simp [G, blocks]
  have size : ∀ i ∈ ({0} : Finset ℕ), (B i).card = 1 + 1 := by simp [B]
  have bound := h 1 ∅ G B (by norm_num) (by simp) (by rw [hb]; simp) (by rw [hb]; exact size)
    (precise_tautologies 1 {0} B size)
  rw [xorVars, hb] at bound
  simp [B] at bound

end Systems

section Comparison

open Finset B0006.Statements

def NonAuthoritarianFun (k r : ℕ) (f : (Fin r → Bool) → Bool) : Prop :=
  ∀ V : Finset (Fin r), V.card ≤ k → ∀ (ρ : Fin r → Bool) (y : Bool),
    ∃ x : Fin r → Bool, f x = y ∧ ∀ j ∈ V, x j = ρ j

theorem nonAuthoritarian_iff {k r : ℕ} {J : Finset ℕ} (hJ : J.Nonempty) {B : Blocks}
    (e : ∀ i, Fin r ≃ B i) (f : (Fin r → Bool) → Bool) :
    B0006.Statements.NonAuthoritarian k J B (fun i a => f fun j => a (e i j).1) ↔
      NonAuthoritarianFun k r f := by
  constructor
  · intro h V hV ρ y
    obtain ⟨i, hi⟩ := hJ
    let a : Assignment := fun v => if hv : v ∈ B i then ρ ((e i).symm ⟨v, hv⟩) else false
    obtain ⟨c, hc, agree⟩ := h.free i hi y (V.image fun j => (e i j).1)
      (fun v hv => by
        obtain ⟨j, _, rfl⟩ := mem_image.mp hv
        exact (e i j).2)
      (card_image_le.trans hV) a
    refine ⟨fun j => c (e i j).1, hc, fun j hj => ?_⟩
    show c (e i j).1 = ρ j
    rw [agree _ (mem_image_of_mem _ hj)]
    simp only [a, (e i j).2, ↓reduceDIte]
    simp
  · intro h
    refine ⟨fun i _ a c hac => ?_, fun i _ y V hVB hV a => ?_⟩
    · show f (fun j => a (e i j).1) = f (fun j => c (e i j).1)
      congr 1
      funext j
      exact hac _ (e i j).2
    · let W : Finset (Fin r) := univ.filter fun j => (e i j).1 ∈ V
      have inj : Function.Injective fun j => (e i j).1 :=
        fun j j' h => (e i).injective (Subtype.ext h)
      have hW : W.card ≤ k := by
        rw [← card_image_of_injective W inj]
        refine (card_le_card fun v hv => ?_).trans hV
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
        exact (mem_filter.mp hj).2
      obtain ⟨x, hx, hρ⟩ := h W hW (fun j => a (e i j).1) y
      refine ⟨fun v => if hv : v ∈ B i then x ((e i).symm ⟨v, hv⟩) else a v, ?_, ?_⟩
      · beta_reduce
        rw [← hx]
        congr 1
        funext j
        simp
      · intro v hv
        have hvB := hVB hv
        beta_reduce
        simp only [hvB, ↓reduceDIte]
        have hj : (e i).symm ⟨v, hvB⟩ ∈ W := by simp [W, hv]
        rw [hρ _ hj]
        simp

def NonAuthoritarianFunExact (k r : ℕ) (f : (Fin r → Bool) → Bool) : Prop :=
  ∀ V : Finset (Fin r), V.card = k → ∀ (ρ : Fin r → Bool) (y : Bool),
    ∃ x : Fin r → Bool, f x = y ∧ ∀ j ∈ V, x j = ρ j

theorem nonAuthoritarian_iff_exact {k r : ℕ} {J : Finset ℕ} (hJ : J.Nonempty) (hkr : k ≤ r)
    {B : Blocks} (e : ∀ i, Fin r ≃ B i) (f : (Fin r → Bool) → Bool) :
    B0006.Statements.NonAuthoritarian k J B (fun i a => f fun j => a (e i j).1) ↔
      NonAuthoritarianFunExact k r f := by
  rw [nonAuthoritarian_iff hJ e f]
  refine ⟨fun h V hV => h V hV.le, fun h V hV ρ y => ?_⟩
  obtain ⟨W, sub, card⟩ := exists_superset_card_eq hV (by simpa using hkr)
  obtain ⟨x, hx, agree⟩ := h W card ρ y
  exact ⟨x, hx, fun j hj => agree j (sub hj)⟩

end Comparison

section Consistency

open Finset B0005.Statements

def tautologyTerms (N : ℕ) : Finset Term := (Icc 1 N).image fun i => {(i, true), (i, false)}

theorem minimallyUnsatisfiable_tautologyTerms (N : ℕ) :
    MinimallyUnsatisfiable {tautologyTerms N} ∧ (varSet {tautologyTerms N}).card = N := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩
    obtain ⟨t, ht, fit⟩ := ha _ (mem_singleton_self _)
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    have h1 : a i = true := fit (i, true) (by simp)
    have h2 : a i = false := fit (i, false) (by simp)
    cases h1.symm.trans h2
  · intro d hd t ht u hu
    rw [mem_singleton.mp hd] at ht ⊢
    obtain ⟨sub, nsup⟩ := ssubset_def.mp hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    refine ⟨fun j => decide ((j, true) ∈ u), fun v hv => ?_⟩
    rcases mem_insert.mp hv with rfl | hv
    · refine ⟨u, mem_insert_self _ _, fun x hx => ?_⟩
      have hx' := sub hx
      rcases mem_insert.mp hx' with rfl | hx'
      · simpa using hx
      · rw [mem_singleton.mp hx'] at hx ⊢
        simp only [decide_eq_false_iff_not]
        intro on
        apply nsup
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact on
        · rw [mem_singleton.mp hy]; exact hx
    · simp at hv
  · have : varSet {tautologyTerms N} = Icc 1 N := by
      ext x
      simp [varSet, tautologyTerms]
    rw [this, Nat.card_Icc, Nat.add_sub_cancel]

theorem not_forall_card_varSet_le :
    (¬ ∀ (k : ℕ) (D : Finset (Finset Term)), 0 < k → (∀ d ∈ D, ∀ t ∈ d, t.card ≤ k) →
      MinimallyUnsatisfiable D → (varSet D).card ≤ (k * D.card) ^ k) ∧
    (¬ ∀ (k : ℕ) (D : Finset (Finset Term)), 0 < k → (∀ d ∈ D, ∀ t ∈ d, t.card ≤ k) →
      MinimallyUnsatisfiable D →
        (varSet D).card ≤ k * D.card * (k * (D.card - 1) + 1) ^ (k - 1)) := by
  have width : ∀ d ∈ ({tautologyTerms 5} : Finset (Finset Term)), ∀ t ∈ d, t.card ≤ 2 := by
    intro d hd t ht
    rw [mem_singleton.mp hd] at ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact card_le_two
  obtain ⟨mu, count⟩ := minimallyUnsatisfiable_tautologyTerms 5
  refine ⟨fun h => ?_, fun h => ?_⟩
  all_goals
    have := h 2 _ (by norm_num) width mu
    rw [count, card_singleton] at this
    norm_num at this

end Consistency

section Autarky

open B0005.Statements

def BalancedLinearAutarky {β : Type} (clauses : β → Finset Literal) (w : ℕ → ℚ) : Prop :=
  ∀ b, ∑ l ∈ clauses b, (if l.2 then w l.1 else -w l.1) = 0

theorem balanced_autarky {β : Type} [Fintype β] (clauses : β → Finset Literal) (V : Finset ℕ)
    (small : Fintype.card β < V.card) :
    ∃ w : ℕ → ℚ, (∀ i, i ∉ V → w i = 0) ∧ (∃ i ∈ V, w i ≠ 0) ∧
      BalancedLinearAutarky clauses w ∧
      ∀ b, (∃ l ∈ clauses b, w l.1 ≠ 0) →
        ∃ m ∈ clauses b, w m.1 ≠ 0 ∧ decide (0 < w m.1) = m.2 := by
  let coord (i : ℕ) : (V → ℚ) →ₗ[ℚ] ℚ :=
    if h : i ∈ V then LinearMap.proj (φ := fun _ : V => ℚ) ⟨i, h⟩ else 0
  let term (l : Literal) := if l.2 then coord l.1 else -coord l.1
  let A : (V → ℚ) →ₗ[ℚ] (β → ℚ) := LinearMap.pi fun b => ∑ l ∈ clauses b, term l
  have singular : ¬ Function.Injective A := by
    intro inj
    apply small.not_ge
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective inj
  obtain ⟨x, y, eq, ne⟩ := Function.not_injective_iff.mp singular
  let v := x - y
  have ker : A v = 0 := by rw [show v = x - y from rfl, map_sub, eq, sub_self]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show v ≠ 0 from sub_ne_zero.mpr ne)
  have row (b : β) : ∑ m ∈ clauses b, term m v = 0 := by
    simpa only [A, LinearMap.pi_apply, LinearMap.sum_apply, Pi.zero_apply] using congrFun ker b
  have same (l : Literal) : term l v = if l.2 then coord l.1 v else -coord l.1 v := by
    obtain ⟨j, c⟩ := l
    cases c <;> simp [term]
  refine ⟨fun j => coord j v, fun j hj => by simp [coord, hj], ⟨i, i.property, ?_⟩, ?_, ?_⟩
  · simpa [coord] using hi
  · intro b
    exact (Finset.sum_congr rfl fun l _ => (same l).symm).trans (row b)
  · rintro b ⟨l, hl, nz⟩
    have touched : term l v ≠ 0 := by cases pol : l.2 <;> simp [term, pol, nz]
    obtain ⟨m, hm, pos⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero
      (fun m => term m v) (row b) ⟨l, hl, touched⟩
    refine ⟨m, hm, ?_⟩
    cases pol : m.2 <;> simp [term, pol] at pos ⊢ <;> grind

end Autarky

end P0002
