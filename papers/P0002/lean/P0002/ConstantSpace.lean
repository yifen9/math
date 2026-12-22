module

public import P0002.Parity

@[expose] public section

namespace P0002

open Finset B0006 B0006.Statements

theorem card_le_one_of_mem_asDNF {A : Clause} {t : Term} (h : t ∈ asDNF A) : t.card ≤ 1 := by
  obtain ⟨y, -, rfl⟩ := mem_image.mp h
  exact (card_singleton y).le

theorem mem_blocks_formula {g : Graph} {v : ℕ} (hv : v ∈ g.vertices) : v ∈ blocks (formula g) :=
  mem_biUnion.mpr ⟨axiomAt g v, mem_insert_of_mem (mem_image_of_mem _ hv),
    mem_image.mpr ⟨(v, true), mem_insert_self _ _, rfl⟩⟩

theorem image_fst_axiomAt (g : Graph) (v : ℕ) :
    (axiomAt g v).image Prod.fst = insert v (g.parents v) := by
  rw [axiomAt, image_insert, image_image]
  simp [Function.comp_def]

theorem mem_xorSubstitute {F : BlockCNF} {B : Blocks}
    (disj : (blocks F : Set ℕ).PairwiseDisjoint B) {A : Clause} (hA : A ∈ F)
    {f : ℕ → Finset ℕ} (sub : ∀ x ∈ A, f x.1 ⊆ B x.1)
    (odd : ∀ x ∈ A, decide ((f x.1).card % 2 = 1) = !x.2) :
    (A.image Prod.fst).biUnion (fun i => exclude (B i) (f i)) ∈ xorSubstitute F B := by
  have dJ : ((A.image Prod.fst : Finset ℕ) : Set ℕ).PairwiseDisjoint B :=
    disj.subset (coe_subset.mpr (subset_biUnion_of_mem (fun C : Clause => C.image Prod.fst) hA))
  have sub' : ∀ i ∈ A.image Prod.fst, f i ⊆ B i := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact sub x hx
  have loc : ∀ i ∈ A.image Prod.fst, ∀ j ∈ B i,
      j ∈ (A.image Prod.fst).biUnion f ↔ j ∈ f i := by
    intro i hi j hj
    refine ⟨fun h => ?_, fun h => mem_biUnion.mpr ⟨i, hi, h⟩⟩
    obtain ⟨i', hi', h⟩ := mem_biUnion.mp h
    by_cases e : i = i'
    · exact e ▸ h
    · exact (disjoint_left.mp (dJ hi hi' e) hj (sub' i' hi' h)).elim
  have hb : bitSet B A = (A.image Prod.fst).biUnion B := by rw [bitSet, image_biUnion]
  refine mem_biUnion.mpr ⟨A, hA, ?_⟩
  simp only [expansion, mem_image, mem_filter, mem_powerset]
  refine ⟨(A.image Prod.fst).biUnion f, ⟨?_, ?_⟩, ?_⟩
  · rw [hb]
    intro j hj
    obtain ⟨i, hi, hj⟩ := mem_biUnion.mp hj
    exact mem_biUnion.mpr ⟨i, hi, sub' i hi hj⟩
  · rintro ⟨⟨i, y⟩, hx, hit⟩
    have hi := mem_image_of_mem Prod.fst hx
    have e : B i ∩ (A.image Prod.fst).biUnion f = f i := by
      ext j
      rw [mem_inter]
      exact ⟨fun h => (loc i hi j h.1).mp h.2,
        fun h => ⟨sub' i hi h, (loc i hi j (sub' i hi h)).mpr h⟩⟩
    have ho : decide ((f i).card % 2 = 1) = !y := odd _ hx
    simp only [xorRead, parity, pattern, decide_eq_true_eq, filter_mem_eq_inter, e, ho] at hit
    cases y <;> simp at hit
  · rw [hb]
    simp only [exclude]
    rw [biUnion_image]
    exact biUnion_congr rfl fun i hi => image_congr fun j hj => by
      simp only [pattern, loc i hi j (mem_coe.mp hj)]

theorem exists_derivable_biUnion_parityDNF (k m w c : ℕ) : ∃ w' c', ∀ {Q : BlockCNF} {s : ℕ}
    (B : Blocks) (P : Finset ℕ) (C : Formula), P.card ≤ m → (∀ u ∈ P, (B u).card = k + 1) →
    (∀ t ∈ C, t.card ≤ k + 1) →
    (∀ f : ℕ → Finset ℕ, (∀ u ∈ P, f u ⊆ B u ∧ (f u).card % 2 = 1) →
      Derivable Q (k + 1) s w c (P.biUnion (fun u => asDNF (exclude (B u) (f u))) ∪ C)) →
    Derivable Q (k + 1) s w' c' (P.biUnion (fun u => parityDNF (B u) false) ∪ C) := by
  induction m with
  | zero =>
    refine ⟨w, c, fun B P C hP _ _ base => ?_⟩
    obtain rfl := card_eq_zero.mp (Nat.le_zero.mp hP)
    simpa using base (fun _ => ∅) (by simp)
  | succ m ih =>
    obtain ⟨w₁, c₁, ih⟩ := ih
    obtain ⟨w₂, c₂, par⟩ := exists_derivable_parityDNF k w₁ c₁
    refine ⟨w₁ + w₂, c₁ + c₂, fun {Q s} B P C hP hB wC base => ?_⟩
    rcases Nat.lt_or_ge P.card (m + 1) with lt | ge
    · exact (ih B P C (by omega) hB wC base).mono (by omega) (by omega)
    obtain ⟨u, P₀, hu, rfl, hP₀⟩ := card_eq_succ.mp (show P.card = m + 1 by omega)
    have hBu := hB u (mem_insert_self u P₀)
    have wP : ∀ t ∈ P₀.biUnion (fun u => parityDNF (B u) false) ∪ C, t.card ≤ k + 1 := by
      intro t ht
      rcases mem_union.mp ht with ht | ht
      · obtain ⟨v, hv, ht⟩ := mem_biUnion.mp ht
        exact (card_le_of_mem_parityDNF ht).trans (hB v (mem_insert_of_mem hv)).le
      · exact wC t ht
    have prem : ∀ σ ∈ parityDNF (B u) (!false), Derivable Q (k + 1) s w₁ c₁
        (asDNF (σ.image opposite) ∪ (P₀.biUnion (fun u => parityDNF (B u) false) ∪ C)) := by
      intro σ hσ
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hσ
      obtain ⟨hTB, hTo⟩ := mem_filter.mp hT
      rw [minterm_image_opposite, union_left_comm]
      refine ih B P₀ _ hP₀.le (fun v hv => hB v (mem_insert_of_mem hv)) (fun t ht => ?_)
        fun f hf => ?_
      · rcases mem_union.mp ht with ht | ht
        · exact (card_le_one_of_mem_asDNF ht).trans (by omega)
        · exact wC t ht
      have h := base (Function.update f u T) fun v hv => by
        rcases mem_insert.mp hv with rfl | hv
        · rw [Function.update_self]
          exact ⟨mem_powerset.mp hTB, by simpa using hTo⟩
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hv hu)]
          exact hf v hv
      have e : P₀.biUnion (fun v => asDNF (exclude (B v) (Function.update f u T v))) =
          P₀.biUnion (fun v => asDNF (exclude (B v) (f v))) :=
        biUnion_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hv hu)]
      rwa [biUnion_insert, Function.update_self, e, union_assoc, union_left_comm] at h
    rw [biUnion_insert, union_assoc]
    exact (par (B u) false _ hBu hBu.le wP prem).mono (by omega) (by omega)

theorem exists_built_biUnion_erase_union_parents (k : ℕ) : ∃ w c, ∀ {s : ℕ} (g : Graph)
    (B : Blocks) {H : Family} {l v : ℕ} {S : Finset ℕ},
    (blocks (formula g) : Set ℕ).PairwiseDisjoint B →
    (∀ i ∈ blocks (formula g), (B i).card = k + 1) → v ∈ S → S ⊆ g.vertices →
    (g.parents v).card ≤ 2 → H.card + w ≤ s →
    Built (xorSubstitute (formula g) B) (k + 1) s
      (insert (S.biUnion fun x => parityDNF (B x) false) H) l Syntactic →
    Built (xorSubstitute (formula g) B) (k + 1) s
      (insert ((S.erase v ∪ g.parents v).biUnion fun x => parityDNF (B x) false) H) (l + c)
      Syntactic := by
  obtain ⟨w₀, c₀, list⟩ := exists_derivable_biUnion_parityDNF k 2 1 1
  refine ⟨w₀ + 3, 1 + 2 ^ (k + 1) * (c₀ + 1),
    fun {s} g B H l v S disj size hv hS deg room h => ?_⟩
  have hvV := hS hv
  have blk : ∀ x ∈ g.vertices, (B x).card = k + 1 := fun x hx => size x (mem_blocks_formula hx)
  have hpar : g.parents v ⊆ g.vertices := g.closed v hvV
  have nv : ∀ u ∈ g.parents v, u ≠ v := fun u hu e => g.loopless v hvV (e ▸ hu)
  have wE : ∀ T ⊆ g.vertices, ∀ t ∈ T.biUnion fun x => parityDNF (B x) false,
      t.card ≤ k + 1 := by
    intro T hT t ht
    obtain ⟨x, hx, ht⟩ := mem_biUnion.mp ht
    exact (card_le_of_mem_parityDNF ht).trans (blk x (hT hx)).le
  have e : (S.biUnion fun x => parityDNF (B x) false) =
      parityDNF (B v) false ∪ (S.erase v).biUnion fun x => parityDNF (B x) false := by
    conv_lhs => rw [← insert_erase hv]
    exact biUnion_insert
  have c1 := card_insert_le (S.biUnion fun x => parityDNF (B x) false) H
  have h1 := Built.extend h (X := parityDNF (B v) false ∪
      ((S.erase v).biUnion (fun x => parityDNF (B x) false) ∪
        (g.parents v).biUnion fun x => parityDNF (B x) false))
    (.inr (.weaken (mem_insert_self _ _) (by
      rw [e]
      intro t
      simp only [mem_union]
      tauto)))
    (fun t ht => by
      rcases mem_union.mp ht with ht | ht
      · exact (card_le_of_mem_parityDNF ht).trans (blk v hvV).le
      rcases mem_union.mp ht with ht | ht
      exacts [wE _ ((erase_subset v S).trans hS) t ht, wE _ hpar t ht])
    (by omega)
  have prem : ∀ τ ∈ parityDNF (B v) false, Derivable (xorSubstitute (formula g) B) (k + 1) s w₀ c₀
      (asDNF (τ.image opposite) ∪ (g.parents v).biUnion fun x => parityDNF (B x) false) := by
    intro τ hτ
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hτ
    obtain ⟨hTB, hTe⟩ := mem_filter.mp hT
    rw [minterm_image_opposite, union_comm]
    refine list B (g.parents v) _ deg (fun u hu => blk u (hpar hu))
      (fun t ht => (card_le_one_of_mem_asDNF ht).trans (by omega)) fun f hf => ?_
    have sub : ∀ x ∈ axiomAt g v, Function.update f v T x.1 ⊆ B x.1 := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rw [Function.update_self]
        exact mem_powerset.mp hTB
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
        rw [Function.update_of_ne (nv u hu)]
        exact (hf u hu).1
    have odd : ∀ x ∈ axiomAt g v, decide ((Function.update f v T x.1).card % 2 = 1) = !x.2 := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rw [Function.update_self]
        exact hTe
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
        rw [Function.update_of_ne (nv u hu)]
        simpa using (hf u hu).2
    have mem := mem_xorSubstitute disj (mem_insert_of_mem (mem_image_of_mem (axiomAt g) hvV))
      sub odd
    have e1 : ((axiomAt g v).image Prod.fst).biUnion
        (fun i => exclude (B i) (Function.update f v T i)) =
        (g.parents v).biUnion (fun i => exclude (B i) (f i)) ∪ exclude (B v) T := by
      rw [image_fst_axiomAt, biUnion_insert, Function.update_self, union_comm]
      congr 1
      exact biUnion_congr rfl fun i hi => by rw [Function.update_of_ne (nv i hi)]
    rw [e1] at mem
    have e2 : (g.parents v).biUnion (fun u => asDNF (exclude (B u) (f u))) ∪
        asDNF (exclude (B v) T) =
        asDNF ((g.parents v).biUnion (fun i => exclude (B i) (f i)) ∪ exclude (B v) T) := by
      simp only [asDNF, image_union, biUnion_image]
    rw [e2]
    exact derivable_of_mem (mem_image_of_mem _ mem) fun t ht =>
      (card_le_one_of_mem_asDNF ht).trans (by omega)
  have h2 := Built.cut_terms (parityDNF (B v) false)
    (N := (S.erase v).biUnion (fun x => parityDNF (B x) false) ∪
      (g.parents v).biUnion fun x => parityDNF (B x) false)
    (C := (g.parents v).biUnion fun x => parityDNF (B x) false) subset_union_right
    (Built.erase h1 (insert_subset_insert _ (subset_insert _ _))) prem (by omega)
  have hc := Nat.mul_le_mul_right (c₀ + 1) (card_parityDNF_le (B v) false)
  rw [blk v hvV] at hc
  rw [union_biUnion]
  exact h2.mono (by omega)

theorem built_insert_empty_of_biUnion {Q : BlockCNF} {K s c : ℕ} {H : Family} {g : Graph}
    {E : ℕ → Formula} {rank : ℕ → ℕ}
    (hrank : ∀ v ∈ g.vertices, ∀ u ∈ g.parents v, rank u < rank v)
    (cut : ∀ {l v : ℕ} {S : Finset ℕ}, v ∈ S → S ⊆ g.vertices →
      Built Q K s (insert (S.biUnion E) H) l Syntactic →
      Built Q K s (insert ((S.erase v ∪ g.parents v).biUnion E) H) (l + c) Syntactic)
    (U : Finset ℕ) : U ⊆ g.vertices → (∀ x ∈ U, g.parents x ⊆ U) → ∀ {S : Finset ℕ} {l : ℕ},
      S ⊆ U → Built Q K s (insert (S.biUnion E) H) l Syntactic →
      Built Q K s (insert ∅ H) (l + U.card * c) Syntactic := by
  refine Finset.induction_on_max_value rank (motive := fun U => U ⊆ g.vertices →
    (∀ x ∈ U, g.parents x ⊆ U) → ∀ {S : Finset ℕ} {l : ℕ}, S ⊆ U →
      Built Q K s (insert (S.biUnion E) H) l Syntactic →
      Built Q K s (insert ∅ H) (l + U.card * c) Syntactic) U ?_ ?_
  · intro _ _ S l hS h
    rw [subset_empty.mp hS] at h
    simpa using h
  · intro a U fresh top ih hU closed S l hS h
    have hU' : U ⊆ g.vertices := (subset_insert a U).trans hU
    have ha : a ∈ g.vertices := hU (mem_insert_self a U)
    have closed' : ∀ x ∈ U, g.parents x ⊆ U := fun x hx y hy => by
      rcases mem_insert.mp (closed x (mem_insert_of_mem hx) hy) with rfl | hy'
      · exact absurd (top x hx) (not_le.mpr (hrank x (hU' hx) _ hy))
      · exact hy'
    rw [card_insert_of_notMem fresh]
    by_cases haS : a ∈ S
    · refine (ih hU' closed' (fun x hx => ?_) (cut haS (hS.trans hU) h)).mono
        (le_of_eq (by ring))
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨ne, hx⟩ := mem_erase.mp hx
        exact (mem_insert.mp (hS hx)).resolve_left ne
      · exact (mem_insert.mp (closed a (mem_insert_self a U) hx)).resolve_left
          fun e => g.loopless a ha (by subst e; exact hx)
    · exact (ih hU' closed' (fun x hx => (mem_insert.mp (hS hx)).resolve_left
        fun e => haS (by subst e; exact hx)) h).mono
        (Nat.add_le_add_left (Nat.mul_le_mul_right c (Nat.le_succ _)) l)

theorem exists_refutes_xorSubstitute_formula (k : ℕ) : ∃ S L : ℕ, ∀ (g : Graph) (B : Blocks)
    (rank : ℕ → ℕ), (blocks (formula g) : Set ℕ).PairwiseDisjoint B →
    (∀ i ∈ blocks (formula g), (B i).card = k + 1) →
    (∀ v ∈ g.vertices, (g.parents v).card ≤ 2) →
    (∀ v ∈ g.vertices, ∀ u ∈ g.parents v, rank u < rank v) →
    ∃ d l, Refutes (xorSubstitute (formula g) B) (k + 1) S Syntactic d l ∧
      l ≤ L * (g.vertices.card + 1) := by
  obtain ⟨w₀, c₀, list⟩ := exists_derivable_biUnion_parityDNF k 1 1 1
  obtain ⟨w, c, cut⟩ := exists_built_biUnion_erase_union_parents k
  refine ⟨w₀ + w, c₀ + c, fun g B rank disj size deg hrank => ?_⟩
  have hz := g.goal
  have base : ∀ f : ℕ → Finset ℕ,
      (∀ u ∈ ({g.target} : Finset ℕ), f u ⊆ B u ∧ (f u).card % 2 = 1) →
      Derivable (xorSubstitute (formula g) B) (k + 1) (w₀ + w) 1 1
        (({g.target} : Finset ℕ).biUnion (fun u => asDNF (exclude (B u) (f u))) ∪ ∅) := by
    intro f hf
    have hfz := hf g.target (mem_singleton_self _)
    have mem := mem_xorSubstitute disj (A := {(g.target, false)}) (mem_insert_self _ _) (f := f)
      (fun x hx => by rw [mem_singleton.mp hx]; exact hfz.1)
      (fun x hx => by rw [mem_singleton.mp hx]; simpa using hfz.2)
    rw [image_singleton, singleton_biUnion] at mem
    rw [singleton_biUnion, union_empty]
    exact derivable_of_mem (mem_image_of_mem _ mem) fun t ht =>
      (card_le_one_of_mem_asDNF ht).trans (by omega)
  have h0 := list B {g.target} ∅ (by simp)
    (fun u hu => by rw [mem_singleton.mp hu]; exact size _ (mem_blocks_formula hz)) (by simp)
    base ∅ 0 (by simp) Built.empty
  rw [union_empty] at h0
  have h1 := built_insert_empty_of_biUnion hrank
    (fun hv hS h => cut g B disj size hv hS (deg _ (hS hv)) (by simp) h)
    g.vertices subset_rfl g.closed (singleton_subset_iff.mpr hz) h0
  obtain ⟨d, l, ref, hl⟩ := Built.refute h1 (mem_insert_self _ _)
  refine ⟨d, l, ref, hl.trans ?_⟩
  have e : (c₀ + c) * (g.vertices.card + 1) =
      c₀ + g.vertices.card * c + (c₀ * g.vertices.card + c) := by ring
  omega

end P0002
