module

public import P0002.Pebbling.GilbertTarjan

@[expose] public section

namespace P0002

open Finset B0006.Statements Nat

structure SuperconcentratorFamily (K : ℕ) where
  V : ℕ → Finset ℕ
  par : ℕ → ℕ → Finset ℕ
  src : ℕ → ℕ → ℕ
  snk : ℕ → ℕ → ℕ
  superconcentrator : ∀ i, Superconcentrator (par i) (V i) (src i) (snk i) (K * 2 ^ i)
  src_mem : ∀ i, ∀ j < K * 2 ^ i, src i j ∈ V i
  snk_mem : ∀ i, ∀ j < K * 2 ^ i, snk i j ∈ V i
  src_injOn : ∀ i, Set.InjOn (src i) (range (K * 2 ^ i))
  par_src : ∀ i, ∀ j < K * 2 ^ i, par i (src i j) = ∅
  par_subset : ∀ i, ∀ v ∈ V i, par i v ⊆ V i
  card_par_le : ∀ i, ∀ v ∈ V i, (par i v).card ≤ 2
  rank : ℕ → ℕ → ℕ
  height : ℕ → ℕ
  rank_lt : ∀ i, ∀ v ∈ V i, ∀ u ∈ par i v, rank i u < rank i v
  rank_lt_height : ∀ i, ∀ v ∈ V i, rank i v < height i

def IsDigraphEmbedding (V : Finset ℕ) (P P' : ℕ → Finset ℕ) (e : ℕ → ℕ) : Prop :=
  Set.InjOn e V ∧ ∀ v ∈ V, ∀ u ∈ P v, e u ∈ P' (e v)

namespace GilbertTarjan

variable {K : ℕ} (F : SuperconcentratorFamily K)

def vertices : ℕ → Finset ℕ
  | 0 => (F.V 0).image (pair 2) ∪ (range K).image (pair 4) ∪ (range K).image (pair 5)
  | i + 1 => (vertices i).image (pair 0) ∪ (vertices i).image (pair 1) ∪ (F.V i).image (pair 2) ∪
      (F.V i).image (pair 3) ∪ (range (K * 2 ^ (i + 1))).image (pair 4) ∪
      (range (K * 2 ^ (i + 1))).image (pair 5)

def parents : ℕ → ℕ → Finset ℕ
  | 0, v =>
    if (unpair v).1 = 2 then (F.par 0 (unpair v).2).image (pair 2) ∪
        ((range K).filter fun j => F.src 0 j = (unpair v).2).image (pair 4)
    else if (unpair v).1 = 5 then {pair 4 (unpair v).2, pair 2 (F.snk 0 (unpair v).2)}
    else ∅
  | i + 1, v =>
    if (unpair v).1 = 0 then (parents i (unpair v).2).image (pair 0) ∪
        (if (unpair (unpair v).2).1 = 4 then {pair 2 (F.snk i (unpair (unpair v).2).2)} else ∅)
    else if (unpair v).1 = 1 then (parents i (unpair v).2).image (pair 1) ∪
        (if (unpair (unpair v).2).1 = 4 then {pair 0 (pair 5 (unpair (unpair v).2).2)} else ∅)
    else if (unpair v).1 = 2 then (F.par i (unpair v).2).image (pair 2) ∪
        ((range (K * 2 ^ i)).filter fun j => F.src i j = (unpair v).2).biUnion
          fun j => {pair 4 j, pair 4 (K * 2 ^ i + j)}
    else if (unpair v).1 = 3 then (F.par i (unpair v).2).image (pair 3) ∪
        ((range (K * 2 ^ i)).filter fun j => F.src i j = (unpair v).2).image
          fun j => pair 1 (pair 5 j)
    else if (unpair v).1 = 5 then
      {pair 4 (unpair v).2, pair 3 (F.snk i ((unpair v).2 % (K * 2 ^ i)))}
    else ∅

def height : ℕ → ℕ
  | 0 => 2 + F.height 0
  | i + 1 => 2 + 2 * F.height i + 2 * height i

def rank : ℕ → ℕ → ℕ
  | 0, v => if (unpair v).1 = 2 then 1 + F.rank 0 (unpair v).2
      else if (unpair v).1 = 5 then 1 + F.height 0 else 0
  | i + 1, v =>
    if (unpair v).1 = 0 then 1 + F.height i + rank i (unpair v).2
    else if (unpair v).1 = 1 then 1 + F.height i + height F i + rank i (unpair v).2
    else if (unpair v).1 = 2 then 1 + F.rank i (unpair v).2
    else if (unpair v).1 = 3 then 1 + F.height i + 2 * height F i + F.rank i (unpair v).2
    else if (unpair v).1 = 5 then 1 + 2 * F.height i + 2 * height F i
    else 0

variable {F}

theorem parents_zero_two (w : ℕ) : parents F 0 (pair 2 w) = (F.par 0 w).image (pair 2) ∪
    ((range K).filter fun j => F.src 0 j = w).image (pair 4) := by
  simp [parents]

theorem parents_zero_five (j : ℕ) :
    parents F 0 (pair 5 j) = {pair 4 j, pair 2 (F.snk 0 j)} := by
  simp [parents]

theorem parents_succ_zero (i w : ℕ) : parents F (i + 1) (pair 0 w) =
    (parents F i w).image (pair 0) ∪
      (if (unpair w).1 = 4 then {pair 2 (F.snk i (unpair w).2)} else ∅) := by
  simp [parents]

theorem parents_succ_one (i w : ℕ) : parents F (i + 1) (pair 1 w) =
    (parents F i w).image (pair 1) ∪
      (if (unpair w).1 = 4 then {pair 0 (pair 5 (unpair w).2)} else ∅) := by
  simp [parents]

theorem parents_succ_two (i w : ℕ) : parents F (i + 1) (pair 2 w) =
    (F.par i w).image (pair 2) ∪ ((range (K * 2 ^ i)).filter fun j => F.src i j = w).biUnion
      fun j => {pair 4 j, pair 4 (K * 2 ^ i + j)} := by
  simp [parents]

theorem parents_succ_three (i w : ℕ) : parents F (i + 1) (pair 3 w) =
    (F.par i w).image (pair 3) ∪ ((range (K * 2 ^ i)).filter fun j => F.src i j = w).image
      fun j => pair 1 (pair 5 j) := by
  simp [parents]

theorem parents_succ_five (i j : ℕ) :
    parents F (i + 1) (pair 5 j) = {pair 4 j, pair 3 (F.snk i (j % (K * 2 ^ i)))} := by
  simp [parents]

theorem parents_pair_four (i j : ℕ) : parents F i (pair 4 j) = ∅ := by
  cases i <;> simp [parents]

theorem pair_four_mem_parents_pair_five (i j : ℕ) : pair 4 j ∈ parents F i (pair 5 j) := by
  cases i
  · simp [parents_zero_five]
  · simp [parents_succ_five]

theorem pair_four_mem_vertices {i j : ℕ} (hj : j < K * 2 ^ i) : pair 4 j ∈ vertices F i := by
  cases i <;> simp_all [vertices]

theorem pair_five_mem_vertices {i j : ℕ} (hj : j < K * 2 ^ i) : pair 5 j ∈ vertices F i := by
  cases i <;> simp_all [vertices]

theorem pair_mem_vertices_succ {i t v : ℕ} (ht : t = 0 ∨ t = 1) (hv : v ∈ vertices F i) :
    pair t v ∈ vertices F (i + 1) := by
  rcases ht with rfl | rfl <;> simp [vertices, hv]

theorem pair_mem_vertices_succ_of_mem {i t v : ℕ} (ht : t = 2 ∨ t = 3) (hv : v ∈ F.V i) :
    pair t v ∈ vertices F (i + 1) := by
  rcases ht with rfl | rfl <;> simp [vertices, hv]

theorem pair_two_mem_vertices_zero {v : ℕ} (hv : v ∈ F.V 0) : pair 2 v ∈ vertices F 0 := by
  simp [vertices, hv]

theorem pair_mem_parents_succ {i t u v : ℕ} (ht : t = 0 ∨ t = 1) (h : u ∈ parents F i v) :
    pair t u ∈ parents F (i + 1) (pair t v) := by
  rcases ht with rfl | rfl
  · rw [parents_succ_zero]
    exact mem_union_left _ (mem_image_of_mem _ h)
  · rw [parents_succ_one]
    exact mem_union_left _ (mem_image_of_mem _ h)

theorem isDigraphEmbedding_pair {P' : ℕ → Finset ℕ} {e : ℕ → ℕ} {i t : ℕ} (ht : t = 0 ∨ t = 1)
    (he : IsDigraphEmbedding (vertices F (i + 1)) (parents F (i + 1)) P' e) :
    IsDigraphEmbedding (vertices F i) (parents F i) P' (fun v => e (Nat.pair t v)) :=
  ⟨fun _ hv _ hw h => (pair_eq_pair.mp (he.1 (pair_mem_vertices_succ ht hv)
    (pair_mem_vertices_succ ht hw) h)).2,
    fun _ hv _ hu => he.2 _ (pair_mem_vertices_succ ht hv) _ (pair_mem_parents_succ ht hu)⟩

variable {g : Graph}

theorem isLinked_of_isDigraphEmbedding {V : Finset ℕ} {P : ℕ → Finset ℕ} {e : ℕ → ℕ}
    (he : IsDigraphEmbedding V P g.parents e) (i t : ℕ) (hV : ∀ v ∈ F.V i, Nat.pair t v ∈ V)
    (hP : ∀ v ∈ F.V i, ∀ u ∈ F.par i v, Nat.pair t u ∈ P (Nat.pair t v)) {a b : ℕ → ℕ}
    (ha : ∀ j < K * 2 ^ i, a j ∈ V ∧ a j ∈ P (Nat.pair t (F.src i j)) ∧ (unpair (a j)).1 ≠ t)
    (hb : ∀ j < K * 2 ^ i, b j ∈ V ∧ Nat.pair t (F.snk i j) ∈ P (b j) ∧ (unpair (b j)).1 ≠ t)
    (ia : Set.InjOn a (range (K * 2 ^ i))) (ib : Set.InjOn b (range (K * 2 ^ i))) :
    IsLinked g.parents (V.image e) (fun j => e (a j)) (range (K * 2 ^ i)) (fun j => e (b j))
      (range (K * 2 ^ i)) := by
  have sc := (F.superconcentrator i).map (par' := g.parents) (e := fun v => e (Nat.pair t v))
    (fun v hv w hw h => (pair_eq_pair.mp (he.1 (hV v hv) (hV w hw) h)).2)
    (fun v hv u hu => he.2 _ (hV v hv) _ (hP v hv u hu))
  have hd : ∀ c : ℕ → ℕ, (∀ j < K * 2 ^ i, c j ∈ V ∧ (unpair (c j)).1 ≠ t) →
      Disjoint ((range (K * 2 ^ i)).image fun j => e (c j))
        ((F.V i).image fun v => e (Nat.pair t v)) := by
    intro c hc
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    obtain ⟨v, hv, hv'⟩ := mem_image.mp hy'
    have := he.1 (hV v hv) (hc j (mem_range.mp hj)).1 hv'
    exact (hc j (mem_range.mp hj)).2 (by rw [← this, unpair_pair])
  have := sc.isLinked.extend (a := fun j => e (a j)) (b := fun j => e (b j))
    (fun j hj => he.2 _ (hV _ (F.src_mem i j (mem_range.mp hj))) _ (ha j (mem_range.mp hj)).2.1)
    (fun j hj => he.2 _ (hb j (mem_range.mp hj)).1 _ (hb j (mem_range.mp hj)).2.1)
    (fun j hj j' hj' h => ia hj hj' (he.1 (ha j (mem_range.mp hj)).1
      (ha j' (mem_range.mp hj')).1 h))
    (fun j hj j' hj' h => ib hj hj' (he.1 (hb j (mem_range.mp hj)).1
      (hb j' (mem_range.mp hj')).1 h))
    (hd a fun j hj => ⟨(ha j hj).1, (ha j hj).2.2⟩) (hd b fun j hj => ⟨(hb j hj).1, (hb j hj).2.2⟩)
  refine this.mono (union_subset (union_subset ?_ ?_) ?_) <;> intro y hy <;>
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  · exact mem_image_of_mem e (hV v hv)
  · exact mem_image_of_mem e (ha v (mem_range.mp hv)).1
  · exact mem_image_of_mem e (hb v (mem_range.mp hv)).1

theorem isEdgeMatching_of_isDigraphEmbedding {V : Finset ℕ} {P : ℕ → Finset ℕ} {e : ℕ → ℕ}
    (he : IsDigraphEmbedding V P g.parents e) {u w : ℕ → ℕ} {n : ℕ} (hu : ∀ j < n, u j ∈ V)
    (hw : ∀ j < n, w j ∈ V) (hpar : ∀ j < n, u j ∈ P (w j)) (iu : Set.InjOn u (range n))
    (iw : Set.InjOn w (range n)) (huw : ∀ j < n, ∀ j' < n, u j ≠ w j') :
    IsEdgeMatching g (V.image e) (fun j => e (u j)) (fun j => e (w j)) n := by
  refine ⟨fun j hj => he.2 _ (hw j hj) _ (hpar j hj),
    fun j hj j' hj' h => iu hj hj' (he.1 (hu j (mem_range.mp hj)) (hu j' (mem_range.mp hj')) h),
    fun j hj j' hj' h => iw hj hj' (he.1 (hw j (mem_range.mp hj)) (hw j' (mem_range.mp hj')) h),
    ?_, ?_, ?_⟩
  · rw [disjoint_left]
    intro y hy hy'
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    obtain ⟨j', hj', h⟩ := mem_image.mp hy'
    exact huw j (mem_range.mp hj) j' (mem_range.mp hj')
      (he.1 (hw j' (mem_range.mp hj')) (hu j (mem_range.mp hj)) h).symm
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem e (hu j (mem_range.mp hj))
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem e (hw j (mem_range.mp hj))

theorem hasHeavyWindow (hK : 172 ≤ K) {s T : ℕ} {c : ℕ → Finset ℕ × Finset ℕ}
    (hc : IsPebbling g s c T) (i : ℕ) : ∀ e : ℕ → ℕ,
    IsDigraphEmbedding (vertices F i) (parents F i) g.parents e →
    HasHeavyWindow c T ((vertices F i).image e) (fun j => e (pair 4 j))
      (fun j => e (pair 5 j)) (K * 2 ^ i) (2 ^ i) := by
  induction i with
  | zero =>
    intro e he
    have hl := isLinked_of_isDigraphEmbedding he 0 2 (fun v hv => pair_two_mem_vertices_zero hv)
      (fun v _ u hu => by
        rw [parents_zero_two]
        exact mem_union_left _ (mem_image_of_mem _ hu))
      (a := pair 4) (b := pair 5)
      (fun j hj => ⟨pair_four_mem_vertices hj, by
        rw [parents_zero_two]
        exact mem_union_right _ (mem_image_of_mem _
          (mem_filter.mpr ⟨mem_range.mpr (by simpa using hj), rfl⟩)), by simp⟩)
      (fun j hj => ⟨pair_five_mem_vertices hj, by
        rw [parents_zero_five]
        simp, by simp⟩)
      (fun _ _ _ _ h => (pair_eq_pair.mp h).2) (fun _ _ _ _ h => (pair_eq_pair.mp h).2)
    simp only [pow_zero, mul_one] at hl ⊢
    exact hasHeavyWindow_of_isLinked hc (by omega) hl
      (fun j hj => mem_image_of_mem e (pair_four_mem_vertices (by simpa using hj)))
      (fun j hj => mem_image_of_mem e (pair_five_mem_vertices (by simpa using hj)))
  | succ i ih =>
    intro e he
    have hn : K * 2 ^ (i + 1) = K * 2 ^ i + K * 2 ^ i := by ring
    have h2 : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := by ring
    have v0 : ∀ v ∈ vertices F i, pair 0 v ∈ vertices F (i + 1) :=
      fun v hv => pair_mem_vertices_succ (Or.inl rfl) hv
    have v1 : ∀ v ∈ vertices F i, pair 1 v ∈ vertices F (i + 1) :=
      fun v hv => pair_mem_vertices_succ (Or.inr rfl) hv
    have hV2 : ∀ v ∈ F.V i, pair 2 v ∈ vertices F (i + 1) :=
      fun v hv => pair_mem_vertices_succ_of_mem (Or.inl rfl) hv
    have hV3 : ∀ v ∈ F.V i, pair 3 v ∈ vertices F (i + 1) :=
      fun v hv => pair_mem_vertices_succ_of_mem (Or.inr rfl) hv
    have hP2 : ∀ v ∈ F.V i, ∀ u ∈ F.par i v, pair 2 u ∈ parents F (i + 1) (pair 2 v) :=
      fun v _ u hu => by
        rw [parents_succ_two]
        exact mem_union_left _ (mem_image_of_mem _ hu)
    have hP3 : ∀ v ∈ F.V i, ∀ u ∈ F.par i v, pair 3 u ∈ parents F (i + 1) (pair 3 v) :=
      fun v _ u hu => by
        rw [parents_succ_three]
        exact mem_union_left _ (mem_image_of_mem _ hu)
    have e2 : ∀ j < K * 2 ^ i, pair 4 j ∈ parents F (i + 1) (pair 2 (F.src i j)) ∧
        pair 4 (K * 2 ^ i + j) ∈ parents F (i + 1) (pair 2 (F.src i j)) := fun j hj => by
      rw [parents_succ_two]
      exact ⟨mem_union_right _ (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, rfl⟩,
        mem_insert_self _ _⟩), mem_union_right _ (mem_biUnion.mpr ⟨j,
          mem_filter.mpr ⟨mem_range.mpr hj, rfl⟩, mem_insert_of_mem (mem_singleton_self _)⟩)⟩
    have e0 : ∀ j, pair 2 (F.snk i j) ∈ parents F (i + 1) (pair 0 (pair 4 j)) := fun j => by
      rw [parents_succ_zero]
      simp
    have e3 : ∀ j < K * 2 ^ i, pair 1 (pair 5 j) ∈ parents F (i + 1) (pair 3 (F.src i j)) :=
      fun j hj => by
        rw [parents_succ_three]
        exact mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, rfl⟩, rfl⟩)
    have e5 : ∀ j < K * 2 ^ i, pair 3 (F.snk i j) ∈ parents F (i + 1) (pair 5 j) ∧
        pair 3 (F.snk i j) ∈ parents F (i + 1) (pair 5 (K * 2 ^ i + j)) := fun j hj => by
      rw [parents_succ_five, parents_succ_five, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
      simp
    have l1 := isLinked_of_isDigraphEmbedding he i 2 hV2 hP2 (a := pair 4)
      (b := fun j => pair 0 (pair 4 j))
      (fun j hj => ⟨pair_four_mem_vertices (by omega), (e2 j hj).1, by simp⟩)
      (fun j hj => ⟨v0 _ (pair_four_mem_vertices hj), e0 j, by simp⟩)
      (fun _ _ _ _ h => (pair_eq_pair.mp h).2)
      (fun _ _ _ _ h => (pair_eq_pair.mp (pair_eq_pair.mp h).2).2)
    have l2 := isLinked_of_isDigraphEmbedding he i 2 hV2 hP2
      (a := fun j => pair 4 (K * 2 ^ i + j)) (b := fun j => pair 0 (pair 4 j))
      (fun j hj => ⟨pair_four_mem_vertices (by omega), (e2 j hj).2, by simp⟩)
      (fun j hj => ⟨v0 _ (pair_four_mem_vertices hj), e0 j, by simp⟩)
      (fun _ _ _ _ h => by
        have := (pair_eq_pair.mp h).2
        omega)
      (fun _ _ _ _ h => (pair_eq_pair.mp (pair_eq_pair.mp h).2).2)
    have l3 := isLinked_of_isDigraphEmbedding he i 3 hV3 hP3
      (a := fun j => pair 1 (pair 5 j)) (b := pair 5)
      (fun j hj => ⟨v1 _ (pair_five_mem_vertices hj), e3 j hj, by simp⟩)
      (fun j hj => ⟨pair_five_mem_vertices (by omega), (e5 j hj).1, by simp⟩)
      (fun _ _ _ _ h => (pair_eq_pair.mp (pair_eq_pair.mp h).2).2)
      (fun _ _ _ _ h => (pair_eq_pair.mp h).2)
    have l4 := isLinked_of_isDigraphEmbedding he i 3 hV3 hP3
      (a := fun j => pair 1 (pair 5 j)) (b := fun j => pair 5 (K * 2 ^ i + j))
      (fun j hj => ⟨v1 _ (pair_five_mem_vertices hj), e3 j hj, by simp⟩)
      (fun j hj => ⟨pair_five_mem_vertices (by omega), (e5 j hj).2, by simp⟩)
      (fun _ _ _ _ h => (pair_eq_pair.mp (pair_eq_pair.mp h).2).2)
      (fun _ _ _ _ h => by
        have := (pair_eq_pair.mp h).2
        omega)
    have m1 := isEdgeMatching_of_isDigraphEmbedding he (u := fun j => pair 0 (pair 5 j))
      (w := fun j => pair 1 (pair 4 j)) (n := K * 2 ^ i)
      (fun j hj => v0 _ (pair_five_mem_vertices hj)) (fun j hj => v1 _ (pair_four_mem_vertices hj))
      (fun j _ => by
        rw [parents_succ_one]
        simp)
      (fun _ _ _ _ h => (pair_eq_pair.mp (pair_eq_pair.mp h).2).2)
      (fun _ _ _ _ h => (pair_eq_pair.mp (pair_eq_pair.mp h).2).2)
      (fun _ _ _ _ h => by simp at h)
    have m2 := isEdgeMatching_of_isDigraphEmbedding he (u := fun j => pair 0 (pair 4 j))
      (w := fun j => pair 0 (pair 5 j)) (n := K * 2 ^ i)
      (fun j hj => v0 _ (pair_four_mem_vertices hj)) (fun j hj => v0 _ (pair_five_mem_vertices hj))
      (fun j _ => pair_mem_parents_succ (Or.inl rfl) (pair_four_mem_parents_pair_five i j))
      (fun _ _ _ _ h => (pair_eq_pair.mp (pair_eq_pair.mp h).2).2)
      (fun _ _ _ _ h => (pair_eq_pair.mp (pair_eq_pair.mp h).2).2)
      (fun _ _ _ _ h => by simp at h)
    have m3 := isEdgeMatching_of_isDigraphEmbedding he (u := fun j => pair 1 (pair 4 j))
      (w := fun j => pair 1 (pair 5 j)) (n := K * 2 ^ i)
      (fun j hj => v1 _ (pair_four_mem_vertices hj)) (fun j hj => v1 _ (pair_five_mem_vertices hj))
      (fun j _ => pair_mem_parents_succ (Or.inr rfl) (pair_four_mem_parents_pair_five i j))
      (fun _ _ _ _ h => (pair_eq_pair.mp (pair_eq_pair.mp h).2).2)
      (fun _ _ _ _ h => (pair_eq_pair.mp (pair_eq_pair.mp h).2).2)
      (fun _ _ _ _ h => by simp at h)
    have hR : ∀ t, t = 0 ∨ t = 1 →
        (vertices F i).image (fun v => e (pair t v)) ⊆ (vertices F (i + 1)).image e := by
      intro t ht y hy
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      exact mem_image_of_mem e (pair_mem_vertices_succ ht hv)
    have hd : Disjoint ((vertices F i).image fun v => e (pair 0 v))
        ((vertices F i).image fun v => e (pair 1 v)) := by
      rw [disjoint_left]
      intro y hy hy'
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      obtain ⟨w, hw, h⟩ := mem_image.mp hy'
      have := he.1 (v1 w hw) (v0 v hv) h
      simp at this
    have key := hasHeavyWindow_of_halves hc (by positivity) (Nat.mul_le_mul_right _ hK)
      l1 l2 l3 l4 m1 m2 m3 (hR 0 (Or.inl rfl)) (hR 1 (Or.inr rfl)) hd
      (ih _ (isDigraphEmbedding_pair (Or.inl rfl) he))
      (ih _ (isDigraphEmbedding_pair (Or.inr rfl) he))
    rw [hn, h2]
    exact key

theorem mem_vertices_zero {v : ℕ} : v ∈ vertices F 0 ↔ (∃ w ∈ F.V 0, pair 2 w = v) ∨
    (∃ j < K, pair 4 j = v) ∨ ∃ j < K, pair 5 j = v := by
  simp [vertices]

theorem mem_vertices_succ {i v : ℕ} : v ∈ vertices F (i + 1) ↔
    (∃ w ∈ vertices F i, pair 0 w = v) ∨ (∃ w ∈ vertices F i, pair 1 w = v) ∨
      (∃ w ∈ F.V i, pair 2 w = v) ∨ (∃ w ∈ F.V i, pair 3 w = v) ∨
        (∃ j < K * 2 ^ (i + 1), pair 4 j = v) ∨ ∃ j < K * 2 ^ (i + 1), pair 5 j = v := by
  simp [vertices]

theorem lt_of_pair_four_mem_vertices {i j : ℕ} (h : pair 4 j ∈ vertices F i) :
    j < K * 2 ^ i := by
  cases i with
  | zero =>
    rcases mem_vertices_zero.mp h with ⟨w, -, hw⟩ | ⟨a, ha, hw⟩ | ⟨a, -, hw⟩ <;>
      simp only [pair_eq_pair] at hw <;> omega
  | succ i =>
    rcases mem_vertices_succ.mp h with ⟨w, -, hw⟩ | ⟨w, -, hw⟩ | ⟨w, -, hw⟩ | ⟨w, -, hw⟩ |
      ⟨a, ha, hw⟩ | ⟨a, -, hw⟩ <;> simp only [pair_eq_pair] at hw <;> omega

theorem unpair_fst_le_of_mem_vertices {i v : ℕ} (h : v ∈ vertices F i) : (unpair v).1 ≤ 5 := by
  cases i with
  | zero =>
    rcases mem_vertices_zero.mp h with ⟨w, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> simp
  | succ i =>
    rcases mem_vertices_succ.mp h with ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ |
      ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> simp

theorem parents_subset_vertices (hK : 0 < K) {i v : ℕ} (hv : v ∈ vertices F i) :
    parents F i v ⊆ vertices F i := by
  induction i generalizing v with
  | zero =>
    rcases mem_vertices_zero.mp hv with ⟨w, hw, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [parents_zero_two]
      intro u hu
      rcases mem_union.mp hu with hu | hu <;> obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      · exact pair_two_mem_vertices_zero (F.par_subset 0 w hw hx)
      · exact pair_four_mem_vertices (by simpa using (mem_filter.mp hx).1)
    · simp [parents_pair_four]
    · rw [parents_zero_five]
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact pair_four_mem_vertices (by simpa using ha)
      · rw [mem_singleton.mp hu]
        exact pair_two_mem_vertices_zero (F.snk_mem 0 a (by simpa using ha))
  | succ i ih =>
    rcases mem_vertices_succ.mp hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ |
      ⟨w, hw, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [parents_succ_zero]
      intro u hu
      rcases mem_union.mp hu with hu | hu
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
        exact pair_mem_vertices_succ (Or.inl rfl) (ih hw hx)
      · split_ifs at hu with h4
        · rw [mem_singleton.mp hu]
          have := lt_of_pair_four_mem_vertices (F := F)
            (by rwa [← h4, pair_unpair] : pair 4 (unpair w).2 ∈ vertices F i)
          exact pair_mem_vertices_succ_of_mem (Or.inl rfl) (F.snk_mem i _ this)
        · simp at hu
    · rw [parents_succ_one]
      intro u hu
      rcases mem_union.mp hu with hu | hu
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
        exact pair_mem_vertices_succ (Or.inr rfl) (ih hw hx)
      · split_ifs at hu with h4
        · rw [mem_singleton.mp hu]
          have := lt_of_pair_four_mem_vertices (F := F)
            (by rwa [← h4, pair_unpair] : pair 4 (unpair w).2 ∈ vertices F i)
          exact pair_mem_vertices_succ (Or.inl rfl) (pair_five_mem_vertices this)
        · simp at hu
    · rw [parents_succ_two]
      intro u hu
      rcases mem_union.mp hu with hu | hu
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
        exact pair_mem_vertices_succ_of_mem (Or.inl rfl) (F.par_subset i w hw hx)
      · obtain ⟨j, hj, hu⟩ := mem_biUnion.mp hu
        have hj := mem_range.mp (mem_filter.mp hj).1
        have : K * 2 ^ (i + 1) = K * 2 ^ i + K * 2 ^ i := by ring
        rcases mem_insert.mp hu with rfl | hu
        · exact pair_four_mem_vertices (by omega)
        · rw [mem_singleton.mp hu]
          exact pair_four_mem_vertices (by omega)
    · rw [parents_succ_three]
      intro u hu
      rcases mem_union.mp hu with hu | hu <;> obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      · exact pair_mem_vertices_succ_of_mem (Or.inr rfl) (F.par_subset i w hw hx)
      · exact pair_mem_vertices_succ (Or.inr rfl)
          (pair_five_mem_vertices (mem_range.mp (mem_filter.mp hx).1))
    · simp [parents_pair_four]
    · rw [parents_succ_five]
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact pair_four_mem_vertices ha
      · rw [mem_singleton.mp hu]
        exact pair_mem_vertices_succ_of_mem (Or.inr rfl)
          (F.snk_mem i _ (Nat.mod_lt _ (by positivity)))

theorem filter_src_eq (i w : ℕ) :
    (∃ j < K * 2 ^ i, (range (K * 2 ^ i)).filter (fun j' => F.src i j' = w) = {j} ∧
      F.par i w = ∅) ∨ (range (K * 2 ^ i)).filter (fun j' => F.src i j' = w) = ∅ := by
  by_cases h : ∃ j < K * 2 ^ i, F.src i j = w
  · obtain ⟨j, hj, rfl⟩ := h
    refine Or.inl ⟨j, hj, ?_, F.par_src i j hj⟩
    ext j'
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact F.src_injOn i (mem_range.mpr h1) (mem_range.mpr hj) h2
    · rintro rfl
      exact ⟨hj, rfl⟩
  · push Not at h
    exact Or.inr (filter_eq_empty_iff.mpr fun j hj => h j (mem_range.mp hj))

theorem card_pair_le (a b : ℕ) : ({a, b} : Finset ℕ).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

theorem card_parents_le {i v : ℕ} (hv : v ∈ vertices F i) : (parents F i v).card ≤ 2 := by
  induction i generalizing v with
  | zero =>
    rcases mem_vertices_zero.mp hv with ⟨w, hw, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
    · rw [parents_zero_two]
      have := F.card_par_le 0 w hw
      rcases filter_src_eq (F := F) 0 w with ⟨j, -, h1, h2⟩ | h1 <;> simp only [pow_zero,
        mul_one] at h1 <;> simp only [h1] <;> [simp [h2]; simpa using card_image_le.trans this]
    · simp [parents_pair_four]
    · rw [parents_zero_five]
      exact card_pair_le _ _
  | succ i ih =>
    rcases mem_vertices_succ.mp hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ |
      ⟨w, hw, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
    · rw [parents_succ_zero]
      split_ifs with h4
      · rw [← pair_unpair w, h4, parents_pair_four]
        simp
      · simpa using card_image_le.trans (ih hw)
    · rw [parents_succ_one]
      split_ifs with h4
      · rw [← pair_unpair w, h4, parents_pair_four]
        simp
      · simpa using card_image_le.trans (ih hw)
    · rw [parents_succ_two]
      have := F.card_par_le i w hw
      rcases filter_src_eq (F := F) i w with ⟨j, -, h1, h2⟩ | h1 <;> simp only [h1]
      · simpa [h2] using card_pair_le _ _
      · simpa using card_image_le.trans this
    · rw [parents_succ_three]
      have := F.card_par_le i w hw
      rcases filter_src_eq (F := F) i w with ⟨j, -, h1, h2⟩ | h1 <;> simp only [h1]
      · simp [h2]
      · simpa using card_image_le.trans this
    · simp [parents_pair_four]
    · rw [parents_succ_five]
      exact card_pair_le _ _

theorem rank_lt {i v : ℕ} (hv : v ∈ vertices F i) :
    rank F i v < height F i ∧ ∀ u ∈ parents F i v, rank F i u < rank F i v := by
  induction i generalizing v with
  | zero =>
    rcases mem_vertices_zero.mp hv with ⟨w, hw, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, ha, rfl⟩
    · have := F.rank_lt_height 0 w hw
      refine ⟨by simp [rank, height]; omega, fun u hu => ?_⟩
      rw [parents_zero_two] at hu
      rcases mem_union.mp hu with hu | hu <;> obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      · have := F.rank_lt 0 w hw x hx
        simp [rank]
        omega
      · simp [rank]
    · simp [rank, height, parents_pair_four]
    · have := F.rank_lt_height 0 _ (F.snk_mem 0 a (by simpa using ha))
      refine ⟨by simp [rank, height], fun u hu => ?_⟩
      rw [parents_zero_five] at hu
      rcases mem_insert.mp hu with rfl | hu
      · simp [rank]
      · rw [mem_singleton.mp hu]
        simp [rank]
        omega
  | succ i ih =>
    rcases mem_vertices_succ.mp hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ |
      ⟨w, hw, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, ha, rfl⟩
    · obtain ⟨h1, h2⟩ := ih hw
      refine ⟨by simp [rank, height]; omega, fun u hu => ?_⟩
      rw [parents_succ_zero] at hu
      rcases mem_union.mp hu with hu | hu
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
        have := h2 x hx
        simp [rank]
        omega
      · split_ifs at hu with h4
        · rw [mem_singleton.mp hu]
          have := lt_of_pair_four_mem_vertices (F := F)
            (by rwa [← h4, pair_unpair] : pair 4 (unpair w).2 ∈ vertices F i)
          have := F.rank_lt_height i _ (F.snk_mem i _ this)
          simp [rank]
          omega
        · simp at hu
    · obtain ⟨h1, h2⟩ := ih hw
      refine ⟨by simp [rank, height]; omega, fun u hu => ?_⟩
      rw [parents_succ_one] at hu
      rcases mem_union.mp hu with hu | hu
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
        have := h2 x hx
        simp [rank]
        omega
      · split_ifs at hu with h4
        · rw [mem_singleton.mp hu]
          have := lt_of_pair_four_mem_vertices (F := F)
            (by rwa [← h4, pair_unpair] : pair 4 (unpair w).2 ∈ vertices F i)
          have := (ih (pair_five_mem_vertices this)).1
          simp [rank]
          omega
        · simp at hu
    · have := F.rank_lt_height i w hw
      refine ⟨by simp [rank, height]; omega, fun u hu => ?_⟩
      rw [parents_succ_two] at hu
      rcases mem_union.mp hu with hu | hu
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
        have := F.rank_lt i w hw x hx
        simp [rank]
        omega
      · obtain ⟨j, -, hu⟩ := mem_biUnion.mp hu
        rcases mem_insert.mp hu with rfl | hu
        · simp [rank]
        · rw [mem_singleton.mp hu]
          simp [rank]
    · have := F.rank_lt_height i w hw
      refine ⟨by simp [rank, height]; omega, fun u hu => ?_⟩
      rw [parents_succ_three] at hu
      rcases mem_union.mp hu with hu | hu <;> obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      · have := F.rank_lt i w hw x hx
        simp [rank]
        omega
      · have := (ih (pair_five_mem_vertices (mem_range.mp (mem_filter.mp hx).1))).1
        simp [rank]
        omega
    · simp [rank, height, parents_pair_four]
    · refine ⟨by simp [rank, height], fun u hu => ?_⟩
      rw [parents_succ_five] at hu
      rcases mem_insert.mp hu with rfl | hu
      · simp [rank]
      · rw [mem_singleton.mp hu]
        have hn : 0 < K * 2 ^ i := by
          rcases Nat.eq_zero_or_pos K with hK | hK
          · simp [hK] at ha
          · positivity
        have := F.rank_lt_height i _ (F.snk_mem i _ (Nat.mod_lt a hn))
        simp [rank]
        omega

theorem card_vertices_zero_le : (vertices F 0).card ≤ (F.V 0).card + 2 * K := by
  refine ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)) card_image_le)).trans ?_
  simp only [card_range]
  omega

theorem card_vertices_succ_le (i : ℕ) : (vertices F (i + 1)).card ≤
    2 * (vertices F i).card + 2 * (F.V i).card + 2 * (K * 2 ^ (i + 1)) := by
  refine ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
        card_image_le)) card_image_le)) card_image_le)) card_image_le)).trans ?_
  simp only [card_range]
  omega

end GilbertTarjan

end P0002
