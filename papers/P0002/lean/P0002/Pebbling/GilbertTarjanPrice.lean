module

public import P0002.Pebbling.GilbertTarjanGraph

@[expose] public section

namespace P0002

open Finset B0006.Statements Nat

namespace GilbertTarjan

variable {K : ℕ} (F : SuperconcentratorFamily K)

def graphVertices (i : ℕ) : Finset ℕ :=
  vertices F i ∪ (range (K * 2 ^ i)).image (pair 6)

def graphParents (i v : ℕ) : Finset ℕ :=
  if (unpair v).1 = 6 then
    (if (unpair v).2 = 0 then {pair 5 0} else {pair 6 ((unpair v).2 - 1), pair 5 (unpair v).2})
  else parents F i v

def graphRank (i v : ℕ) : ℕ :=
  if (unpair v).1 = 6 then height F i + (unpair v).2 else rank F i v

variable {F}

theorem graphParents_of_mem_vertices {i v : ℕ} (hv : v ∈ vertices F i) :
    graphParents F i v = parents F i v := by
  have := unpair_fst_le_of_mem_vertices hv
  simp only [graphParents, show (unpair v).1 ≠ 6 by omega, ↓reduceIte]

theorem graphParents_pair_six (i k : ℕ) : graphParents F i (pair 6 k) =
    if k = 0 then {pair 5 0} else {pair 6 (k - 1), pair 5 k} := by
  simp [graphParents]

theorem graphParents_subset (hK : 0 < K) {i v : ℕ} (hv : v ∈ graphVertices F i) :
    graphParents F i v ⊆ graphVertices F i := by
  rcases mem_union.mp hv with hv | hv
  · rw [graphParents_of_mem_vertices hv]
    exact (parents_subset_vertices hK hv).trans subset_union_left
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    have hk := mem_range.mp hk
    rw [graphParents_pair_six]
    intro u hu
    split_ifs at hu with h0
    · rw [mem_singleton.mp hu]
      exact mem_union_left _ (pair_five_mem_vertices (by positivity))
    · rcases mem_insert.mp hu with rfl | hu
      · exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (by omega)))
      · rw [mem_singleton.mp hu]
        exact mem_union_left _ (pair_five_mem_vertices hk)

theorem graphRank_lt (hK : 0 < K) {i v u : ℕ} (hv : v ∈ graphVertices F i)
    (hu : u ∈ graphParents F i v) : graphRank F i u < graphRank F i v := by
  rcases mem_union.mp hv with hv | hv
  · rw [graphParents_of_mem_vertices hv] at hu
    have hu' := parents_subset_vertices hK hv hu
    have h1 := unpair_fst_le_of_mem_vertices hv
    have h2 := unpair_fst_le_of_mem_vertices hu'
    simp only [graphRank, show (unpair v).1 ≠ 6 by omega, show (unpair u).1 ≠ 6 by omega,
      ↓reduceIte]
    exact (rank_lt hv).2 u hu
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    have hk := mem_range.mp hk
    rw [graphParents_pair_six] at hu
    split_ifs at hu with h0
    · rw [mem_singleton.mp hu]
      have := (rank_lt (F := F) (pair_five_mem_vertices (i := i) (j := 0) (by positivity))).1
      simp [graphRank]
      omega
    · rcases mem_insert.mp hu with rfl | hu
      · simp [graphRank]
        omega
      · rw [mem_singleton.mp hu]
        have := (rank_lt (F := F) (pair_five_mem_vertices hk)).1
        simp [graphRank]
        omega

variable (F) in
def graph (hK : 0 < K) (i : ℕ) : Graph where
  vertices := graphVertices F i
  target := pair 6 (K * 2 ^ i - 1)
  parents := graphParents F i
  goal := mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.sub_lt (by positivity)
    one_pos)))
  closed := fun _ hv => graphParents_subset hK hv
  loopless := fun _ hv h => lt_irrefl _ (graphRank_lt hK hv h)

theorem card_graph_parents_le (hK : 0 < K) (i : ℕ) :
    ∀ v ∈ (graph F hK i).vertices, ((graph F hK i).parents v).card ≤ 2 := by
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · change (graphParents F i v).card ≤ 2
    rw [graphParents_of_mem_vertices hv]
    exact card_parents_le hv
  · obtain ⟨k, -, rfl⟩ := mem_image.mp hv
    change (graphParents F i (pair 6 k)).card ≤ 2
    rw [graphParents_pair_six]
    split_ifs
    · simp
    · exact card_pair_le _ _

theorem card_graph_vertices_le (hK : 0 < K) (i : ℕ) :
    (graph F hK i).vertices.card ≤ (vertices F i).card + K * 2 ^ i :=
  (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (card_range _).le) _)

theorem pow_le_of_complete (hK : 172 ≤ K) (i : ℕ) {s t : ℕ}
    (h : Complete (graph F (by omega) i) s t) : 2 ^ i ≤ s := by
  obtain ⟨c, h0, hT, hc, hsp, k, hk, htk⟩ := isPebbling_of_complete h
  have he : IsDigraphEmbedding (vertices F i) (parents F i) (graph F (by omega) i).parents id :=
    ⟨Set.injOn_id _, fun v hv u hu => by
      change u ∈ graphParents F i v
      rwa [graphParents_of_mem_vertices hv]⟩
  have hw := hasHeavyWindow (F := F) hK hc i id he
  have all : range (K * 2 ^ i) ⊆
      indicesPebbledDuring c 0 (t + 1) (fun j => id (pair 5 j)) (range (K * 2 ^ i)) := by
    intro j hj
    have hj := mem_range.mp hj
    have path : ∀ m, j ≤ m → m < K * 2 ^ i → Relation.ReflTransGen
        (fun u v => u ∈ (graph F (by omega) i).parents v ∧ v ∉ (∅ : Finset ℕ))
        (pair 5 j) (pair 6 m) := by
      intro m hjm
      induction m, hjm using Nat.le_induction with
      | base =>
        intro _
        refine .single ⟨?_, notMem_empty _⟩
        change pair 5 j ∈ graphParents F i (pair 6 j)
        rw [graphParents_pair_six]
        split_ifs with h0
        · rw [h0]
          exact mem_singleton_self _
        · exact mem_insert_of_mem (mem_singleton_self _)
      | succ m _ ih =>
        intro hm
        refine (ih (by omega)).tail ⟨?_, notMem_empty _⟩
        change pair 6 m ∈ graphParents F i (pair 6 (m + 1))
        simp [graphParents_pair_six]
    have reach : Reach (graph F (by omega) i).parents ((c 0).1 ∪ (c (t + 1)).1) (pair 5 j)
        (graph F (by omega) i).target := by
      rw [h0, hT]
      exact ⟨notMem_empty _, path _ (by omega) (by omega)⟩
    exact mem_indicesPebbledDuring.mpr ⟨mem_range.mpr hj,
      hc.pebbledDuring_of_reach le_rfl reach ⟨k, Nat.zero_le _, hk, htk⟩⟩
  have hcount := card_le_card all
  rw [card_range] at hcount
  obtain ⟨a', b', -, hab', hb', hsp', -⟩ := hw 0 (t + 1) (Nat.zero_le _) le_rfl
    (by rw [h0]; simp) (by rw [hT]; simp)
    ((Nat.mul_le_mul_right _ (by omega)).trans hcount)
  have := hsp' a' le_rfl hab'
  have := card_le_card (inter_subset_left : (c a').1 ∩ (vertices F i).image id ⊆ (c a').1)
  have := hsp a' (by omega)
  omega

theorem pow_le_bwPrice (hK : 172 ≤ K) (i : ℕ) :
    ((2 ^ i : ℕ) : ℕ∞) ≤ bwPrice (graph F (by omega) i) :=
  le_iInf₂ fun _ ⟨_, h⟩ => Nat.cast_le.mpr (pow_le_of_complete hK i h)

end GilbertTarjan

end P0002
