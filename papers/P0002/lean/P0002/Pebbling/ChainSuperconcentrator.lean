module

public import P0002.Pebbling.GilbertTarjanPrice

@[expose] public section

namespace P0002

open Finset B0006.Statements Nat

def chainVertices (n : ℕ) : Finset ℕ :=
  (range n).image (pair 0) ∪ (range n ×ˢ range n).image fun q => pair (q.1 + 1) q.2

def chainParents (v : ℕ) : Finset ℕ :=
  if (unpair v).1 = 0 then ∅
  else if (unpair v).2 = 0 then {pair 0 0}
  else {pair (unpair v).1 ((unpair v).2 - 1), pair 0 (unpair v).2}

def chainPath (r i : ℕ) : ℕ → ℕ
  | 0 => pair 0 i
  | k + 1 => pair (r + 1) (i + k)

theorem pair_mem_chainVertices {n r k : ℕ} (hr : r < n) (hk : k < n) :
    pair (r + 1) k ∈ chainVertices n :=
  mem_union_right _ (mem_image.mpr ⟨(r, k), mem_product.mpr ⟨mem_range.mpr hr,
    mem_range.mpr hk⟩, rfl⟩)

theorem pair_zero_mem_chainVertices {n j : ℕ} (hj : j < n) : pair 0 j ∈ chainVertices n :=
  mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hj))

theorem chainPath_mem_chainParents (r i k : ℕ) :
    chainPath r i k ∈ chainParents (chainPath r i (k + 1)) := by
  cases k with
  | zero =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [chainPath, chainParents]
    · simp [chainPath, chainParents, hi.ne']
  | succ k => simp [chainPath, chainParents, ← Nat.add_assoc]

theorem superconcentrator_chain (n : ℕ) :
    Superconcentrator chainParents (chainVertices n) (pair 0) (fun r => pair (r + 1) (n - 1))
      n := by
  intro I hI J hJ hc
  classical
  let e := I.equivOfCardEq hc
  let f : ℕ → ℕ := fun i => if h : i ∈ I then (e ⟨i, h⟩ : ℕ) else 0
  have hf : ∀ i ∈ I, f i ∈ J := fun i hi => by
    simp only [f, hi, ↓reduceDIte]
    exact (e ⟨i, hi⟩).2
  have finj : ∀ i ∈ I, ∀ i' ∈ I, f i = f i' → i = i' := fun i hi i' hi' h => by
    simp only [f, hi, hi', ↓reduceDIte] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  refine ⟨f, fun i => n - i, fun i => chainPath (f i) i, fun i hi => ⟨hf i hi, rfl, ?_,
    fun k _ => chainPath_mem_chainParents _ _ _, fun k hk => ?_⟩, ?_⟩
  · have := mem_range.mp (hI hi)
    show chainPath (f i) i (n - i) = pair (f i + 1) (n - 1)
    rw [show n - i = (n - i - 1) + 1 by omega]
    simp only [chainPath]
    congr 1
    omega
  · have := mem_range.mp (hI hi)
    have := mem_range.mp (hJ (hf i hi))
    have hk : k ≤ n - i := hk
    show chainPath (f i) i k ∈ chainVertices n
    cases k with
    | zero => exact pair_zero_mem_chainVertices (by omega)
    | succ k => exact pair_mem_chainVertices (by omega) (by omega)
  · intro i hi i' hi' k _ k' _ h
    cases k <;> cases k' <;> simp only [chainPath, pair_eq_pair] at h
    · omega
    · omega
    · omega
    · exact finj i hi i' hi' (by omega)

theorem chainParents_subset {n v : ℕ} (hv : v ∈ chainVertices n) :
    chainParents v ⊆ chainVertices n := by
  simp only [chainVertices, mem_union, mem_image, mem_range, mem_product, Prod.exists] at hv
  rcases hv with ⟨j, -, rfl⟩ | ⟨r, k, ⟨hr, hk⟩, rfl⟩
  · simp [chainParents]
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa [chainParents] using pair_zero_mem_chainVertices (n := n) (j := 0) (by omega)
    · intro u hu
      simp [chainParents, hk0.ne'] at hu
      rcases hu with rfl | rfl
      · exact pair_mem_chainVertices hr (by omega)
      · exact pair_zero_mem_chainVertices hk

theorem card_chainParents_le (v : ℕ) : (chainParents v).card ≤ 2 := by
  unfold chainParents
  split_ifs
  · simp
  · simp
  · exact GilbertTarjan.card_pair_le _ _

def chainRank (v : ℕ) : ℕ := if (unpair v).1 = 0 then 0 else (unpair v).2 + 1

theorem chainRank_lt {n v : ℕ} (hv : v ∈ chainVertices n) :
    chainRank v < n + 1 ∧ ∀ u ∈ chainParents v, chainRank u < chainRank v := by
  simp only [chainVertices, mem_union, mem_image, mem_range, mem_product, Prod.exists] at hv
  rcases hv with ⟨j, -, rfl⟩ | ⟨r, k, ⟨hr, hk⟩, rfl⟩
  · simp [chainRank, chainParents]
  · refine ⟨by simp [chainRank]; omega, fun u hu => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [chainParents] at hu
      subst hu
      simp [chainRank]
    · simp [chainParents, hk0.ne'] at hu
      rcases hu with rfl | rfl
      · simp [chainRank]
        omega
      · simp [chainRank]

theorem card_chainVertices_le (n : ℕ) : (chainVertices n).card ≤ n + n * n :=
  (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_range n).le)
    (card_image_le.trans (by simp)))

def chainFamily (K : ℕ) : SuperconcentratorFamily K where
  V i := chainVertices (K * 2 ^ i)
  par _ := chainParents
  src _ := pair 0
  snk i r := pair (r + 1) (K * 2 ^ i - 1)
  superconcentrator i := superconcentrator_chain _
  src_mem _ _ hj := pair_zero_mem_chainVertices hj
  snk_mem _ _ hj := pair_mem_chainVertices hj (by omega)
  src_injOn _ := fun _ _ _ _ h => (pair_eq_pair.mp h).2
  par_src _ _ _ := by simp [chainParents]
  par_subset _ _ hv := chainParents_subset hv
  card_par_le _ v _ := card_chainParents_le v
  rank _ := chainRank
  height i := K * 2 ^ i + 1
  rank_lt _ _ hv := (chainRank_lt hv).2
  rank_lt_height _ _ hv := (chainRank_lt hv).1

namespace GilbertTarjan

theorem card_vertices_chainFamily_le (K i : ℕ) :
    (vertices (chainFamily K) i).card ≤ (K ^ 2 + 3 * K) * 4 ^ i := by
  induction i with
  | zero =>
    have h1 := card_vertices_zero_le (F := chainFamily K)
    have h2 := card_chainVertices_le (K * 2 ^ 0)
    simp only [chainFamily, pow_zero, mul_one] at h1 h2 ⊢
    nlinarith
  | succ i ih =>
    have h1 := card_vertices_succ_le (F := chainFamily K) i
    have h2 : ((chainFamily K).V i).card ≤ K * 2 ^ i + K * 2 ^ i * (K * 2 ^ i) :=
      card_chainVertices_le _
    have h3 : K * 2 ^ i * (K * 2 ^ i) = K ^ 2 * 4 ^ i := by
      rw [show (4 : ℕ) ^ i = 2 ^ i * 2 ^ i by rw [← mul_pow]; norm_num]
      ring
    have h4 : K * 2 ^ i ≤ K * 4 ^ i :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) i)
    rw [pow_succ (2 : ℕ) i] at h1
    rw [pow_succ (4 : ℕ) i]
    nlinarith

def quadraticGraph (n : ℕ) : Graph := graph (chainFamily 172) (by norm_num) n

theorem card_quadraticGraph_parents_le (n : ℕ) :
    ∀ v ∈ (quadraticGraph n).vertices, ((quadraticGraph n).parents v).card ≤ 2 :=
  card_graph_parents_le _ n

theorem quadraticGraph_rank_lt (n : ℕ) : ∃ rank : ℕ → ℕ, ∀ v ∈ (quadraticGraph n).vertices,
    ∀ u ∈ (quadraticGraph n).parents v, rank u < rank v :=
  ⟨_, fun _ hv _ hu => graphRank_lt (F := chainFamily 172) (i := n) (by norm_num) hv hu⟩

theorem card_quadraticGraph_vertices_le (n : ℕ) :
    (quadraticGraph n).vertices.card ≤ 30272 * 4 ^ n := by
  have h1 := card_graph_vertices_le (F := chainFamily 172) (by norm_num) n
  have h2 := card_vertices_chainFamily_le 172 n
  have h3 : 172 * 2 ^ n ≤ 172 * 4 ^ n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) n)
  change (graph (chainFamily 172) _ n).vertices.card ≤ _
  norm_num at h2
  omega

theorem pow_le_card_quadraticGraph_vertices (n : ℕ) :
    2 ^ n ≤ (quadraticGraph n).vertices.card := by
  have h := card_le_card (subset_union_right :
    (range (172 * 2 ^ n)).image (pair 6) ⊆ graphVertices (chainFamily 172) n)
  rw [card_image_of_injective _ (fun a b e => (Nat.pair_eq_pair.mp e).2), card_range] at h
  exact le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) h

theorem pow_le_bwPrice_quadraticGraph (n : ℕ) :
    ((2 ^ n : ℕ) : ℕ∞) ≤ bwPrice (quadraticGraph n) :=
  pow_le_bwPrice (F := chainFamily 172) le_rfl n

theorem sqrt_le_bwPrice_quadraticGraph (n : ℕ) :
    ((Nat.sqrt ((quadraticGraph n).vertices.card / 30272) : ℕ) : ℕ∞) ≤
      bwPrice (quadraticGraph n) := by
  refine le_trans (Nat.cast_le.mpr ?_) (pow_le_bwPrice_quadraticGraph n)
  have h1 := card_quadraticGraph_vertices_le n
  rw [show (4 : ℕ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at h1
  calc Nat.sqrt ((quadraticGraph n).vertices.card / 30272) ≤ Nat.sqrt ((2 ^ n) ^ 2) :=
        Nat.sqrt_le_sqrt (Nat.div_le_of_le_mul h1)
    _ = 2 ^ n := Nat.sqrt_eq' _

end GilbertTarjan

end P0002
