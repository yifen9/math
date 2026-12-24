module

public import P0023.Prisms
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace P0023

open B0074.Statements

theorem adjacent_tail_head {n k : ℕ} (t h : Fin k → Fin n) (g : Fin k) :
    Adjacent t h (t g) (h g) := by
  unfold Adjacent
  exact ⟨g, Or.inl ⟨rfl, rfl⟩⟩

theorem adjacent_head_tail {n k : ℕ} (t h : Fin k → Fin n) (g : Fin k) :
    Adjacent t h (h g) (t g) := by
  unfold Adjacent
  exact ⟨g, Or.inr ⟨rfl, rfl⟩⟩

theorem triangleFree_of_coloring {n k : ℕ} {t h : Fin k → Fin n} (c : Fin n → Bool)
    (hc : ∀ e, c (t e) ≠ c (h e)) : TriangleFree t h := by
  have key : ∀ x y, Adjacent t h x y → c x ≠ c y := by
    intro x y hxy
    unfold Adjacent at hxy
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hxy
    · exact hc e
    · exact (hc e).symm
  have hb : ∀ x y z : Bool, x ≠ y → y ≠ z → z ≠ x → False := by decide
  intro u v w huv hvw hwu
  exact hb _ _ _ (key u v huv) (key v w hvw) (key w u hwu)

def cubeTail : Fin 12 → Fin 8 := ![0, 2, 4, 6, 0, 1, 4, 5, 0, 1, 2, 3]

def cubeHead : Fin 12 → Fin 8 := ![1, 3, 5, 7, 2, 3, 6, 7, 4, 5, 6, 7]

def heawoodTail : Fin 21 → Fin 14 :=
  ![0, 1, 3, 1, 2, 4, 2, 3, 5, 3, 4, 6, 4, 5, 0, 5, 6, 1, 6, 0, 2]

def heawoodHead : Fin 21 → Fin 14 :=
  ![7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13]

def petersenLabel : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

theorem cor_k33_adjacent :
    ∀ u v, Adjacent B0074.k33Tail B0074.k33Head u v ↔ (u.val < 3 ↔ 3 ≤ v.val) := by
  unfold Adjacent
  decide +kernel

theorem cor_cube_adjacent :
    ∀ u v, Adjacent cubeTail cubeHead u v ↔
      (u.val ^^^ v.val = 1 ∨ u.val ^^^ v.val = 2 ∨ u.val ^^^ v.val = 4) := by
  unfold Adjacent
  decide +kernel

theorem cor_heawood_adjacent :
    ∀ u v, Adjacent heawoodTail heawoodHead u v ↔ ∃ p q : Fin 7,
      ((p.val + 7 - q.val) % 7 = 0 ∨ (p.val + 7 - q.val) % 7 = 1 ∨
        (p.val + 7 - q.val) % 7 = 3) ∧
      (u.val = p.val ∧ v.val = 7 + q.val ∨ v.val = p.val ∧ u.val = 7 + q.val) := by
  unfold Adjacent
  decide +kernel

theorem cor_petersen_kneser :
    (∀ u, (petersenLabel u).1 < (petersenLabel u).2) ∧
      (∀ u v, petersenLabel u = petersenLabel v → u = v) ∧
      (∀ a b : Fin 5, a < b → ∃ u, petersenLabel u = (a, b)) ∧
      ∀ u v, Adjacent petersenTail petersenHead u v ↔
        ((petersenLabel u).1 ≠ (petersenLabel v).1 ∧ (petersenLabel u).1 ≠ (petersenLabel v).2 ∧
          (petersenLabel u).2 ≠ (petersenLabel v).1 ∧
          (petersenLabel u).2 ≠ (petersenLabel v).2) := by
  unfold Adjacent
  decide +kernel

theorem cube_isSimple : IsSimple cubeTail cubeHead := by
  unfold IsSimple
  decide +kernel

theorem cube_triangleFree : TriangleFree cubeTail cubeHead :=
  triangleFree_of_coloring ![false, true, true, false, true, false, false, true] (by decide)

theorem cube_three_le_degree : ∀ v, 3 ≤ degree cubeTail cubeHead v := by
  decide +kernel

theorem heawood_isSimple : IsSimple heawoodTail heawoodHead := by
  unfold IsSimple
  decide +kernel

theorem heawood_triangleFree : TriangleFree heawoodTail heawoodHead :=
  triangleFree_of_coloring (fun v : Fin 14 => decide (v.val < 7)) (by decide)

theorem heawood_three_le_degree : ∀ v, 3 ≤ degree heawoodTail heawoodHead v := by
  decide +kernel

theorem cor_k33_prism : Separation B0074.k33Tail B0074.k33Head :=
  cor_prism_separation _ _ B0074.k33_isSimple B0074.k33_triangleFree B0074.k33_three_le_degree

theorem cor_cube_prism : Separation cubeTail cubeHead :=
  cor_prism_separation _ _ cube_isSimple cube_triangleFree cube_three_le_degree

theorem cor_heawood_prism : Separation heawoodTail heawoodHead :=
  cor_prism_separation _ _ heawood_isSimple heawood_triangleFree heawood_three_le_degree

def MinorModel {n k n' k' : ℕ} (t h : Fin k → Fin n) (t' h' : Fin k' → Fin n')
    (β : Fin n → Option (Fin n')) : Prop :=
  (∀ u, ((SimpleGraph.fromRel (Adjacent t h)).induce {v | β v = some u}).Connected) ∧
    ∀ u u', Adjacent t' h' u u' → ∃ v w, β v = some u ∧ β w = some u' ∧ Adjacent t h v w

def IsMinor {n k n' k' : ℕ} (t h : Fin k → Fin n) (t' h' : Fin k' → Fin n') : Prop :=
  ∃ β, MinorModel t h t' h' β

theorem connected_of_adjacent {n k : ℕ} {t h : Fin k → Fin n} (s : Set (Fin n)) (v : Fin n)
    (hv : v ∈ s) (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Adjacent t h x y) :
    ((SimpleGraph.fromRel (Adjacent t h)).induce s).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v, hv⟩, fun w => ?_⟩
  obtain ⟨w, hw⟩ := w
  by_cases hvw : v = w
  · subst hvw
    exact ⟨SimpleGraph.Walk.nil⟩
  · have hadj : (SimpleGraph.fromRel (Adjacent t h)).Adj v w :=
      (SimpleGraph.fromRel_adj _ _ _).2 ⟨hvw, Or.inl (hs v hv w hw hvw)⟩
    exact (show ((SimpleGraph.fromRel (Adjacent t h)).induce s).Adj ⟨v, hv⟩ ⟨w, hw⟩ from
      hadj).reachable

def heawoodBranch : Fin 20 → Fin 14 :=
  ![7, 5, 0, 9, 0, 9, 12, 1, 7, 11, 4, 10, 6, 2, 13, 3, 6, 8, 3, 4]

def heawoodLift : Fin 21 → Fin 40 :=
  ![8, 0, 38, 37, 26, 15, 33, 35, 3, 18, 20, 19, 39, 5, 12, 4, 36, 14, 21, 34, 24]

theorem heawoodBranch_surjective : ∀ u : Fin 14, ∃ v : Fin (10 + 10), heawoodBranch v = u := by
  decide +kernel

theorem heawoodBranch_adjacent : ∀ v w : Fin (10 + 10), heawoodBranch v = heawoodBranch w →
    v ≠ w → Adjacent (prismTail petersenTail) (prismHead petersenHead) v w := by
  unfold Adjacent
  decide +kernel

theorem heawoodLift_spec : ∀ e : Fin 21,
    (heawoodBranch (prismTail petersenTail (heawoodLift e)) = heawoodTail e ∧
      heawoodBranch (prismHead petersenHead (heawoodLift e)) = heawoodHead e) ∨
    (heawoodBranch (prismTail petersenTail (heawoodLift e)) = heawoodHead e ∧
      heawoodBranch (prismHead petersenHead (heawoodLift e)) = heawoodTail e) := by
  decide +kernel

theorem cor_heawood_minor_model :
    MinorModel (prismTail petersenTail) (prismHead petersenHead) heawoodTail heawoodHead
      fun v => some (heawoodBranch v) := by
  refine ⟨fun u => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := heawoodBranch_surjective u
    refine connected_of_adjacent _ v (congrArg some hv) fun x hx y hy hxy => ?_
    have hx' : heawoodBranch x = u := Option.some.inj hx
    have hy' : heawoodBranch y = u := Option.some.inj hy
    exact heawoodBranch_adjacent x y (hx'.trans hy'.symm) hxy
  · intro u u' huu
    unfold Adjacent at huu
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := huu
    · rcases heawoodLift_spec e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, _, congrArg some h1, congrArg some h2, adjacent_tail_head _ _ _⟩
      · exact ⟨_, _, congrArg some h2, congrArg some h1, adjacent_head_tail _ _ _⟩
    · rcases heawoodLift_spec e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, _, congrArg some h2, congrArg some h1, adjacent_head_tail _ _ _⟩
      · exact ⟨_, _, congrArg some h1, congrArg some h2, adjacent_tail_head _ _ _⟩

theorem cor_heawood_minor :
    IsMinor (prismTail petersenTail) (prismHead petersenHead) heawoodTail heawoodHead :=
  ⟨_, cor_heawood_minor_model⟩

end P0023
