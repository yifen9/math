module

public import P0002.Pebbling.Superconcentrator

@[expose] public section

namespace P0002

open Finset B0006.Statements

abbrev IsHeavyWindow (c : ℕ → Finset ℕ × Finset ℕ) (R : Finset ℕ) (x : ℕ → ℕ) (n M a b : ℕ) :
    Prop :=
  (∀ t, a ≤ t → t ≤ b → M ≤ ((c t).1 ∩ R).card) ∧
    160 * M ≤ (indicesPebbledDuring c a b x (range n)).card

def HasHeavyWindow (c : ℕ → Finset ℕ × Finset ℕ) (T : ℕ) (R : Finset ℕ) (x z : ℕ → ℕ)
    (n M : ℕ) : Prop :=
  ∀ a b, a ≤ b → b ≤ T → ((c a).1 ∩ R).card ≤ 3 * M → ((c b).1 ∩ R).card ≤ 3 * M →
    80 * M ≤ (indicesPebbledDuring c a b z (range n)).card →
    ∃ a' b', a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ IsHeavyWindow c R x n M a' b'

def IsEdgeMatching (g : Graph) (R : Finset ℕ) (u w : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ j < n, u j ∈ g.parents (w j)) ∧ Set.InjOn u (range n) ∧ Set.InjOn w (range n) ∧
    Disjoint ((range n).image u) ((range n).image w) ∧ (range n).image u ⊆ R ∧
      (range n).image w ⊆ R

variable {g : Graph} {s T : ℕ} {c : ℕ → Finset ℕ × Finset ℕ}

theorem IsPebbling.card_le_of_isEdgeMatching (hc : IsPebbling g s c T) {R : Finset ℕ}
    {u w : ℕ → ℕ} {n : ℕ} (h : IsEdgeMatching g R u w n) {a b : ℕ} (hbT : b ≤ T) :
    (indicesPebbledDuring c a b w (range n)).card ≤
      (indicesPebbledDuring c a b u (range n)).card + ((c a).1 ∩ R).card +
        ((c b).1 ∩ R).card :=
  hc.card_le_of_mem_parents (fun j hj => h.1 j (mem_range.mp hj)) h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2 hbT

theorem card_indicesPebbledDuring_range_add (a b n : ℕ) (z : ℕ → ℕ) :
    (indicesPebbledDuring c a b z (range (n + n))).card =
      (indicesPebbledDuring c a b z (range n)).card +
        (indicesPebbledDuring c a b (fun j => z (n + j)) (range n)).card := by
  unfold indicesPebbledDuring
  rw [card_filter, card_filter, card_filter, sum_range_add]

theorem exists_heavy_window_of_isLinked (hc : IsPebbling g s c T) {R : Finset ℕ}
    {x x₁ : ℕ → ℕ} {n M : ℕ} (hn : 172 * M ≤ n)
    (h₁ : IsLinked g.parents R x (range n) x₁ (range n))
    (h₂ : IsLinked g.parents R (fun j => x (n + j)) (range n) x₁ (range n))
    {a b u v : ℕ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hbT : b ≤ T)
    (ha : ((c a).1 ∩ R).card ≤ 6 * M) (hb : ((c b).1 ∩ R).card ≤ 6 * M)
    (hsp : ∀ t, u ≤ t → t ≤ v → 3 * M ≤ ((c t).1 ∩ R).card)
    (hx : 12 * M < (indicesPebbledDuring c u v x₁ (range n)).card) :
    ∃ a' b', a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ IsHeavyWindow c R x (n + n) (2 * M) a' b' := by
  obtain ⟨σ, τ, h1, h2, h3, h4, h5, h6, h7, -⟩ := exists_window_of_le
    (f := fun t => ((c t).1 ∩ R).card) (hc.card_inter R) hau huv hvb hbT ha hb hsp
  have hx' := card_indicesPebbledDuring_le (c := c) (z := x₁) (I := range n) h2 h3
  have e1 := hc.card_le_of_isLinked h₁ (h4.trans hbT) h5 h6 (by omega)
  have e2 := hc.card_le_of_isLinked h₂ (h4.trans hbT) h5 h6 (by omega)
  have e3 := card_indicesPebbledDuring_range_add (c := c) σ τ n x
  rw [card_range] at e1 e2
  refine ⟨σ, τ, h1, h2.trans (huv.trans h3), h4, fun t ht1 ht2 => ?_, by omega⟩
  have := h7 t ht1 ht2
  omega

theorem exists_heavy_window_of_isEdgeMatching (hc : IsPebbling g s c T) {R : Finset ℕ}
    {x x₁ z₁ x₂ : ℕ → ℕ} {n M : ℕ} (hn : 172 * M ≤ n)
    (h₁ : IsLinked g.parents R x (range n) x₁ (range n))
    (h₂ : IsLinked g.parents R (fun j => x (n + j)) (range n) x₁ (range n))
    (hm₁ : IsEdgeMatching g R z₁ x₂ n) (hm₂ : IsEdgeMatching g R x₁ z₁ n)
    {a b u v : ℕ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hbT : b ≤ T)
    (ha : ((c a).1 ∩ R).card ≤ 6 * M) (hb : ((c b).1 ∩ R).card ≤ 6 * M)
    (hsp : ∀ t, u ≤ t → t ≤ v → 3 * M ≤ ((c t).1 ∩ R).card)
    (hx : 36 * M < (indicesPebbledDuring c u v x₂ (range n)).card) :
    ∃ a' b', a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ IsHeavyWindow c R x (n + n) (2 * M) a' b' := by
  obtain ⟨σ, τ, h1, h2, h3, h4, h5, h6, h7, -⟩ := exists_window_of_le
    (f := fun t => ((c t).1 ∩ R).card) (hc.card_inter R) hau huv hvb hbT ha hb hsp
  have hx' := card_indicesPebbledDuring_le (c := c) (z := x₂) (I := range n) h2 h3
  have e1 := hc.card_le_of_isEdgeMatching hm₁ (a := σ) (h4.trans hbT)
  have e2 := hc.card_le_of_isEdgeMatching hm₂ (a := σ) (h4.trans hbT)
  exact exists_heavy_window_of_isLinked hc hn h₁ h₂ h1 (h2.trans (huv.trans h3)) h4 hbT ha hb
    (fun t ht1 ht2 => by
      have := h7 t ht1 ht2
      omega) (by omega)

theorem exists_heavy_window_of_card_sinks (hc : IsPebbling g s c T) {R : Finset ℕ}
    {x z x₁ z₁ x₂ z₂ : ℕ → ℕ} {n M : ℕ} (hM : 0 < M) (hn : 172 * M ≤ n)
    (h₁ : IsLinked g.parents R x (range n) x₁ (range n))
    (h₂ : IsLinked g.parents R (fun j => x (n + j)) (range n) x₁ (range n))
    (h₃ : IsLinked g.parents R z₂ (range n) z (range n))
    (h₄ : IsLinked g.parents R z₂ (range n) (fun j => z (n + j)) (range n))
    (hm₁ : IsEdgeMatching g R z₁ x₂ n) (hm₂ : IsEdgeMatching g R x₁ z₁ n)
    (hm₃ : IsEdgeMatching g R x₂ z₂ n)
    {a b u v : ℕ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hbT : b ≤ T)
    (ha : ((c a).1 ∩ R).card ≤ 6 * M) (hb : ((c b).1 ∩ R).card ≤ 6 * M)
    (hsp : ∀ t, u ≤ t → t ≤ v → 3 * M ≤ ((c t).1 ∩ R).card)
    (hz : 24 * M < (indicesPebbledDuring c u v z (range (n + n))).card) :
    ∃ a' b', a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ IsHeavyWindow c R x (n + n) (2 * M) a' b' := by
  obtain ⟨σ, τ, h1, h2, h3, h4, h5, h6, h7, -⟩ := exists_window_of_le
    (f := fun t => ((c t).1 ∩ R).card) (hc.card_inter R) hau huv hvb hbT ha hb hsp
  have hz' := card_indicesPebbledDuring_le (c := c) (z := z) (I := range (n + n)) h2 h3
  have e0 := card_indicesPebbledDuring_range_add (c := c) σ τ n z
  have e1 : (range n).card ≤ (indicesPebbledDuring c σ τ z₂ (range n)).card + 6 * M + 6 * M := by
    by_cases hl : 6 * M + 6 * M < (indicesPebbledDuring c σ τ z (range n)).card
    · exact hc.card_le_of_isLinked h₃ (h4.trans hbT) h5 h6 hl
    · exact hc.card_le_of_isLinked h₄ (h4.trans hbT) h5 h6 (by omega)
  have e2 := hc.card_le_of_isEdgeMatching hm₃ (a := σ) (h4.trans hbT)
  rw [card_range] at e1
  exact exists_heavy_window_of_isEdgeMatching hc hn h₁ h₂ hm₁ hm₂ h1 (h2.trans (huv.trans h3))
    h4 hbT ha hb (fun t ht1 ht2 => by
      have := h7 t ht1 ht2
      omega) (by omega)

theorem hasHeavyWindow_of_halves (hc : IsPebbling g s c T) {R R₁ R₂ : Finset ℕ}
    {x z x₁ z₁ x₂ z₂ : ℕ → ℕ} {n M : ℕ} (hM : 0 < M) (hn : 172 * M ≤ n)
    (h₁ : IsLinked g.parents R x (range n) x₁ (range n))
    (h₂ : IsLinked g.parents R (fun j => x (n + j)) (range n) x₁ (range n))
    (h₃ : IsLinked g.parents R z₂ (range n) z (range n))
    (h₄ : IsLinked g.parents R z₂ (range n) (fun j => z (n + j)) (range n))
    (hm₁ : IsEdgeMatching g R z₁ x₂ n) (hm₂ : IsEdgeMatching g R x₁ z₁ n)
    (hm₃ : IsEdgeMatching g R x₂ z₂ n) (hR₁ : R₁ ⊆ R) (hR₂ : R₂ ⊆ R) (hd : Disjoint R₁ R₂)
    (ih₁ : HasHeavyWindow c T R₁ x₁ z₁ n M) (ih₂ : HasHeavyWindow c T R₂ x₂ z₂ n M) :
    HasHeavyWindow c T R x z (n + n) (2 * M) := by
  intro a b _ hbT ha hb hz
  by_contra hne
  have l3 : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      24 * M + 1 ≤ (indicesPebbledDuring c u v z (range (n + n))).card →
      ∃ t, u ≤ t ∧ t ≤ v ∧ ((c t).1 ∩ R).card < 3 * M := by
    intro u v h1 h2 h3 h4
    by_contra hno
    push Not at hno
    exact hne (exists_heavy_window_of_card_sinks hc hM hn h₁ h₂ h₃ h₄ hm₁ hm₂ hm₃ h1 h2 h3 hbT
      (by omega) (by omega) hno (by omega))
  have l2 : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      36 * M + 1 ≤ (indicesPebbledDuring c u v x₂ (range n)).card →
      ∃ t, u ≤ t ∧ t ≤ v ∧ ((c t).1 ∩ R).card < 3 * M := by
    intro u v h1 h2 h3 h4
    by_contra hno
    push Not at hno
    exact hne (exists_heavy_window_of_isEdgeMatching hc hn h₁ h₂ hm₁ hm₂ h1 h2 h3 hbT
      (by omega) (by omega) hno (by omega))
  have l1 : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      12 * M + 1 ≤ (indicesPebbledDuring c u v x₁ (range n)).card →
      ∃ t, u ≤ t ∧ t ≤ v ∧ ((c t).1 ∩ R).card < 3 * M := by
    intro u v h1 h2 h3 h4
    by_contra hno
    push Not at hno
    exact hne (exists_heavy_window_of_isLinked hc hn h₁ h₂ h1 h2 h3 hbT
      (by omega) (by omega) hno (by omega))
  obtain ⟨σ₁, τ₁, a1, b1, c1, d1, e1, f1⟩ := exists_window_card_lt
    (f := fun t => ((c t).1 ∩ R).card) (m := 24 * M + 1) (by omega) (by omega) l3
  have s1 := card_indicesPebbledDuring_range_add (c := c) σ₁ τ₁ n z
  have g1 : (range n).card ≤ (indicesPebbledDuring c σ₁ τ₁ z₂ (range n)).card + 3 * M + 3 * M := by
    by_cases hl : 3 * M + 3 * M < (indicesPebbledDuring c σ₁ τ₁ z (range n)).card
    · exact hc.card_le_of_isLinked h₃ (a := σ₁) (b := τ₁) (p := 3 * M) (q := 3 * M) (c1.trans hbT)
        (by omega) (by omega) hl
    · exact hc.card_le_of_isLinked h₄ (a := σ₁) (b := τ₁) (p := 3 * M) (q := 3 * M) (c1.trans hbT)
        (by omega) (by omega) (by omega)
  rw [card_range] at g1
  have r1 := card_le_card (inter_subset_inter_left hR₁ : (c σ₁).1 ∩ R₁ ⊆ (c σ₁).1 ∩ R)
  have r2 := card_le_card (inter_subset_inter_left hR₂ : (c σ₁).1 ∩ R₂ ⊆ (c σ₁).1 ∩ R)
  have r3 := card_le_card (inter_subset_inter_left hR₂ : (c τ₁).1 ∩ R₂ ⊆ (c τ₁).1 ∩ R)
  obtain ⟨σ₂, τ₂, a2, b2, c2, hsp₂, h2⟩ := ih₂ σ₁ τ₁ b1 (c1.trans hbT) (by omega) (by omega)
    (by omega)
  obtain ⟨σ₃, τ₃, a3, b3, c3, d3, e3, f3⟩ := exists_window_card_lt
    (f := fun t => ((c t).1 ∩ R).card) (a := σ₂) (b := τ₂) (z := x₂) (I := range n)
    (m := 36 * M + 1) (by omega) (by omega)
    (fun u v h1 h2 h3 h4 => l2 u v (by omega) h2 (by omega) h4)
  have t3 := hc.card_le_of_isEdgeMatching hm₁ (a := σ₃) (b := τ₃) (by omega)
  have r4 := card_le_card (inter_subset_inter_left hR₁ : (c σ₃).1 ∩ R₁ ⊆ (c σ₃).1 ∩ R)
  have r5 := card_le_card (inter_subset_inter_left hR₁ : (c τ₃).1 ∩ R₁ ⊆ (c τ₃).1 ∩ R)
  obtain ⟨σ₄, τ₄, a4, b4, c4, hsp₁, h4⟩ := ih₁ σ₃ τ₃ b3 (by omega) (by omega) (by omega)
    (by omega)
  obtain ⟨σ₅, τ₅, a5, b5, c5, d5, e5, f5⟩ := exists_window_card_lt
    (f := fun t => ((c t).1 ∩ R).card) (a := σ₄) (b := τ₄) (z := x₁) (I := range n)
    (m := 12 * M + 1) (by omega) (by omega)
    (fun u v h1 h2 h3 h4 => l1 u v (by omega) h2 (by omega) h4)
  have k1 := hc.card_le_of_isLinked h₁ (a := σ₅) (b := τ₅) (p := 3 * M) (q := 3 * M) (by omega)
    (by omega) (by omega) (by omega)
  have k2 := hc.card_le_of_isLinked h₂ (a := σ₅) (b := τ₅) (p := 3 * M) (q := 3 * M) (by omega)
    (by omega) (by omega) (by omega)
  rw [card_range] at k1 k2
  have k3 := card_indicesPebbledDuring_range_add (c := c) σ₅ τ₅ n x
  refine hne ⟨σ₅, τ₅, by omega, b5, by omega, fun t ht1 ht2 => ?_, by omega⟩
  have := hsp₁ t (by omega) (by omega)
  have := hsp₂ t (by omega) (by omega)
  have := card_inter_add_card_inter_le hR₁ hR₂ hd (c t).1
  omega

theorem hasHeavyWindow_of_isLinked (hc : IsPebbling g s c T) {R : Finset ℕ} {x z : ℕ → ℕ}
    {n : ℕ} (hn : 166 ≤ n) (h : IsLinked g.parents R x (range n) z (range n))
    (hx : ∀ j < n, x j ∈ R) (hz : ∀ j < n, z j ∈ R) : HasHeavyWindow c T R x z n 1 := by
  intro a b _ hbT ha hb hcount
  by_cases hs : ∃ u v, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ (∀ t, u ≤ t → t ≤ v → 1 ≤ ((c t).1 ∩ R).card) ∧
      6 < (indicesPebbledDuring c u v z (range n)).card
  · obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := hs
    obtain ⟨σ, τ, k1, k2, k3, k4, k5, k6, k7, -⟩ := exists_window_of_le
      (f := fun t => ((c t).1 ∩ R).card) (hc.card_inter R) h1 h2 h3 hbT ha hb h4
    have := card_indicesPebbledDuring_le (c := c) (z := z) (I := range n) k2 k3
    have e := hc.card_le_of_isLinked h (k4.trans hbT) k5 k6 (by omega)
    rw [card_range] at e
    refine ⟨σ, τ, k1, k2.trans (h2.trans k3), k4, fun t ht1 ht2 => ?_, by omega⟩
    have := k7 t ht1 ht2
    omega
  push Not at hs
  obtain ⟨σ, τ, h1, h2, h3, h4, h5, h6⟩ := exists_window_card_lt
    (f := fun t => ((c t).1 ∩ R).card) (c := c) (a := a) (b := b) (z := z) (I := range n)
    (m := 7) (L := 1) (by omega) (by omega)
    (fun u v k1 k2 k3 k4 => by
      by_contra hno
      push Not at hno
      have := hs u v k1 k2 k3 hno
      omega)
  obtain ⟨j, hj⟩ : (indicesPebbledDuring c σ τ z (range n)).Nonempty := card_pos.mp (by omega)
  obtain ⟨hj, t, ht1, ht2, ht3⟩ := mem_indicesPebbledDuring.mp hj
  have hspt : 0 < ((c t).1 ∩ R).card :=
    card_pos.mpr ⟨_, mem_inter.mpr ⟨ht3, hz j (mem_range.mp hj)⟩⟩
  obtain ⟨σ', τ', g1, g2, g3, g4, g5, g6, -, g8⟩ := exists_window_of_le
    (f := fun t => ((c t).1 ∩ R).card) (L := 0) (m := 1) (hc.card_inter R) ht1 le_rfl ht2
    (h3.trans hbT) (by omega) (by omega) (fun t' k1 k2 => by
      rw [show t' = t by omega]
      exact hspt)
  have n1 : σ' ≠ t := fun e => by subst e; omega
  have n2 : τ' ≠ t := fun e => by subst e; omega
  have hle := hc.card_le_of_isLinked h (p := 0) (q := 0) (g4.trans (h3.trans hbT)) g5 g6
    (card_pos.mpr ⟨j, mem_indicesPebbledDuring.mpr ⟨hj, t, g2, g3, ht3⟩⟩)
  rw [card_range] at hle
  have shift : indicesPebbledDuring c σ' τ' x (range n) ⊆
      indicesPebbledDuring c (σ' + 1) (τ' - 1) x (range n) := by
    intro i hi
    obtain ⟨hi, t', k1, k2, k3⟩ := mem_indicesPebbledDuring.mp hi
    have hiR := hx i (mem_range.mp hi)
    have := card_pos.mpr ⟨x i, mem_inter.mpr ⟨k3, hiR⟩⟩
    have m1 : t' ≠ σ' := fun e => by subst e; omega
    have m2 : t' ≠ τ' := fun e => by subst e; omega
    exact mem_indicesPebbledDuring.mpr ⟨hi, t', by omega, by omega, k3⟩
  refine ⟨σ' + 1, τ' - 1, by omega, by omega, by omega, fun t' k1 k2 => ?_, ?_⟩
  · have := g8 t' (by omega) (by omega)
    omega
  · have := card_le_card shift
    omega

end P0002
