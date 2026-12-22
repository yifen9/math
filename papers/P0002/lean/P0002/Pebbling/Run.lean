module

public import P0002.Corollaries

@[expose] public section

namespace P0002

open Finset B0006.Statements

def IsPebbling (g : Graph) (s : ℕ) (c : ℕ → Finset ℕ × Finset ℕ) (T : ℕ) : Prop :=
  (∀ i < T, Step g s (c i) (c (i + 1))) ∧ ∀ i ≤ T, (c i).2 ⊆ (c i).1

def PebbledDuring (c : ℕ → Finset ℕ × Finset ℕ) (a b v : ℕ) : Prop :=
  ∃ t, a ≤ t ∧ t ≤ b ∧ v ∈ (c t).1

open Classical in
noncomputable def indicesPebbledDuring (c : ℕ → Finset ℕ × Finset ℕ) (a b : ℕ) (z : ℕ → ℕ)
    (I : Finset ℕ) : Finset ℕ :=
  I.filter fun j => PebbledDuring c a b (z j)

def Reach (par : ℕ → Finset ℕ) (X : Finset ℕ) (x y : ℕ) : Prop :=
  x ∉ X ∧ Relation.ReflTransGen (fun u v => u ∈ par v ∧ v ∉ X) x y

variable {g : Graph} {s T : ℕ} {c : ℕ → Finset ℕ × Finset ℕ}

theorem mem_indicesPebbledDuring {a b j : ℕ} {z : ℕ → ℕ} {I : Finset ℕ} :
    j ∈ indicesPebbledDuring c a b z I ↔ j ∈ I ∧ PebbledDuring c a b (z j) := by
  simp [indicesPebbledDuring]

theorem indicesPebbledDuring_subset {a b a' b' : ℕ} {z : ℕ → ℕ} {I : Finset ℕ} (ha : a' ≤ a)
    (hb : b ≤ b') : indicesPebbledDuring c a b z I ⊆ indicesPebbledDuring c a' b' z I := by
  intro j hj
  obtain ⟨hj, t, h1, h2, h3⟩ := mem_indicesPebbledDuring.mp hj
  exact mem_indicesPebbledDuring.mpr ⟨hj, t, by omega, by omega, h3⟩

theorem card_indicesPebbledDuring_le {a b a' b' : ℕ} {z : ℕ → ℕ} {I : Finset ℕ} (ha : a' ≤ a)
    (hb : b ≤ b') :
    (indicesPebbledDuring c a b z I).card ≤ (indicesPebbledDuring c a' b' z I).card :=
  card_le_card (indicesPebbledDuring_subset ha hb)

theorem indicesPebbledDuring_eq_empty {a b : ℕ} {z : ℕ → ℕ} {I : Finset ℕ} (h : b < a) :
    indicesPebbledDuring c a b z I = ∅ :=
  eq_empty_of_forall_notMem fun j hj => by
    obtain ⟨-, t, h1, h2, -⟩ := mem_indicesPebbledDuring.mp hj
    omega

theorem indicesPebbledDuring_subset_union (a k b : ℕ) (z : ℕ → ℕ) (I : Finset ℕ) :
    indicesPebbledDuring c a b z I ⊆
      indicesPebbledDuring c a k z I ∪ indicesPebbledDuring c (k + 1) b z I := by
  intro j hj
  obtain ⟨hj, t, h1, h2, h3⟩ := mem_indicesPebbledDuring.mp hj
  rcases le_or_gt t k with h | h
  · exact mem_union_left _ (mem_indicesPebbledDuring.mpr ⟨hj, t, h1, h, h3⟩)
  · exact mem_union_right _ (mem_indicesPebbledDuring.mpr ⟨hj, t, h, h2, h3⟩)

theorem exists_lt_not_succ {p : ℕ → Prop} {a t : ℕ} (hat : a ≤ t) (ha : ¬ p a) (ht : p t) :
    ∃ u, a ≤ u ∧ u < t ∧ ¬ p u ∧ p (u + 1) := by
  induction t, hat using Nat.le_induction with
  | base => exact absurd ht ha
  | succ n hn ih =>
    by_cases hp : p n
    · obtain ⟨u, h1, h2, h3, h4⟩ := ih hp
      exact ⟨u, h1, by omega, h3, h4⟩
    · exact ⟨n, hn, by omega, hp, ht⟩

theorem exists_ge_succ_not {p : ℕ → Prop} {t b : ℕ} (htb : t ≤ b) (ht : p t) (hb : ¬ p b) :
    ∃ u, t ≤ u ∧ u < b ∧ p u ∧ ¬ p (u + 1) := by
  induction b, htb using Nat.le_induction with
  | base => exact absurd ht hb
  | succ n hn ih =>
    by_cases hp : p n
    · exact ⟨n, hn, by omega, hp, hb⟩
    · obtain ⟨u, h1, h2, h3, h4⟩ := ih hp
      exact ⟨u, h1, by omega, h3, h4⟩

theorem Step.parents_subset_of_notMem {x y : Finset ℕ × Finset ℕ} (h : Step g s x y) {w : ℕ}
    (hx : w ∈ x.1) (hy : w ∉ y.1) (hb : w ∉ x.2) : g.parents w ⊆ x.1 := by
  cases h with
  | white | black => exact absurd (mem_insert_of_mem hx) hy
  | @removeWhite O B v there white ready =>
    obtain rfl : w = v := by
      by_contra hne
      exact hy (mem_erase.mpr ⟨hne, hx⟩)
    exact ready
  | @removeBlack O B v there =>
    obtain rfl : w = v := by
      by_contra hne
      exact hy (mem_erase.mpr ⟨hne, hx⟩)
    exact absurd there hb

theorem Step.parents_subset_of_mem_black {x y : Finset ℕ × Finset ℕ} (h : Step g s x y) {w : ℕ}
    (hx : w ∉ x.2) (hy : w ∈ y.2) : g.parents w ⊆ x.1 := by
  cases h with
  | white | removeWhite => exact absurd hy hx
  | @black O B v vertex free ready room =>
    obtain rfl : w = v := by
      by_contra hne
      exact hx ((mem_insert.mp hy).resolve_left hne)
    exact ready
  | removeBlack => exact absurd (mem_of_mem_erase hy) hx

theorem card_inter_insert_le (O R : Finset ℕ) (v : ℕ) :
    (insert v O ∩ R).card ≤ (O ∩ R).card + 1 :=
  (card_le_card fun x hx => by
    simp only [mem_inter, mem_insert] at hx ⊢
    tauto).trans (card_insert_le v (O ∩ R))

theorem card_inter_le_insert (O R : Finset ℕ) (v : ℕ) : (O ∩ R).card ≤ (insert v O ∩ R).card :=
  card_le_card (inter_subset_inter_right (subset_insert v O))

theorem card_inter_le_erase (O R : Finset ℕ) (v : ℕ) :
    (O ∩ R).card ≤ (O.erase v ∩ R).card + 1 :=
  (card_le_card (inter_subset_inter_right (insert_erase_subset v O))).trans
    (card_inter_insert_le _ R v)

theorem Step.card_inter {x y : Finset ℕ × Finset ℕ} (h : Step g s x y) (R : Finset ℕ) :
    (y.1 ∩ R).card ≤ (x.1 ∩ R).card + 1 ∧ (x.1 ∩ R).card ≤ (y.1 ∩ R).card + 1 := by
  cases h with
  | white | black =>
    exact ⟨card_inter_insert_le _ R _, Nat.le_succ_of_le (card_inter_le_insert _ R _)⟩
  | removeWhite | removeBlack =>
    exact ⟨Nat.le_succ_of_le (card_le_card (inter_subset_inter_right (erase_subset _ _))),
      card_inter_le_erase _ R _⟩

theorem IsPebbling.card_inter (hc : IsPebbling g s c T) (R : Finset ℕ) :
    ∀ t < T, ((c (t + 1)).1 ∩ R).card ≤ ((c t).1 ∩ R).card + 1 ∧
      ((c t).1 ∩ R).card ≤ ((c (t + 1)).1 ∩ R).card + 1 :=
  fun t ht => (hc.1 t ht).card_inter R

theorem IsPebbling.pebbledDuring_of_mem_parents (hc : IsPebbling g s c T) {a b t u w : ℕ}
    (hat : a ≤ t) (htb : t ≤ b) (hbT : b ≤ T) (ha : w ∉ (c a).1) (hb : w ∉ (c b).1)
    (ht : w ∈ (c t).1) (hu : u ∈ g.parents w) : PebbledDuring c a b u := by
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ := exists_ge_succ_not (p := fun i => w ∈ (c i).1) htb ht hb
  by_cases hB : w ∈ (c r).2
  · obtain ⟨r', h1, h2, h3, h4⟩ := exists_lt_not_succ (p := fun i => w ∈ (c i).2)
      (hat.trans hr1) (fun h => ha (hc.2 a (by omega) h)) hB
    exact ⟨r', h1, by omega, (hc.1 r' (by omega)).parents_subset_of_mem_black h3 h4 hu⟩
  · exact ⟨r, by omega, by omega, (hc.1 r (by omega)).parents_subset_of_notMem hr3 hr4 hB hu⟩

theorem IsPebbling.pebbledDuring_of_reach (hc : IsPebbling g s c T) {a b x y : ℕ}
    (hbT : b ≤ T) (h : Reach g.parents ((c a).1 ∪ (c b).1) x y)
    (hy : PebbledDuring c a b y) : PebbledDuring c a b x := by
  obtain ⟨-, h⟩ := h
  induction h with
  | refl => exact hy
  | tail _ e ih =>
    obtain ⟨t, h1, h2, h3⟩ := hy
    exact ih (hc.pebbledDuring_of_mem_parents h1 h2 hbT (fun h => e.2 (mem_union_left _ h))
      (fun h => e.2 (mem_union_right _ h)) h3 e.1)

theorem Step.invariant {x y : Finset ℕ × Finset ℕ} (h : Step g s x y)
    (hx : x.2 ⊆ x.1 ∧ x.1.card ≤ s) : y.2 ⊆ y.1 ∧ y.1.card ≤ s := by
  cases h with
  | white _ _ room => exact ⟨hx.1.trans (subset_insert _ _), room⟩
  | black _ _ _ room => exact ⟨insert_subset_insert _ hx.1, room⟩
  | @removeWhite O B v there white ready =>
    exact ⟨fun b hb => mem_erase.mpr ⟨fun e => white (e ▸ hb), hx.1 hb⟩,
      card_erase_le.trans hx.2⟩
  | removeBlack => exact ⟨erase_subset_erase _ hx.1, card_erase_le.trans hx.2⟩

theorem isPebbling_of_complete {t : ℕ} (h : Complete g s t) :
    ∃ c : ℕ → Finset ℕ × Finset ℕ, c 0 = (∅, ∅) ∧ c (t + 1) = (∅, ∅) ∧
      IsPebbling g s c (t + 1) ∧ (∀ k ≤ t + 1, (c k).1.card ≤ s) ∧
        ∃ k ≤ t + 1, g.target ∈ (c k).1 := by
  obtain ⟨c, h0, hT, hs, k, hk, ht⟩ := exists_step_seq_of_complete h
  have inv : ∀ k ≤ t + 1, (c k).2 ⊆ (c k).1 ∧ (c k).1.card ≤ s := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [h0]
      simp
    | succ k ih => exact fun hk => (hs k (by omega)).invariant (ih (by omega))
  exact ⟨c, h0, hT, ⟨hs, fun k hk => (inv k hk).1⟩, fun k hk => (inv k hk).2, k, hk, ht⟩

theorem exists_window_of_le {f : ℕ → ℕ} {a u v b L m : ℕ}
    (hf : ∀ t < T, f (t + 1) ≤ f t + 1 ∧ f t ≤ f (t + 1) + 1)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hbT : b ≤ T) (ha : f a ≤ L) (hb : f b ≤ L)
    (hm : ∀ t, u ≤ t → t ≤ v → m ≤ f t) :
    ∃ σ τ, a ≤ σ ∧ σ ≤ u ∧ v ≤ τ ∧ τ ≤ b ∧ f σ ≤ L ∧ f τ ≤ L ∧
      (∀ t, σ ≤ t → t ≤ τ → min m L ≤ f t) ∧ ∀ t, σ < t → t < τ → min m (L + 1) ≤ f t := by
  classical
  have hσP : a ≤ Nat.findGreatest (fun t => a ≤ t ∧ f t ≤ L) u ∧
      f (Nat.findGreatest (fun t => a ≤ t ∧ f t ≤ L) u) ≤ L :=
    Nat.findGreatest_spec (P := fun t => a ≤ t ∧ f t ≤ L) hau ⟨le_rfl, ha⟩
  have hσu := Nat.findGreatest_le (P := fun t => a ≤ t ∧ f t ≤ L) u
  have hσg : ∀ k, Nat.findGreatest (fun t => a ≤ t ∧ f t ≤ L) u < k → k ≤ u → L < f k :=
    fun k h1 h2 => by
      have := Nat.findGreatest_is_greatest (P := fun t => a ≤ t ∧ f t ≤ L) h1 h2
      simp only [not_and, not_le] at this
      exact this (by omega)
  generalize Nat.findGreatest (fun t => a ≤ t ∧ f t ≤ L) u = σ at hσP hσu hσg
  have hex : ∃ t, v ≤ t ∧ f t ≤ L := ⟨b, hvb, hb⟩
  have hτP : v ≤ Nat.find hex ∧ f (Nat.find hex) ≤ L := Nat.find_spec hex
  have hτb : Nat.find hex ≤ b := Nat.find_min' hex ⟨hvb, hb⟩
  have hτg : ∀ k, v ≤ k → k < Nat.find hex → L < f k := fun k h1 h2 => by
    have := Nat.find_min hex h2
    simp only [not_and, not_le] at this
    exact this h1
  generalize Nat.find hex = τ at hτP hτb hτg
  have inner : ∀ t, σ < t → t < τ → min m (L + 1) ≤ f t := by
    intro t h1 h2
    by_cases htu : t ≤ u
    · have := hσg t h1 htu
      omega
    by_cases htv : v ≤ t
    · have := hτg t htv h2
      omega
    have := hm t (by omega) (by omega)
    omega
  refine ⟨σ, τ, hσP.1, hσu, hτP.1, hτb, hσP.2, hτP.2, fun t h1 h2 => ?_, inner⟩
  rcases h1.lt_or_eq with h1 | rfl
  · rcases h2.lt_or_eq with h2 | rfl
    · have := inner t h1 h2
      omega
    · rcases hτP.1.lt_or_eq with h3 | h3
      · have := hτg (t - 1) (by omega) (by omega)
        have := (hf (t - 1) (by omega)).2
        rw [Nat.sub_add_cancel (by omega)] at this
        omega
      · have := hm t (by omega) h3.ge
        omega
  · rcases hσu.lt_or_eq with h3 | h3
    · have := hσg (σ + 1) (by omega) h3
      have := (hf σ (by omega)).1
      omega
    · have := hm σ h3.ge (by omega)
      omega

theorem exists_window_card_lt {f : ℕ → ℕ} {z : ℕ → ℕ} {I : Finset ℕ} {a b m L : ℕ}
    (hm : 0 < m) (hab : 2 * m ≤ (indicesPebbledDuring c a b z I).card)
    (hlow : ∀ u v, a ≤ u → u ≤ v → v ≤ b → m ≤ (indicesPebbledDuring c u v z I).card →
      ∃ t, u ≤ t ∧ t ≤ v ∧ f t < L) :
    ∃ σ τ, a ≤ σ ∧ σ ≤ τ ∧ τ ≤ b ∧ f σ < L ∧ f τ < L ∧
      (indicesPebbledDuring c a b z I).card < (indicesPebbledDuring c σ τ z I).card + 2 * m := by
  classical
  have hab' : a ≤ b := by
    by_contra h
    rw [indicesPebbledDuring_eq_empty (by omega)] at hab
    simp at hab
    omega
  have hex : ∃ t, m ≤ (indicesPebbledDuring c a t z I).card := ⟨b, by omega⟩
  have h1 := Nat.find_spec hex
  have h1b : Nat.find hex ≤ b := Nat.find_min' hex (by omega)
  have h1min : ∀ k < Nat.find hex, (indicesPebbledDuring c a k z I).card < m := fun k hk =>
    not_le.mp (Nat.find_min hex hk)
  generalize Nat.find hex = t₁ at h1 h1b h1min
  have h1a : a ≤ t₁ := by
    by_contra h
    rw [indicesPebbledDuring_eq_empty (by omega)] at h1
    simp at h1
    omega
  obtain ⟨σ, hσ1, hσ2, hσ⟩ := hlow a t₁ le_rfl h1a h1b h1
  have h2 : m ≤ (indicesPebbledDuring c (Nat.findGreatest
      (fun t => m ≤ (indicesPebbledDuring c t b z I).card) b) b z I).card :=
    Nat.findGreatest_spec (P := fun t => m ≤ (indicesPebbledDuring c t b z I).card) hab'
      (by omega)
  have h2a : a ≤ Nat.findGreatest (fun t => m ≤ (indicesPebbledDuring c t b z I).card) b :=
    Nat.le_findGreatest hab' (by omega)
  have h2b := Nat.findGreatest_le (P := fun t => m ≤ (indicesPebbledDuring c t b z I).card) b
  have h2max : ∀ k, Nat.findGreatest (fun t => m ≤ (indicesPebbledDuring c t b z I).card) b < k →
      k ≤ b → (indicesPebbledDuring c k b z I).card < m := fun k hk hkb =>
    not_le.mp (Nat.findGreatest_is_greatest
      (P := fun t => m ≤ (indicesPebbledDuring c t b z I).card) hk hkb)
  generalize Nat.findGreatest (fun t => m ≤ (indicesPebbledDuring c t b z I).card) b = t₂
    at h2 h2a h2b h2max
  obtain ⟨τ, hτ1, hτ2, hτ⟩ := hlow t₂ b h2a h2b le_rfl h2
  have left : (indicesPebbledDuring c a b z I).card ≤
      (indicesPebbledDuring c σ b z I).card + (m - 1) := by
    rcases hσ1.lt_or_eq with h | rfl
    · have e := indicesPebbledDuring_subset_union (c := c) a (σ - 1) b z I
      rw [Nat.sub_add_cancel (by omega)] at e
      have := (card_le_card e).trans (card_union_le _ _)
      have := h1min (σ - 1) (by omega)
      omega
    · omega
  have right : (indicesPebbledDuring c σ b z I).card ≤
      (indicesPebbledDuring c σ τ z I).card + (m - 1) := by
    rcases hτ2.lt_or_eq with h | rfl
    · have := (card_le_card (indicesPebbledDuring_subset_union (c := c) σ τ b z I)).trans
        (card_union_le _ _)
      have := h2max (τ + 1) (by omega) (by omega)
      omega
    · omega
  have hστ : σ ≤ τ := by
    by_contra h
    rw [indicesPebbledDuring_eq_empty (a := σ) (b := τ) (by omega)] at right
    simp at right
    omega
  exact ⟨σ, τ, hσ1, hστ, hτ2, hσ, hτ, by omega⟩

end P0002
