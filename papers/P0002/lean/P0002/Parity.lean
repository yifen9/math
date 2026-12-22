module

public import P0002.Theorems
public import Mathlib.Tactic.Ring

@[expose] public section

namespace P0002

open Finset B0006 B0006.Statements

def minterm (b T : Finset ℕ) : Term := b.image fun i => (i, decide (i ∈ T))

def parityDNF (b : Finset ℕ) (p : Bool) : Formula :=
  (b.powerset.filter fun T => decide (T.card % 2 = 1) = p).image (minterm b)

def Derivable (Q : BlockCNF) (K s w c : ℕ) (X : Formula) : Prop :=
  ∀ H l, H.card + w ≤ s → Built Q K s H l Syntactic → Built Q K s (insert X H) (l + c) Syntactic

variable {Q : BlockCNF} {K s w c l : ℕ} {H : Family} {X : Formula}

theorem minterm_image_opposite (b T : Finset ℕ) : (minterm b T).image opposite = exclude b T := by
  rw [minterm, image_image]
  rfl

theorem minterm_insert (x : ℕ) (b T : Finset ℕ) :
    minterm (insert x b) T = insert (x, decide (x ∈ T)) (minterm b T) :=
  image_insert ..

theorem minterm_insert_of_notMem {x : ℕ} {b : Finset ℕ} (hx : x ∉ b) (T : Finset ℕ) :
    minterm b (insert x T) = minterm b T :=
  image_congr fun i hi => by
    simp [show i ≠ x from fun e => hx (e ▸ mem_coe.mp hi)]

theorem parityDNF_insert {x : ℕ} {b : Finset ℕ} (hx : x ∉ b) (p : Bool) :
    parityDNF (insert x b) p =
      (parityDNF b p).image (insert (x, false)) ∪ (parityDNF b (!p)).image (insert (x, true)) := by
  have notin : ∀ T ∈ b.powerset, x ∉ T := fun T hT h => hx (mem_powerset.mp hT h)
  have flip : b.powerset.filter (fun T => decide ((insert x T).card % 2 = 1) = p) =
      b.powerset.filter (fun T => decide (T.card % 2 = 1) = !p) := filter_congr fun T hT => by
    rw [card_insert_of_notMem (notin T hT)]
    cases p <;> simp <;> omega
  simp only [parityDNF, powerset_insert, filter_union, image_union, filter_image, image_image, flip]
  congr 1 <;> refine image_congr fun T hT => ?_ <;>
    simp [minterm_insert, minterm_insert_of_notMem hx, notin T (mem_filter.mp (mem_coe.mp hT)).1]

theorem parityDNF_singleton (x : ℕ) (p : Bool) : parityDNF {x} p = {{(x, p)}} := by
  have e := parityDNF_insert (notMem_empty x) p
  rw [insert_empty] at e
  rw [e]
  cases p <;> simp [parityDNF, minterm, filter_singleton]

theorem card_le_of_mem_parityDNF {b : Finset ℕ} {p : Bool} {t : Term} (ht : t ∈ parityDNF b p) :
    t.card ≤ b.card := by
  obtain ⟨T, -, rfl⟩ := mem_image.mp ht
  exact card_image_le

theorem card_parityDNF_le (b : Finset ℕ) (p : Bool) : (parityDNF b p).card ≤ 2 ^ b.card :=
  card_image_le.trans ((card_filter_le _ _).trans (card_powerset b).le)

theorem asDNF_insert_union (x : Literal) (A : Clause) (C : Formula) :
    asDNF (insert x A) ∪ C = asDNF A ∪ insert {x} C := by
  simp only [asDNF, image_insert, insert_union, union_insert]

theorem Built.extend (h : Built Q K s H l Syntactic) (ok : X ∈ Q.image asDNF ∨ Syntactic H X)
    (wide : ∀ t ∈ X, t.card ≤ K) (room : H.card + 1 ≤ s) :
    Built Q K s (insert X H) (l + 1) Syntactic := by
  obtain ⟨d, t, run, le⟩ := h
  have v : Within K s (insert X H) := ⟨(card_insert_le X H).trans room, fun Y hY => by
    rcases mem_insert.mp hY with rfl | hY
    exacts [wide, run.last.2 Y hY]⟩
  rcases ok with ax | r
  · exact ⟨_, _, run.next (.load ax) v, by omega⟩
  · exact ⟨_, _, run.next (.infer r) v, by omega⟩

theorem Built.narrow (h : Built Q K s H l Syntactic) : ∀ Y ∈ H, ∀ t ∈ Y, t.card ≤ K := by
  obtain ⟨_, _, run, _⟩ := h
  exact run.last.2

theorem Derivable.mono {w' c' : ℕ} (h : Derivable Q K s w c X) (hw : w ≤ w') (hc : c ≤ c') :
    Derivable Q K s w' c' X :=
  fun H l room b => (h H l (by omega) b).mono (by omega)

theorem derivable_of_mem (ax : X ∈ Q.image asDNF) (wide : ∀ t ∈ X, t.card ≤ K) :
    Derivable Q K s 1 1 X :=
  fun _ _ room b => Built.extend b (.inl ax) wide room

theorem Built.distribute {y : Literal} {R N : Formula} (W : Formula)
    (h : Built Q K s (insert (W ∪ N) H) l Syntactic) (hy : insert {y} R ∈ H) (hR : R ⊆ N)
    (wide : ∀ t ∈ W, (insert y t).card ≤ K) (room : H.card + 3 ≤ s) :
    Built Q K s (insert (W.image (insert y) ∪ N) H) (l + 2 * W.card) Syntactic := by
  induction W using Finset.induction_on generalizing N l with
  | empty => simpa using h
  | @insert a W fresh ih =>
    rw [insert_union, ← union_insert] at h
    have h1 := ih (N := insert a N) (l := l) h (hR.trans (subset_insert a N))
      fun t ht => wide t (mem_insert_of_mem ht)
    rw [union_insert] at h1
    have n1 := Built.narrow h1
    have yK : ({y} : Term).card ≤ K := n1 _ (mem_insert_of_mem hy) _ (mem_insert_self _ _)
    have wA : ∀ t ∈ W.image (insert y) ∪ N, t.card ≤ K := fun t ht =>
      n1 _ (mem_insert_self _ _) t (mem_insert_of_mem ht)
    have c1 := card_insert_le (insert a (W.image (insert y) ∪ N)) H
    have h2 := Built.extend h1 (X := insert {y} (W.image (insert y) ∪ N))
      (.inr (.weaken (mem_insert_of_mem hy)
        (insert_subset_insert _ (hR.trans subset_union_right))))
      (fun t ht => by
        rcases mem_insert.mp ht with rfl | ht
        exacts [yK, wA t ht])
      (by omega)
    have c2 := card_insert_le (insert {y} (W.image (insert y) ∪ N))
      (insert (insert a (W.image (insert y) ∪ N)) H)
    have ay : a ∪ {y} = insert y a := by rw [union_comm, ← insert_eq]
    have h3 := Built.extend h2 (X := insert (a ∪ {y}) (W.image (insert y) ∪ N))
      (.inr (.introAnd (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _)))
      (fun t ht => by
        rcases mem_insert.mp ht with rfl | ht
        · rw [ay]; exact wide a (mem_insert_self a W)
        · exact wA t ht)
      (by omega)
    have e : (insert a W).image (insert y) ∪ N = insert (a ∪ {y}) (W.image (insert y) ∪ N) := by
      rw [image_insert, insert_union, ay]
    rw [e, card_insert_of_notMem fresh]
    exact (Built.erase h3 (by intro t; simp only [mem_insert]; tauto)).mono (by omega)

theorem Built.cut_terms {N C : Formula} (W : Formula) (hC : C ⊆ N)
    (h : Built Q K s (insert (W ∪ N) H) l Syntactic)
    (prem : ∀ a ∈ W, Derivable Q K s w c (asDNF (a.image opposite) ∪ C))
    (room : H.card + w + 3 ≤ s) :
    Built Q K s (insert N H) (l + W.card * (c + 1)) Syntactic := by
  induction W using Finset.induction_on generalizing N l with
  | empty => simpa using h
  | @insert a W fresh ih =>
    rw [insert_union, ← union_insert] at h
    have h1 := ih (N := insert a N) (l := l) (hC.trans (subset_insert a N)) h
      fun b hb => prem b (mem_insert_of_mem hb)
    have c1 := card_insert_le (insert a N) H
    have h2 := prem a (mem_insert_self a W) _ _ (by omega) h1
    have c2 := card_insert_le (asDNF (a.image opposite) ∪ C) (insert (insert a N) H)
    have r : Syntactic (insert (asDNF (a.image opposite) ∪ C) (insert (insert a N) H)) (N ∪ C) :=
      .cut (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _)
    rw [union_eq_left.mpr hC] at r
    have h3 := Built.extend h2 (.inr r)
      (fun t ht => Built.narrow h1 _ (mem_insert_self _ _) t (mem_insert_of_mem ht)) (by omega)
    rw [card_insert_of_notMem fresh]
    exact (Built.erase h3 (by intro t; simp only [mem_insert]; tauto)).mono (le_of_eq (by ring))

theorem exists_derivable_parityDNF (n w c : ℕ) : ∃ w' c', ∀ {Q : BlockCNF} {K s : ℕ}
    (b : Finset ℕ) (p : Bool) (C : Formula), b.card = n + 1 → b.card ≤ K →
    (∀ t ∈ C, t.card ≤ K) →
    (∀ σ ∈ parityDNF b (!p), Derivable Q K s w c (asDNF (σ.image opposite) ∪ C)) →
    Derivable Q K s w' c' (parityDNF b p ∪ C) := by
  induction n with
  | zero =>
    refine ⟨w, c, fun b p C hb _ _ prem => ?_⟩
    obtain ⟨x, rfl⟩ := card_eq_one.mp hb
    have h := prem {(x, !p)} (by rw [parityDNF_singleton]; exact mem_singleton_self _)
    simpa [parityDNF_singleton, asDNF, opposite] using h
  | succ n ih =>
    obtain ⟨w₁, c₁, ih⟩ := ih
    refine ⟨w₁ + w + 5, 2 * c₁ + 2 ^ (n + 1) * (c + 5) + 2,
      fun {Q K s} b p C hb hK wC prem H l room h0 => ?_⟩
    obtain ⟨x, b₀, hx, rfl, hb₀⟩ := card_eq_succ.mp hb
    rw [card_insert_of_notMem hx] at hK
    have w0 : ∀ q, ∀ t ∈ parityDNF b₀ q, t.card ≤ K := fun q t ht =>
      (card_le_of_mem_parityDNF ht).trans (by omega)
    have w1 : ∀ q y, ∀ t ∈ parityDNF b₀ q, (insert y t).card ≤ K := fun q y t ht =>
      (card_insert_le y t).trans (by have := card_le_of_mem_parityDNF ht; omega)
    have wy : ∀ y : Literal, ({y} : Term).card ≤ K := fun y => by rw [card_singleton]; omega
    have wAll : ∀ t, t ∈ parityDNF b₀ p ∨ t ∈ parityDNF b₀ (!p) ∨ t ∈ C ∨ t = {(x, false)} ∨
        t = {(x, true)} ∨ t ∈ (parityDNF b₀ p).image (insert (x, false)) ∨
        t ∈ (parityDNF b₀ (!p)).image (insert (x, true)) → t.card ≤ K := by
      rintro t (ht | ht | ht | rfl | rfl | ht | ht)
      · exact w0 _ t ht
      · exact w0 _ t ht
      · exact wC t ht
      · exact wy _
      · exact wy _
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
        exact w1 _ _ u hu
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
        exact w1 _ _ u hu
    have wIns : ∀ y : Literal, ∀ t ∈ insert {y} C, t.card ≤ K := fun y t ht => by
      rcases mem_insert.mp ht with rfl | ht
      exacts [wy y, wC t ht]
    have pT : ∀ σ ∈ parityDNF b₀ p,
        Derivable Q K s w c (asDNF (σ.image opposite) ∪ insert {(x, false)} C) := by
      intro σ hσ
      have h := prem (insert (x, true) σ) (by
        rw [parityDNF_insert hx]
        exact mem_union_right _ (mem_image_of_mem _ (by rwa [Bool.not_not])))
      rwa [image_insert, asDNF_insert_union] at h
    have pF : ∀ σ ∈ parityDNF b₀ (!p),
        Derivable Q K s w c (asDNF (σ.image opposite) ∪ insert {(x, true)} C) := by
      intro σ hσ
      have h := prem (insert (x, false) σ) (by
        rw [parityDNF_insert hx]
        exact mem_union_left _ (mem_image_of_mem _ hσ))
      rwa [image_insert, asDNF_insert_union] at h
    have h1 := ih b₀ (!p) (insert {(x, false)} C) hb₀ (by omega) (wIns _)
      (by simpa only [Bool.not_not] using pT) H l (by omega) h0
    rw [union_insert] at h1
    have c1 := card_insert_le (insert {(x, false)} (parityDNF b₀ (!p) ∪ C)) H
    have h2 := ih b₀ p (insert {(x, true)} C) hb₀ (by omega) (wIns _) pF _ _ (by omega) h1
    rw [union_insert] at h2
    have c2 := card_insert_le (insert {(x, true)} (parityDNF b₀ p ∪ C))
      (insert (insert {(x, false)} (parityDNF b₀ (!p) ∪ C)) H)
    have h3 := Built.extend h2
      (X := parityDNF b₀ (!p) ∪ insert {(x, false)} (parityDNF b₀ p ∪ C))
      (.inr (.weaken (mem_insert_of_mem (mem_insert_self _ _))
        (by intro t; simp only [mem_union, mem_insert]; tauto)))
      (fun t ht => wAll t (by simp only [mem_union, mem_insert] at ht; tauto)) (by omega)
    have c3 := card_insert_le (insert {(x, true)} (parityDNF b₀ p ∪ C)) H
    have h4 := Built.distribute (y := (x, true)) (R := parityDNF b₀ p ∪ C) (parityDNF b₀ (!p))
      (Built.erase h3 (E := insert (parityDNF b₀ (!p) ∪ insert {(x, false)} (parityDNF b₀ p ∪ C))
        (insert (insert {(x, true)} (parityDNF b₀ p ∪ C)) H))
        (by intro t; simp only [mem_insert]; tauto))
      (mem_insert_self _ _) (subset_insert _ _) (fun t ht => w1 _ _ t ht) (by omega)
    have eo : asDNF (({(x, true)} : Term).image opposite) = {{(x, false)}} := by
      simp [asDNF, opposite]
    have eZ : (parityDNF b₀ (!p)).image (insert (x, true)) ∪
        insert {(x, false)} (parityDNF b₀ p ∪ C) =
        asDNF (({(x, true)} : Term).image opposite) ∪
          ((parityDNF b₀ (!p)).image (insert (x, true)) ∪ (parityDNF b₀ p ∪ C)) := by
      rw [eo, union_insert, insert_eq]
    rw [eZ] at h4
    have c4 := card_insert_le (asDNF (({(x, true)} : Term).image opposite) ∪
      ((parityDNF b₀ (!p)).image (insert (x, true)) ∪ (parityDNF b₀ p ∪ C)))
      (insert (insert {(x, true)} (parityDNF b₀ p ∪ C)) H)
    have h5 := Built.extend h4
      (X := parityDNF b₀ p ∪ ((parityDNF b₀ (!p)).image (insert (x, true)) ∪ C))
      (.inr (by
        rw [show parityDNF b₀ p ∪ ((parityDNF b₀ (!p)).image (insert (x, true)) ∪ C) =
          (parityDNF b₀ p ∪ C) ∪
            ((parityDNF b₀ (!p)).image (insert (x, true)) ∪ (parityDNF b₀ p ∪ C)) by
          ext; simp only [mem_union]; tauto]
        exact .cut (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _)))
      (fun t ht => wAll t (by simp only [mem_union] at ht; tauto)) (by omega)
    have eZ2 : asDNF (({(x, true)} : Term).image opposite) ∪
        ((parityDNF b₀ (!p)).image (insert (x, true)) ∪ (parityDNF b₀ p ∪ C)) =
        parityDNF b₀ p ∪ ((parityDNF b₀ (!p)).image (insert (x, true)) ∪
          insert {(x, false)} C) := by
      rw [eo]
      ext t
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
    rw [eZ2] at h5
    have c5 := card_insert_le
      (parityDNF b₀ p ∪ ((parityDNF b₀ (!p)).image (insert (x, true)) ∪ C)) H
    have h6 := Built.cut_terms (parityDNF b₀ p) (C := insert {(x, false)} C) subset_union_right
      (Built.erase h5 (E := insert (parityDNF b₀ p ∪ ((parityDNF b₀ (!p)).image (insert (x, true)) ∪
          insert {(x, false)} C))
        (insert (parityDNF b₀ p ∪ ((parityDNF b₀ (!p)).image (insert (x, true)) ∪ C)) H))
        (by intro t; simp only [mem_insert]; tauto))
      pT (by omega)
    rw [union_insert] at h6
    have c6 := card_insert_le
      (insert {(x, false)} ((parityDNF b₀ (!p)).image (insert (x, true)) ∪ C)) H
    have h7 := Built.distribute (y := (x, false))
      (R := (parityDNF b₀ (!p)).image (insert (x, true)) ∪ C) (parityDNF b₀ p)
      (Built.erase h6
        (E := insert (parityDNF b₀ p ∪ ((parityDNF b₀ (!p)).image (insert (x, true)) ∪ C))
          (insert (insert {(x, false)} ((parityDNF b₀ (!p)).image (insert (x, true)) ∪ C)) H))
        (by intro t; simp only [mem_insert]; tauto))
      (mem_insert_self _ _) subset_rfl (fun t ht => w1 _ _ t ht) (by omega)
    have hF₀ := card_parityDNF_le b₀ p
    have hF₁ := card_parityDNF_le b₀ (!p)
    rw [hb₀] at hF₀ hF₁
    have m := Nat.mul_le_mul_right (c + 1) hF₀
    have e : 2 ^ (n + 1) * (c + 5) = 2 ^ (n + 1) * (c + 1) + 4 * 2 ^ (n + 1) := by ring
    rw [parityDNF_insert hx, union_assoc]
    exact (Built.erase h7 (insert_subset_insert _ (subset_insert _ _))).mono (by omega)

end P0002
