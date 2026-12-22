module

public import P0002.Pebbling.Run

@[expose] public section

namespace P0002

open Finset B0006.Statements

def IsPath (par : ℕ → Finset ℕ) (p : ℕ → ℕ) (ℓ : ℕ) : Prop :=
  ∀ k < ℓ, p k ∈ par (p (k + 1))

def Superconcentrator (par : ℕ → Finset ℕ) (W : Finset ℕ) (x y : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ I ⊆ range n, ∀ J ⊆ range n, I.card = J.card →
    ∃ (f ℓ : ℕ → ℕ) (p : ℕ → ℕ → ℕ), (∀ i ∈ I, f i ∈ J ∧ p i 0 = x i ∧ p i (ℓ i) = y (f i) ∧
      IsPath par (p i) (ℓ i) ∧ ∀ k ≤ ℓ i, p i k ∈ W) ∧
      ∀ i ∈ I, ∀ i' ∈ I, ∀ k ≤ ℓ i, ∀ k' ≤ ℓ i', p i k = p i' k' → i = i'

def IsLinked (par : ℕ → Finset ℕ) (W : Finset ℕ) (x : ℕ → ℕ) (I : Finset ℕ) (y : ℕ → ℕ)
    (J : Finset ℕ) : Prop :=
  ∀ X : Finset ℕ, ∀ I' ⊆ I, ∀ J' ⊆ J, (X ∩ W).card < I'.card → (X ∩ W).card < J'.card →
    ∃ i ∈ I', ∃ j ∈ J', Reach par X (x i) (y j)

variable {par : ℕ → Finset ℕ} {W : Finset ℕ} {x y : ℕ → ℕ}

theorem IsPath.reach {p : ℕ → ℕ} {ℓ : ℕ} {X : Finset ℕ} (h : IsPath par p ℓ)
    (hX : ∀ k ≤ ℓ, p k ∉ X) : Reach par X (p 0) (p ℓ) := by
  have : ∀ k ≤ ℓ, Relation.ReflTransGen (fun u v => u ∈ par v ∧ v ∉ X) (p 0) (p k) := by
    intro k
    induction k with
    | zero => exact fun _ => .refl
    | succ k ih => exact fun hk => (ih (by omega)).tail ⟨h k (by omega), hX (k + 1) hk⟩
  exact ⟨hX 0 (Nat.zero_le _), this ℓ le_rfl⟩

theorem Superconcentrator.isLinked {n : ℕ} (h : Superconcentrator par W x y n) :
    IsLinked par W x (range n) y (range n) := by
  intro X I' hI J' hJ h1 h2
  obtain ⟨I'', hI'', c1⟩ := exists_subset_card_eq (s := I') (n := (X ∩ W).card + 1) (by omega)
  obtain ⟨J'', hJ'', c2⟩ := exists_subset_card_eq (s := J') (n := (X ∩ W).card + 1) (by omega)
  obtain ⟨f, ℓ, p, hp, disj⟩ := h I'' (hI''.trans hI) J'' (hJ''.trans hJ) (by rw [c1, c2])
  by_contra hne
  push Not at hne
  have hit : ∀ i ∈ I'', ∃ k ≤ ℓ i, p i k ∈ X := by
    intro i hi
    by_contra hno
    push Not at hno
    obtain ⟨hf, h0, hl, hpath, -⟩ := hp i hi
    have := hpath.reach hno
    rw [h0, hl] at this
    exact hne i (hI'' hi) (f i) (hJ'' hf) this
  choose! κ hκ using hit
  have : I''.card ≤ (X ∩ W).card :=
    card_le_card_of_injOn (fun i => p i (κ i))
      (fun i hi => mem_inter.mpr ⟨(hκ i hi).2, (hp i hi).2.2.2.2 _ (hκ i hi).1⟩)
      (fun i hi i' hi' e => disj i hi i' hi' _ (hκ i hi).1 _ (hκ i' hi').1 e)
  omega

theorem Superconcentrator.map {n : ℕ} (h : Superconcentrator par W x y n)
    {par' : ℕ → Finset ℕ} {e : ℕ → ℕ} (he : Set.InjOn e W)
    (hpar : ∀ v ∈ W, ∀ u ∈ par v, e u ∈ par' (e v)) :
    Superconcentrator par' (W.image e) (fun i => e (x i)) (fun j => e (y j)) n := by
  intro I hI J hJ hc
  obtain ⟨f, ℓ, p, hp, disj⟩ := h I hI J hJ hc
  refine ⟨f, ℓ, fun i k => e (p i k), fun i hi => ?_, fun i hi i' hi' k hk k' hk' hkk => ?_⟩
  · obtain ⟨hf, h0, hl, hpath, hW⟩ := hp i hi
    exact ⟨hf, congrArg e h0, congrArg e hl, fun k hk => hpar _ (hW (k + 1) hk) _ (hpath k hk),
      fun k hk => mem_image_of_mem e (hW k hk)⟩
  · exact disj i hi i' hi' k hk k' hk'
      (he ((hp i hi).2.2.2.2 k hk) ((hp i' hi').2.2.2.2 k' hk') hkk)

theorem IsLinked.mono {I J : Finset ℕ} {W' : Finset ℕ} (h : IsLinked par W x I y J)
    (hW : W ⊆ W') : IsLinked par W' x I y J := by
  intro X I' hI' J' hJ' h1 h2
  have := card_le_card (inter_subset_inter_left hW : X ∩ W ⊆ X ∩ W')
  exact h X I' hI' J' hJ' (by omega) (by omega)

theorem card_filter_mem_le {I : Finset ℕ} {u : ℕ → ℕ} (X : Finset ℕ) (iu : Set.InjOn u I) :
    (I.filter fun i => u i ∈ X).card ≤ (X ∩ I.image u).card :=
  card_le_card_of_injOn u
    (fun _ hi => mem_inter.mpr ⟨(mem_filter.mp hi).2, mem_image_of_mem u (mem_filter.mp hi).1⟩)
    (iu.mono fun _ hi => (mem_filter.mp hi).1)

theorem card_inter_add_card_inter_le {R R₁ R₂ : Finset ℕ} (h₁ : R₁ ⊆ R) (h₂ : R₂ ⊆ R)
    (hd : Disjoint R₁ R₂) (O : Finset ℕ) : (O ∩ R₁).card + (O ∩ R₂).card ≤ (O ∩ R).card := by
  rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hd)]
  exact card_le_card (union_subset (inter_subset_inter_left h₁) (inter_subset_inter_left h₂))

theorem IsLinked.extend {I J : Finset ℕ} (h : IsLinked par W x I y J) {a b : ℕ → ℕ}
    (ha : ∀ i ∈ I, a i ∈ par (x i)) (hb : ∀ j ∈ J, y j ∈ par (b j)) (ia : Set.InjOn a I)
    (ib : Set.InjOn b J) (da : Disjoint (I.image a) W) (db : Disjoint (J.image b) W) :
    IsLinked par (W ∪ I.image a ∪ J.image b) a I b J := by
  intro X I' hI' J' hJ' h1 h2
  have sa : (X ∩ W).card + (X ∩ I.image a).card ≤ (X ∩ (W ∪ I.image a ∪ J.image b)).card :=
    card_inter_add_card_inter_le (subset_union_left.trans subset_union_left)
      (subset_union_right.trans subset_union_left) da.symm X
  have sb : (X ∩ W).card + (X ∩ J.image b).card ≤ (X ∩ (W ∪ I.image a ∪ J.image b)).card :=
    card_inter_add_card_inter_le (subset_union_left.trans subset_union_left) subset_union_right
      db.symm X
  have cI := card_filter_add_card_filter_not (s := I') (fun i => a i ∈ X)
  have cJ := card_filter_add_card_filter_not (s := J') (fun j => b j ∈ X)
  have ca := card_filter_mem_le (I := I') X (ia.mono hI')
  have cb := card_filter_mem_le (I := J') X (ib.mono hJ')
  have ca' := card_le_card (inter_subset_inter_left (image_subset_image hI') :
    X ∩ I'.image a ⊆ X ∩ I.image a)
  have cb' := card_le_card (inter_subset_inter_left (image_subset_image hJ') :
    X ∩ J'.image b ⊆ X ∩ J.image b)
  obtain ⟨i, hi, j, hj, r⟩ := h X (I'.filter fun i => ¬ a i ∈ X) ((filter_subset _ _).trans hI')
    (J'.filter fun j => ¬ b j ∈ X) ((filter_subset _ _).trans hJ') (by omega) (by omega)
  obtain ⟨hi, hai⟩ := mem_filter.mp hi
  obtain ⟨hj, hbj⟩ := mem_filter.mp hj
  exact ⟨i, hi, j, hj, And.intro hai
    ((Relation.ReflTransGen.head ⟨ha i (hI' hi), r.1⟩ r.2).tail ⟨hb j (hJ' hj), hbj⟩)⟩

variable {g : Graph} {s T : ℕ} {c : ℕ → Finset ℕ × Finset ℕ}

theorem card_union_inter_le (A B W : Finset ℕ) :
    ((A ∪ B) ∩ W).card ≤ (A ∩ W).card + (B ∩ W).card := by
  rw [union_inter_distrib_right]
  exact card_union_le _ _

theorem IsPebbling.card_le_of_isLinked (hc : IsPebbling g s c T) {I J : Finset ℕ}
    (h : IsLinked g.parents W x I y J) {a b p q : ℕ} (hbT : b ≤ T)
    (ha : ((c a).1 ∩ W).card ≤ p) (hb : ((c b).1 ∩ W).card ≤ q)
    (hJ : p + q < (indicesPebbledDuring c a b y J).card) :
    I.card ≤ (indicesPebbledDuring c a b x I).card + p + q := by
  classical
  have hX := card_union_inter_le (c a).1 (c b).1 W
  have cover : I ⊆ indicesPebbledDuring c a b x I ∪
      I.filter (fun i => ¬ PebbledDuring c a b (x i)) := fun i hi => by
    by_cases hp : PebbledDuring c a b (x i)
    · exact mem_union_left _ (mem_indicesPebbledDuring.mpr ⟨hi, hp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, hp⟩)
  have := (card_le_card cover).trans (card_union_le _ _)
  by_contra hlt
  obtain ⟨i, hi, j, hj, r⟩ := h ((c a).1 ∪ (c b).1)
    (I.filter fun i => ¬ PebbledDuring c a b (x i)) (filter_subset _ _)
    (indicesPebbledDuring c a b y J) (fun j hj => (mem_indicesPebbledDuring.mp hj).1)
    (by omega) (by omega)
  exact (mem_filter.mp hi).2
    (hc.pebbledDuring_of_reach hbT r (mem_indicesPebbledDuring.mp hj).2)

theorem IsPebbling.card_le_of_mem_parents (hc : IsPebbling g s c T) {u w : ℕ → ℕ}
    {I R : Finset ℕ} (hpar : ∀ i ∈ I, u i ∈ g.parents (w i)) (iu : Set.InjOn u I)
    (iw : Set.InjOn w I) (duw : Disjoint (I.image u) (I.image w)) (hu : I.image u ⊆ R)
    (hw : I.image w ⊆ R) {a b : ℕ} (hbT : b ≤ T) :
    (indicesPebbledDuring c a b w I).card ≤
      (indicesPebbledDuring c a b u I).card + ((c a).1 ∩ R).card + ((c b).1 ∩ R).card := by
  classical
  have cover : indicesPebbledDuring c a b w I ⊆ indicesPebbledDuring c a b u I ∪
      (I.filter (fun i => u i ∈ (c a).1 ∪ (c b).1) ∪
        I.filter (fun i => w i ∈ (c a).1 ∪ (c b).1)) := fun i hi => by
    obtain ⟨hi, hw⟩ := mem_indicesPebbledDuring.mp hi
    by_cases h1 : u i ∈ (c a).1 ∪ (c b).1
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi, h1⟩))
    by_cases h2 : w i ∈ (c a).1 ∪ (c b).1
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi, h2⟩))
    exact mem_union_left _ (mem_indicesPebbledDuring.mpr ⟨hi, hc.pebbledDuring_of_reach hbT
      (And.intro h1 (Relation.ReflTransGen.single ⟨hpar i hi, h2⟩)) hw⟩)
  have := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have c1 := card_filter_mem_le ((c a).1 ∪ (c b).1) iu
  have c2 := card_filter_mem_le ((c a).1 ∪ (c b).1) iw
  have c3 := card_inter_add_card_inter_le hu hw duw ((c a).1 ∪ (c b).1)
  have := card_union_inter_le (c a).1 (c b).1 R
  omega

end P0002
