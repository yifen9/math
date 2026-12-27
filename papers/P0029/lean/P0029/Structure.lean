module

public import P0029.Threshold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace P0029

open B0029.Statements Finset

theorem count_eq (d r s : ℕ) (hs : s ≤ d) : (d + (d + 1) * r + s - d) / (d + 1) = r := by
  rw [show d + (d + 1) * r + s - d = s + (d + 1) * r by omega,
    Nat.add_mul_div_left _ _ (by omega : 0 < d + 1), Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem cardCondition_of_remainder {d r s : ℕ} (pos : 1 ≤ d) (h : (r - d) ^ 2 / 4 ≤ s) :
    B0029.CardCondition (d + (d + 1) * r + s) d (d + r) := by
  refine ⟨by omega, by nlinarith, fun a lo hi => .inl ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨u, rfl⟩ : ∃ u, r = j + u := ⟨r - j, by omega⟩
  have e1 : (d + 1) * (j + u) = d * (j + u) + (j + u) := by ring
  rw [show d + (j + u) - (d + j) = u by omega,
    show d + (d + 1) * (j + u) + s - (d + (j + u)) = d * (j + u) + s by omega]
  by_cases hud : u ≤ d
  · nlinarith [Nat.mul_le_mul_left j hud]
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ u by omega)
    rw [show j + (d + w) - d = j + w by omega] at h
    have sq : (4 * (j * w) : ℤ) ≤ ((j : ℤ) + w) ^ 2 := by nlinarith [sq_nonneg ((j : ℤ) - w)]
    have sq' : j * w * 4 ≤ (j + w) ^ 2 := by
      have : ((4 * (j * w) : ℕ) : ℤ) ≤ ((((j + w) ^ 2 : ℕ)) : ℤ) := by push_cast; exact sq
      have := Nat.cast_le.mp this
      linarith
    have hjw : j * w ≤ s := ((Nat.le_div_iff_mul_le (by norm_num)).mpr sq').trans h
    nlinarith

theorem cor_exact_remainder {d r s : ℕ} (pos : 1 ≤ d) (hs : s ≤ d) (h : (r - d) ^ 2 / 4 ≤ s) :
    Feasible (d + (d + 1) * r + s) d (d + r) ∧
      (d + (d + 1) * r + s - d) / (d + 1) = r ∧ maxThreshold (d + (d + 1) * r + s) d = d + r := by
  have feas : Feasible (d + (d + 1) * r + s) d (d + r) :=
    (cardCondition_of_remainder pos h).hasPartition
  have eqr := count_eq d r s hs
  have nd : d ≤ d + (d + 1) * r + s := by omega
  have top := cor_maxThreshold_le nd
  rw [eqr] at top
  exact ⟨feas, eqr, le_antisymm top ((cor_feasible_iff nd).mp feas)⟩

theorem cor_exact_remainder_shift {d s : ℕ} (two : 2 ≤ s) (hs : s ≤ d) :
    maxThreshold (d + (d + 1) * (d + 3) + s) d = d + (d + 3) := by
  have e : (3 : ℕ) ^ 2 / 4 = 2 := by norm_num
  refine (cor_exact_remainder (by omega) hs ?_).2.2
  rw [Nat.add_sub_cancel_left, e]
  exact two

theorem cor_ray_iff (d k : ℕ) : k ≤ d + 2 ↔ (d + 1) * k + d ≤ d ^ 2 + 5 * d + 2 := by
  constructor
  · intro hk
    nlinarith [Nat.mul_le_mul_left (d + 1) hk]
  · intro h
    by_contra hk
    have h3 : d + 3 ≤ k := by omega
    nlinarith [Nat.mul_le_mul_left (d + 1) h3]

theorem cor_ray {d k : ℕ} (pos : 1 ≤ d) (hk : k ≤ d + 2) :
    Feasible ((d + 1) * k + d) d (d + k) ∧ ((d + 1) * k + d - d) / (d + 1) = k ∧
      maxThreshold ((d + 1) * k + d) d = d + k := by
  have eqk : ((d + 1) * k + d - d) / (d + 1) = k := by
    rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
  have nd : d ≤ (d + 1) * k + d := Nat.le_add_left _ _
  have eq := cor_maxThreshold_eq pos nd (.inr ((cor_ray_iff d k).mp hk))
  rw [eqk] at eq
  exact ⟨(cor_feasible_iff nd).mpr eq.ge, eqk, eq⟩

theorem cor_rigid {n d r : ℕ} {P : Finset (Finset ℕ × Finset ℕ)} (hn : n = d + (d + 1) * r)
    (h : Partitions n d (d + r) P) :
    (∀ I ∈ P, I.1.card = d → I.2.card = d + r) ∧
      ∀ X ⊆ range n, X.card = d + 1 → ∃ I ∈ P, I.1.card = d ∧ I.1 ⊆ X ∧ X ⊆ I.2 := by
  classical
  obtain ⟨valid, cover⟩ := h
  have hnd : n - d = r * (d + 1) := by rw [hn, Nat.mul_comm]; omega
  have pick (A : Finset ℕ) (ha : A ∈ B0029.layer n d) : ∃ U, (A, U) ∈ P := by
    obtain ⟨s, e⟩ := mem_powersetCard.mp ha
    obtain ⟨⟨B, U⟩, ⟨m, l, _⟩, _⟩ := cover A s e.ge
    have eq : B = A := eq_of_subset_of_card_le l (e.le.trans (valid _ m).1)
    subst eq
    exact ⟨U, m⟩
  have : Nonempty (Finset ℕ) := ⟨∅⟩
  choose! U hU using pick
  have good (A : Finset ℕ) (ha : A ∈ B0029.layer n d) :
      A ⊆ U A ∧ U A ⊆ range n ∧ d + r ≤ (U A).card := by
    obtain ⟨_, b, c, e⟩ := valid _ (hU A ha)
    exact ⟨b, c, e⟩
  let up := fun A => B0029.upShadowIn (U A) A
  have mem (A : Finset ℕ) (ha : A ∈ B0029.layer n d) (X : Finset ℕ) (hx : X ∈ up A) :
      X ∈ B0029.layer n (d + 1) ∧ A ⊆ X ∧ X ⊆ U A := by
    obtain ⟨l, inside, _⟩ := good A ha
    obtain ⟨a, b, c⟩ := B0029.mem_upShadowIn l hx
    exact ⟨mem_powersetCard.mpr ⟨b.trans inside, by rw [c, (mem_powersetCard.mp ha).2]⟩, a, b⟩
  have sub : (B0029.layer n d).biUnion up ⊆ B0029.layer n (d + 1) := by
    intro X hx
    obtain ⟨A, hA, hX⟩ := mem_biUnion.mp hx
    exact (mem A hA X hX).1
  have dis : Set.PairwiseDisjoint (↑(B0029.layer n d)) up := by
    intro A ha B hb ne
    refine disjoint_left.mpr fun X ax bx => ne ?_
    have a := mem A ha X ax
    have b := mem B hb X bx
    obtain ⟨s, e⟩ := mem_powersetCard.mp a.1
    exact congrArg Prod.fst ((cover X s (by omega)).unique (y₁ := (A, U A)) (y₂ := (B, U B))
      ⟨hU A ha, a.2.1, a.2.2⟩ ⟨hU B hb, b.2.1, b.2.2⟩)
  have each (A : Finset ℕ) (ha : A ∈ B0029.layer n d) : r ≤ (up A).card := by
    obtain ⟨l, _, e⟩ := good A ha
    rw [show up A = B0029.upShadowIn (U A) A from rfl, B0029.card_upShadowIn l,
      (mem_powersetCard.mp ha).2]
    omega
  have count : (B0029.layer n (d + 1)).card = (B0029.layer n d).card * r := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < d + 1 by omega)
    rw [B0029.layer_size, B0029.layer_size, Nat.choose_succ_right_eq, hnd, Nat.mul_assoc]
  have total : ∑ A ∈ B0029.layer n d, (up A).card ≤ ∑ _A ∈ B0029.layer n d, r := by
    rw [← card_biUnion dis, sum_const, smul_eq_mul, ← count]
    exact card_le_card sub
  have eqs : ∀ A ∈ B0029.layer n d, r = (up A).card :=
    (sum_eq_sum_iff_of_le each).mp
      (le_antisymm (sum_le_sum each) total)
  have full : (B0029.layer n d).biUnion up = B0029.layer n (d + 1) := by
    refine eq_of_subset_of_card_le sub ?_
    rw [card_biUnion dis, count, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum each
  refine ⟨fun I hI hc => ?_, fun X hX hc => ?_⟩
  · obtain ⟨_, b, c, _⟩ := valid I hI
    have ha : I.1 ∈ B0029.layer n d := mem_powersetCard.mpr ⟨b.trans c, hc⟩
    have same : I = (I.1, U I.1) := (cover I.1 (b.trans c) hc.ge).unique
      ⟨hI, Subset.rfl, b⟩ ⟨hU _ ha, Subset.rfl, (good _ ha).1⟩
    have h2 : I.2 = U I.1 := congrArg Prod.snd same
    have e := eqs _ ha
    rw [show up I.1 = B0029.upShadowIn (U I.1) I.1 from rfl, B0029.card_upShadowIn (good _ ha).1,
      hc] at e
    have g := (good _ ha).2.2
    rw [h2]
    omega
  · have hx : X ∈ B0029.layer n (d + 1) := mem_powersetCard.mpr ⟨hX, hc⟩
    rw [← full] at hx
    obtain ⟨A, ha, hA⟩ := mem_biUnion.mp hx
    obtain ⟨_, a, b⟩ := mem A ha X hA
    exact ⟨(A, U A), hU A ha, (mem_powersetCard.mp ha).2, a, b⟩

theorem cor_packing {n d q : ℕ} (pos : 1 ≤ d) (nd : d ≤ n) (lo : d ≤ q)
    (hi : q ≤ d + (n - d) / (d + 1)) :
    ∃ U : Finset ℕ → Finset ℕ,
      (∀ A ⊆ range n, A.card = d → A ⊆ U A ∧ U A ⊆ range n ∧ (U A).card = q) ∧
      ∀ A ⊆ range n, ∀ B ⊆ range n, A.card = d → B.card = d →
        ∀ X : Finset ℕ, A ⊆ X → X ⊆ U A → B ⊆ X → X ⊆ U B → A = B := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le lo
  rcases Nat.eq_zero_or_pos e with rfl | epos
  · refine ⟨id, fun A hA hc => ⟨Subset.rfl, hA, hc⟩, fun A _ B _ _ _ X a ax b bx => ?_⟩
    exact (Subset.antisymm a ax).trans (Subset.antisymm b bx).symm
  have he : e * (d + 1) ≤ n - d :=
    (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
  have e1 : e * (d + 1) = d * e + e := by ring
  have size : d + e ≤ n := by omega
  have ready (A : Finset ℕ) (hA : A ⊆ range n) (hc : A.card = d) :
      B0029.Admissible n (d + e) A := by
    refine ⟨hA, by omega, by omega, ?_⟩
    rw [hc, Nat.add_sub_cancel_left]
    omega
  have pick (A : Finset ℕ) : ∃ V : Finset ℕ, A ⊆ range n → A.card = d →
      A ⊆ V ∧ V ⊆ B0029.upperEnd n (d + e) A ∧ V.card = d + e := by
    by_cases h : A ⊆ range n ∧ A.card = d
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨V, l, u, c⟩ := exists_subsuperset_card_eq (B0029.subset_upperEnd n (d + e) A)
        (by omega : A.card ≤ d + e)
        (B0029.le_card_upperEnd h1 (by omega) (by omega) size)
      exact ⟨V, fun _ _ => ⟨l, u, c⟩⟩
    · exact ⟨A, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose V hV using pick
  refine ⟨V, fun A hA hc => ?_, fun A hA B hB ha hb X ax xa bx xb => ?_⟩
  · obtain ⟨l, u, c⟩ := hV A hA hc
    exact ⟨l, u.trans (B0029.upperEnd_subset_range _ hA), c⟩
  · obtain ⟨_, ua, _⟩ := hV A hA ha
    obtain ⟨_, ub, _⟩ := hV B hB hb
    have s := B0029.subset_of_mutual size (ready A hA ha) (ready B hB hb) (by omega)
      (ax.trans (xb.trans ub)) (bx.trans (xa.trans ua))
    exact eq_of_subset_of_card_le s (by omega)

theorem optimalQ_one {n : ℕ} (h : 1 ≤ n) : B0029.optimalQ n 1 = (n + 1) / 2 := by
  unfold B0029.optimalQ
  omega

theorem le_optimalQ_iff {n d q : ℕ} (nd : d ≤ n) (dq : d ≤ q) :
    q ≤ B0029.optimalQ n d ↔ (d + 1) * (q - d) + d ≤ n := by
  unfold B0029.optimalQ
  have key : q ≤ d + (n - d) / (d + 1) ↔ q - d ≤ (n - d) / (d + 1) :=
    ⟨fun h => by omega, fun h => by omega⟩
  rw [key, Nat.le_div_iff_mul_le (by omega), Nat.mul_comm (q - d) (d + 1)]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem remainder_length (d s : ℕ) :
    d + (d + 1) * (d + 3) + s = d ^ 2 + 5 * d + 3 + s ∧
      d ^ 2 + 5 * d + 2 < d + (d + 1) * (d + 3) + s := by
  constructor
  · ring
  · nlinarith

theorem optimalQ_eq_div {n d : ℕ} (nd : d ≤ n) :
    B0029.optimalQ n d = (n + d * (d - 1) + d) / (d + 1) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le nd
  have h1 : d * (d - 1) + d = d * d := by
    rcases Nat.eq_zero_or_pos d with rfl | p
    · rfl
    · rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel p]
  have h2 : (d + 1) * d = d * d + d := by ring
  unfold B0029.optimalQ
  rw [show d + e + d * (d - 1) + d = e + (d + 1) * d by omega,
    Nat.add_mul_div_left _ _ (by omega : 0 < d + 1), Nat.add_sub_cancel_left]
  omega

theorem card_extension {n q : ℕ} {A : Finset ℕ} (sub : A ⊆ range n) (pos : 0 < A.card)
    (hle : A.card ≤ q) (size : q ≤ n) :
    (B0029.extension n q A).card = q - A.card ∧ (B0029.upperEnd n q A).card = q := by
  obtain ⟨peak, top, least⟩ : ∃ p, (∀ y ≤ n, B0029.slack n q A y ≤ p) ∧
      ∀ x, (∀ y ≤ n, B0029.slack n q A y ≤ x) → p ≤ x :=
    ⟨(range (n + 1)).sup (B0029.slack n q A), fun y h => le_sup (mem_range.mpr (by omega)),
      fun x h => Finset.sup_le fun y hy => h y (by have := mem_range.mp hy; omega)⟩
  have step (x : ℕ) (hx : x ∉ A) : B0029.slack n q A (x + 1) = B0029.slack n q A x + 1 := by
    have a := B0029.slack_add_scaledCount hle size x
    have b := B0029.slack_add_scaledCount hle size (x + 1)
    simp only [B0029.pre_step, hx, reduceIte, Nat.add_zero] at b
    omega
  have ext (x : ℕ) (hx : x ∈ B0029.extension n q A) : x < n ∧ x ∉ A ∧
      (∀ y ≤ x, B0029.slack n q A y ≤ B0029.slack n q A x) ∧
      ∀ y ≤ n, B0029.slack n q A y ≤ B0029.slack n q A x + (q - A.card) := by
    obtain ⟨r, rest⟩ := mem_filter.mp hx
    exact ⟨mem_range.mp r, rest⟩
  have high := (B0029.slack_end sub pos hle size).symm.le.trans (top n le_rfl)
  have maps : ∀ x ∈ B0029.extension n q A,
      B0029.slack n q A x ∈ Ico (peak - (q - A.card)) peak := by
    intro x hx
    obtain ⟨lt, out, _, all⟩ := ext x hx
    have up := least _ all
    have nxt := top (x + 1) (by omega)
    rw [step x out] at nxt
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have inj : Set.InjOn (B0029.slack n q A) (B0029.extension n q A) := by
    intro x hx y hy e
    obtain ⟨_, ox, rx, _⟩ := ext x hx
    obtain ⟨_, oy, ry, _⟩ := ext y hy
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with h | h
    · have := ry (x + 1) (by omega)
      rw [step x ox] at this
      omega
    · have := rx (y + 1) (by omega)
      rw [step y oy] at this
      omega
  have le := card_le_card_of_injOn _ maps inj
  rw [Nat.card_Ico] at le
  have big := B0029.le_card_upperEnd sub pos hle size
  have dis : Disjoint A (B0029.extension n q A) :=
    disjoint_left.mpr fun _ h l => (mem_filter.mp l).2.1 h
  rw [B0029.upperEnd, card_union_of_disjoint dis] at big ⊢
  omega

theorem upperEnd_example :
    B0029.extension 7 4 {1, 4} = {0, 3} ∧ B0029.upperEnd 7 4 {1, 4} = {0, 1, 3, 4} := by
  decide +kernel

theorem cardCondition_remainder_iff {n d r s : ℕ} (pos : 1 ≤ d) (hs : s ≤ d)
    (hn : n = d + (d + 1) * r + s) :
    B0029.CardCondition n d (d + r) ↔ (r ≤ d + 2 ∨ (r - d) ^ 2 / 4 ≤ s) := by
  subst hn
  constructor
  · intro cc
    by_cases h1 : r ≤ d + 2
    · exact .inl h1
    by_cases h2 : (r - d) ^ 2 / 4 ≤ s
    · exact .inr h2
    exfalso
    have big : d + 2 < r := not_le.mp h1
    have few : s < (r - d) ^ 2 / 4 := not_le.mp h2
    obtain ⟨t, rfl⟩ : ∃ t, r = d + t := ⟨r - d, by omega⟩
    rw [Nat.add_sub_cancel_left] at few
    have e1 : (d + 1) * (d + t) = d * (d + t) + (d + t) := by ring
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' t
    · have hi := cc.layers (d + i) (by omega) (by omega)
      rw [show d + (d + 2 * i) - (d + i) = d + i by omega,
        show d + (d + 1) * (d + 2 * i) + s - (d + (d + 2 * i)) = d * (d + 2 * i) + s by
          omega] at hi
      rcases hi with hi | ⟨hi, _⟩
      · have e2 : (2 * i) ^ 2 / 4 = i * i := by
          rw [show (2 * i) ^ 2 = 4 * (i * i) by ring]
          omega
        rw [e2] at few
        nlinarith
      · omega
    · have hi := cc.layers (d + i + 1) (by omega) (by omega)
      rw [show d + (d + (2 * i + 1)) - (d + i + 1) = d + i by omega,
        show d + (d + 1) * (d + (2 * i + 1)) + s - (d + (d + (2 * i + 1))) =
          d * (d + (2 * i + 1)) + s by omega] at hi
      rcases hi with hi | ⟨hi, _⟩
      · have e2 : (2 * i + 1) ^ 2 / 4 = i * i + i := by
          rw [show (2 * i + 1) ^ 2 = 4 * (i * i + i) + 1 by ring]
          omega
        rw [e2] at few
        nlinarith
      · omega
  · rintro (h | h)
    · have small : (d + (d + 1) * r + s - d) / (d + 1) ≤ d + 2 := by
        rw [count_eq d r s hs]
        exact h
      have cc := B0029.cardCondition_optimalQ (by omega) (by omega) small
      unfold B0029.optimalQ at cc
      rwa [count_eq d r s hs] at cc
    · exact cardCondition_of_remainder pos h

theorem cardCondition_remainder_bound {n d r s : ℕ} (pos : 1 ≤ d) (hs : s ≤ d)
    (hn : n = d + (d + 1) * r + s) (h : B0029.CardCondition n d (d + r)) :
    r ≤ d + Nat.sqrt (4 * d + 3) := by
  rcases (cardCondition_remainder_iff pos hs hn).mp h with h | h
  · have : 2 ≤ Nat.sqrt (4 * d + 3) := Nat.le_sqrt.mpr (by omega)
    omega
  · obtain ⟨N, hN⟩ : ∃ N, (r - d) ^ 2 = N := ⟨_, rfl⟩
    rw [hN] at h
    have le : (r - d) ^ 2 ≤ 4 * d + 3 := by
      rw [hN]
      omega
    have := Nat.le_sqrt'.mpr le
    omega

theorem ceiling_identity {n d r s : ℕ} {P : Finset (Finset ℕ × Finset ℕ)}
    (hn : n = d + (d + 1) * r + s) (h : Partitions n d (d + r) P) (U : Finset ℕ → Finset ℕ)
    (hU : ∀ A ∈ B0029.layer n d, (A, U A) ∈ P) :
    (d + 1) * (∑ A ∈ B0029.layer n d, ((U A).card - (d + r)) +
      ((B0029.layer n (d + 1)).filter fun X =>
        ∀ A ∈ B0029.layer n d, ¬(A ⊆ X ∧ X ⊆ U A)).card) = s * n.choose d := by
  classical
  obtain ⟨valid, cover⟩ := h
  have good (A : Finset ℕ) (ha : A ∈ B0029.layer n d) :
      A ⊆ U A ∧ U A ⊆ range n ∧ d + r ≤ (U A).card := by
    obtain ⟨_, b, c, e⟩ := valid _ (hU A ha)
    exact ⟨b, c, e⟩
  let up := fun A => B0029.upShadowIn (U A) A
  have mem (A : Finset ℕ) (ha : A ∈ B0029.layer n d) (X : Finset ℕ) (hx : X ∈ up A) :
      X ∈ B0029.layer n (d + 1) ∧ A ⊆ X ∧ X ⊆ U A := by
    obtain ⟨l, inside, _⟩ := good A ha
    obtain ⟨a, b, c⟩ := B0029.mem_upShadowIn l hx
    exact ⟨mem_powersetCard.mpr ⟨b.trans inside, by rw [c, (mem_powersetCard.mp ha).2]⟩, a, b⟩
  have sub : (B0029.layer n d).biUnion up ⊆ B0029.layer n (d + 1) := by
    intro X hx
    obtain ⟨A, hA, hX⟩ := mem_biUnion.mp hx
    exact (mem A hA X hX).1
  have dis : Set.PairwiseDisjoint (↑(B0029.layer n d)) up := by
    intro A ha B hb ne
    refine disjoint_left.mpr fun X ax bx => ne ?_
    have a := mem A ha X ax
    have b := mem B hb X bx
    obtain ⟨s, e⟩ := mem_powersetCard.mp a.1
    exact congrArg Prod.fst ((cover X s (by omega)).unique (y₁ := (A, U A)) (y₂ := (B, U B))
      ⟨hU A ha, a.2.1, a.2.2⟩ ⟨hU B hb, b.2.1, b.2.2⟩)
  have back (A : Finset ℕ) (ha : A ∈ B0029.layer n d) (X : Finset ℕ)
      (hX : X ∈ B0029.layer n (d + 1)) (l : A ⊆ X) (u : X ⊆ U A) : X ∈ up A := by
    have ca := (mem_powersetCard.mp ha).2
    have cx := (mem_powersetCard.mp hX).2
    obtain ⟨x, hx⟩ := card_eq_one.mp (show (X \ A).card = 1 by
      rw [card_sdiff_of_subset l]
      omega)
    have xin : x ∈ X \ A := by
      rw [hx]
      exact mem_singleton_self x
    show X ∈ (U A \ A).image fun y => insert y A
    refine mem_image.mpr ⟨x, mem_sdiff.mpr ⟨u (mem_sdiff.mp xin).1, (mem_sdiff.mp xin).2⟩, ?_⟩
    show insert x A = X
    rw [Finset.insert_eq, ← hx, sdiff_union_of_subset l]
  have unc : ((B0029.layer n (d + 1)).filter fun X =>
      ∀ A ∈ B0029.layer n d, ¬(A ⊆ X ∧ X ⊆ U A)) =
      B0029.layer n (d + 1) \ (B0029.layer n d).biUnion up := by
    ext X
    simp only [mem_filter, mem_sdiff, mem_biUnion]
    constructor
    · rintro ⟨hX, no⟩
      exact ⟨hX, fun ⟨A, ha, hx⟩ => no A ha ⟨(mem A ha X hx).2.1, (mem A ha X hx).2.2⟩⟩
    · rintro ⟨hX, no⟩
      exact ⟨hX, fun A ha ⟨l, u⟩ => no ⟨A, ha, back A ha X hX l u⟩⟩
  have hcard : (B0029.layer n (d + 1)).card = ((B0029.layer n d).biUnion up).card +
      ((B0029.layer n (d + 1)).filter fun X =>
        ∀ A ∈ B0029.layer n d, ¬(A ⊆ X ∧ X ⊆ U A)).card := by
    rw [unc, card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  have hbu : ((B0029.layer n d).biUnion up).card =
      ∑ A ∈ B0029.layer n d, ((U A).card - d) := by
    rw [card_biUnion dis]
    refine sum_congr rfl fun A ha => ?_
    show (B0029.upShadowIn (U A) A).card = _
    rw [B0029.card_upShadowIn (good A ha).1, (mem_powersetCard.mp ha).2]
  have hsplit : ∑ A ∈ B0029.layer n d, ((U A).card - d) =
      ∑ A ∈ B0029.layer n d, ((U A).card - (d + r)) + (B0029.layer n d).card * r := by
    rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun A ha => ?_
    have := (good A ha).2.2
    omega
  have hch := Nat.choose_succ_right_eq n d
  rw [B0029.layer_size] at hcard hsplit
  have nd : n - d = (d + 1) * r + s := by omega
  rw [nd] at hch
  rw [hbu, hsplit] at hcard
  have e2 : n.choose (d + 1) * (d + 1) = (∑ A ∈ B0029.layer n d, ((U A).card - (d + r)) +
      n.choose d * r + ((B0029.layer n (d + 1)).filter fun X =>
        ∀ A ∈ B0029.layer n d, ¬(A ⊆ X ∧ X ⊆ U A)).card) * (d + 1) := by
    rw [← hcard]
  linarith [hch, e2]

end P0029
