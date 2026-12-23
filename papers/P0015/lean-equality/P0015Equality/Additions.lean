module

public import P0015Equality.Theorems
import Mathlib.Tactic.FinCases

public section

namespace P0015Equality

open B0049 Real EuclideanGeometry
open scoped RealInnerProductSpace

theorem cor_trivial_equality (d k : ℕ) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    (0 < bestBlockValue w ↔ ∃ i j, i ≠ j ∧ 0 < w i ∧ 0 < w j) ∧
    (1 ≤ k → (0 < firstIntrinsicVolume x ↔ ∃ i l, x i ≠ x l)) ∧
    (bestBlockValue w = 0 ∨ firstIntrinsicVolume x = 0 →
      medianValue w x = bestBlockValue w * firstIntrinsicVolume x ∧
        bestBlockValue w * firstIntrinsicVolume x = 0) := by
  classical
  have hs0 : ∀ (β : Fin k → Fin 3) j, 0 ≤ blockSum w β j :=
    fun β j ↦ Finset.sum_nonneg fun i _ ↦ hw i
  refine ⟨⟨fun hV ↦ ?_, ?_⟩, fun hk ↦ ⟨fun hμ ↦ ?_, ?_⟩, fun h ↦ ?_⟩
  · by_contra hne
    push Not at hne
    have hle : ∀ β : Fin k → Fin 3, blockValue w β ≤ 0 := by
      intro β
      have hz : ∃ j₀ : Fin 3, ∀ j, j ≠ j₀ → blockSum w β j = 0 := by
        by_cases hp : ∃ i, 0 < w i
        · obtain ⟨i, hi⟩ := hp
          refine ⟨β i, fun j hj ↦ Finset.sum_eq_zero fun l hl ↦ ?_⟩
          have hl' : β l = j := (Finset.mem_filter.1 hl).2
          have hli : i ≠ l := fun h ↦ hj (by rw [← hl', ← h])
          exact le_antisymm (hne i l hli hi) (hw l)
        · push Not at hp
          exact ⟨0, fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ le_antisymm (hp l) (hw l)⟩
      obtain ⟨j₀, hj₀⟩ := hz
      obtain ⟨τ, hv, h01, h12⟩ := blockValue_eq w β
      have hz2 : blockSum w β (τ 0) = 0 ∧ blockSum w β (τ 1) = 0 := by
        by_cases h2 : τ 2 = j₀
        · have a1 : τ 1 ≠ j₀ := fun h ↦ absurd (τ.injective (h.trans h2.symm)) (by decide)
          have a0 : τ 0 ≠ j₀ := fun h ↦ absurd (τ.injective (h.trans h2.symm)) (by decide)
          exact ⟨hj₀ _ a0, hj₀ _ a1⟩
        · have e := hj₀ _ h2
          exact ⟨le_antisymm (by linarith) (hs0 _ _), le_antisymm (by linarith) (hs0 _ _)⟩
      have hval : blockValue w β = 0 := by
        rw [hv, hz2.1, hz2.2]
        exact orderedBlockValue_zero (hs0 _ _) le_rfl
      exact hval.le
    exact absurd (Finset.sup'_le _ _ fun β _ ↦ hle β) (not_le.2 hV)
  · rintro ⟨i, j, hij, hi, hj⟩
    obtain ⟨β, hβ⟩ : ∃ β : Fin k → Fin 3, ∀ l, β l = if l = i then 0 else 1 :=
      ⟨_, fun _ ↦ rfl⟩
    have s0 : w i ≤ blockSum w β 0 :=
      Finset.single_le_sum (f := w) (fun l _ ↦ hw l) (by simp [hβ])
    have s1 : w j ≤ blockSum w β 1 :=
      Finset.single_le_sum (f := w) (fun l _ ↦ hw l) (by simp [hβ, hij.symm])
    have s2 : blockSum w β 2 = 0 := Finset.sum_eq_zero fun l hl ↦ by
      have h := (Finset.mem_filter.1 hl).2
      rw [hβ] at h
      split_ifs at h <;> exact absurd h (by decide)
    have hv := blockValue_of_two w β (hs0 _ _) (hs0 _ _) s2
    calc 0 < min (blockSum w β 0) (blockSum w β 1) := lt_min (hi.trans_le s0) (hj.trans_le s1)
      _ = blockValue w β := hv.symm
      _ ≤ bestBlockValue w := blockValue_le_best w β
  · have : NeZero k := ⟨by omega⟩
    obtain ⟨l, hl⟩ := B0068.exists_ne_of_firstIntrinsicVolume_pos hμ (x ⟨0, by omega⟩)
    exact ⟨l, _, hl⟩
  · rintro ⟨i, l, h⟩
    have : NeZero k := ⟨by omega⟩
    exact (norm_pos_iff.2 (sub_ne_zero.2 h)).trans_le (dist_le_firstIntrinsicVolume x i l)
  · have hprod : bestBlockValue w * firstIntrinsicVolume x = 0 := by
      rcases h with h | h <;> rw [h] <;> simp
    refine ⟨?_, hprod⟩
    rw [hprod]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [medianValue]
    · have : NeZero k := ⟨hk.ne'⟩
      have h1 := medianValue_le_firstIntrinsicVolume w hw x
      rw [hprod] at h1
      exact le_antisymm h1 (medianValue_nonneg hw x)

theorem arcsin_le_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : arcsin t ≤ π / 2 * t := by
  have h := convexOn_arcsin.2 (Set.right_mem_Icc.2 zero_le_one) (Set.left_mem_Icc.2 zero_le_one)
    ht0 (sub_nonneg.2 ht1) (by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, arcsin_one, arcsin_zero] at h
  linarith

theorem orderedBlockValue_le_half {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    orderedBlockValue a b c ≤ (a + b + c) / 2 := by
  unfold orderedBlockValue
  split_ifs with h
  · have h1 := min_le_left a (b + c)
    have h2 := min_le_right a (b + c)
    linarith
  rw [not_le] at h
  have hc0 : 0 < c := lt_of_le_of_ne hc fun h0 ↦ by rw [← h0] at h; nlinarith
  have hb0 : 0 < b := hc0.trans_le hcb
  have ha0 : 0 < a := hb0.trans_le hba
  obtain ⟨hla, hlb, hlc, hsum⟩ := acute_arcsin ha0 hb0 hc0 h (by nlinarith) (by nlinarith)
  set D := 2 * a * b * c / √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c))
  have hD0 : 0 < D := ha0.trans hla
  have hx : ∀ x : ℝ, 0 < x → x < D → arcsin (x / D) ≤ π / 2 * (x / D) := fun x hx0 hxD ↦
    arcsin_le_mul (div_nonneg hx0.le hD0.le) ((div_le_one hD0).2 hxD.le)
  have h4 : π * D ≤ π / 2 * (a + b + c) := by
    calc π * D = (arcsin (a / D) + arcsin (b / D) + arcsin (c / D)) * D := by rw [hsum]
      _ ≤ (π / 2 * (a / D) + π / 2 * (b / D) + π / 2 * (c / D)) * D :=
          mul_le_mul_of_nonneg_right
            (by linarith [hx a ha0 hla, hx b hb0 hlb, hx c hc0 hlc]) hD0.le
      _ = π / 2 * (a + b + c) * (D⁻¹ * D) := by ring
      _ = π / 2 * (a + b + c) := by rw [inv_mul_cancel₀ hD0.ne', mul_one]
  nlinarith [pi_pos]

theorem bestBlockValue_le_half {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    bestBlockValue w ≤ (∑ i, w i) / 2 := by
  refine Finset.sup'_le _ _ fun β _ ↦ ?_
  obtain ⟨σ, hv, h01, h12⟩ := blockValue_eq w β
  have hs0 : 0 ≤ blockSum w β (σ 0) := Finset.sum_nonneg fun i _ ↦ hw i
  rw [hv]
  have h := orderedBlockValue_le_half hs0 h01 h12
  have e1 : blockSum w β 0 + blockSum w β 1 + blockSum w β 2 = ∑ i, w i := by
    unfold blockSum
    rw [← Finset.sum_fiberwise Finset.univ β w, Fin.sum_univ_three]
  have e2 := sum_perm_three σ (blockSum w β)
  linarith

theorem card_filter_fin (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin n ↦ p i).card = ((Finset.range n).filter p).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.2, hj⟩
  · rintro ⟨hi, hp⟩
    exact ⟨⟨i, hi⟩, hp, rfl⟩

theorem cor_even_equality (m : ℕ) (hm : 1 ≤ m) (d : ℕ)
    (x : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) (hμ : 0 < firstIntrinsicVolume x) :
    bestBlockValue (fun _ : Fin (2 * m) ↦ (1 : ℝ)) = m ∧
    (medianValue (fun _ ↦ 1) x = m * firstIntrinsicVolume x ↔
      ∃ y₁ y₂, y₁ ≠ y₂ ∧ (Finset.univ.filter fun i ↦ x i = y₁).card = m ∧
        (Finset.univ.filter fun i ↦ x i = y₂).card = m ∧ ∀ i, x i = y₁ ∨ x i = y₂) := by
  classical
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hw : ∀ i : Fin (2 * m), (0 : ℝ) ≤ (fun _ ↦ (1 : ℝ)) i := fun _ ↦ zero_le_one
  have hsum : ∑ _i : Fin (2 * m), (1 : ℝ) = 2 * m := by norm_num
  have hbest : bestBlockValue (fun _ : Fin (2 * m) ↦ (1 : ℝ)) = m := by
    refine le_antisymm ?_ ?_
    · have h := bestBlockValue_le_half (fun _ : Fin (2 * m) ↦ (1 : ℝ)) hw
      rw [hsum] at h
      linarith
    · obtain ⟨β, hβ⟩ : ∃ β : Fin (2 * m) → Fin 3, ∀ i, β i = if (i : ℕ) < m then 0 else 1 :=
        ⟨_, fun _ ↦ rfl⟩
      have c0 : (Finset.univ.filter fun i ↦ β i = 0).card = m := by
        have e : (Finset.univ.filter fun i ↦ β i = 0) =
            Finset.univ.filter fun i : Fin (2 * m) ↦ (i : ℕ) < m := by
          ext i
          by_cases h : (i : ℕ) < m <;> simp [hβ, h]
        rw [e, card_filter_fin (2 * m) (fun i ↦ i < m)]
        have e2 : (Finset.range (2 * m)).filter (fun i ↦ i < m) = Finset.range m := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [e2, Finset.card_range]
      have c1 : (Finset.univ.filter fun i ↦ β i = 1).card = m := by
        have e : (Finset.univ.filter fun i ↦ β i = 1) =
            Finset.univ.filter fun i : Fin (2 * m) ↦ m ≤ (i : ℕ) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hβ]
          split_ifs with h
          · exact ⟨fun e ↦ absurd e (by decide), fun e ↦ by omega⟩
          · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
        rw [e, card_filter_fin (2 * m) (fun i ↦ m ≤ i)]
        have e2 : (Finset.range (2 * m)).filter (fun i ↦ m ≤ i) = Finset.Ico m (2 * m) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          omega
        rw [e2, Nat.card_Ico]
        omega
      have s2 : blockSum (fun _ ↦ (1 : ℝ)) β 2 = 0 := Finset.sum_eq_zero fun l hl ↦ by
        have h := (Finset.mem_filter.1 hl).2
        rw [hβ] at h
        split_ifs at h <;> exact absurd h (by decide)
      have hv := blockValue_of_two (fun _ ↦ (1 : ℝ)) β
        (Finset.sum_nonneg fun i _ ↦ zero_le_one) (Finset.sum_nonneg fun i _ ↦ zero_le_one) s2
      rw [B0049.blockSum_one_eq_card, B0049.blockSum_one_eq_card, c0, c1, min_self] at hv
      rw [← hv]
      exact blockValue_le_best _ β
  have hVpos : 0 < bestBlockValue (fun _ : Fin (2 * m) ↦ (1 : ℝ)) := by
    rw [hbest]
    linarith
  have hS : {i : Fin (2 * m) | 0 < (fun _ ↦ (1 : ℝ)) i} = Set.univ := by
    ext i
    simp
  have key := thm_equality d (2 * m) (fun _ ↦ 1) x hw hVpos hμ
  rw [hbest, hS, Set.image_univ] at key
  refine ⟨hbest, ⟨fun h ↦ ?_, ?_⟩⟩
  · obtain ⟨-, hc⟩ := key.1 h
    rcases hc with ⟨y₁, y₂, hY, hmin⟩ | ⟨y, hind, hY, hω⟩
    · simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hmin
      have hxi : ∀ i, x i = y₁ ∨ x i = y₂ := fun i ↦ by
        have h := Set.mem_range_self (f := x) i
        rw [hY] at h
        simpa using h
      have hne : y₁ ≠ y₂ := by
        rintro rfl
        have : NeZero (2 * m) := ⟨by omega⟩
        obtain ⟨l, hl⟩ := B0068.exists_ne_of_firstIntrinsicVolume_pos hμ y₁
        exact hl ((hxi l).elim id id)
      have hfil : (Finset.univ.filter fun i ↦ x i = y₂) =
          Finset.univ.filter fun i ↦ ¬x i = y₁ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h e
          exact hne (e.symm.trans h)
        · intro h
          exact (hxi i).resolve_left h
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i ↦ x i = y₁
      rw [← hfil, Finset.card_univ, Fintype.card_fin] at htot
      have h1 : (m : ℝ) ≤ (Finset.univ.filter fun i ↦ x i = y₁).card := by
        rw [← hmin]
        exact min_le_left _ _
      have h2 : (m : ℝ) ≤ (Finset.univ.filter fun i ↦ x i = y₂).card := by
        rw [← hmin]
        exact min_le_right _ _
      have h1' : m ≤ (Finset.univ.filter fun i ↦ x i = y₁).card := by exact_mod_cast h1
      have h2' : m ≤ (Finset.univ.filter fun i ↦ x i = y₂).card := by exact_mod_cast h2
      exact ⟨y₁, y₂, hne, by omega, by omega, hxi⟩
    · exfalso
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hω
      have hinj := hind.injective
      have hnc : ∀ j : Fin 3, ¬Collinear ℝ {y (j + 1), y j, y (j + 2)} := by
        intro j hc
        refine affineIndependent_iff_not_collinear.1 hind (hc.subset ?_)
        rintro _ ⟨l, rfl⟩
        rcases fin_three_cases j with rfl | rfl | rfl <;>
          rcases fin_three_cases l with rfl | rfl | rfl <;> simp
      have hcos : ∀ α : ℝ, 0 < α → α < π → 1 - α / π < cos (α / 2) := by
        intro α h0 h1
        have h := mul_lt_sin (x := π / 2 - α / 2) (by linarith) (by linarith)
        rw [sin_pi_div_two_sub] at h
        have hπ := pi_pos.ne'
        have e : 2 / π * (π / 2 - α / 2) = 1 - α / π := by
          field_simp
        linarith
      have hlt : ∀ j : Fin 3, (m : ℝ) * (1 - ∠ (y (j + 1)) (y j) (y (j + 2)) / π) <
          ((Finset.univ.filter fun i ↦ x i = y j).card : ℝ) := by
        intro j
        rw [hω j]
        obtain ⟨-, -, h0, h1⟩ := B0068.angle_pos_of_not_collinear (hnc j)
        exact mul_lt_mul_of_pos_left (hcos _ h0 h1) (by linarith)
      have hsumα := angle_add_angle_add_angle_eq_pi (p₁ := y 1) (p₂ := y 0) (y 2)
        (hinj.ne (by decide))
      have hq : ∠ (y (0 + 1)) (y 0) (y (0 + 2)) / π + ∠ (y (1 + 1)) (y 1) (y (1 + 2)) / π +
          ∠ (y (2 + 1)) (y 2) (y (2 + 2)) / π = 1 := by
        show ∠ (y 1) (y 0) (y 2) / π + ∠ (y 2) (y 1) (y 0) / π + ∠ (y 0) (y 2) (y 1) / π = 1
        rw [← add_div, ← add_div, div_eq_one_iff_eq pi_pos.ne']
        linarith
      set β : Fin (2 * m) → Fin 3 :=
        fun i ↦ if x i = y 0 then 0 else if x i = y 1 then 1 else 2 with hβ
      have hsub : ∀ j, (Finset.univ.filter fun i ↦ x i = y j) ⊆
          Finset.univ.filter fun i ↦ β i = j := by
        intro j i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact B0068.ite_three_eq hinj hi
      have htot := sum_card_filter β
      have hc0 := Finset.card_le_card (hsub 0)
      have hc1 := Finset.card_le_card (hsub 1)
      have hc2 := Finset.card_le_card (hsub 2)
      have hN : (Finset.univ.filter fun i ↦ x i = y 0).card +
          (Finset.univ.filter fun i ↦ x i = y 1).card +
          (Finset.univ.filter fun i ↦ x i = y 2).card ≤ 2 * m := by omega
      have hR : ((Finset.univ.filter fun i ↦ x i = y 0).card : ℝ) +
          (Finset.univ.filter fun i ↦ x i = y 1).card +
          (Finset.univ.filter fun i ↦ x i = y 2).card ≤ 2 * m := by exact_mod_cast hN
      have l0 := hlt 0
      have l1 := hlt 1
      have l2 := hlt 2
      have e : (m : ℝ) * (1 - ∠ (y (0 + 1)) (y 0) (y (0 + 2)) / π) +
          m * (1 - ∠ (y (1 + 1)) (y 1) (y (1 + 2)) / π) +
          m * (1 - ∠ (y (2 + 1)) (y 2) (y (2 + 2)) / π) = 2 * m := by
        linear_combination (-(m : ℝ)) * hq
      linarith
  · rintro ⟨y₁, y₂, hne, h1, h2, hxi⟩
    refine key.2 ⟨fun i ↦ subset_convexHull ℝ _ (Set.mem_range_self i),
      Or.inl ⟨y₁, y₂, ?_, ?_⟩⟩
    · ext z
      constructor
      · rintro ⟨i, rfl⟩
        rcases hxi i with h | h <;> simp [h]
      · intro hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · obtain ⟨i, hi⟩ :=
            Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter fun i ↦ x i = z).card)
          exact ⟨i, (Finset.mem_filter.1 hi).2⟩
        · obtain ⟨i, hi⟩ :=
            Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter fun i ↦ x i = z).card)
          exact ⟨i, (Finset.mem_filter.1 hi).2⟩
    · simp only [Finset.sum_const, nsmul_eq_mul, mul_one, h1, h2, min_self]

theorem cor_odd_shape (m d : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m + 1) → EuclideanSpace ℝ (Fin d))
    (hμ : 0 < firstIntrinsicVolume x)
    (h : medianValue (fun _ ↦ 1) x =
      (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) * firstIntrinsicVolume x) :
    ∃ y : Fin 3 → EuclideanSpace ℝ (Fin d), AffineIndependent ℝ y ∧
      (Finset.univ.filter fun i ↦ x i = y 0).card = m ∧
      (Finset.univ.filter fun i ↦ x i = y 1).card = m ∧
      (Finset.univ.filter fun i ↦ x i = y 2).card = 1 ∧
      ∠ (y 1) (y 0) (y 2) = 2 * arcsin (1 / (2 * m)) ∧
      ∠ (y 0) (y 1) (y 2) = 2 * arcsin (1 / (2 * m)) ∧
      ∠ (y 0) (y 2) (y 1) = π - 4 * arcsin (1 / (2 * m)) ∧
      ‖y 2 - y 0‖ = ‖y 2 - y 1‖ := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨y, hind, h0, h1, h2, hs0, hs1⟩ := (thm_odd_equality m d hm x hμ).1 h
  have harc : ∀ a b c : EuclideanSpace ℝ (Fin d), sin (∠ a b c / 2) = 1 / (2 * m) →
      ∠ a b c = 2 * arcsin (1 / (2 * m)) := by
    intro a b c hs
    rw [← hs, arcsin_sin (by linarith [angle_nonneg a b c, pi_pos])
      (by linarith [angle_le_pi a b c])]
    ring
  have e0 := harc _ _ _ hs0
  have e1 := harc _ _ _ hs1
  have hsum := angle_add_angle_add_angle_eq_pi (p₁ := y 1) (p₂ := y 0) (y 2)
    (hind.injective.ne (by decide))
  rw [angle_comm (y 2) (y 1) (y 0)] at hsum
  have e2 : ∠ (y 0) (y 2) (y 1) = π - 4 * arcsin (1 / (2 * m)) := by linarith
  refine ⟨y, hind, h0, h1, h2, e0, e1, e2, ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  refine dist_eq_of_angle_eq_angle_of_angle_ne_pi ?_ ?_
  · rw [angle_comm, e0, angle_comm, e1]
  · rw [e2]
    intro hpi
    have := arcsin_pos.2 (div_pos one_pos (by linarith : (0 : ℝ) < 2 * m))
    linarith

theorem cor_odd_equilateral (d : ℕ) (x : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    (0 < firstIntrinsicVolume x ∧ medianValue (fun _ ↦ 1) x = 2 / √3 * firstIntrinsicVolume x) ↔
      x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0 ∧ ‖x 0 - x 1‖ = ‖x 1 - x 2‖ ∧
        ‖x 1 - x 2‖ = ‖x 2 - x 0‖ := by
  classical
  have hc : ((1 : ℕ) : ℝ) ^ 2 / √(((1 : ℕ) : ℝ) ^ 2 - 1 / 4) = 2 / √3 := by
    rw [Nat.cast_one, one_pow, show (1 : ℝ) - 1 / 4 = 3 / 2 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq (by norm_num), one_div_div]
  have hpi3 : ∀ a b c : EuclideanSpace ℝ (Fin d), sin (∠ a b c / 2) = 1 / (2 * ((1 : ℕ) : ℝ)) →
      ∠ a b c = π / 3 := by
    intro a b c hs
    rw [Nat.cast_one, mul_one] at hs
    have e := arcsin_sin (x := ∠ a b c / 2) (by linarith [angle_nonneg a b c, pi_pos])
      (by linarith [angle_le_pi a b c])
    rw [hs, ← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])] at e
    linarith
  constructor
  · rintro ⟨hμ, h⟩
    have key := thm_odd_equality 1 d le_rfl x hμ
    rw [hc] at key
    obtain ⟨y, hind, h0, h1, h2, hs0, hs1⟩ := key.1 h
    have hinj := hind.injective
    have a0 := hpi3 _ _ _ hs0
    have a1 := hpi3 _ _ _ hs1
    have hsum := angle_add_angle_add_angle_eq_pi (p₁ := y 1) (p₂ := y 0) (y 2) (hinj.ne (by decide))
    rw [angle_comm (y 2) (y 1) (y 0)] at hsum
    have a2 : ∠ (y 0) (y 2) (y 1) = π / 3 := by linarith
    have hne : π / 3 ≠ π := by intro h; linarith [pi_pos]
    have d1 : dist (y 2) (y 0) = dist (y 2) (y 1) :=
      dist_eq_of_angle_eq_angle_of_angle_ne_pi (by rw [angle_comm, a0, angle_comm, a1])
        (by rw [a2]; exact hne)
    have d2 : dist (y 0) (y 1) = dist (y 0) (y 2) :=
      dist_eq_of_angle_eq_angle_of_angle_ne_pi (by rw [a1, a2]) (by rw [a0]; exact hne)
    have hall : ∀ j l : Fin 3, j ≠ l → dist (y j) (y l) = dist (y 0) (y 1) := by
      intro j l hjl
      rcases fin_three_cases j with rfl | rfl | rfl <;>
        rcases fin_three_cases l with rfl | rfl | rfl <;>
        first | exact absurd rfl hjl |
          linarith [dist_comm (y 0) (y 1), dist_comm (y 0) (y 2), dist_comm (y 1) (y 2)]
    have h0' : (Finset.univ.filter fun i : Fin 3 ↦ x i = y 0).card = 1 := h0
    have h1' : (Finset.univ.filter fun i : Fin 3 ↦ x i = y 1).card = 1 := h1
    have h2' : (Finset.univ.filter fun i : Fin 3 ↦ x i = y 2).card = 1 := h2
    obtain ⟨b0, hb0⟩ := Finset.card_eq_one.1 h0'
    obtain ⟨b1, hb1⟩ := Finset.card_eq_one.1 h1'
    obtain ⟨b2, hb2⟩ := Finset.card_eq_one.1 h2'
    have m0 : ∀ i, x i = y 0 ↔ i = b0 := fun i ↦ by simpa using Finset.ext_iff.1 hb0 i
    have m1 : ∀ i, x i = y 1 ↔ i = b1 := fun i ↦ by simpa using Finset.ext_iff.1 hb1 i
    have m2 : ∀ i, x i = y 2 ↔ i = b2 := fun i ↦ by simpa using Finset.ext_iff.1 hb2 i
    have hd : ∀ a b c i : Fin 3, a ≠ b → a ≠ c → b ≠ c → i = a ∨ i = b ∨ i = c := by decide
    have n01 : b0 ≠ b1 := by
      intro e
      rw [e] at m0
      exact absurd (hinj (((m0 b1).2 rfl).symm.trans ((m1 b1).2 rfl))) (by decide)
    have n02 : b0 ≠ b2 := by
      intro e
      rw [e] at m0
      exact absurd (hinj (((m0 b2).2 rfl).symm.trans ((m2 b2).2 rfl))) (by decide)
    have n12 : b1 ≠ b2 := by
      intro e
      rw [e] at m1
      exact absurd (hinj (((m1 b2).2 rfl).symm.trans ((m2 b2).2 rfl))) (by decide)
    have hxy : ∀ i, x i = y 0 ∨ x i = y 1 ∨ x i = y 2 := by
      intro i
      rcases hd b0 b1 b2 i n01 n02 n12 with e | e | e
      · exact Or.inl ((m0 i).2 e)
      · exact Or.inr (Or.inl ((m1 i).2 e))
      · exact Or.inr (Or.inr ((m2 i).2 e))
    have hxinj : ∀ i l, x i = x l → i = l := by
      intro i l h
      rcases hxy i with e | e | e
      · exact ((m0 i).1 e).trans ((m0 l).1 (h.symm.trans e)).symm
      · exact ((m1 i).1 e).trans ((m1 l).1 (h.symm.trans e)).symm
      · exact ((m2 i).1 e).trans ((m2 l).1 (h.symm.trans e)).symm
    have hdist : ∀ i l, i ≠ l → dist (x i) (x l) = dist (y 0) (y 1) := by
      intro i l hil
      rcases hxy i with e | e | e <;> rcases hxy l with f | f | f <;> rw [e, f] <;>
        first | exact absurd (hxinj i l (e.trans f.symm)) hil | exact hall _ _ (by decide)
    refine ⟨fun h ↦ absurd (hxinj 0 1 h) (by decide), fun h ↦ absurd (hxinj 1 2 h) (by decide),
      fun h ↦ absurd (hxinj 2 0 h) (by decide), ?_, ?_⟩
    · rw [← dist_eq_norm, ← dist_eq_norm, hdist 0 1 (by decide), hdist 1 2 (by decide)]
    · rw [← dist_eq_norm, ← dist_eq_norm, hdist 1 2 (by decide), hdist 2 0 (by decide)]
  · rintro ⟨n01, n12, n20, e1, e2⟩
    have hμ : 0 < firstIntrinsicVolume x :=
      (norm_pos_iff.2 (sub_ne_zero.2 n01)).trans_le (dist_le_firstIntrinsicVolume x 0 1)
    have heq3 : ∀ p q r : EuclideanSpace ℝ (Fin d), p ≠ q → ‖p - q‖ = ‖r - q‖ →
        ‖p - q‖ = ‖p - r‖ → ∠ p q r = π / 3 := by
      intro p q r hpq h1 h2
      have hs : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
      have hcos : cos (∠ p q r) = cos (π / 3) := by
        rw [cos_pi_div_three, EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub,
          vsub_eq_sub]
        have hsub : p - q - (r - q) = p - r := by abel
        have h3 := norm_sub_sq_real (p - q) (r - q)
        rw [hsub, ← h2, ← h1] at h3
        rw [← h1, div_eq_iff (by positivity)]
        linear_combination h3 / 2
      exact injOn_cos ⟨angle_nonneg p q r, angle_le_pi p q r⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hcos
    have α0 : ∠ (x 1) (x 0) (x 2) = π / 3 := heq3 _ _ _ (Ne.symm n01)
      (by rw [norm_sub_rev (x 1) (x 0)]; exact e1.trans e2)
      (by rw [norm_sub_rev (x 1) (x 0)]; exact e1)
    have α1 : ∠ (x 0) (x 1) (x 2) = π / 3 := heq3 _ _ _ n01
      (e1.trans (norm_sub_rev _ _)) ((e1.trans e2).trans (norm_sub_rev _ _))
    have hind : AffineIndependent ℝ x := by
      have e : x = ![x 0, x 1, x 2] := by
        funext i
        rcases fin_three_cases i with rfl | rfl | rfl <;> rfl
      rw [e]
      refine affineIndependent_iff_not_collinear_set.2 fun hcol ↦ ?_
      rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi, α1] at hcol
      rcases hcol with h | h | h | h
      · exact n01 h
      · exact n12 h.symm
      · linarith [pi_pos]
      · linarith [pi_pos]
    have hcard : ∀ j : Fin 3, (Finset.univ.filter fun i : Fin 3 ↦ x i = x j).card = 1 := by
      intro j
      refine Finset.card_eq_one.2 ⟨j, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases fin_three_cases i with rfl | rfl | rfl <;>
        rcases fin_three_cases j with rfl | rfl | rfl <;>
        simp [n01, n12, n20, n01.symm, n12.symm, n20.symm]
    have hs : ∀ α : ℝ, α = π / 3 → sin (α / 2) = 1 / (2 * ((1 : ℕ) : ℝ)) := by
      intro α hα
      rw [hα, Nat.cast_one, mul_one, show π / 3 / 2 = π / 6 by ring, sin_pi_div_six]
    have key := thm_odd_equality 1 d le_rfl x hμ
    rw [hc] at key
    exact ⟨hμ, key.2 ⟨x, hind, hcard 0, hcard 1, hcard 2, hs _ α0, hs _ α1⟩⟩

theorem cor_odd_example (m : ℕ) (hm : 1 ≤ m) (t h : ℝ)
    (ht : t = 1 / (2 * √((m : ℝ) ^ 2 - 1 / 4))) (hh : h = t / (1 - t ^ 2))
    (y : Fin 3 → EuclideanSpace ℝ (Fin 2)) (hy : y = ![!₂[-1 / 2, 0], !₂[1 / 2, 0], !₂[0, h]]) :
    0 < firstIntrinsicVolume (fun i ↦ y (oddSplit m i)) ∧
      medianValue (fun _ ↦ 1) (fun i ↦ y (oddSplit m i)) =
        (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) * firstIntrinsicVolume (fun i ↦ y (oddSplit m i)) := by
  classical
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set s := √((m : ℝ) ^ 2 - 1 / 4) with hs
  have hs2 : s ^ 2 = (m : ℝ) ^ 2 - 1 / 4 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have e : t * (2 * s) = 1 := by rw [ht, one_div, inv_mul_cancel₀ (mul_pos two_pos hs0).ne']
  have ht0 : 0 < t := by rw [ht]; exact div_pos one_pos (mul_pos two_pos hs0)
  have ht2 : t ^ 2 * (4 * (m : ℝ) ^ 2 - 1) = 1 := by
    linear_combination (2 * t * s + 1) * e - 4 * t ^ 2 * hs2
  have ht1 : t ^ 2 < 1 := by
    nlinarith [mul_nonneg (sq_nonneg t) (by nlinarith : (0 : ℝ) ≤ 4 * (m : ℝ) ^ 2 - 4)]
  have hq : 0 < 1 - t ^ 2 := by linarith
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hq0 := hq.ne'
  have hp0 := hp.ne'
  have inner2 : ∀ a b c e : ℝ,
      ⟪(!₂[a, b] : EuclideanSpace ℝ (Fin 2)), !₂[c, e]⟫ = a * c + b * e := by
    intro a b c e
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hy0 : y 0 = !₂[-1 / 2, 0] := by rw [hy]; rfl
  have hy1 : y 1 = !₂[1 / 2, 0] := by rw [hy]; rfl
  have hy2 : y 2 = !₂[0, h] := by rw [hy]; rfl
  set L := (1 + t ^ 2) / (2 * (1 - t ^ 2)) with hL
  have hL0 : 0 < L := by positivity
  have hLsq : 1 / 4 + h ^ 2 = L ^ 2 := by
    rw [hL, hh]
    field_simp
    ring
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪v, v⟫ = 1 / 4 + h ^ 2 → ‖v‖ = L := fun v hv ↦
    (sq_eq_sq₀ (norm_nonneg _) hL0.le).1 (by rw [← real_inner_self_eq_norm_sq, hv, hLsq])
  have hnorm1 : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪v, v⟫ = 1 → ‖v‖ = 1 := fun v hv ↦
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [← real_inner_self_eq_norm_sq, hv, one_pow])
  have hcosv : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, v⟫ = 1 / 2 → ‖u‖ = 1 → ‖v‖ = L →
      cos (InnerProductGeometry.angle u v) = (1 - t ^ 2) / (1 + t ^ 2) := by
    intro u v huv hu hv
    rw [InnerProductGeometry.cos_angle, huv, hu, hv, hL]
    field_simp
  have hsin : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, v⟫ = 1 / 2 → ‖u‖ = 1 → ‖v‖ = L →
      sin (InnerProductGeometry.angle u v / 2) = 1 / (2 * m) := by
    intro u v huv hu hv
    have hc := hcosv u v huv hu hv
    have h2 := cos_two_mul_eq_one_sub (InnerProductGeometry.angle u v / 2)
    rw [show 2 * (InnerProductGeometry.angle u v / 2) = InnerProductGeometry.angle u v by ring,
      hc] at h2
    have hsn : 0 ≤ sin (InnerProductGeometry.angle u v / 2) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [InnerProductGeometry.angle_nonneg u v])
        (by linarith [InnerProductGeometry.angle_le_pi u v, pi_pos])
    set S := sin (InnerProductGeometry.angle u v / 2) ^ 2 with hS
    have e1 : (1 - 2 * S) * (1 + t ^ 2) = 1 - t ^ 2 := by rw [← h2, div_mul_cancel₀ _ hp0]
    have e3 : t ^ 2 * (S * (2 * m) ^ 2 - 1) = 0 := by linear_combination S * ht2 - e1 / 2
    have e4 := (mul_eq_zero.1 e3).resolve_left (pow_pos ht0 2).ne'
    refine (sq_eq_sq₀ hsn (by positivity)).1 ?_
    rw [div_pow, one_pow, eq_div_iff (pow_pos (by linarith : (0 : ℝ) < 2 * m) 2).ne']
    linarith
  have i0 : ⟪y 1 - y 0, y 2 - y 0⟫ = 1 / 2 := by
    rw [hy0, hy1, hy2]
    simp only [inner_sub_left, inner_sub_right, inner2]
    ring
  have i1 : ⟪y 0 - y 1, y 2 - y 1⟫ = 1 / 2 := by
    rw [hy0, hy1, hy2]
    simp only [inner_sub_left, inner_sub_right, inner2]
    ring
  have n10 : ‖y 1 - y 0‖ = 1 := hnorm1 _ (by
    rw [hy0, hy1]
    simp only [inner_sub_left, inner_sub_right, inner2]
    ring)
  have n01 : ‖y 0 - y 1‖ = 1 := hnorm1 _ (by
    rw [hy0, hy1]
    simp only [inner_sub_left, inner_sub_right, inner2]
    ring)
  have n20 : ‖y 2 - y 0‖ = L := hnorm _ (by
    rw [hy0, hy2]
    simp only [inner_sub_left, inner_sub_right, inner2]
    ring)
  have n21 : ‖y 2 - y 1‖ = L := hnorm _ (by
    rw [hy1, hy2]
    simp only [inner_sub_left, inner_sub_right, inner2]
    ring)
  have hind : AffineIndependent ℝ y := by
    have ey : y = ![y 0, y 1, y 2] := by
      funext i
      rcases fin_three_cases i with rfl | rfl | rfl <;> rfl
    rw [ey]
    refine affineIndependent_iff_not_collinear_set.2 fun hcol ↦ ?_
    rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi] at hcol
    have hc1 : cos (∠ (y 0) (y 1) (y 2)) = (1 - t ^ 2) / (1 + t ^ 2) := by
      rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
      exact hcosv _ _ i1 n01 n21
    rcases hcol with h' | h' | h' | h'
    · rw [h', sub_self, norm_zero] at n01
      exact zero_ne_one n01
    · rw [h', sub_self, norm_zero] at n21
      exact hL0.ne n21
    · rw [h', cos_zero, eq_div_iff hp0] at hc1
      nlinarith [pow_pos ht0 2]
    · rw [h', cos_pi, eq_div_iff hp0] at hc1
      linarith
  have hinj := hind.injective
  have hfil : ∀ j : Fin 3, (Finset.univ.filter fun i ↦ y (oddSplit m i) = y j) =
      Finset.univ.filter fun i ↦ oddSplit m i = j := by
    intro j
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hinj.eq_iff
  have c0 : (Finset.univ.filter fun i ↦ y (oddSplit m i) = y 0).card = m := by
    rw [hfil]
    have e' : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ oddSplit m i = 0) =
        Finset.univ.filter fun i : Fin (2 * m + 1) ↦ (i : ℕ) < m := by
      ext i
      simp [(oddSplit_iff m i).1]
    rw [e', card_filter_fin (2 * m + 1) (fun i ↦ i < m)]
    have e2 : (Finset.range (2 * m + 1)).filter (fun i ↦ i < m) = Finset.range m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e2, Finset.card_range]
  have c1 : (Finset.univ.filter fun i ↦ y (oddSplit m i) = y 1).card = m := by
    rw [hfil]
    have e' : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ oddSplit m i = 1) =
        Finset.univ.filter fun i : Fin (2 * m + 1) ↦ m ≤ (i : ℕ) ∧ (i : ℕ) < 2 * m := by
      ext i
      simp [(oddSplit_iff m i).2.1]
    rw [e', card_filter_fin (2 * m + 1) (fun i ↦ m ≤ i ∧ i < 2 * m)]
    have e2 : (Finset.range (2 * m + 1)).filter (fun i ↦ m ≤ i ∧ i < 2 * m) =
        Finset.Ico m (2 * m) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [e2, Nat.card_Ico]
    omega
  have c2 : (Finset.univ.filter fun i ↦ y (oddSplit m i) = y 2).card = 1 := by
    rw [hfil]
    have e' : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ oddSplit m i = 2) =
        Finset.univ.filter fun i : Fin (2 * m + 1) ↦ 2 * m ≤ (i : ℕ) := by
      ext i
      simp [(oddSplit_iff m i).2.2]
    rw [e', card_filter_fin (2 * m + 1) (fun i ↦ 2 * m ≤ i)]
    have e2 : (Finset.range (2 * m + 1)).filter (fun i ↦ 2 * m ≤ i) = {2 * m} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    rw [e2, Finset.card_singleton]
  have s0 : sin (∠ (y 1) (y 0) (y 2) / 2) = 1 / (2 * m) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
    exact hsin _ _ i0 n10 n20
  have s1 : sin (∠ (y 0) (y 1) (y 2) / 2) = 1 / (2 * m) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
    exact hsin _ _ i1 n01 n21
  have ho0 : oddSplit m ⟨0, by omega⟩ = 0 := (oddSplit_iff m _).1.2 (by show 0 < m; omega)
  have ho2 : oddSplit m ⟨2 * m, by omega⟩ = 2 :=
    (oddSplit_iff m _).2.2.2 (by show 2 * m ≤ 2 * m; omega)
  have hdl : ‖y (oddSplit m ⟨0, by omega⟩) - y (oddSplit m ⟨2 * m, by omega⟩)‖ ≤
      firstIntrinsicVolume (fun i ↦ y (oddSplit m i)) :=
    dist_le_firstIntrinsicVolume (fun i ↦ y (oddSplit m i)) ⟨0, by omega⟩ ⟨2 * m, by omega⟩
  rw [ho0, ho2] at hdl
  have hμ : 0 < firstIntrinsicVolume (fun i ↦ y (oddSplit m i)) :=
    (norm_pos_iff.2 (sub_ne_zero.2 (hinj.ne (by decide)))).trans_le hdl
  exact ⟨hμ, (thm_odd_equality m 2 hm _ hμ).2 ⟨y, hind, c0, c1, c2, s0, s1⟩⟩

end P0015Equality
