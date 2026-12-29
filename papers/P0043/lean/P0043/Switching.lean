module

public import P0043.Conflict

@[expose] public section

namespace P0043

open B0114 Matrix

theorem indepNum_compl_conflictGraph_sign {R S : Type} [Fintype R] [DecidableEq R] [Fintype S]
    [DecidableEq S] [Nonempty R] [Nonempty S] (D : R → S → ℤˣ) :
    (conflictGraph D)ᶜ.indepNum = 2 := by
  obtain ⟨r⟩ := ‹Nonempty R›
  obtain ⟨s⟩ := ‹Nonempty S›
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (conflictGraph D)ᶜ.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    by_contra hlt
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (not_le.mp hlt)
    have hconf : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → x.Conflict y := by
      intro x hx y hy hxy
      by_contra hn
      exact hI.isIndepSet hx hy hxy ((SimpleGraph.compl_adj _ _ _).mpr ⟨hxy, hn⟩)
    exact no_conflict_triangle (hconf a ha b hb hab) (hconf a ha c hc hac) (hconf b hb c hc hbc)
  · let v : SignVertex D := ⟨r, s, 1, D r s, one_mul _⟩
    let w : SignVertex D := ⟨r, s, -1, -D r s, by rw [neg_mul_neg, one_mul]⟩
    have hvw : v ≠ w := fun e => (show (1 : ℤˣ) ≠ -1 by decide) (congrArg SignVertex.a e)
    have hconf : v.Conflict w := Or.inl ⟨rfl, show (1 : ℤˣ) ≠ -1 by decide⟩
    have hind : (conflictGraph D)ᶜ.IsIndepSet ({v, w} : Finset (SignVertex D)) := by
      intro x hx y hy hxy hadj
      rw [SimpleGraph.compl_adj] at hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · exact hadj.2 hconf
      · exact hadj.2 (conflict_comm.mp hconf)
      · exact hxy rfl
    have := hind.card_le_indepNum
    rwa [Finset.card_pair hvw] at this

theorem units_val_mul_eq : ∀ u v : ℤˣ, ((u * v : ℤˣ) : ℤ) =
    (if u = 1 ∧ v = 1 then 1 else 0) + (if u = -1 ∧ v = -1 then 1 else 0) -
      (if u = 1 ∧ v = -1 then 1 else 0) - (if u = -1 ∧ v = 1 then 1 else 0) := by
  decide

theorem weighted_rank_normalized {F K : Type*} [Field F] [Fintype K] [DecidableEq K]
    {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] {D : R → S → ℤˣ}
    (lab : K → SignVertex D) (M : Matrix K K F)
    (hN1 : ∀ k k', lab k = lab k' → M k k' = if k = k' then 1 else 0)
    (hN2 : ∀ k k', lab k ≠ lab k' → ¬ (lab k).Conflict (lab k') → M k k' = 0) :
    7 * (Fintype.card K : ℤ) + 3 * ∑ k, ((D (lab k).r (lab k).s : ℤˣ) : ℤ) ≤
      24 * (M.rank : ℤ) := by
  have hrow1 := rank_bound_rowFirst lab M hN1 hN2 1 1
  have hrow2 := rank_bound_rowFirst lab M hN1 hN2 (-1) (-1)
  simp only [neg_neg] at hrow1 hrow2
  have hcard := card_eq_four lab
  have hterm : ∀ k, ((D (lab k).r (lab k).s : ℤˣ) : ℤ) =
      (if (lab k).a = 1 ∧ (lab k).b = 1 then 1 else 0) +
        (if (lab k).a = -1 ∧ (lab k).b = -1 then 1 else 0) -
        (if (lab k).a = 1 ∧ (lab k).b = -1 then 1 else 0) -
        (if (lab k).a = -1 ∧ (lab k).b = 1 then 1 else 0) := fun k => by
    rw [← (lab k).mul_eq]
    exact units_val_mul_eq _ _
  have hsum : ∑ k, ((D (lab k).r (lab k).s : ℤˣ) : ℤ) =
      (Fintype.card {k // (lab k).a = 1 ∧ (lab k).b = 1} : ℤ) +
        Fintype.card {k // (lab k).a = -1 ∧ (lab k).b = -1} -
        Fintype.card {k // (lab k).a = 1 ∧ (lab k).b = -1} -
        Fintype.card {k // (lab k).a = -1 ∧ (lab k).b = 1} := by
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_boole,
      Fintype.card_subtype]
  rw [hsum]
  omega

theorem conflict_rank_weighted (F : Type) [Field F] {R S : Type} [Fintype R] [DecidableEq R]
    [Fintype S] [DecidableEq S] (D : R → S → ℤˣ) (K : Type) [Fintype K] [DecidableEq K]
    (lab : K → SignVertex D) (M : Matrix K K F)
    (hunit : ∀ v : SignVertex D, IsUnit (M.submatrix (fun k : {k // lab k = v} => k.1)
      (fun k : {k // lab k = v} => k.1)))
    (hsupp : ∀ k k', lab k ≠ lab k' → ¬ (lab k).Conflict (lab k') → M k k' = 0) :
    7 * (Fintype.card K : ℤ) + 3 * ∑ k, ((D (lab k).r (lab k).s : ℤˣ) : ℤ) ≤
      24 * (M.rank : ℤ) := by
  obtain ⟨M', hrank, hN1, hN2⟩ := exists_normalized lab SignVertex.Conflict M hunit hsupp
  have h := weighted_rank_normalized lab M' hN1 hN2
  have hr : (M'.rank : ℤ) ≤ M.rank := by exact_mod_cast hrank
  linarith

def switchVertex {R S : Type*} {D : R → S → ℤˣ} (ε : R → ℤˣ) (δ : S → ℤˣ) (v : SignVertex D) :
    SignVertex (fun r s => ε r * D r s * δ s) :=
  ⟨v.r, v.s, ε v.r * v.a, v.b * δ v.s, by
    show ε v.r * v.a * (v.b * δ v.s) = ε v.r * D v.r v.s * δ v.s
    rw [← v.mul_eq]
    simp only [mul_assoc]⟩

theorem switchVertex_conflict_iff {R S : Type*} {D : R → S → ℤˣ} (ε : R → ℤˣ) (δ : S → ℤˣ)
    (v w : SignVertex D) :
    (switchVertex ε δ v).Conflict (switchVertex ε δ w) ↔ v.Conflict w := by
  simp only [SignVertex.Conflict, switchVertex]
  constructor
  · rintro (⟨hr, ha⟩ | ⟨hs, hb⟩)
    · exact Or.inl ⟨hr, fun e => ha (by rw [hr, e])⟩
    · exact Or.inr ⟨hs, fun e => hb (by rw [hs, e])⟩
  · rintro (⟨hr, ha⟩ | ⟨hs, hb⟩)
    · refine Or.inl ⟨hr, fun e => ha ?_⟩
      rw [hr] at e
      exact mul_left_cancel e
    · refine Or.inr ⟨hs, fun e => hb ?_⟩
      rw [hs] at e
      exact mul_right_cancel e

theorem switchVertex_eq_iff {R S : Type*} {D : R → S → ℤˣ} (ε : R → ℤˣ) (δ : S → ℤˣ)
    {v w : SignVertex D} : switchVertex ε δ v = switchVertex ε δ w ↔ v = w := by
  constructor
  · intro e
    have hr' := congrArg SignVertex.r e
    have hs' := congrArg SignVertex.s e
    have ha' := congrArg SignVertex.a e
    have hr : v.r = w.r := hr'
    have hs : v.s = w.s := hs'
    have ha : ε v.r * v.a = ε w.r * w.a := ha'
    rw [hr] at ha
    exact SignVertex.eq_of_r_s_a hr hs (mul_left_cancel ha)
  · rintro rfl
    rfl

theorem conflict_rank_switched (F : Type) [Field F] {R S : Type} [Fintype R] [DecidableEq R]
    [Fintype S] [DecidableEq S] (D : R → S → ℤˣ) (K : Type) [Fintype K] [DecidableEq K]
    (lab : K → SignVertex D) (M : Matrix K K F)
    (hunit : ∀ v : SignVertex D, IsUnit (M.submatrix (fun k : {k // lab k = v} => k.1)
      (fun k : {k // lab k = v} => k.1)))
    (hsupp : ∀ k k', lab k ≠ lab k' → ¬ (lab k).Conflict (lab k') → M k k' = 0)
    (ε : R → ℤˣ) (δ : S → ℤˣ) :
    7 * (Fintype.card K : ℤ) +
        3 * ∑ k, ((ε (lab k).r * D (lab k).r (lab k).s * δ (lab k).s : ℤˣ) : ℤ) ≤
      24 * (M.rank : ℤ) := by
  obtain ⟨M', hrank, hN1, hN2⟩ := exists_normalized lab SignVertex.Conflict M hunit hsupp
  have h : 7 * (Fintype.card K : ℤ) +
        3 * ∑ k, ((ε (lab k).r * D (lab k).r (lab k).s * δ (lab k).s : ℤˣ) : ℤ) ≤
      24 * (M'.rank : ℤ) :=
    weighted_rank_normalized (fun k => switchVertex ε δ (lab k)) M'
      (fun k k' e => hN1 k k' ((switchVertex_eq_iff ε δ).mp e))
      (fun k k' hne hc => hN2 k k' (fun e => hne ((switchVertex_eq_iff ε δ).mpr e))
        (fun c => hc ((switchVertex_conflict_iff ε δ _ _).mpr c)))
  have hr : (M'.rank : ℤ) ≤ M.rank := by exact_mod_cast hrank
  linarith

def signVertexEquiv {R S : Type*} (D : R → S → ℤˣ) : SignVertex D ≃ R × S × ℤˣ where
  toFun v := (v.r, v.s, v.a)
  invFun x := ⟨x.1, x.2.1, x.2.2, x.2.2⁻¹ * D x.1 x.2.1, mul_inv_cancel_left _ _⟩
  left_inv v := SignVertex.ext rfl rfl rfl (by
    change v.a⁻¹ * D v.r v.s = v.b
    rw [← v.mul_eq, inv_mul_cancel_left])
  right_inv _ := rfl

theorem sum_signVertex_triple {R S : Type*} [Fintype R] [Fintype S] (D : R → S → ℤˣ)
    (f : R → S → ℤˣ → ℤ) :
    ∑ v : SignVertex D, f v.r v.s v.a = ∑ r, ∑ s, ∑ a, f r s a := by
  calc ∑ v : SignVertex D, f v.r v.s v.a = ∑ x : R × S × ℤˣ, f x.1 x.2.1 x.2.2 :=
        Fintype.sum_equiv (signVertexEquiv D) _ _ fun _ => rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

theorem sum_signVertex_two {R S : Type*} [Fintype R] [Fintype S] (D : R → S → ℤˣ)
    (g : R → S → ℤ) : ∑ v : SignVertex D, g v.r v.s = 2 * ∑ r, ∑ s, g r s := by
  have h := sum_signVertex_triple D fun r s _ => g r s
  refine h.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_units_int, nsmul_eq_mul,
    Finset.mul_sum, Nat.cast_ofNat]

noncomputable def strategySet {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (D : R → S → ℤˣ) (ε : R → ℤˣ) (δ : S → ℤˣ) : Finset (SignVertex D) :=
  Finset.univ.filter fun v => v.a = ε v.r ∧ v.b = δ v.s

theorem isIndepSet_strategySet {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R]
    [DecidableEq S] (D : R → S → ℤˣ) (ε : R → ℤˣ) (δ : S → ℤˣ) :
    (conflictGraph D).IsIndepSet (strategySet D ε δ : Set (SignVertex D)) := by
  intro v hv w hw _ hc
  rw [Finset.mem_coe, strategySet, Finset.mem_filter] at hv hw
  rcases hc with ⟨hr, ha⟩ | ⟨hs, hb⟩
  · exact ha (by rw [hv.2.1, hw.2.1, hr])
  · exact hb (by rw [hv.2.2, hw.2.2, hs])

theorem indicator_strategy : ∀ a b e d : ℤˣ,
    2 * (((if a = e ∧ b = d then 1 else 0 : ℕ)) : ℤ) =
      (if a = e then 1 else 0) * (1 + ((e * (a * b) * d : ℤˣ) : ℤ)) := by
  decide

theorem two_mul_card_strategySet {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R]
    [DecidableEq S] (D : R → S → ℤˣ) (ε : R → ℤˣ) (δ : S → ℤˣ) :
    2 * ((strategySet D ε δ).card : ℤ) = Fintype.card R * Fintype.card S +
      ∑ r, ∑ s, ((ε r * D r s * δ s : ℤˣ) : ℤ) := by
  have h1 : 2 * ((strategySet D ε δ).card : ℤ) = ∑ v : SignVertex D,
      (if v.a = ε v.r then 1 else 0) * (1 + ((ε v.r * D v.r v.s * δ v.s : ℤˣ) : ℤ)) := by
    rw [strategySet, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← v.mul_eq]
    exact indicator_strategy _ _ _ _
  have h2 := h1.trans (sum_signVertex_triple D fun r s a =>
    (if a = ε r then 1 else 0) * (1 + ((ε r * D r s * δ s : ℤˣ) : ℤ)))
  rw [h2]
  have h3 : ∀ r s, ∑ a : ℤˣ, (if a = ε r then (1 : ℤ) else 0) *
      (1 + ((ε r * D r s * δ s : ℤˣ) : ℤ)) = 1 + ((ε r * D r s * δ s : ℤˣ) : ℤ) := by
    intro r s
    rw [Fintype.sum_eq_single (ε r) fun a ha => by rw [ite_eq_right ha, zero_mul], ite_eq_left rfl,
      one_mul]
  simp only [h3, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]

theorem indepNum_conflictGraph_strategies {R S : Type} [Fintype R] [DecidableEq R] [Fintype S]
    [DecidableEq S] (D : R → S → ℤˣ) :
    (∀ (ε : R → ℤˣ) (δ : S → ℤˣ), (Fintype.card R * Fintype.card S : ℤ) +
        ∑ r, ∑ s, ((ε r * D r s * δ s : ℤˣ) : ℤ) ≤ 2 * ((conflictGraph D).indepNum : ℤ)) ∧
      ∃ (ε : R → ℤˣ) (δ : S → ℤˣ), 2 * ((conflictGraph D).indepNum : ℤ) =
        Fintype.card R * Fintype.card S + ∑ r, ∑ s, ((ε r * D r s * δ s : ℤˣ) : ℤ) := by
  have hlow : ∀ (ε : R → ℤˣ) (δ : S → ℤˣ), (Fintype.card R * Fintype.card S : ℤ) +
      ∑ r, ∑ s, ((ε r * D r s * δ s : ℤˣ) : ℤ) ≤ 2 * ((conflictGraph D).indepNum : ℤ) := by
    intro ε δ
    rw [← two_mul_card_strategySet]
    have := (isIndepSet_strategySet D ε δ).card_le_indepNum
    have h' : ((strategySet D ε δ).card : ℤ) ≤ (conflictGraph D).indepNum := by
      exact_mod_cast this
    linarith
  refine ⟨hlow, ?_⟩
  classical
  obtain ⟨I, hI⟩ := (conflictGraph D).exists_isNIndepSet_indepNum
  let ε : R → ℤˣ := fun r => if h : ∃ v ∈ I, v.r = r then (Classical.choose h).a else 1
  let δ : S → ℤˣ := fun s => if h : ∃ v ∈ I, v.s = s then (Classical.choose h).b else 1
  have hsub : I ⊆ strategySet D ε δ := by
    intro v hv
    rw [strategySet, Finset.mem_filter]
    refine ⟨Finset.mem_univ v, ?_, ?_⟩
    · have h : ∃ w ∈ I, w.r = v.r := ⟨v, hv, rfl⟩
      simp only [ε, dite_eq_left h]
      obtain ⟨hw, hwr⟩ := Classical.choose_spec h
      by_contra hne
      by_cases heq : Classical.choose h = v
      · exact hne (by rw [heq])
      · exact hI.isIndepSet hw hv heq (Or.inl ⟨hwr, fun e => hne e.symm⟩)
    · have h : ∃ w ∈ I, w.s = v.s := ⟨v, hv, rfl⟩
      simp only [δ, dite_eq_left h]
      obtain ⟨hw, hws⟩ := Classical.choose_spec h
      by_contra hne
      by_cases heq : Classical.choose h = v
      · exact hne (by rw [heq])
      · exact hI.isIndepSet hw hv heq (Or.inr ⟨hws, fun e => hne e.symm⟩)
  refine ⟨ε, δ, le_antisymm ?_ (hlow ε δ)⟩
  rw [← two_mul_card_strategySet]
  have := Finset.card_le_card hsub
  rw [hI.card_eq] at this
  have h' : ((conflictGraph D).indepNum : ℤ) ≤ (strategySet D ε δ).card := by
    exact_mod_cast this
  linarith

theorem sum_switched_signVertex {R S : Type} [Fintype R] [Fintype S] (D : R → S → ℤˣ)
    (ε : R → ℤˣ) (δ : S → ℤˣ) :
    ∑ v : SignVertex D, ((ε v.r * D v.r v.s * δ v.s : ℤˣ) : ℤ) =
      2 * ∑ r, ∑ s, ((ε r * D r s * δ s : ℤˣ) : ℤ) :=
  sum_signVertex_two D fun r s => ((ε r * D r s * δ s : ℤˣ) : ℤ)

theorem haemers_ge_switched (F : Type) [Field F] {R S : Type} [Fintype R] [DecidableEq R]
    [Fintype S] [DecidableEq S] (D : R → S → ℤˣ) (ε : R → ℤˣ) (δ : S → ℤˣ) :
    (14 * ((Fintype.card R : ℝ) * Fintype.card S) +
        6 * (((∑ r, ∑ s, ((ε r * D r s * δ s : ℤˣ) : ℤ) : ℤ)) : ℝ)) / 24 ≤
      fractionalHaemers (conflictGraph D) F := by
  unfold fractionalHaemers
  refine le_ciInf fun p => ?_
  obtain ⟨d, M, hM⟩ := p
  dsimp only
  have hu : ∀ v : SignVertex D, IsUnit (M.submatrix (fun k : {k // Prod.fst k = v} => k.1)
      (fun k : {k // Prod.fst k = v} => k.1)) := by
    intro v
    have : M.submatrix (fun k : {k // Prod.fst k = v} => k.1)
        (fun k : {k // Prod.fst k = v} => k.1) = 1 := by
      ext a b
      obtain ⟨⟨va, i⟩, ha⟩ := a
      obtain ⟨⟨vb, j⟩, hb⟩ := b
      simp only at ha hb
      subst ha hb
      simp [hM.1, Matrix.one_apply]
    rw [this]
    exact isUnit_one
  have h := conflict_rank_switched F D (SignVertex D × Fin d) Prod.fst M hu
    (fun k k' h hc => hM.2 _ _ h hc _ _) ε δ
  have hsum : ∑ k : SignVertex D × Fin d,
      ((ε k.1.r * D k.1.r k.1.s * δ k.1.s : ℤˣ) : ℤ) =
        (d : ℕ) * (2 * ∑ r, ∑ s, ((ε r * D r s * δ s : ℤˣ) : ℤ)) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_switched_signVertex]
  rw [hsum, Fintype.card_prod, card_signVertex, Fintype.card_fin] at h
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  have hd : (0 : ℝ) < ((d : ℕ) : ℝ) := by exact_mod_cast d.pos
  have h3 : (14 * ((Fintype.card R : ℤ) * Fintype.card S) +
      6 * ∑ r, ∑ s, ((ε r * D r s * δ s : ℤˣ) : ℤ)) * ((d : ℕ) : ℤ) ≤ 24 * (M.rank : ℤ) := by
    linarith
  have h4 : (((14 * ((Fintype.card R : ℤ) * Fintype.card S) +
      6 * ∑ r, ∑ s, ((ε r * D r s * δ s : ℤˣ) : ℤ)) * ((d : ℕ) : ℤ) : ℤ) : ℝ) ≤
        ((24 * (M.rank : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast h3
  push_cast at h4 ⊢
  rw [div_le_div_iff₀ (by norm_num) hd]
  linarith

theorem haemers_ge_indepNum (F : Type) [Field F] {R S : Type} [Fintype R] [DecidableEq R]
    [Fintype S] [DecidableEq S] (D : R → S → ℤˣ) :
    (2 * ((Fintype.card R : ℝ) * Fintype.card S) + 3 * (conflictGraph D).indepNum) / 6 ≤
      fractionalHaemers (conflictGraph D) F := by
  obtain ⟨ε, δ, he⟩ := (indepNum_conflictGraph_strategies D).2
  refine le_trans (le_of_eq ?_) (haemers_ge_switched F D ε δ)
  have he' : 2 * ((conflictGraph D).indepNum : ℝ) = (Fintype.card R : ℝ) * Fintype.card S +
      (((∑ r, ∑ s, ((ε r * D r s * δ s : ℤˣ) : ℤ) : ℤ)) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) he
    push_cast at this ⊢
    linarith
  rw [div_eq_div_iff (by norm_num) (by norm_num)]
  linarith

theorem minrank_ge_indepNum (F : Type) [Field F] {R S : Type} [Fintype R] [DecidableEq R]
    [Fintype S] [DecidableEq S] (D : R → S → ℤˣ) :
    2 * (Fintype.card R * Fintype.card S) + 3 * (conflictGraph D).indepNum ≤
      6 * minrank (conflictGraph D) F := by
  obtain ⟨ε, δ, he⟩ := (indepNum_conflictGraph_strategies D).2
  obtain ⟨M, hd, hz, hr⟩ := exists_minrank (F := F) (conflictGraph D)
  have hu : ∀ v : SignVertex D, IsUnit (M.submatrix (fun k : {k // id k = v} => k.1)
      (fun k : {k // id k = v} => k.1)) := by
    intro v
    let _ : Unique {k : SignVertex D // id k = v} :=
      { default := ⟨v, rfl⟩, uniq := fun x => Subtype.ext x.2 }
    rw [isUnit_iff_isUnit_det, det_unique]
    exact (hd v).isUnit
  have h := conflict_rank_switched F D (SignVertex D) id M hu (fun k k' h hc => hz k k' h hc) ε δ
  simp only [id] at h
  rw [sum_switched_signVertex, card_signVertex] at h
  rw [← hr]
  have : (2 * (Fintype.card R * Fintype.card S) + 3 * (conflictGraph D).indepNum : ℤ) ≤
      6 * (M.rank : ℤ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h
    linarith
  exact_mod_cast this

def bentSign (r : Fin 4 → ZMod 2) : ℤˣ := (-1) ^ (r 0 * r 1 + r 2 * r 3).val

theorem sum_bentSign :
    ∑ r : Fin 4 → ZMod 2, ∑ s : Fin 4 → ZMod 2,
      ((bentSign r * innerProductSign 4 r s * bentSign s : ℤˣ) : ℤ) = 64 := by
  decide +kernel

theorem sum_innerProductSign_five :
    ∑ r : Fin 5 → ZMod 2, ∑ s : Fin 5 → ZMod 2,
      ((1 * innerProductSign 5 r s * 1 : ℤˣ) : ℤ) = 32 := by
  simp only [one_mul, mul_one]
  have hc : ∀ s : Fin 5 → ZMod 2, ∑ r : Fin 5 → ZMod 2,
      (((innerProductSign 5 r s : ℤˣ) : ℤ) : ℝ) = if s = 0 then 2 ^ 5 else 0 :=
    fun s => sum_character s
  have h : ((∑ r : Fin 5 → ZMod 2, ∑ s : Fin 5 → ZMod 2,
      ((innerProductSign 5 r s : ℤˣ) : ℤ) : ℤ) : ℝ) = 32 := by
    rw [Int.cast_sum]
    simp only [Int.cast_sum]
    rw [Finset.sum_comm]
    simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  exact_mod_cast h

theorem two_rpow_neg_five_half_le : (2 : ℝ) ^ (-((5 : ℕ) : ℝ) / 2) ≤ 17 / 96 := by
  have hs : (24 : ℝ) / 17 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hsplit : (2 : ℝ) ^ (-((5 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ (-(2 : ℝ)) * (Real.sqrt 2)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    norm_num
  have h4 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  have hinv : (Real.sqrt 2)⁻¹ ≤ 17 / 24 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  rw [hsplit, h4]
  linarith

theorem lovaszTheta_lt_haemers_four (F : Type) [Field F] {h : ℕ} (hh : 4 ≤ h) :
    lovaszTheta (conflictGraph (innerProductSign h)) <
      fractionalHaemers (conflictGraph (innerProductSign h)) F := by
  rcases (show h = 4 ∨ h = 5 ∨ 6 ≤ h by omega) with rfl | rfl | h6
  · have hH := haemers_ge_switched F (innerProductSign 4) bentSign bentSign
    rw [sum_bentSign] at hH
    have hθ := lovaszTheta_conflictGraph_le 4
    have h2 : (2 : ℝ) ^ (-((4 : ℕ) : ℝ) / 2) = 1 / 4 := by
      rw [show -((4 : ℕ) : ℝ) / 2 = -(2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_two]
      norm_num
    rw [h2] at hθ
    have hcard : (Fintype.card (Fin 4 → ZMod 2) : ℝ) = 16 := by
      simp [ZMod.card]
    rw [hcard] at hH
    norm_num at hH hθ
    linarith
  · have hH := haemers_ge_switched F (innerProductSign 5) (fun _ => 1) (fun _ => 1)
    rw [sum_innerProductSign_five] at hH
    have hθ := lovaszTheta_conflictGraph_le 5
    have h2 := two_rpow_neg_five_half_le
    have hθ' : lovaszTheta (conflictGraph (innerProductSign 5)) ≤
        2 ^ (2 * 5 + 1) * (1 + 17 / 96) / 4 := hθ.trans (by gcongr)
    have hcard : (Fintype.card (Fin 5 → ZMod 2) : ℝ) = 32 := by
      simp [ZMod.card]
    rw [hcard] at hH
    norm_num at hH hθ'
    linarith
  · exact cor_lovaszTheta_lt_haemers F h6

end P0043
