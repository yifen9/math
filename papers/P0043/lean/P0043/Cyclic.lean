module

public import P0043.Words

@[expose] public section

namespace P0043

open B0114 Matrix Module

def cyclicSet {n : ℕ} (k : Fin n) (a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun l => (l - k).val < a

theorem val_sub_eq_ite {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n - b.val + a.val := by
  rw [Fin.val_sub]
  have ha := a.isLt
  have hb := b.isLt
  split_ifs with h
  · rw [show n - b.val + a.val = (a.val - b.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem card_cyclicSet {n : ℕ} (k : Fin n) {a : ℕ} (ha : a ≤ n) : (cyclicSet k a).card = a := by
  have : NeZero n := ⟨(Fin.pos k).ne'⟩
  have h : cyclicSet k a = (Finset.univ.filter fun j : Fin n => j.val < a).map
      (Equiv.addRight k).toEmbedding := by
    ext l
    simp only [cyclicSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.coe_addRight]
    constructor
    · intro hl
      exact ⟨l - k, hl, sub_add_cancel l k⟩
    · rintro ⟨j, hj, rfl⟩
      rwa [add_sub_cancel_right]
  rw [h, Finset.card_map, card_filter_val_lt ha]

theorem cyclicSet_mono {n : ℕ} (k : Fin n) {a a' : ℕ} (h : a ≤ a') :
    cyclicSet k a ⊆ cyclicSet k a' := by
  intro l hl
  simp only [cyclicSet, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  omega

theorem cyclicSet_eq_compl {n : ℕ} {k k' : Fin n} (hne : k ≠ k') :
    cyclicSet k' (n - (k' - k).val) = (cyclicSet k (k' - k).val)ᶜ := by
  ext l
  simp only [cyclicSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
    val_sub_eq_ite]
  have hk := k.isLt
  have hk' := k'.isLt
  have hl := l.isLt
  have hv : k.val ≠ k'.val := fun h => hne (Fin.ext h)
  split_ifs <;> constructor <;> intro h <;> omega

theorem finrank_span_basisFun (K : Type) [Field K] {n : ℕ} (s : Finset (Fin n)) :
    finrank K (Submodule.span K (Pi.basisFun K (Fin n) '' (s : Set (Fin n)))) = s.card := by
  have hli : LinearIndependent K (fun x : (s : Set (Fin n)) => Pi.basisFun K (Fin n) x) :=
    (Pi.basisFun K (Fin n)).linearIndependent.comp _ Subtype.val_injective
  rw [Set.image_eq_range, finrank_span_eq_card hli]
  simp

theorem isCompl_span_basisFun (K : Type) [Field K] {n : ℕ} (s : Finset (Fin n)) :
    IsCompl (Submodule.span K (Pi.basisFun K (Fin n) '' (s : Set (Fin n))))
      (Submodule.span K (Pi.basisFun K (Fin n) '' ((sᶜ : Finset (Fin n)) : Set (Fin n)))) := by
  constructor
  · refine (Pi.basisFun K (Fin n)).linearIndependent.disjoint_span_image ?_
    rw [Finset.coe_compl]
    exact disjoint_compl_right
  · rw [codisjoint_iff, ← Submodule.span_union, ← Set.image_union, Finset.coe_compl,
      Set.union_compl_self, Set.image_univ, (Pi.basisFun K (Fin n)).span_eq]

noncomputable def cyclicFlag (K : Type) [Field K] {n : ℕ} (k : Fin n) :
    FlagPair K n (Finset.Icc 1 (n - 1)) where
  P a := Submodule.span K (Pi.basisFun K (Fin n) '' (cyclicSet k a : Set (Fin n)))
  Q a := Submodule.span K (Pi.basisFun K (Fin n) ''
    (((cyclicSet k a)ᶜ : Finset (Fin n)) : Set (Fin n)))
  finrank_P a ha := by
    rw [Finset.mem_Icc] at ha
    rw [finrank_span_basisFun, card_cyclicSet k (by omega)]
  finrank_Q a ha := by
    rw [Finset.mem_Icc] at ha
    rw [finrank_span_basisFun, Finset.card_compl, Fintype.card_fin, card_cyclicSet k (by omega)]
  isCompl a _ := isCompl_span_basisFun K _
  mono_P a _ a' _ haa' :=
    Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (cyclicSet_mono k haa')))
  anti_Q a _ a' _ haa' :=
    Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr
      (Finset.compl_subset_compl.mpr (cyclicSet_mono k haa'))))

noncomputable def cyclicFamily (K : Type) [Field K] {p : ℕ} (n : Fin p → ℕ) :
    Fin (Fintype.card ((c : Fin p) → Fin (n c))) → (c : Fin p) →
      FlagPair K (n c) (Finset.Icc 1 (n c - 1)) :=
  fun i c => cyclicFlag K ((Fintype.equivFin ((c : Fin p) → Fin (n c))).symm i c)

def onesMatrix (K : Type) [Field K] (m : ℕ) : Matrix (Σ _ : Fin m, Fin 1) (Σ _ : Fin m, Fin 1) K :=
  Matrix.of fun _ _ => 1

theorem cyclicFamily_share (K : Type) [Field K] {p : ℕ} (n : Fin p → ℕ)
    (i j : Fin (Fintype.card ((c : Fin p) → Fin (n c)))) (hij : i ≠ j) :
    ∃ c, ∃ a ∈ Finset.Icc 1 (n c - 1), ∃ a' ∈ Finset.Icc 1 (n c - 1),
      (cyclicFamily K n j c).P a = (cyclicFamily K n i c).Q a' := by
  have hne : (Fintype.equivFin ((c : Fin p) → Fin (n c))).symm i ≠
      (Fintype.equivFin ((c : Fin p) → Fin (n c))).symm j := fun e =>
    hij ((Fintype.equivFin _).symm.injective e)
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hne
  have hd := val_sub_eq_ite ((Fintype.equivFin ((c : Fin p) → Fin (n c))).symm j c)
    ((Fintype.equivFin ((c : Fin p) → Fin (n c))).symm i c)
  have hv : ((Fintype.equivFin ((c : Fin p) → Fin (n c))).symm i c).val ≠
      ((Fintype.equivFin ((c : Fin p) → Fin (n c))).symm j c).val := fun h => hc (Fin.ext h)
  have hlt := ((Fintype.equivFin ((c : Fin p) → Fin (n c))).symm j c -
    (Fintype.equivFin ((c : Fin p) → Fin (n c))).symm i c).isLt
  have hi := ((Fintype.equivFin ((c : Fin p) → Fin (n c))).symm i c).isLt
  have hj := ((Fintype.equivFin ((c : Fin p) → Fin (n c))).symm j c).isLt
  have hpos : 1 ≤ ((Fintype.equivFin ((c : Fin p) → Fin (n c))).symm j c -
      (Fintype.equivFin ((c : Fin p) → Fin (n c))).symm i c).val := by
    rw [hd]
    split_ifs <;> omega
  refine ⟨c, n c - ((Fintype.equivFin ((c : Fin p) → Fin (n c))).symm j c -
      (Fintype.equivFin ((c : Fin p) → Fin (n c))).symm i c).val,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    ((Fintype.equivFin ((c : Fin p) → Fin (n c))).symm j c -
      (Fintype.equivFin ((c : Fin p) → Fin (n c))).symm i c).val,
    Finset.mem_Icc.mpr ⟨hpos, by omega⟩, ?_⟩
  exact congrArg (fun s : Finset (Fin (n c)) =>
    Submodule.span K (Pi.basisFun K (Fin (n c)) '' (s : Set (Fin (n c)))))
    (cyclicSet_eq_compl hc)

theorem cyclicFamily_attains (K : Type) [Field K] (p : ℕ) (n : Fin p → ℕ) (hn : ∀ c, 2 ≤ n c) :
    (∀ i, IsUnit ((onesMatrix K (Fintype.card ((c : Fin p) → Fin (n c)))).submatrix
      (Sigma.mk i) (Sigma.mk i))) ∧
    (∀ i j, i < j →
      (∃ x y, onesMatrix K (Fintype.card ((c : Fin p) → Fin (n c))) ⟨i, x⟩ ⟨j, y⟩ ≠ 0) →
      ∃ c, ∃ a ∈ Finset.Icc 1 (n c - 1), ∃ a' ∈ Finset.Icc 1 (n c - 1),
        (cyclicFamily K n j c).P a = (cyclicFamily K n i c).Q a') ∧
    (onesMatrix K (Fintype.card ((c : Fin p) → Fin (n c)))).rank = 1 ∧
    (∏ c, centeredSumProbability (n c) (Finset.Icc 1 (n c - 1))) *
      (∑ _i : Fin (Fintype.card ((c : Fin p) → Fin (n c))), ((1 : ℕ) : ℝ)) = 1 := by
  have hunit : ∀ i, IsUnit ((onesMatrix K (Fintype.card ((c : Fin p) → Fin (n c)))).submatrix
      (Sigma.mk i) (Sigma.mk i)) := by
    intro i
    have h1 : (onesMatrix K (Fintype.card ((c : Fin p) → Fin (n c)))).submatrix
        (Sigma.mk i) (Sigma.mk i) = 1 := by
      ext x y
      rw [Fin.fin_one_eq_zero x, Fin.fin_one_eq_zero y]
      simp [onesMatrix]
    rw [h1]
    exact isUnit_one
  have hsupp : ∀ i j, i < j →
      (∃ x y, onesMatrix K (Fintype.card ((c : Fin p) → Fin (n c))) ⟨i, x⟩ ⟨j, y⟩ ≠ 0) →
      ∃ c, ∃ a ∈ Finset.Icc 1 (n c - 1), ∃ a' ∈ Finset.Icc 1 (n c - 1),
        (cyclicFamily K n j c).P a = (cyclicFamily K n i c).Q a' :=
    fun i j hij _ => cyclicFamily_share K n i j hij.ne
  have hprod : (∏ c, centeredSumProbability (n c) (Finset.Icc 1 (n c - 1))) *
      (∑ _i : Fin (Fintype.card ((c : Fin p) → Fin (n c))), ((1 : ℕ) : ℝ)) = 1 := by
    rw [Finset.prod_congr rfl fun c _ => thm_flag_chain.2.1 (n c) (hn c)]
    simp only [Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Fintype.card_pi]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun c _ => ?_
    have : (n c : ℝ) ≠ 0 := by have := hn c; positivity
    field_simp
  refine ⟨hunit, hsupp, le_antisymm ?_ ?_, hprod⟩
  · exact (Matrix.rank_vecMulVec_le (fun _ => (1 : K)) (fun _ => (1 : K))).trans_eq' (by
      congr 1
      ext x y
      simp [onesMatrix, Matrix.vecMulVec])
  · have h := thm_flag_chain.1 K (Fintype.card ((c : Fin p) → Fin (n c))) p n
      (fun c => Finset.Icc 1 (n c - 1))
      (fun c => ⟨hn c, fun a ha => by rw [Finset.mem_Icc] at ha; have := hn c; omega⟩)
      (cyclicFamily K n) (fun _ => 1) (onesMatrix K _) hunit hsupp
    have h' : (∏ c, centeredSumProbability (n c) (Finset.Icc 1 (n c - 1))) *
        (∑ _i : Fin (Fintype.card ((c : Fin p) → Fin (n c))), ((1 : ℕ) : ℝ)) ≤
          ((onesMatrix K (Fintype.card ((c : Fin p) → Fin (n c)))).rank : ℝ) := h
    rw [hprod] at h'
    exact_mod_cast h'

end P0043
