module

public import P0031.Shear

@[expose] public section

namespace P0031

open Finset Matrix B0034 B0034.Statements

section Mask

variable {K : Type*} [Field K]

def mask {m : Type*} [DecidableEq m] (A : Matrix m m K) (I J : Finset m) : Matrix m m K :=
  Matrix.of fun i j => if i ∈ I ∧ j ∈ J then A i j else 0

noncomputable def maskCount {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m K) : ℕ :=
  (univ.filter fun p : Finset m × Finset m =>
    p.1.card = p.2.card ∧ (mask A p.1 p.2).rank = p.1.card).card

theorem rank_mask {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m K) (I J : Finset m) :
    (mask A I J).rank = (A.submatrix ((↑) : I → m) ((↑) : J → m)).rank := by
  apply le_antisymm
  · have h1 := rank_le_rows (mask A I J) I
    have hz1 : (mask A I J).submatrix ((↑) : ↥Iᶜ → m) id = 0 := by
      ext ⟨i, hi⟩ j
      simp only [Matrix.submatrix_apply, id_eq, mask, Matrix.of_apply, Matrix.zero_apply]
      exact ite_eq_right fun h => (mem_compl.1 hi) h.1
    rw [hz1, Matrix.rank_zero, add_zero] at h1
    have h2 := rank_le_cols ((mask A I J).submatrix ((↑) : I → m) id) J
    have hz2 : ((mask A I J).submatrix ((↑) : I → m) id).submatrix id ((↑) : ↥Jᶜ → m) = 0 := by
      ext i ⟨j, hj⟩
      simp only [Matrix.submatrix_apply, id_eq, mask, Matrix.of_apply, Matrix.zero_apply]
      exact ite_eq_right fun h => (mem_compl.1 hj) h.2
    have he : ((mask A I J).submatrix ((↑) : I → m) id).submatrix id ((↑) : J → m) =
        A.submatrix ((↑) : I → m) ((↑) : J → m) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Matrix.submatrix_apply, id_eq, mask, Matrix.of_apply]
      exact ite_eq_left ⟨hi, hj⟩
    rw [hz2, Matrix.rank_zero, add_zero, he] at h2
    exact h1.trans h2
  · have he : (mask A I J).submatrix ((↑) : I → m) ((↑) : J → m) =
        A.submatrix ((↑) : I → m) ((↑) : J → m) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Matrix.submatrix_apply, mask, Matrix.of_apply]
      exact ite_eq_left ⟨hi, hj⟩
    rw [← he]
    exact Matrix.rank_submatrix_le _ _ _

theorem rank_mask_le_left {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m K)
    (I J : Finset m) : (mask A I J).rank ≤ I.card :=
  rank_le_of_zero_rows _ I fun i hi j => by
    simp only [mask, Matrix.of_apply]
    exact ite_eq_right fun h => hi h.1

theorem rank_mask_le_right {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m K)
    (I J : Finset m) : (mask A I J).rank ≤ J.card :=
  rank_le_of_zero_cols _ J fun j hj i => by
    simp only [mask, Matrix.of_apply]
    exact ite_eq_right fun h => hj h.2

theorem minorCount_eq_maskCount {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    minorCount A = maskCount A := by
  classical
  rw [minorCount, Nat.card_eq_fintype_card, Fintype.card_subtype, maskCount]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, minor_ne_zero_iff, rank_mask]

theorem maskCount_submatrix {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m']
    [DecidableEq m'] (A : Matrix m m K) (e : m' ≃ m) :
    maskCount (A.submatrix e e) = maskCount A := by
  have hmask : ∀ I J : Finset m', mask (A.submatrix e e) I J =
      (mask A (I.map e.toEmbedding) (J.map e.toEmbedding)).submatrix e e := by
    intro I J
    ext i j
    simp [mask, mem_map_equiv]
  have hrank : ∀ I J : Finset m', (mask (A.submatrix e e) I J).rank =
      (mask A (I.map e.toEmbedding) (J.map e.toEmbedding)).rank := by
    intro I J
    rw [hmask, Matrix.rank_submatrix]
  have hinv : ∀ I : Finset m, (I.map e.symm.toEmbedding).map e.toEmbedding = I := by
    intro I
    ext x
    simp [mem_map_equiv]
  have hinv' : ∀ I : Finset m', (I.map e.toEmbedding).map e.symm.toEmbedding = I := by
    intro I
    ext x
    simp [mem_map_equiv]
  unfold maskCount
  refine card_nbij' (fun p => (p.1.map e.toEmbedding, p.2.map e.toEmbedding))
    (fun p => (p.1.map e.symm.toEmbedding, p.2.map e.symm.toEmbedding)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    rw [card_map, card_map, ← hrank]
    exact hp
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    rw [card_map, card_map, hrank, hinv, hinv]
    exact hp
  · intro p _
    simp only [hinv', Prod.mk.eta]
  · intro p _
    simp only [hinv, Prod.mk.eta]

theorem rank_fromBlocks_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (X : Matrix m m K) (Y : Matrix n n K) :
    (fromBlocks X 0 0 Y).rank = X.rank + Y.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow m n K K
  have hmv : (fromBlocks X 0 0 Y).mulVecLin =
      e.symm.toLinearMap ∘ₗ (X.mulVecLin.prodMap Y.mulVecLin) ∘ₗ e.toLinearMap := by
    refine LinearMap.ext fun v => funext fun i => ?_
    rcases i with a | a <;> simp [e, Matrix.fromBlocks_mulVec, Function.comp_def] <;> rfl
  unfold Matrix.rank
  rw [hmv, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq, LinearMap.range_prodMap, (Submodule.prodEquiv _ _).finrank_eq,
    Module.finrank_prod]

theorem maskCount_fromBlocks {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m K) (B : Matrix n n K) :
    maskCount (fromBlocks A 0 0 B) = maskCount A * maskCount B := by
  have hmask : ∀ I J : Finset (m ⊕ n), mask (fromBlocks A 0 0 B) I J =
      fromBlocks (mask A I.toLeft J.toLeft) 0 0 (mask B I.toRight J.toRight) := by
    intro I J
    ext i j
    rcases i with a | a <;> rcases j with b | b <;> simp [mask]
  have hcond : ∀ I J : Finset (m ⊕ n),
      (I.card = J.card ∧ (mask (fromBlocks A 0 0 B) I J).rank = I.card) ↔
        ((I.toLeft.card = J.toLeft.card ∧ (mask A I.toLeft J.toLeft).rank = I.toLeft.card) ∧
          (I.toRight.card = J.toRight.card ∧
            (mask B I.toRight J.toRight).rank = I.toRight.card)) := by
    intro I J
    rw [hmask, rank_fromBlocks_zero]
    have h1 := card_toLeft_add_card_toRight (u := I)
    have h2 := card_toLeft_add_card_toRight (u := J)
    have h3 := rank_mask_le_left A I.toLeft J.toLeft
    have h4 := rank_mask_le_right A I.toLeft J.toLeft
    have h5 := rank_mask_le_left B I.toRight J.toRight
    have h6 := rank_mask_le_right B I.toRight J.toRight
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
    · rintro ⟨⟨ha, hb⟩, hc, hd⟩
      constructor <;> omega
  unfold maskCount
  rw [← card_product]
  refine card_nbij' (fun p => ((p.1.toLeft, p.2.toLeft), (p.1.toRight, p.2.toRight)))
    (fun q => (q.1.1.disjSum q.2.1, q.1.2.disjSum q.2.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_product, Set.mem_prod]
      at hp ⊢
    exact (hcond p.1 p.2).1 hp
  · intro q hq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_product, Set.mem_prod]
      at hq ⊢
    rw [hcond]
    simpa only [toLeft_disjSum, toRight_disjSum] using hq
  · intro p _
    simp only [toLeft_disjSum_toRight, Prod.mk.eta]
  · intro q _
    simp only [toLeft_disjSum, toRight_disjSum, Prod.mk.eta]

theorem minorCount_of_submatrix_eq {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) (C : Matrix (Fin (a + b)) (Fin (a + b)) K)
    (hC : C.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks A 0 0 B) :
    minorCount C = minorCount A * minorCount B := by
  rw [minorCount_eq_maskCount, minorCount_eq_maskCount, minorCount_eq_maskCount,
    ← maskCount_submatrix C finSumFinEquiv, hC, maskCount_fromBlocks]

theorem shear_succ_submatrix (t n : ℕ) (h : 2 * t ≤ n) :
    (shear K t (n + 1)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (shear K t n) 0 0 (1 : Matrix (Fin 1) (Fin 1) K) := by
  ext a b
  rcases a with i | i <;> rcases b with j | j
  all_goals
    have hi := i.isLt
    have hj := j.isLt
    simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, shear, Matrix.of_apply, Fin.ext_iff, Fin.val_castAdd,
      Fin.val_natAdd, Matrix.zero_apply, Matrix.one_apply]
  all_goals split_ifs <;> first | rfl | omega

theorem shear_double_submatrix (t : ℕ) :
    (shear K (t + 1) (2 * t + 2)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (shear K t (2 * t)) 0 0 (shear K 1 2) := by
  ext a b
  rcases a with i | i <;> rcases b with j | j
  all_goals
    have hi := i.isLt
    have hj := j.isLt
    simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, shear, Matrix.of_apply, Fin.ext_iff, Fin.val_castAdd,
      Fin.val_natAdd, Matrix.zero_apply]
    split_ifs <;> first | rfl | omega

theorem minorCount_one_one : minorCount (1 : Matrix (Fin 1) (Fin 1) K) = 2 :=
  (cor_monomial_iff (1 : Matrix (Fin 1) (Fin 1) K) (by rw [Matrix.rank_one, Fintype.card_fin])).2
    (isMonomial_one K 1)

theorem minorCount_shear_one_two : minorCount (shear K 1 2) = 5 := by
  have hdet : (shear K 1 2).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [shear]
  have hrank : (shear K 1 2).rank = 2 := by
    rw [Matrix.rank_of_det_ne_zero (by rw [hdet]; exact one_ne_zero), Fintype.card_fin]
  have hnot : ¬ IsMonomial (shear K 1 2) := by
    intro h
    obtain ⟨j, _, hu⟩ := h.1 0
    have h0 := hu 0 (by simp [shear])
    have h1 := hu 1 (by simp [shear])
    exact absurd (h0.trans h1.symm) (by decide)
  have hne : minorCount (shear K 1 2) ≠ 4 := fun h =>
    hnot ((cor_monomial_iff _ hrank).1 (by rw [h]; norm_num))
  have hge := (thm_minors K 2 (shear K 1 2)).1
  rw [hrank] at hge
  have hle : minorCount (shear K 1 2) ≤ 5 := by
    classical
    rw [minorCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (card_le_card (t := univ.filter fun p : Finset (Fin 2) × Finset (Fin 2) =>
      p.1.card = p.2.card ∧ p ≠ ({1}, {0})) ?_).trans (by decide)
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨?_, ?_⟩
    · by_contra hc
      exact hp (minor_eq_zero_of_card_ne _ fun h => hc h.symm)
    · rintro rfl
      apply hp
      rw [minor_eq_det _ (card_singleton 1) (card_singleton 0), Matrix.det_unique]
      simp [shear]
  omega

theorem minorCount_shear_double (t : ℕ) : minorCount (shear K t (2 * t)) = 5 ^ t := by
  induction t with
  | zero =>
    have hm : IsMonomial (shear K 0 (2 * 0)) :=
      ⟨fun i => absurd i.isLt (by omega), fun j => absurd j.isLt (by omega)⟩
    have hr : (shear K 0 (2 * 0)).rank = 2 * 0 := by
      have := Matrix.rank_le_width (shear K 0 (2 * 0))
      omega
    rw [(cor_monomial_iff _ hr).2 hm]
    rfl
  | succ t ih =>
    show minorCount (shear K (t + 1) (2 * t + 2)) = 5 ^ (t + 1)
    rw [minorCount_of_submatrix_eq _ _ _ (shear_double_submatrix t), ih,
      minorCount_shear_one_two, pow_succ]

theorem minorCount_shear_add (t r : ℕ) :
    minorCount (shear K t (2 * t + r)) = 5 ^ t * 2 ^ r := by
  induction r with
  | zero =>
    show minorCount (shear K t (2 * t)) = 5 ^ t * 2 ^ 0
    rw [pow_zero, mul_one]
    exact minorCount_shear_double t
  | succ r ih =>
    show minorCount (shear K t (2 * t + r + 1)) = 5 ^ t * 2 ^ (r + 1)
    rw [minorCount_of_submatrix_eq _ _ _ (shear_succ_submatrix t (2 * t + r) (by omega)), ih,
      minorCount_one_one, pow_succ, mul_assoc]

theorem cor_shear_minorCount {t n : ℕ} (htn : 2 * t ≤ n) :
    minorCount (shear K t n) = 5 ^ t * 2 ^ (n - 2 * t) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = 2 * t + r := ⟨n - 2 * t, by omega⟩
  rw [show 2 * t + r - 2 * t = r by omega]
  exact minorCount_shear_add t r

end Mask

end P0031
