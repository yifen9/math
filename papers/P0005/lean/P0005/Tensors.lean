module

public import P0005.Explicit

@[expose] public section

namespace P0005

open B0021 B0021.Statements Finset

def Isomorphic {K ι ι' : Type*} (S : Tensor ι K) (S' : Tensor ι' K) : Prop :=
  ∃ e : ι ≃ ι', S' = reindex e S

theorem listTensor_reorder (s D : ℕ) {N : ℕ} {p q : Fin N → Graph}
    (h : univ.val.map p = univ.val.map q) :
    ∃ β : Fin N ≃ Fin N,
      listTensor s D q = reindex (β.prodCongr (Equiv.refl _)) (listTensor s D p) := by
  obtain ⟨β, hβ⟩ := exists_perm_of_map_eq h
  refine ⟨β, funext fun y => ?_⟩
  simp only [listTensor, reindex, flagSum, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.refl_symm, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id_eq]
  have hc : (∀ i, β.symm (y i).1 = β.symm (y 0).1) ↔ ∀ i, (y i).1 = (y 0).1 :=
    forall_congr' fun i => β.symm.injective.eq_iff
  have hp : p (β.symm (y 0).1) = q (y 0).1 := by rw [← hβ, Equiv.apply_symm_apply]
  by_cases hy : ∀ i, (y i).1 = (y 0).1
  · rw [ite_eq_left hy, ite_eq_left (hc.mpr hy), hp]
  · rw [ite_eq_right hy, ite_eq_right (mt hc.mp hy)]

theorem listTensor_isomorphic (s D : ℕ) {N : ℕ} {p q : Fin N → Graph}
    (h : univ.val.map p = univ.val.map q) : Isomorphic (listTensor s D p) (listTensor s D q) := by
  exact ⟨_, (listTensor_reorder s D h).choose_spec⟩

theorem lem_drop (K : Type*) [CommSemiring K] (s : ℕ) [NeZero s] {R R' : Type*} [Fintype R]
    [Fintype R'] [DecidableEq R] [DecidableEq R'] {lay : R → Option (Fin 6)}
    {lay' : R' → Option (Fin 6)} (h₁ : ∀ e, #{r | lay r = some e} = #{r | lay' r = some e})
    (h₂ : #{r | lay' r = none} ≤ #{r | lay r = none}) :
    Restricts (castTensor K (rowTensor s lay)) (castTensor K (rowTensor s lay')) := by
  obtain ⟨ρ, hρ, hn⟩ := exists_layout_embedding h₁ h₂
  exact restricts_cast K (restricts_rowTensor_drop s ρ hρ hn)

theorem lem_blockmerge (s D : ℕ) [NeZero s] {g g' : Graph} (hg : ∀ e, g e ≤ D)
    (hg' : ∀ e, g' e ≤ D) {u w : Fin 4} (huw : u ≠ w)
    (h : profile (edgeOf u w) g = profile (edgeOf u w) g') :
    PairEquivalent u w (rowTensor s (graphLayout D g)) (rowTensor s (graphLayout D g')) :=
  pairEquivalent_rowTensor s huw (count_mergedEdge_eq D hg hg' huw h)

theorem sliceBound_matMul_sq (K : Type*) [CommSemiring K] (q : ℕ) :
    SliceBound (matMul K q) (q ^ 2) := by
  classical
  let e : Fin (q ^ 2) ≃ Fin q × Fin q := (finCongr (sq q)).trans finProdFinEquiv.symm
  refine SliceBound.of_first (fun k a => if a = e k then (1 : K) else 0) fun b c =>
    ⟨fun k => matMul K q (e k) b c, fun a => ?_⟩
  rw [Fintype.sum_eq_single (e.symm a)]
  · simp
  · intro k hk
    have hne : a ≠ e k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
    simp [hne]

theorem slice_matMul (K : Type*) [Field K] (q : ℕ) :
    SliceBound (matMul K q) (q ^ 2) ∧ ∀ d, SliceBound (matMul K q) d → q ^ 2 ≤ d :=
  ⟨sliceBound_matMul_sq K q, fun _ h => sq_le_of_sliceBound_matMul h⟩

section Flat

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [Fintype κ]

def flatOf (S : Tensor ι K) (i : Fin 4) : Matrix ι ({j // j ≠ i} → ι) K :=
  Matrix.of fun a y => S fun j => if h : j = i then a else y ⟨j, h⟩

theorem rank_flatOf (S : Tensor ι K) (i : Fin 4) :
    (flatOf S i).rank = (flatten S i).rank := by
  classical
  apply le_antisymm
  · rcases isEmpty_or_nonempty ι with h | ⟨⟨c⟩⟩
    · exact ((flatOf S i).rank_le_card_height.trans_eq Fintype.card_eq_zero).trans
        (Nat.zero_le _)
    · have e : flatOf S i = (flatten S i).submatrix id
          (fun y j => if h : j = i then c else y ⟨j, h⟩) := by
        ext a y
        simp only [flatOf, flatten, Matrix.of_apply, Matrix.submatrix_apply, id]
        congr 1
        funext j
        by_cases h : j = i
        · subst h
          simp
        · simp [h]
      rw [e]
      exact Matrix.rank_submatrix_le _ _ _
  · have e : flatten S i = flatOf S i * Matrix.of fun (y : {j // j ≠ i} → ι) (x : Fin 4 → ι) =>
        if (fun j : {j // j ≠ i} => x j.1) = y then (1 : K) else 0 := by
      ext a x
      rw [Matrix.mul_apply, Fintype.sum_eq_single (fun j : {j // j ≠ i} => x j.1)]
      · simp only [flatOf, flatten, Matrix.of_apply, ite_true, mul_one]
        congr 1
        funext j
        by_cases h : j = i
        · subst h
          simp
        · simp [h]
      · intro y hy
        simp [Ne.symm hy]
    rw [e]
    exact Matrix.rank_mul_le_left _ _

theorem flat_restricts {S : Tensor ι K} {T : Tensor κ K} (h : Restricts S T) (i : Fin 4) :
    (flatOf T i).rank ≤ (flatOf S i).rank := by
  classical
  rw [rank_flatOf, rank_flatOf]
  rcases isEmpty_or_nonempty ι with e | e
  · have hT : flatten T i = 0 := by
      obtain ⟨A, hA⟩ := h
      ext a x
      rw [Matrix.zero_apply]
      show T (Function.update x i a) = 0
      rw [hA]
      exact Finset.sum_eq_zero fun z _ => isEmptyElim (z 0)
    rw [hT, Matrix.rank_zero]
    exact Nat.zero_le _
  · exact rank_flatten_le_of_restricts h i

theorem flat_flagSum {F : Type*} [Fintype F] [DecidableEq F] (B : F → Tensor κ K) (i : Fin 4) :
    (flatOf (flagSum B) i).rank ≤ ∑ f, (flatOf (B f) i).rank := by
  classical
  simp only [rank_flatOf]
  exact rank_flatten_flagSum_le B i

theorem flat_rowTensor (s : ℕ) [NeZero s] {R : Type*} [Fintype R] [DecidableEq R]
    (lay : R → Option (Fin 6)) (i : Fin 4) :
    (flatOf (castTensor K (rowTensor s lay)) i).rank = (s ^ 2) ^ degree lay i := by
  rw [rank_flatOf]
  exact le_antisymm (rank_flatten_rowTensor_le s lay i) (le_rank_flatten_rowTensor s lay i)

theorem relabel_flat (π π' : Equiv.Perm (Fin 4)) (U : Tensor ι K) :
    relabel π (relabel π' U) = relabel (π * π') U ∧
      (∃ e : ({j // j ≠ 0} → ι) ≃ ({j // j ≠ π.symm 0} → ι),
        flatOf (relabel π U) 0 = (flatOf U (π.symm 0)).submatrix id e) ∧
      (π 0 = 0 → (flatOf (relabel π U) 0).rank = (flatOf U 0).rank) := by
  have key : ∃ e : ({j // j ≠ 0} → ι) ≃ ({j // j ≠ π.symm 0} → ι),
      flatOf (relabel π U) 0 = (flatOf U (π.symm 0)).submatrix id e := by
    let φ : {k // k ≠ π.symm 0} ≃ {j : Fin 4 // j ≠ 0} :=
      π.subtypeEquiv fun k => not_congr π.eq_symm_apply
    refine ⟨(φ.arrowCongr (Equiv.refl ι)).symm, ?_⟩
    ext a y
    simp only [flatOf, relabel, Matrix.of_apply, Matrix.submatrix_apply, id]
    congr 1
    funext k
    show (if h : π k = 0 then a else y ⟨π k, h⟩) = _
    by_cases hk : k = π.symm 0
    · have h0 : π k = 0 := by rw [hk, Equiv.apply_symm_apply]
      rw [dite_eq_left h0, dite_eq_left hk]
    · have h0 : π k ≠ 0 := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
      rw [dite_eq_right h0, dite_eq_right hk]
      rfl
  refine ⟨relabel_relabel π π' U, key, fun h0 => ?_⟩
  obtain ⟨e, he⟩ := key
  have hs : π.symm 0 = 0 := π.symm_apply_eq.mpr h0.symm
  calc (flatOf (relabel π U) 0).rank = (flatOf U (π.symm 0)).rank := by
        rw [he]
        exact Matrix.rank_submatrix _ (Equiv.refl _) e
    _ = (flatOf U 0).rank := by rw [hs]

end Flat

section Merged

variable {ι : Type*}

def merged {K : Type*} (c : Fin 4 → Fin 4) (S : Tensor ι K) :
    ((γ : Fin 4) → ({i // c i = γ} → ι)) → K :=
  fun y => S fun i => y (c i) ⟨i, rfl⟩

private theorem restrict_eq (c : Fin 4 → Fin 4) (y : (γ : Fin 4) → ({i // c i = γ} → ι))
    (γ : Fin 4) : (fun j : {j // c j = γ} => y (c j.1) ⟨j.1, rfl⟩) = y γ := by
  funext ⟨j, hj⟩
  subst hj
  rfl

theorem grouped_iff_merged {K : Type*} (c : Fin 4 → Fin 4) (S T : Tensor ι K) :
    (GroupedEquivalent c S T ↔ ∃ σ : (γ : Fin 4) → Equiv.Perm ({i // c i = γ} → ι),
      ∀ y, merged c T y = merged c S fun γ => σ γ (y γ)) ∧
    ∀ γ, (∀ i, c i ≠ γ) →
      Nonempty ({i // c i = γ} → ι) ∧ ∀ y y' : {i // c i = γ} → ι, y = y' := by
  refine ⟨⟨fun ⟨σ, hσ⟩ => ⟨σ, fun y => ?_⟩, fun ⟨σ, hσ⟩ => ⟨σ, fun x => hσ fun _ j => x j.1⟩⟩,
    fun γ h => ⟨⟨fun j => absurd j.2 (h j.1)⟩, fun y y' => funext fun j => absurd j.2 (h j.1)⟩⟩
  show T _ = S _
  rw [hσ]
  congr 1
  funext i
  exact congrArg (fun f => σ (c i) f ⟨i, rfl⟩) (restrict_eq c y (c i))

def joinP (P : Finset (Fin 4)) (a : {j // j ∈ P} → ι) (b : {j // j ∉ P} → ι) : Fin 4 → ι :=
  fun j => if h : j ∈ P then a ⟨j, h⟩ else b ⟨j, h⟩

def flattenSet {K : Type*} (S : Tensor ι K) (P : Finset (Fin 4)) :
    Matrix ({j // j ∈ P} → ι) ({j // j ∉ P} → ι) K :=
  Matrix.of fun a b => S (joinP P a b)

private theorem sigma_at (c : Fin 4 → Fin 4)
    (σ : (b : Fin 4) → ({i // c i = b} → ι) ≃ ({i // c i = b} → ι)) (x : Fin 4 → ι) (i : Fin 4)
    {γ : Fin 4} (h : c i = γ) :
    σ (c i) (fun j : {j // c j = c i} => x j.1) ⟨i, rfl⟩ =
      σ γ (fun j : {j // c j = γ} => x j.1) ⟨i, h⟩ := by
  subst h
  rfl

theorem rank_flattenSet {K : Type*} [Field K] [Fintype ι] {S T : Tensor ι K}
    (same : ∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T)
    (P : Finset (Fin 4)) : (flattenSet T P).rank = (flattenSet S P).rank := by
  classical
  let c : Fin 4 → Fin 4 := fun j => if j ∈ P then 0 else 1
  have hc : ¬ Function.Injective c := by
    intro inj
    have h : c 0 = c 1 ∨ c 0 = c 2 ∨ c 1 = c 2 := by
      simp only [c]
      split_ifs <;> simp
    rcases h with h | h | h <;> exact absurd (inj h) (by decide)
  obtain ⟨σ, hσ⟩ := same c hc
  have h0 : ∀ k, c k = 0 ↔ k ∈ P := fun k => by by_cases hk : k ∈ P <;> simp [c, hk]
  have h1 : ∀ k, c k = 1 ↔ k ∉ P := fun k => by by_cases hk : k ∈ P <;> simp [c, hk]
  let e0 : {k // c k = 0} ≃ {j // j ∈ P} := Equiv.subtypeEquivRight h0
  let e1 : {k // c k = 1} ≃ {j // j ∉ P} := Equiv.subtypeEquivRight h1
  let A := (e0.arrowCongr (Equiv.refl ι)).permCongr (σ 0)
  let B := (e1.arrowCongr (Equiv.refl ι)).permCongr (σ 1)
  have key : flattenSet T P = (flattenSet S P).submatrix A B := by
    ext a b
    simp only [flattenSet, Matrix.of_apply, Matrix.submatrix_apply]
    rw [hσ]
    congr 1
    funext i
    by_cases hi : i ∈ P
    · have f : (fun j : {j // c j = 0} => joinP P a b j.1) = fun k => a (e0 k) :=
        funext fun k => dite_eq_left ((h0 k.1).mp k.2)
      rw [sigma_at c σ (joinP P a b) i ((h0 i).mpr hi), f,
        show joinP P (A a) (B b) i = A a ⟨i, hi⟩ from dite_eq_left hi]
      rfl
    · have f : (fun j : {j // c j = 1} => joinP P a b j.1) = fun k => b (e1 k) :=
        funext fun k => dite_eq_right ((h1 k.1).mp k.2)
      rw [sigma_at c σ (joinP P a b) i ((h1 i).mpr hi), f,
        show joinP P (A a) (B b) i = B b ⟨i, hi⟩ from dite_eq_right hi]
      rfl
  rw [key]
  exact Matrix.rank_submatrix _ A B

theorem grouped_invariants {K : Type*} [Field K] [Fintype ι] {S T : Tensor ι K}
    (same : ∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T) :
    (∀ P : Finset (Fin 4), (flattenSet T P).rank = (flattenSet S P).rank) ∧
      ∀ c : Fin 4 → Fin 4, ¬ Function.Injective c →
        ∀ {α : Sort*} (F : (((γ : Fin 4) → ({i // c i = γ} → ι)) → K) → α),
          (∀ (σ : (γ : Fin 4) → Equiv.Perm ({i // c i = γ} → ι))
            (M : ((γ : Fin 4) → ({i // c i = γ} → ι)) → K),
              F (fun y => M fun γ => σ γ (y γ)) = F M) →
          F (merged c T) = F (merged c S) := by
  refine ⟨rank_flattenSet same, fun c hc _ F hF => ?_⟩
  obtain ⟨σ, hσ⟩ := ((grouped_iff_merged c S T).1).mp (same c hc)
  exact (congrArg F (funext hσ)).trans (hF σ (merged c S))

end Merged

end P0005
