module

public import P0065.Theorems

public section

noncomputable section

namespace P0065

open B0176 B0183 B0183.MatrixRepresentation Matrix

universe u v w z

theorem rank_add_card_le_fromBlocks {K : Type u} [Field K] {ι : Type v} {κ : Type w}
    {γ : Type z} [Fintype ι] [Fintype κ] [Fintype γ] [DecidableEq κ] {u : K} (hu : u ≠ 0)
    (A : Matrix ι γ K) (C : Matrix κ γ K) :
    A.rank + Fintype.card κ ≤ (fromBlocks A 0 C (u • (1 : Matrix κ κ K))).rank := by
  classical
  set M := fromBlocks A 0 C (u • (1 : Matrix κ κ K))
  have htop : ∀ v : γ ⊕ κ → K, ∀ i, (M *ᵥ v) (Sum.inl i) = (A *ᵥ (v ∘ Sum.inl)) i := by
    intro v i
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hbot : ∀ v : γ ⊕ κ → K, ∀ l, (M *ᵥ v) (Sum.inr l) =
      (C *ᵥ (v ∘ Sum.inl)) l + u * v (Sum.inr l) := by
    intro v l
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  let f : LinearMap.ker M.mulVecLin →ₗ[K] LinearMap.ker A.mulVecLin :=
    { toFun := fun v => ⟨v.1 ∘ Sum.inl, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        funext i
        rw [← htop, show M *ᵥ v.1 = 0 from LinearMap.mem_ker.mp v.2]
        rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun v hv => ?_
    have h0 : v.1 ∘ Sum.inl = 0 := congrArg Subtype.val hv
    have hM : M *ᵥ v.1 = 0 := LinearMap.mem_ker.mp v.2
    refine Subtype.ext (funext fun x => ?_)
    rcases x with i | l
    · exact congrFun h0 i
    · have h := hbot v.1 l
      rw [hM, h0, Matrix.mulVec_zero] at h
      simp only [Pi.zero_apply, zero_add] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hu
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  have h1 := M.mulVecLin.finrank_range_add_finrank_ker
  have h2 := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h1
  rw [Module.finrank_fintype_fun_eq_card] at h2
  unfold Matrix.rank
  omega

variable {S : Type u} [Ring S] {R : Type w} [CommRing R] {ι : Type v} [Fintype ι]
  [DecidableEq ι] {a c r : ℕ}

theorem det_border_eq [IsDomain R] (φ : S →+* Matrix ι ι R) {s : S} {t : R}
    (ht : φ s = t • 1) (hne : t ≠ 0) (D : Mat S a c) (P : Mat S a r) (Q : Mat S r c)
    {F : Mat S a c} (h : ∀ i j, F i j = s * D i j + (P * Q) i j)
    {α : Type*} [Fintype α] [DecidableEq α] (i : α → Fin a × ι) (j : α → Fin c × ι)
    (hα : r * Fintype.card ι ≤ Fintype.card α) :
    ((evaluate φ F).submatrix i j).det =
      t ^ (Fintype.card α - r * Fintype.card ι) *
        ((evaluate φ (border s D P Q)).submatrix
          (B0183.Series.borderEquiv a r ι ∘ Sum.map i id)
          (B0183.Series.borderEquiv c r ι ∘ Sum.map j id)).det := by
  rw [← Matrix.submatrix_submatrix, evaluate_border φ ht, evaluate_eq φ ht D P Q h]
  have he : (fromBlocks (evaluate φ D) (evaluate φ P) (-evaluate φ Q)
      (t • (1 : Matrix (Fin r × ι) (Fin r × ι) R))).submatrix (Sum.map i id) (Sum.map j id) =
      fromBlocks ((evaluate φ D).submatrix i j) ((evaluate φ P).submatrix i id)
        (-((evaluate φ Q).submatrix id j)) (t • 1) := by
    refine Matrix.ext fun x y => ?_
    cases x <;> cases y <;> rfl
  rw [he]
  have key : t ^ Fintype.card α * (fromBlocks ((evaluate φ D).submatrix i j)
      ((evaluate φ P).submatrix i id) (-((evaluate φ Q).submatrix id j))
      (t • (1 : Matrix (Fin r × ι) (Fin r × ι) R))).det =
      ((t • evaluate φ D + evaluate φ P * evaluate φ Q).submatrix i j).det *
        t ^ (r * Fintype.card ι) := by
    have h0 := det_borderedMatrix t ((evaluate φ D).submatrix i j)
      ((evaluate φ P).submatrix i id) ((evaluate φ Q).submatrix id j)
    rw [Fintype.card_prod, Fintype.card_fin] at h0
    exact h0
  obtain ⟨e, he'⟩ := Nat.exists_eq_add_of_le hα
  rw [show Fintype.card α - r * Fintype.card ι = e by omega]
  refine mul_right_cancel₀ (pow_ne_zero (r * Fintype.card ι) hne) ?_
  rw [← key, he', pow_add]
  ring

theorem rank_border_eq {L : Type w} [Field L] (ψ : S →+* Matrix ι ι L) {s : S} {u : L}
    (he : ψ s = u • 1) (hu : u ≠ 0) (D : Mat S a c) (P : Mat S a r) (Q : Mat S r c)
    {F : Mat S a c} (h : ∀ i j, F i j = s * D i j + (P * Q) i j) :
    (evaluate ψ (border s D P Q)).rank = (evaluate ψ F).rank + r * Fintype.card ι := by
  refine le_antisymm (rank_border D P Q ψ he hu h) ?_
  rw [← Matrix.rank_submatrix _ (B0183.Series.borderEquiv a r ι)
    (B0183.Series.borderEquiv c r ι),
    evaluate_border ψ he]
  let T := fromBlocks (u • (1 : Matrix (Fin a × ι) (Fin a × ι) L)) (-evaluate ψ P) 0
    (1 : Matrix (Fin r × ι) (Fin r × ι) L)
  have hT : IsUnit T.det := by
    unfold T
    rw [det_fromBlocks_zero₂₁, det_smul, det_one, det_one, mul_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hu)
  rw [← rank_mul_eq_right_of_isUnit_det T _ hT]
  have hm : T * fromBlocks (evaluate ψ D) (evaluate ψ P) (-evaluate ψ Q)
      (u • (1 : Matrix (Fin r × ι) (Fin r × ι) L)) =
      fromBlocks (evaluate ψ F) 0 (-evaluate ψ Q)
        (u • (1 : Matrix (Fin r × ι) (Fin r × ι) L)) := by
    rw [evaluate_eq ψ he D P Q h]
    unfold T
    rw [fromBlocks_multiply]
    simp [Matrix.smul_mul, Matrix.mul_smul]
  rw [hm]
  have hc := rank_add_card_le_fromBlocks hu (evaluate ψ F) (-evaluate ψ Q)
  rwa [Fintype.card_prod, Fintype.card_fin] at hc

end P0065
