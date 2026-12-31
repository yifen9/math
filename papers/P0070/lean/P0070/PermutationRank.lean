module

public import B0190

public section

namespace P0070

noncomputable section

open scoped Matrix
open B0062 (pmat pmat_apply)
open B0062.Statements (IsSofic)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (k : Type*) [Field k]

theorem pmat_mulVec (σ : Equiv.Perm ι) (v : ι → k) (x : ι) :
    (pmat k σ *ᵥ v) x = v (σ.symm x) := by
  simp only [Matrix.mulVec, dotProduct, pmat_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm x)]
  · simp
  · intro y _ hy
    have hne : σ y ≠ x := fun he => hy (by rw [← he, Equiv.symm_apply_apply])
    simp [hne]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

theorem mem_ker_pmat_sub_one (σ : Equiv.Perm ι) (v : ι → k) :
    v ∈ LinearMap.ker (pmat k σ - 1).mulVecLin ↔ ∀ x, v (σ x) = v x := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec v,
    sub_eq_zero]
  constructor
  · intro h x
    have hx := congrFun h (σ x)
    rwa [pmat_mulVec, Equiv.symm_apply_apply, eq_comm] at hx
  · intro h
    funext x
    rw [pmat_mulVec, ← h (σ.symm x), Equiv.apply_symm_apply]

omit [Fintype ι] [DecidableEq ι] [Field k] in
theorem eq_of_sameCycle {σ : Equiv.Perm ι} {v : ι → k} (hv : ∀ x, v (σ x) = v x) {x y : ι}
    (h : σ.SameCycle x y) : v y = v x := by
  obtain ⟨i, rfl⟩ := h
  have hinv : ∀ z, v (σ⁻¹ z) = v z := fun z => by
    rw [← hv (σ⁻¹ z)]
    simp
  induction i using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hv]
  | pred n ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv]

theorem finrank_ker_pmat_sub_one (σ : Equiv.Perm ι) :
    Module.finrank k (LinearMap.ker (pmat k σ - 1).mulVecLin) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let : Fintype Q := Fintype.ofFinite Q
  let Φ : (Q → k) →ₗ[k] (ι → k) :=
    LinearMap.funLeft k k (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))
  have hinj : Function.Injective Φ := by
    intro w₁ w₂ h
    funext c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact congrFun h x
  have hr : LinearMap.ker (pmat k σ - 1).mulVecLin = LinearMap.range Φ := by
    ext v
    rw [mem_ker_pmat_sub_one, LinearMap.mem_range]
    constructor
    · intro hv
      refine ⟨Quotient.lift v (fun _ _ h => (eq_of_sameCycle k hv h).symm), ?_⟩
      funext x
      rfl
    · rintro ⟨w, rfl⟩ x
      have hq : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ x) =
          Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x :=
        Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ x))
      exact congrArg w hq
  rw [hr, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

theorem rank_pmat_sub_one_add (σ : Equiv.Perm ι) :
    (pmat k σ - 1).rank + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) =
      Fintype.card ι := by
  unfold Matrix.rank
  rw [← finrank_ker_pmat_sub_one k σ, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

theorem rank_pmat_sub_one (σ : Equiv.Perm ι) :
    (pmat k σ - 1).rank =
      Fintype.card ι - Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  have h := rank_pmat_sub_one_add k σ
  omega

theorem two_mul_card_cycles_le (σ : Equiv.Perm ι) :
    2 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) ≤
      Fintype.card ι + (Finset.univ.filter fun x => σ x = x).card := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let : Fintype Q := Fintype.ofFinite Q
  let q : ι → Q := Quotient.mk (Equiv.Perm.SameCycle.setoid σ)
  have hc : ∀ x : ι, 2 ≤ (Finset.univ.filter fun y => q y = q x).card +
      ((Finset.univ.filter fun y => σ y = y).filter fun y => q y = q x).card := by
    intro x
    by_cases hx : σ x = x
    · have h1 : 0 < (Finset.univ.filter fun y => q y = q x).card :=
        Finset.card_pos.mpr ⟨x, by simp⟩
      have h2 : 0 < ((Finset.univ.filter fun y => σ y = y).filter fun y => q y = q x).card :=
        Finset.card_pos.mpr ⟨x, by simp [hx]⟩
      omega
    · have hq : q (σ x) = q x :=
        Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ x))
      have h2 : 2 ≤ (Finset.univ.filter fun y => q y = q x).card := by
        rw [← Finset.card_pair_eq_two_iff.mpr (Ne.symm hx)]
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · simp
        · simp [hq]
      omega
  calc 2 * Nat.card Q = ∑ _c : Q, 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
    _ ≤ ∑ c : Q, ((Finset.univ.filter fun y => q y = c).card +
        ((Finset.univ.filter fun y => σ y = y).filter fun y => q y = c).card) := by
      refine Finset.sum_le_sum fun c _ => ?_
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      exact hc x
    _ = Fintype.card ι + (Finset.univ.filter fun x => σ x = x).card := by
      rw [Finset.sum_add_distrib,
        ← Finset.card_eq_sum_card_fiberwise (f := q) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _),
        ← Finset.card_eq_sum_card_fiberwise (f := q)
          (s := Finset.univ.filter fun x => σ x = x) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _), Finset.card_univ]

theorem card_le_two_mul_rank (σ : Equiv.Perm ι) :
    Fintype.card ι ≤ 2 * (pmat k σ - 1).rank + (Finset.univ.filter fun x => σ x = x).card := by
  have h1 := rank_pmat_sub_one_add k σ
  have h2 := two_mul_card_cycles_le σ
  omega

theorem sofic_linear_const {G : Type*} [Group G] (h : IsSofic G) {c : ℝ} (hc : c < 1 / 2)
    (F : Finset G) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (θ : G → GL (Fin n) k), 0 < n ∧ θ 1 = 1 ∧
      (∀ x ∈ F, ∀ y ∈ F, (((θ (x * y) : Matrix (Fin n) (Fin n) k) -
        (θ x : Matrix (Fin n) (Fin n) k) * (θ y : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤
          ε * n) ∧
      ∀ x ∈ F, x ≠ 1 → c * n ≤ (((θ x : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ) := by
  obtain ⟨n, σ, hn, h1, hm, hs⟩ := h F (min ε (1 - 2 * c)) (lt_min hε (by linarith))
  let f : Equiv.Perm (Fin n) →* GL (Fin n) k := (B0190.pmatHom k).toHomUnits
  refine ⟨n, f ∘ σ, hn, by simp [h1], ?_, ?_⟩
  · intro x hx y hy
    change ((pmat k (σ (x * y)) - pmat k (σ x) * pmat k (σ y)).rank : ℝ) ≤ _
    rw [← B0062.pmat_mul]
    exact (Nat.cast_le.mpr (B0062.rank_pmat_sub_le _ _)).trans
      ((hm x hx y hy).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
  · intro x hx hne
    change c * (n : ℝ) ≤ ((pmat k (σ x) - 1).rank : ℝ)
    have hle := (hs x hx hne).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    have hr := Nat.cast_le (α := ℝ) |>.mpr (card_le_two_mul_rank k (σ x))
    rw [Fintype.card_fin] at hr
    push_cast at hr
    linarith

end

end P0070
