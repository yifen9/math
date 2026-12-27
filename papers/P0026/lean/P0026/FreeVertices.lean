module

public import P0026.Defs

@[expose] public section

namespace P0026

open Finset B0056
open scoped BigOperators ComplexConjugate

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
theorem cubeProduct_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : (Fin n → Bool) → G → ℂ)
    (x : G) (h : Fin n → G) :
    cubeProduct (fun ω => F (ω ∘ σ)) x h = cubeProduct F x (h ∘ σ) := by
  unfold cubeProduct
  refine Fintype.prod_equiv (Equiv.mk (fun ω : Fin n → Bool => ω ∘ σ) (fun ω => ω ∘ σ.symm)
    (fun ω => by funext i; simp) (fun ω => by funext i; simp)) _ _ (fun ω => ?_)
  have h1 : #{i | (ω ∘ σ) i} = #{i | ω i} := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Equiv.sum_comp σ (fun i => if ω i then 1 else 0)
  have h2 : cubeSum (ω ∘ σ) (h ∘ σ) = cubeSum ω h := by
    unfold cubeSum
    exact Equiv.sum_comp σ (fun i => if ω i then h i else 0)
  show _ = conjPow #{i | (ω ∘ σ) i} (F (ω ∘ σ) (x + cubeSum (ω ∘ σ) (h ∘ σ)))
  rw [h1, h2]

theorem gowersInner_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : (Fin n → Bool) → G → ℂ) :
    gowersInner n (fun ω => F (ω ∘ σ)) = gowersInner n F := by
  simp only [gowersInner, cubeProduct_comp_perm]
  refine Finset.expect_congr rfl fun x _ => ?_
  exact Fintype.expect_equiv (Equiv.mk (fun h : Fin n → G => h ∘ σ) (fun h => h ∘ σ.symm)
    (fun h => by funext i; simp) (fun h => by funext i; simp)) _ _ (fun h => rfl)

theorem norm_gowersInner_update_zero (t : ℕ) (F : (Fin (t + 1) → Bool) → G → ℂ) (j : Bool) :
    ‖gowersInner (t + 1) (fun ω => F (Function.update ω 0 j))‖ =
      𝔼 h : Fin t → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons j ω)) x h‖ ^ 2 := by
  have e : (fun ω : Fin (t + 1) → Bool => F (Function.update ω 0 j)) =
      fun ω => F (Fin.cons j (Fin.tail ω)) := by
    funext ω
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [Fin.tail]
  have h := gowersInner_succ_eq_expect (G := G) t (fun ω => F (Fin.cons j (Fin.tail ω)))
  simp only [Fin.tail_cons] at h
  have h2 : (𝔼 h : Fin t → G, (𝔼 x, cubeProduct (fun ω => F (Fin.cons j ω)) x h) *
      conj (𝔼 y, cubeProduct (fun ω => F (Fin.cons j ω)) y h)) =
      ((𝔼 h : Fin t → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons j ω)) x h‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun h _ => ?_
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [e, h, h2, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _)]

theorem norm_gowersInner_sq_le_mul (t : ℕ) (F : (Fin (t + 1) → Bool) → G → ℂ) :
    ‖gowersInner (t + 1) F‖ ^ 2 ≤
      ‖gowersInner (t + 1) (fun ω => F (Function.update ω 0 false))‖ *
        ‖gowersInner (t + 1) (fun ω => F (Function.update ω 0 true))‖ := by
  rw [norm_gowersInner_update_zero t F false, norm_gowersInner_update_zero t F true,
    gowersInner_succ_eq_expect]
  calc _ ≤ (𝔼 h : Fin t → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons false ω)) x h‖ *
        ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons true ω)) x h‖) ^ 2 := by
        gcongr
        refine (RCLike.norm_expect_le (K := ℝ)).trans
          (le_of_eq (Finset.expect_congr rfl fun h _ => ?_))
        rw [norm_mul, Complex.norm_conj]
    _ ≤ _ := Finset.expect_mul_sq_le_sq_mul_sq _ _ _

theorem norm_gowersInner_sq_le_update (t : ℕ) (F : (Fin (t + 1) → Bool) → G → ℂ)
    (k : Fin (t + 1)) :
    ‖gowersInner (t + 1) F‖ ^ 2 ≤
      ‖gowersInner (t + 1) (fun ω => F (Function.update ω k false))‖ *
        ‖gowersInner (t + 1) (fun ω => F (Function.update ω k true))‖ := by
  have hσ : ∀ (j : Bool) (ω : Fin (t + 1) → Bool),
      Function.update ω 0 j ∘ Equiv.swap 0 k = Function.update (ω ∘ Equiv.swap 0 k) k j := by
    intro j ω
    funext i
    simp only [Function.comp_apply, Function.update_apply]
    by_cases hi : i = k
    · subst hi
      simp
    · have hne : Equiv.swap 0 k i ≠ 0 := fun h =>
        hi (by simpa using congrArg (Equiv.swap 0 k) h)
      simp [hne, hi]
  have h := norm_gowersInner_sq_le_mul t (fun ω => F (ω ∘ Equiv.swap 0 k))
  simp only [hσ] at h
  rw [gowersInner_comp_perm (Equiv.swap 0 k) F,
    gowersInner_comp_perm (Equiv.swap 0 k) (fun ω => F (Function.update ω k false)),
    gowersInner_comp_perm (Equiv.swap 0 k) (fun ω => F (Function.update ω k true))] at h
  exact h

def fixCoords {n : ℕ} (S : Finset (Fin n)) (η ω : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ S then η i else ω i

theorem fixCoords_empty {n : ℕ} (η ω : Fin n → Bool) : fixCoords ∅ η ω = ω := by
  funext i
  simp [fixCoords]

theorem fixCoords_univ {n : ℕ} (η ω : Fin n → Bool) : fixCoords univ η ω = η := by
  funext i
  simp [fixCoords]

theorem fixCoords_update {n : ℕ} {S : Finset (Fin n)} {k : Fin n} (hk : k ∉ S)
    (η ω : Fin n → Bool) (j : Bool) :
    fixCoords S η (Function.update ω k j) = fixCoords (insert k S) (Function.update η k j) ω := by
  funext i
  by_cases hi : i = k
  · subst hi
    simp [fixCoords, hk]
  · simp [fixCoords, hi]

theorem prod_update_mul_eq_sq {n : ℕ} (k : Fin n) (a : (Fin n → Bool) → ℝ) :
    ∏ η, a (Function.update η k false) * a (Function.update η k true) = (∏ η, a η) ^ 2 := by
  have hflip : ∀ η : Fin n → Bool, a (Function.update η k false) * a (Function.update η k true) =
      a η * a (Function.update η k (!η k)) := by
    intro η
    cases hη : η k
    · have e : Function.update η k false = η := by
        rw [← hη]
        exact Function.update_eq_self k η
      rw [Bool.not_false, e]
    · have e : Function.update η k true = η := by
        rw [← hη]
        exact Function.update_eq_self k η
      rw [Bool.not_true, e, mul_comm]
  have hinv : Function.Involutive (fun η : Fin n → Bool => Function.update η k (!η k)) := by
    intro η
    simp
  simp_rw [hflip]
  rw [Finset.prod_mul_distrib, sq]
  congr 1
  exact Fintype.prod_equiv hinv.toPerm _ _ (fun _ => rfl)

theorem prod_norm_gowersInner_fix_le (t : ℕ) (F : (Fin (t + 1) → Bool) → G → ℂ)
    (S : Finset (Fin (t + 1))) (k : Fin (t + 1)) (hk : k ∉ S) :
    ∏ η, ‖gowersInner (t + 1) (fun ω => F (fixCoords S η ω))‖ ≤
      ∏ η, ‖gowersInner (t + 1) (fun ω => F (fixCoords (insert k S) η ω))‖ := by
  have hstep : ∀ η : Fin (t + 1) → Bool,
      ‖gowersInner (t + 1) (fun ω => F (fixCoords S η ω))‖ ^ 2 ≤
        ‖gowersInner (t + 1) (fun ω => F (fixCoords (insert k S) (Function.update η k false) ω))‖ *
          ‖gowersInner (t + 1)
            (fun ω => F (fixCoords (insert k S) (Function.update η k true) ω))‖ := by
    intro η
    have h := norm_gowersInner_sq_le_update t (fun ω => F (fixCoords S η ω)) k
    simp only [fixCoords_update hk] at h
    exact h
  have h2 : (∏ η, ‖gowersInner (t + 1) (fun ω => F (fixCoords S η ω))‖) ^ 2 ≤
      (∏ η, ‖gowersInner (t + 1) (fun ω => F (fixCoords (insert k S) η ω))‖) ^ 2 := by
    rw [← Finset.prod_pow, ← prod_update_mul_eq_sq k
      (fun η => ‖gowersInner (t + 1) (fun ω => F (fixCoords (insert k S) η ω))‖)]
    exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun η _ => hstep η)
  exact (pow_le_pow_iff_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) two_ne_zero).1 h2

theorem norm_gowersInner_pow_le_prod (t : ℕ) (F : (Fin (t + 1) → Bool) → G → ℂ) :
    ‖gowersInner (t + 1) F‖ ^ 2 ^ (t + 1) ≤ ∏ ω, ‖gowersAvg (t + 1) (F ω)‖ := by
  have hmono : ∀ S : Finset (Fin (t + 1)),
      ∏ η, ‖gowersInner (t + 1) (fun ω => F (fixCoords ∅ η ω))‖ ≤
        ∏ η, ‖gowersInner (t + 1) (fun ω => F (fixCoords S η ω))‖ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert k S hk ih => exact ih.trans (prod_norm_gowersInner_fix_le t F S k hk)
  have h := hmono univ
  simp only [fixCoords_empty, fixCoords_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact h

end

end P0026
