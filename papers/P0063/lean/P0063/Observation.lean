module

public import P0063.Theorems

@[expose] public section

noncomputable section

namespace P0063

open B0176
open scoped Matrix

universe u w

section Monomial

variable (K : Type u) [Field K] {X : Type w}

open scoped Classical in
def monomial (l : List X) : Series K X := ⟨fun w => if w = l then 1 else 0⟩

open scoped Classical in
theorem coeff_monomial (l w : List X) :
    (monomial K l).coeff w = if w = l then 1 else 0 :=
  rfl

theorem monomial_ne_zero (l : List X) : monomial K l ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : Series K X => f.coeff l) h
  simp [coeff_monomial, Series.coeff_zero] at h1

theorem innerRank_monomial (l : List X) :
    innerRank (Matrix.of fun _ _ => monomial K l : Mat (Series K X) 1 1) = 1 :=
  le_antisymm (innerRank_le_width _)
    (one_le_innerRank (i := 0) (j := 0) (monomial_ne_zero K l))

theorem restrict_monomial (l : List X) (J : Finset X) (hJ : ∃ x ∈ l, x ∉ J) :
    Series.restrict J (monomial K l) = 0 := by
  classical
  refine Series.ext fun w => ?_
  show (monomial K l).coeff (w.map Subtype.val) = 0
  rw [coeff_monomial, ite_eq_right_iff]
  intro heq
  exfalso
  obtain ⟨x, hxl, hxJ⟩ := hJ
  rw [← heq] at hxl
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hxl
  exact hxJ y.2

theorem innerRank_restrict_monomial (l : List X) (J : Finset X) (hJ : ∃ x ∈ l, x ∉ J) :
    innerRank ((Matrix.of fun _ _ => monomial K l : Mat (Series K X) 1 1).map
      (Series.restrict J)) = 0 := by
  have h0 : (Matrix.of fun _ _ => monomial K l : Mat (Series K X) 1 1).map
      (Series.restrict J) = (0 : Mat (Series K J) 1 0) * (0 : Mat (Series K J) 0 1) := by
    rw [Matrix.zero_mul]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply]
    exact restrict_monomial K l J hJ
  exact Nat.le_zero.mp (innerRank_le_of_eq_mul _ _ h0)

theorem observation_long_word (x : X) (N : ℕ) (F : Finset (List X))
    (g : (F × Fin 1 → K) →ₗ[K] (Fin 1 → K))
    (hg : ∀ u : Fin 1 → Series K X, Series.coeffVec u [] =
      g (fun p => Series.coeffVec
        ((Matrix.of fun _ _ => monomial K (List.replicate N x) : Mat (Series K X) 1 1) *ᵥ u)
          p.1.1 p.2)) :
    ∃ w ∈ F, N ≤ w.length := by
  by_contra hlt
  push Not at hlt
  have hz : (fun p : F × Fin 1 => Series.coeffVec
      ((Matrix.of fun _ _ => monomial K (List.replicate N x) : Mat (Series K X) 1 1) *ᵥ
        fun _ => (1 : Series K X)) p.1.1 p.2) = 0 := by
    funext p
    have hne : p.1.1 ≠ List.replicate N x := by
      intro h
      have h1 := hlt p.1.1 p.1.2
      rw [h, List.length_replicate] at h1
      exact lt_irrefl _ h1
    simp [Series.coeffVec, Matrix.mulVec, dotProduct, coeff_monomial, hne]
  have h1 := (hg fun _ => 1).trans ((congrArg g hz).trans (map_zero g))
  have h2 := congrFun h1 0
  simp [Series.coeffVec, Series.coeff_one] at h2

end Monomial

end P0063
