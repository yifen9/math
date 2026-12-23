module

public import B0068
import Mathlib.Tactic.FinCases

public section

namespace P0015Equality

open B0049 Real

theorem thm_equality : B0068.Statements.MedianEquality := B0068.R0144

theorem thm_odd_equality : B0068.Statements.OddMedianEquality := B0068.R0145

theorem cor_equality_coplanar (d k : ℕ) (w : Fin k → ℝ) (x : Fin k → EuclideanSpace ℝ (Fin d))
    (hw : ∀ i, 0 ≤ w i) (hV : 0 < bestBlockValue w) (hμ : 0 < firstIntrinsicVolume x)
    (h : medianValue w x = bestBlockValue w * firstIntrinsicVolume x) :
    Coplanar ℝ (Set.range x) := by
  obtain ⟨hx, hc⟩ := (thm_equality d k w x hw hV hμ).1 h
  have hY : Coplanar ℝ (x '' {i | 0 < w i}) := by
    rcases hc with ⟨y₁, y₂, hY, -⟩ | ⟨y, -, hY, -⟩
    · rw [hY]
      exact coplanar_pair ℝ y₁ y₂
    · rw [hY]
      refine (coplanar_triple ℝ (y 0) (y 1) (y 2)).subset ?_
      rintro _ ⟨j, rfl⟩
      fin_cases j <;> simp
  have hA : Coplanar ℝ (affineSpan ℝ (x '' {i | 0 < w i}) : Set (EuclideanSpace ℝ (Fin d))) := by
    unfold Coplanar
    rw [← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
    exact hY
  refine hA.subset ?_
  rintro _ ⟨i, rfl⟩
  exact convexHull_subset_affineSpan _ (hx i)

end P0015Equality
