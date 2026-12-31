module

public import B0185

public section

namespace P0064Covering

theorem thm_covering_criterion : B0185.Statements.CoveringCriterion := B0185.R0484

theorem thm_component_criterion : B0185.Statements.ComponentCriterion := B0185.R0485

section Projections

open B0184 B0185

open Finset Real Classical

theorem thm_covering {A B : Type} [Fintype A] [Fintype B] (P : Table A B) (hP : IsLaw P) :
    (T P = 0 ↔ IndependentCoveringOn P (LawSpace A B) (LawSpace A B)) ∧
    (∀ {U V : Type} [MeasurableSpace U] [MeasurableSpace V],
      IndependentCoveringOn P U V → T P = 0) ∧
    (T P = 0 ↔ ∀ k : ℕ, 0 < k → LinearTestsFeasible P k) ∧
    (T P = 0 ↔ ∀ n : ℕ, ∃ k : ℕ, n < k ∧ LinearTestsFeasible P k) ∧
    (T P = 0 → ∀ k : ℕ, 0 < k → ∃ w : Grid A B k → ℝ, IsLaw w ∧
      (∀ g, 0 < w g → Supported P g) ∧ (∀ i j z, prob w (fun g => g i j = z) = P z) ∧
      (∀ i j i' j' z z', i ≠ i' → j ≠ j' →
        prob w (fun g => g i j = z ∧ g i' j' = z') = P z * P z') ∧
      (∀ i, LineTest w (fun g j => g i j) ∧ LineBound w (fun g => g i)) ∧
      ∀ j, LineTest w (fun g i => g i j) ∧ LineBound w (fun g i => g i j)) ∧
    (T P = 0 ↔ SharpArrayTests P) ∧
    (T P = 0 ↔ SmallDiscrepancy P) ∧
    (T P = 0 ↔ ∀ δ : ℝ, 0 < δ → ∃ r : Extension P,
      mutualInfo r.μ r.C r.D = 0 ∧ r.costT < δ) ∧
    (∀ k : ℕ, 0 < k → LinearTestsFeasible P k → ArrayPasses P k (26 / k)) ∧
    ∀ k : ℕ, 0 < k → ∀ a : Grid A B k, ∃ r : Extension P,
      mutualInfo r.μ r.C r.D = 0 ∧ r.cardC ≤ k ∧ r.cardD ≤ k ∧
        HasUniformLaw r.μ r.C k ∧ HasUniformLaw r.μ r.D k ∧
        r.costT ≤ 2 * entropyModulus (cellCount P)
          (2 * √((cellCount P : ℝ) * arrayDistance P a)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11⟩ := B0185.R0484 P hP
  exact ⟨h1, @h2, h3, h4, h5, h6, h8, h9, h10, h11⟩

theorem thm_component_tests {A B : Type} [Fintype A] [Fintype B] (P : Table A B)
    (hP : IsLaw P) :
    (E P + T P = M P ↔ T P = componentEntropy P) ∧
    (E P + T P = M P ↔ Tinf P = componentEntropy P) ∧
    (∀ n : ℕ, 0 < n → (E P + rate P n = M P ↔ E P + T P = M P)) ∧
    (E P + T P = M P → ∀ n : ℕ, 0 < n → T (power P n) = n * componentEntropy P) ∧
    (E P + T P = M P ↔ EachComponent P CompactIndependentCovering) ∧
    (E P + T P = M P ↔ EachComponent P LinearTests) ∧
    (E P + T P = M P ↔ EachComponent P SharpArrayTests) ∧
    (E P + T P = M P ↔ EachComponent P SmallDiscrepancy) ∧
    (M P < E P + T P → IsGreatest {δ : ℝ | 0 < δ ∧ ∀ n : ℕ, 0 < n →
      ∀ r : Extension (power P n), (n : ℝ) * (M P - E P + δ) ≤ r.costT}
      (E P + Tinf P - M P)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9, -, -, -, -, h14⟩ := B0185.R0485 P hP
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h9, h14⟩

theorem thm_disjoint {A B : Type} [Fintype A] [Fintype B] (P : Table A B) (hP : IsLaw P) :
    DisjointRowBound P ∧ DisjointRowBound (transpose P) ∧
    (ConnectedSupport P → DisjointRows P ∨ DisjointRows (transpose P) →
      UniformUncertaintyGap P) ∧
    (∀ j ∈ components P, DisjointRows (componentLaw P j) ∨
      DisjointRows (transpose (componentLaw P j)) → UniformUncertaintyGap P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, h11, h12, h13, -⟩ := B0185.R0485 P hP
  exact ⟨h10, h11, h12, h13⟩

end Projections

end P0064Covering
