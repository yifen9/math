module

public import P0062.Theorems
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.MonotoneConvergence

public section

namespace P0062

open B0177 Filter Topology

universe u

theorem restrictedRank_kerSmul_one {R : Type u} [Ring R] (r : SylvesterRank R) (c : ℕ) :
    r.restrictedRank (PPFormula.kerSmul c) (1 : RM R 1 1) = 1 - r.rankOf (c : R) := by
  rw [r.restrictedRank_one]
  linarith [PPFormula.dim_kerSmul_add_dim_rangeSmul r c, PPFormula.dim_rangeSmul r c]

theorem cor_primary_sum {R : Type u} [Ring R] (r : SylvesterRank R)
    (h : ∀ p : ℕ, p.Prime → r.rankOf ((p : R) ^ 2) = r.rankOf (p : R)) (k : ℕ) :
    ∑ i ∈ Finset.range k, (1 - r.rankOf (Nat.nth Nat.Prime i : R)) ≤ 1 := by
  have e := PPFormula.rank_eq_sum_restrictedRank r h k (1 : RM R 1 1)
  rw [r.rank_one] at e
  simp only [restrictedRank_kerSmul_one] at e
  linarith [r.restrictedRank_nonneg (PPFormula.rangeSmul (PPFormula.primeProduct k))
    (1 : RM R 1 1)]

theorem cor_splitting {R : Type u} [Ring R] (r : SylvesterRank R)
    (h : ∀ p : ℕ, p.Prime → r.rankOf ((p : R) ^ 2) = r.rankOf (p : R)) {m n : ℕ}
    (M : RM R m n) :
    Antitone (fun k => r.restrictedRank (PPFormula.rangeSmul (PPFormula.primeProduct k)) M) ∧
      ∃ L : ℝ,
        Tendsto (fun k => r.restrictedRank (PPFormula.rangeSmul (PPFormula.primeProduct k)) M)
          atTop (𝓝 L) ∧
        Summable (fun i => r.restrictedRank (PPFormula.kerSmul (Nat.nth Nat.Prime i)) M) ∧
        r.rank M = ∑' i, r.restrictedRank (PPFormula.kerSmul (Nat.nth Nat.Prime i)) M + L := by
  set a : ℕ → ℝ := fun i => r.restrictedRank (PPFormula.kerSmul (Nat.nth Nat.Prime i)) M
  set b : ℕ → ℝ := fun k => r.restrictedRank (PPFormula.rangeSmul (PPFormula.primeProduct k)) M
  have e : ∀ k, r.rank M = ∑ i ∈ Finset.range k, a i + b k := fun k =>
    PPFormula.rank_eq_sum_restrictedRank r h k M
  have a0 : ∀ i, 0 ≤ a i := fun i => r.restrictedRank_nonneg _ M
  have b0 : ∀ k, 0 ≤ b k := fun k => r.restrictedRank_nonneg _ M
  have anti : Antitone b := by
    refine antitone_nat_of_succ_le fun k => ?_
    have e₁ := e k
    have e₂ := e (k + 1)
    rw [Finset.sum_range_succ] at e₂
    linarith [a0 k]
  have hlim : Tendsto b atTop (𝓝 (⨅ k, b k)) := by
    refine tendsto_atTop_ciInf anti ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact b0 k
  have hsum : Summable a :=
    summable_of_sum_range_le (c := r.rank M) a0 fun k => by linarith [e k, b0 k]
  refine ⟨anti, ⨅ k, b k, hlim, hsum, ?_⟩
  have h₁ : Tendsto (fun k => ∑ i ∈ Finset.range k, a i + b k) atTop
      (𝓝 (∑' i, a i + ⨅ k, b k)) := hsum.hasSum.tendsto_sum_nat.add hlim
  have h₂ : (fun k => ∑ i ∈ Finset.range k, a i + b k) = fun _ => r.rank M :=
    funext fun k => (e k).symm
  rw [h₂] at h₁
  exact tendsto_nhds_unique tendsto_const_nhds h₁

end P0062
