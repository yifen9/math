module

public import P0031.Matroid
public import P0031.Minors

@[expose] public section

namespace P0031

open Finset Filter Asymptotics B0034 B0034.Statements

universe u

theorem sum_pairs_le (n k : ℕ) :
    ∑ j ∈ range (min k (n / 2) + 1), n.choose (2 * j) * (2 * j).choose j * 2 ^ (n - 2 * j) ≤
      2 ^ n * ∑ i ∈ range (min (2 * k) n + 1), n.choose i := by
  calc ∑ j ∈ range (min k (n / 2) + 1), n.choose (2 * j) * (2 * j).choose j * 2 ^ (n - 2 * j)
      ≤ ∑ j ∈ range (min k (n / 2) + 1), 2 ^ n * n.choose (2 * j) := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.1 hj
        have h2 : 2 * j ≤ n := by omega
        have h3 : (2 * j).choose j * 2 ^ (n - 2 * j) ≤ 2 ^ n := by
          calc (2 * j).choose j * 2 ^ (n - 2 * j) ≤ 2 ^ (2 * j) * 2 ^ (n - 2 * j) :=
                Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
            _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' h2]
        calc n.choose (2 * j) * (2 * j).choose j * 2 ^ (n - 2 * j)
            = n.choose (2 * j) * ((2 * j).choose j * 2 ^ (n - 2 * j)) := by ring
          _ ≤ n.choose (2 * j) * 2 ^ n := Nat.mul_le_mul_left _ h3
          _ = 2 ^ n * n.choose (2 * j) := by ring
    _ = 2 ^ n * ∑ i ∈ (range (min k (n / 2) + 1)).image (fun j => 2 * j), n.choose i := by
        rw [mul_sum, sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_left two_pos h]
    _ ≤ 2 ^ n * ∑ i ∈ range (min (2 * k) n + 1), n.choose i := by
        refine Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _)
        intro i hi
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
        have := mem_range.1 hj
        exact mem_range.2 (show 2 * j < min (2 * k) n + 1 by omega)

theorem cor_bases_growth_iff (α : ℕ → Type u) (d : ℕ → ℕ) (M : ∀ i, Matroid (α i))
    (b c : ∀ i, Fin (d i) → α i) (hb : ∀ i, Function.Injective (b i))
    (hc : ∀ i, Function.Injective (c i)) (hbc : ∀ i x y, b i x ≠ c i y)
    (hE : ∀ i, (M i).E = Set.range (b i) ∪ Set.range (c i))
    (hB : ∀ i, (M i).IsBase (Set.range (b i))) (hC : ∀ i, (M i).IsBase (Set.range (c i))) :
    (fun i => Real.logb 2 {S : Set (α i) | (M i).IsBase S}.ncard - d i) =o[atTop]
        (fun i => (d i : ℝ)) ↔
      ∃ (σ : ∀ i, Equiv.Perm (Fin (d i))) (D : ℕ → ℝ), D =o[atTop] (fun i => (d i : ℝ)) ∧
        ∀ i (I J : Finset (Fin (d i))),
          |(((M i).eRk (b i '' ↑I ∪ c i '' (σ i '' ↑J))).toNat : ℝ) - (I ∪ J).card| ≤ D i := by
  constructor
  · intro h
    choose σ hσ using fun i => cor_rank_distance (hb i) (hc i) (hbc i) (hE i) (hB i) (hC i)
    exact ⟨σ, fun i => 312 * (Real.logb 2 {S : Set (α i) | (M i).IsBase S}.ncard - d i),
      h.const_mul_left 312, hσ⟩
  · rintro ⟨σ, D, hD, hσ⟩
    have hD0 : ∀ i, 0 ≤ D i := fun i => (abs_nonneg _).trans (hσ i ∅ ∅)
    have hk : ∀ i (I J : Finset (Fin (d i))),
        ((M i).eRk (b i '' ↑I ∪ c i '' (σ i '' ↑J))).toNat ≤ (I ∪ J).card + ⌊D i⌋₊ := by
      intro i I J
      by_cases hle : ((M i).eRk (b i '' ↑I ∪ c i '' (σ i '' ↑J))).toNat ≤ (I ∪ J).card
      · omega
      · have h1 := (abs_le.1 (hσ i I J)).2
        have h2 : ((((M i).eRk (b i '' ↑I ∪ c i '' (σ i '' ↑J))).toNat - (I ∪ J).card : ℕ) : ℝ)
            ≤ D i := by
          rw [Nat.cast_sub (by omega)]
          exact h1
        have h3 := Nat.le_floor h2
        omega
    have hcount : ∀ i, ({S : Set (α i) | (M i).IsBase S}.ncard : ℝ) ≤
        2 ^ d i * ∑ j ∈ range (min (2 * ⌊D i⌋₊) (d i) + 1), ((d i).choose j : ℝ) := by
      intro i
      have h := (ncard_isBase_le_of_rank_le (hb i) (hc i) (hbc i) (hE i) (hB i) (hC i) (σ i)
        ⌊D i⌋₊ (hk i)).trans (sum_pairs_le (d i) ⌊D i⌋₊)
      exact_mod_cast h
    have hkD : (fun i => ((2 * ⌊D i⌋₊ : ℕ) : ℝ)) =o[atTop] fun i => (d i : ℝ) := by
      have h1 : (fun i => ((⌊D i⌋₊ : ℕ) : ℝ)) =O[atTop] D := by
        refine IsBigO.of_bound' (Eventually.of_forall fun i => ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (hD0 i)]
        exact Nat.floor_le (hD0 i)
      simpa using (h1.trans_isLittleO hD).const_mul_left 2
    have hE' := isLittleO_logb_sum_choose d (fun i => 2 * ⌊D i⌋₊) hkD
    refine (IsBigO.of_bound' (Eventually.of_forall fun i => ?_)).trans_isLittleO hE'
    have hS1 : (1 : ℝ) ≤ ∑ j ∈ range (min (2 * ⌊D i⌋₊) (d i) + 1), ((d i).choose j : ℝ) := by
      have h := single_le_sum (f := fun j => ((d i).choose j : ℝ)) (fun j _ => Nat.cast_nonneg _)
        (mem_range.2 (Nat.succ_pos (min (2 * ⌊D i⌋₊) (d i))))
      simpa using h
    have hlow : (2 : ℝ) ^ d i ≤ {S : Set (α i) | (M i).IsBase S}.ncard := by
      exact_mod_cast (thm_pairing (α i) (d i) (M i) (b i) (c i) (hb i) (hc i) (hbc i) (hE i)
        (hB i) (hC i)).1
    have hpos : (0 : ℝ) < {S : Set (α i) | (M i).IsBase S}.ncard :=
      lt_of_lt_of_le (by positivity) hlow
    have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) hlow
    rw [logb_two_pow] at h1
    have h2 := Real.logb_le_logb_of_le one_lt_two hpos (hcount i)
    rw [Real.logb_mul (by positivity) (ne_of_gt (by linarith)), logb_two_pow] at h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonneg (Real.logb_nonneg one_lt_two hS1)]
    linarith

end P0031
