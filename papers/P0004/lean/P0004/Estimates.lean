module

public import P0004.Theorems
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace P0004

open B0014 B0014.Statements Filter Topology Module

theorem lt_one_of_one_sub_div_pos {A D : ℝ} (hD0 : 0 ≤ D) (hD : D < 1)
    (h : 0 < 1 - A / (1 - D)) : A < 1 := by
  have h1 : 0 < 1 - D := by linarith
  have h2 : A / (1 - D) < 1 := by linarith
  rw [div_lt_one h1] at h2
  linarith

theorem tendsto_div_zero_of_clauseCount_mul_rpow_lt_one {α ξ : ℝ} (hα : 0 < α) (hξ : 0 < ξ)
    (k : ℕ → ℕ) (h : ∀ᶠ n in atTop, (clauseCount α n : ℝ) * ((k n : ℝ) / n) ^ ξ < 1) :
    Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 0) := by
  have hm : Tendsto (fun n : ℕ => (clauseCount α n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hα))
  have hlim : Tendsto (fun n : ℕ => (clauseCount α n : ℝ) ^ (-ξ⁻¹)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (inv_pos.2 hξ)).comp hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [h, hm.eventually_gt_atTop 0] with n hn hpos
  have ht : (0 : ℝ) ≤ (k n : ℝ) / n := by positivity
  have h1 : ((k n : ℝ) / n) ^ ξ < 1 / (clauseCount α n : ℝ) := (lt_div_iff₀' hpos).2 hn
  calc (k n : ℝ) / n = (((k n : ℝ) / n) ^ ξ) ^ ξ⁻¹ := (Real.rpow_rpow_inv ht hξ.ne').symm
    _ ≤ (1 / (clauseCount α n : ℝ)) ^ ξ⁻¹ :=
      Real.rpow_le_rpow (by positivity) h1.le (inv_pos.2 hξ).le
    _ = (clauseCount α n : ℝ) ^ (-ξ⁻¹) := by
      rw [one_div, Real.inv_rpow hpos.le, Real.rpow_neg hpos.le]

theorem exp_mul_choose_le_sub_pow_div_factorial (β : ℝ) (hβ : 1 ≤ β) (n k : ℕ) (hk : 2 ≤ k)
    (hkn : 4 * β * k ≤ n) :
    Real.exp (-(4 * β * k ^ 2 / n)) * n.choose k ≤ (n - β * (k - 1)) ^ k / k.factorial ∧
      (n - β * (k - 1)) ^ k / k.factorial ≤ Real.exp (-(k ^ 2 / (4 * n))) * n.choose k := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkR : (k : ℝ) ≤ n := by nlinarith
  have hkn' : k ≤ n := by exact_mod_cast hkR
  have hn : (0 : ℝ) < n := by linarith
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hD : (k.factorial : ℝ) * n.choose k = ∏ i ∈ Finset.range k, ((n : ℝ) - i) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi => by
      rw [Nat.cast_sub (by have := Finset.mem_range.1 hi; omega)]
  have hpow : ((n : ℝ) - β * (k - 1)) ^ k = ∏ _i ∈ Finset.range k, ((n : ℝ) - β * (k - 1)) := by
    rw [Finset.prod_const, Finset.card_range]
  have hpos : 0 ≤ (n : ℝ) - β * (k - 1) := by nlinarith
  have hi' : ∀ i ∈ Finset.range k, (i : ℝ) + 1 ≤ k := fun i hi => by
    exact_mod_cast Finset.mem_range.1 hi
  constructor
  · rw [le_div_iff₀ hf, mul_assoc, mul_comm (n.choose k : ℝ), hD, hpow]
    set t := β * k / n with ht
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have ht1 : t ≤ 1 / 4 := by
      rw [ht, div_le_iff₀ hn]
      linarith
    have htn : t * n = β * k := by rw [ht, div_mul_cancel₀ _ hn.ne']
    have he := LayerDeletion.exp_loss t ht0 ht1
    have hexp : Real.exp (-(4 * β * k ^ 2 / n)) ≤ ∏ _i ∈ Finset.range k, Real.exp (-(2 * t)) := by
      rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have e1 : (k : ℝ) * -(2 * t) = -(2 * (k * t)) := by ring
      have e2 : 4 * β * (k : ℝ) ^ 2 / n = 4 * (k * t) := by rw [ht]; ring
      have : 0 ≤ (k : ℝ) * t := by positivity
      rw [e1, e2]
      linarith
    calc Real.exp (-(4 * β * k ^ 2 / n)) * ∏ i ∈ Finset.range k, ((n : ℝ) - i)
        ≤ (∏ _i ∈ Finset.range k, Real.exp (-(2 * t))) * ∏ i ∈ Finset.range k, ((n : ℝ) - i) :=
          mul_le_mul_of_nonneg_right hexp (Finset.prod_nonneg fun i hi => by
            linarith [hi' i hi])
      _ = ∏ i ∈ Finset.range k, (Real.exp (-(2 * t)) * ((n : ℝ) - i)) :=
          (Finset.prod_mul_distrib).symm
      _ ≤ ∏ _i ∈ Finset.range k, ((n : ℝ) - β * (k - 1)) := by
          refine Finset.prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
          · have := hi' i hi
            have : (0 : ℝ) ≤ n - i := by linarith
            exact mul_nonneg (Real.exp_pos _).le this
          · have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
            have h1 : Real.exp (-(2 * t)) * ((n : ℝ) - i) ≤ Real.exp (-(2 * t)) * n :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
            have h2 : Real.exp (-(2 * t)) * (n : ℝ) ≤ (1 - t) * n :=
              mul_le_mul_of_nonneg_right he hn.le
            have h3 : (1 - t) * (n : ℝ) = n - β * k := by rw [sub_mul, one_mul, htn]
            linarith
  · rw [div_le_iff₀ hf, mul_assoc, mul_comm (n.choose k : ℝ), hD, hpow]
    have hfac : ∀ i ∈ Finset.range k, (n : ℝ) - β * (k - 1) ≤
        Real.exp (-((β * (k - 1) - i) / n)) * (n - i) := by
      intro i hi
      have hik := hi' i hi
      have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have ha : 0 ≤ β * (k - 1) - i := by
        nlinarith [mul_nonneg (sub_nonneg.2 hβ) (show (0 : ℝ) ≤ k - 1 by linarith)]
      have hN : 0 ≤ (n : ℝ) - i := by linarith
      have hq : ((n : ℝ) - i) / n ≤ 1 := (div_le_one hn).2 (by linarith)
      have he := Real.add_one_le_exp (-((β * (k - 1) - i) / n))
      have h1 : ((n : ℝ) - i) * (1 - (β * (k - 1) - i) / n) ≤
          ((n : ℝ) - i) * Real.exp (-((β * (k - 1) - i) / n)) :=
        mul_le_mul_of_nonneg_left (by linarith) hN
      have h2 : ((n : ℝ) - i) * (1 - (β * (k - 1) - i) / n) =
          (n - i) - (β * (k - 1) - i) * (((n : ℝ) - i) / n) := by ring
      have h3 : (β * (k - 1) - i) * (((n : ℝ) - i) / n) ≤ β * (k - 1) - i :=
        mul_le_of_le_one_right ha hq
      nlinarith
    have hs : (∑ i ∈ Finset.range k, (i : ℝ)) * 2 = k * (k - 1) := by
      have h := Finset.sum_range_id_mul_two k
      have h' : ((∑ i ∈ Finset.range k, i : ℕ) : ℝ) * 2 = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast h
      rw [Nat.cast_sum, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h'
      exact h'
    have hsum : ∑ i ∈ Finset.range k, -((β * (k - 1) - i) / n) =
        -((k * (β * (k - 1)) - ∑ i ∈ Finset.range k, (i : ℝ)) / n) := by
      have h1 : ∑ i ∈ Finset.range k, (β * (k - 1) - i) =
          k * (β * (k - 1)) - ∑ i ∈ Finset.range k, (i : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_neg_distrib, ← h1]
      congr 1
      simp only [div_eq_mul_inv, Finset.sum_mul]
    have hX : (k : ℝ) ^ 2 ≤ 4 * (k * (β * (k - 1)) - ∑ i ∈ Finset.range k, (i : ℝ)) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ k by linarith)
        (mul_nonneg (sub_nonneg.2 hβ) (show (0 : ℝ) ≤ k - 1 by linarith)),
        mul_nonneg (show (0 : ℝ) ≤ k by linarith) (show (0 : ℝ) ≤ k - 2 by linarith)]
    have hsum2 : (k : ℝ) ^ 2 / (4 * n) ≤
        (k * (β * (k - 1)) - ∑ i ∈ Finset.range k, (i : ℝ)) / n := by
      rw [div_le_div_iff₀ (by positivity) hn]
      nlinarith
    calc ∏ _i ∈ Finset.range k, ((n : ℝ) - β * (k - 1))
        ≤ ∏ i ∈ Finset.range k, (Real.exp (-((β * (k - 1) - i) / n)) * (n - i)) :=
          Finset.prod_le_prod₀ (fun _ _ => hpos) hfac
      _ = Real.exp (∑ i ∈ Finset.range k, -((β * (k - 1) - i) / n)) *
            ∏ i ∈ Finset.range k, ((n : ℝ) - i) := by
          rw [Finset.prod_mul_distrib, Real.exp_sum]
      _ ≤ Real.exp (-(k ^ 2 / (4 * n))) * ∏ i ∈ Finset.range k, ((n : ℝ) - i) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
            (Finset.prod_nonneg fun i hi => by linarith [hi' i hi])
          rw [hsum]
          linarith

theorem finrank_range_le_two_mul_choose {n k : ℕ} (hk : 3 * k ≤ n) {W : Type} [AddCommGroup W]
    [Module (ZMod 2) W] (Φ : degLE n k →ₗ[ZMod 2] W) :
    finrank (ZMod 2) (LinearMap.range Φ) ≤ 2 * n.choose k :=
  (LinearMap.finrank_range_le Φ).trans ((finrank_degLE n k).trans_le (binomSum_le_nat hk))

theorem one_lt_div_mul_exp_iff {ρ N G : ℝ} (hN : 0 < N) :
    1 < ρ / (2 * N) * Real.exp G ↔ 2 * N * Real.exp (-G) < ρ := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos G), div_mul_eq_mul_div,
    one_lt_div (by linarith)]

theorem div_four_mul_pow_le {n r w k : ℕ} (hw : 1 ≤ w) (h : 3 * r * w ≤ n) :
    (r / 4 : ℝ) * (k / (2 * n)) ^ w ≤ n / (12 * w) * (k / (2 * n)) ^ w := by
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hw' : (0 : ℝ) < 12 * w := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  rw [div_le_div_iff₀ (by norm_num) hw']
  have : (3 * r * w : ℝ) ≤ n := by exact_mod_cast h
  nlinarith

theorem card_scopes_mul_pow_le_weight {n b m : ℕ} (S : Scopes n b m) {s : ℕ} (hs : 1 ≤ s)
    {q : ℝ} (hq : 0 ≤ q) :
    ((Finset.univ.image fun i => (S i).1).card : ℝ) * q ^ b ≤
      LayerDeletion.weight (boundaryFamily S s) q := by
  classical
  have hsub : Finset.univ.image (fun i => (S i).1) ⊆ boundaryFamily S s := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    have hconn : Connected S {i} := ⟨Finset.singleton_nonempty i, fun I hI hne hIJ => by
      rcases Finset.subset_singleton_iff.1 hI with rfl | rfl
      · exact absurd hne Finset.not_nonempty_empty
      · exact absurd rfl hIJ⟩
    refine Finset.mem_image.2 ⟨{i}, Finset.mem_filter.2 ⟨Finset.mem_univ _, hconn,
      by rw [Finset.card_singleton]; exact hs⟩, ?_⟩
    ext v
    simp only [boundary, vars, Finset.singleton_biUnion, Finset.mem_filter,
      Finset.filter_singleton]
    constructor
    · exact fun h => h.1
    · intro h
      simp [h]
  unfold LayerDeletion.weight
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun e he => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq _)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
  rw [(S i).2]

end P0004
