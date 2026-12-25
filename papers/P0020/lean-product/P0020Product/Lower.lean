module

public import P0020Product.ZeroSwap

@[expose] public section

namespace P0020Product

open Matrix B0076 B0076.Statements
open B0059 (Ad matrixUnit sqNorm origin IsSumLinear zeroSwapMap)
open B0059.Statements (Op IsLOStar IsLOCCChannel TensorIndex zeroSwapPower)
open scoped ENNReal Kronecker

noncomputable def fullWitness (d k : ℕ) (N : Op (TensorIndex d k × TensorIndex d k)) : ℂ :=
  ∑ a, ∑ b, ∑ c, N (matrixUnit (origin d k, a) (origin d k, b)) (a, c) (b, c)

theorem fullWitness_isSumLinear (d k : ℕ) : IsSumLinear (fullWitness d k) :=
  B0059.IsSumLinear.sum Finset.univ fun a => B0059.IsSumLinear.sum Finset.univ fun b =>
    B0059.IsSumLinear.sum Finset.univ fun c =>
      B0059.isSumLinear_entry (matrixUnit (origin d k, a) (origin d k, b)) (a, c) (b, c)

theorem fullWitness_zeroSwap (d k : ℕ) :
    fullWitness d k (zeroSwapChannel d k) = ((d : ℂ) + 1) ^ (2 * k) := by
  have h : ∀ a b c : TensorIndex d k,
      zeroSwapChannel d k (matrixUnit (origin d k, a) (origin d k, b)) (a, c) (b, c) =
        if c = origin d k then 1 else 0 := by
    intro a b c
    rw [show zeroSwapChannel d k (matrixUnit (origin d k, a) (origin d k, b)) =
      Ad (zeroSwapPower d k) (matrixUnit (origin d k, a) (origin d k, b)) from rfl,
      B0059.ad_matrixUnit_apply, B0059.zeroSwapPower_eq]
    simp only [B0059.zeroSwapMap_origin, Prod.mk.injEq, true_and]
    by_cases hc : c = origin d k <;> simp [hc]
  have hcard : Fintype.card (TensorIndex d k) = (d + 1) ^ k := by simp
  simp only [fullWitness, h, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
  push_cast
  ring

theorem fullWitness_ad (d k : ℕ) (K L : Matrix (TensorIndex d k) (TensorIndex d k) ℂ) :
    fullWitness d k (fun X => (K ⊗ₖ L) * X * (K ⊗ₖ L)ᴴ) =
      (sqNorm (L *ᵥ fun a => K a (origin d k)) : ℂ) := by
  have h : ∀ a b c : TensorIndex d k, ((K ⊗ₖ L) * matrixUnit (origin d k, a) (origin d k, b) *
      (K ⊗ₖ L)ᴴ) (a, c) (b, c) = (L c a * K a (origin d k)) * star (L c b * K b (origin d k)) := by
    intro a b c
    rw [show (K ⊗ₖ L) * matrixUnit (origin d k, a) (origin d k, b) * (K ⊗ₖ L)ᴴ =
      Ad (K ⊗ₖ L) (matrixUnit (origin d k, a) (origin d k, b)) from rfl,
      B0059.ad_matrixUnit_apply, kronecker_apply, kronecker_apply,
      mul_comm (K a (origin d k)) (L c a), mul_comm (K b (origin d k)) (L c b)]
  have e : ∀ c, ((‖(L *ᵥ fun a => K a (origin d k)) c‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ b, (L c a * K a (origin d k)) * star (L c b * K b (origin d k)) := by
    intro c
    rw [← B0059.mul_star_self_eq, mulVec, dotProduct, star_sum, Finset.sum_mul_sum]
  simp only [fullWitness, h]
  rw [sqNorm, Complex.ofReal_sum]
  simp only [e]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

theorem fullWitness_loStar (d k : ℕ) {G : Op (TensorIndex d k × TensorIndex d k)}
    (hG : IsLOStar G) : ‖fullWitness d k G‖ ≤ 1 := by
  obtain ⟨r, s, K, L, a, hK, hL, ha, hGX⟩ := hG
  have h2 : ∀ p : ℕ × ℕ, fullWitness d k (fun X => (a p.1 p.2 : ℂ) •
      ∑ l, ∑ m, (K p.1 l ⊗ₖ L p.2 m) * X * (K p.1 l ⊗ₖ L p.2 m)ᴴ) =
        (a p.1 p.2 : ℂ) * ∑ l, ∑ m, ((sqNorm (L p.2 m *ᵥ
          (fun x => K p.1 l x (origin d k))) : ℝ) : ℂ) := by
    intro p
    rw [(fullWitness_isSumLinear d k).map_ad_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => fullWitness_ad d k _ _
  have h1 := (fullWitness_isSumLinear d k).map_hasSum hGX
  simp only [h2] at h1
  refine B0059.norm_le_one_of_majorant (g := fun p => ∑ l, ∑ m, sqNorm (L p.2 m *ᵥ
    (fun x => K p.1 l x (origin d k)))) (fun p => ?_) (fun F => ?_) (fun p => ?_) h1
  · exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => B0059.sqNorm_nonneg _
  · classical
    calc ∑ p ∈ F, ∑ l, ∑ m, sqNorm (L p.2 m *ᵥ (fun x => K p.1 l x (origin d k)))
        ≤ ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, ∑ l, ∑ m,
            sqNorm (L p.2 m *ᵥ (fun x => K p.1 l x (origin d k))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
            Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => B0059.sqNorm_nonneg _
          intro p hp
          exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
            Finset.mem_image_of_mem _ hp⟩
      _ = ∑ i ∈ F.image Prod.fst, ∑ l, ∑ j ∈ F.image Prod.snd, ∑ m,
            sqNorm (L j m *ᵥ (fun x => K i l x (origin d k))) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_comm
      _ ≤ ∑ i ∈ F.image Prod.fst, ∑ l, sqNorm (fun x => K i l x (origin d k)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => B0059.instr_finset_le hL _ _
      _ = ∑ i ∈ F.image Prod.fst, ∑ l, sqNorm (K i l *ᵥ Pi.single (origin d k) 1) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
            congrArg sqNorm (Matrix.mulVec_single_one (K i l) (origin d k)).symm
      _ ≤ sqNorm (Pi.single (origin d k) (1 : ℂ) : TensorIndex d k → ℂ) :=
          B0059.instr_finset_le hK _ _
      _ = 1 := B0059.sqNorm_single _
  · rw [norm_mul]
    simp only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ =>
      B0059.sqNorm_nonneg _)]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ =>
      B0059.sqNorm_nonneg _) (ha p.1 p.2)

theorem zeroSwap_lower_succ (d k m : ℕ) (c : Fin m → ℝ)
    (G : Fin m → Op (TensorIndex d k × TensorIndex d k))
    (hG : ∀ t, IsLOStar (G t))
    (hdec : ∀ X, zeroSwapPower d k * X * (zeroSwapPower d k)ᴴ = ∑ t, (c t : ℂ) • G t X) :
    ((d : ℝ) + 1) ^ (2 * k) ≤ ∑ t, |c t| :=
  B0059.cost_ge (fullWitness_isSumLinear d k) IsLOStar (fun _ h => fullWitness_loStar d k h)
    (N := zeroSwapChannel d k) (by simp [fullWitness_zeroSwap]) c G hG hdec

theorem ofReal_succ_pow (d n : ℕ) :
    ENNReal.ofReal (((d : ℝ) + 1) ^ n) = ((d : ℝ≥0∞) + 1) ^ n := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]

theorem cost_loStar_zeroSwapChannel_ge_succ (d k : ℕ) :
    ((d : ℝ≥0∞) + 1) ^ (2 * k) ≤ cost IsLOStar (zeroSwapChannel d k) := by
  unfold cost
  refine le_iInf fun m => le_iInf fun c => le_iInf fun G => le_iInf fun h => ?_
  have h1 := zeroSwap_lower_succ d k m c G h.1 h.2
  rw [← ofReal_succ_pow]
  exact ENNReal.ofReal_le_ofReal h1

theorem two_pow_le_of_le (a b k₀ k : ℕ) (h₀ : 2 * a ^ k₀ ≤ b ^ k₀) (hab : a ≤ b) (hk : k₀ ≤ k) :
    2 * a ^ k ≤ b ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul h₀ (Nat.pow_le_pow_left hab j)

theorem zeroSwap_bounds_nat_succ (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    2 * (4 * d) ^ k ≤ (d + 1) ^ (2 * k) ↔
      6 ≤ d ∨ ((d = 4 ∨ d = 5) ∧ 2 ≤ k) ∨ (d = 3 ∧ 3 ≤ k) ∨ (d = 2 ∧ 6 ≤ k) := by
  rw [pow_mul]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    interval_cases d
    · have e : 0 < 4 ^ k := pow_pos (by norm_num) k
      have e2 : 2 * (4 * 1) ^ k = 2 * 4 ^ k := by norm_num
      have e3 : ((1 + 1) ^ 2) ^ k = 4 ^ k := by norm_num
      omega
    · have hk' : k < 6 := h4 rfl
      interval_cases k <;> norm_num at h
    · have hk' : k < 3 := h3 rfl
      interval_cases k <;> norm_num at h
    · have hk' : k < 2 := h2 (Or.inl rfl)
      interval_cases k
      norm_num at h
    · have hk' : k < 2 := h2 (Or.inr rfl)
      interval_cases k
      norm_num at h
  · have hab : 4 * d ≤ (d + 1) ^ 2 := by nlinarith
    rintro (h6 | ⟨h45, hk2⟩ | ⟨h3, hk3⟩ | ⟨h2, hk6⟩)
    · refine two_pow_le_of_le _ _ 1 k ?_ hab hk
      simp only [pow_one]
      nlinarith
    · refine two_pow_le_of_le _ _ 2 k ?_ hab hk2
      rcases h45 with rfl | rfl <;> norm_num
    · subst h3
      exact two_pow_le_of_le _ _ 3 k (by norm_num) hab hk3
    · subst h2
      exact two_pow_le_of_le _ _ 6 k (by norm_num) hab hk6

theorem cor_zeroSwap_cost_separation_succ (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (h : 6 ≤ d ∨ ((d = 4 ∨ d = 5) ∧ 2 ≤ k) ∨ (d = 3 ∧ 3 ≤ k) ∨ (d = 2 ∧ 6 ≤ k)) :
    cost IsLOCCChannel (zeroSwapChannel d k) < cost IsLOStar (zeroSwapChannel d k) := by
  have : NeZero d := ⟨by omega⟩
  have hn := (zeroSwap_bounds_nat_succ d k hd hk).mpr h
  have hr : 2 * (4 * (d : ℝ)) ^ k - 1 < ((d : ℝ) + 1) ^ (2 * k) := by
    have h' : ((2 * (4 * d) ^ k : ℕ) : ℝ) ≤ (((d + 1) ^ (2 * k) : ℕ) : ℝ) := Nat.cast_le.mpr hn
    push_cast at h'
    linarith
  calc cost IsLOCCChannel (zeroSwapChannel d k)
      ≤ ENNReal.ofReal (2 * (4 * (d : ℝ)) ^ k - 1) := cost_locc_zeroSwapChannel_le d k
    _ < ENNReal.ofReal (((d : ℝ) + 1) ^ (2 * k)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hr
    _ = ((d : ℝ≥0∞) + 1) ^ (2 * k) := ofReal_succ_pow d (2 * k)
    _ ≤ cost IsLOStar (zeroSwapChannel d k) := cost_loStar_zeroSwapChannel_ge_succ d k

theorem cor_max_ratio_succ (d : ℕ) (hd : 1 ≤ d) :
    ENNReal.ofReal (((d : ℝ) + 1) ^ 2 / (8 * d - 1)) ≤
      maxCostRatio (TensorIndex d 1) (TensorIndex d 1) := by
  have : NeZero d := ⟨by omega⟩
  have hup := cost_swapWithBasisZeroChannel_le d
  have hlo : ((d : ℝ≥0∞) + 1) ^ 2 ≤ cost IsLOStar (swapWithBasisZeroChannel d) := by
    have h := cost_loStar_zeroSwapChannel_ge_succ d 1
    rw [mul_one] at h
    exact h
  have hgen := thm_local_cost_ratio.1 (TensorIndex d 1) (TensorIndex d 1)
    (swapWithBasisZeroChannel d)
  have hd' : (0 : ℝ) < 8 * d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h0 : cost IsLOCCChannel (swapWithBasisZeroChannel d) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hgen
    have hpos : (0 : ℝ≥0∞) < ((d : ℝ≥0∞) + 1) ^ 2 := by positivity
    exact absurd (hlo.trans hgen) (not_le.mpr hpos)
  have htop : cost IsLOCCChannel (swapWithBasisZeroChannel d) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  unfold maxCostRatio
  refine le_iSup_of_le (swapWithBasisZeroChannel d)
    (le_iSup_of_le h0 (le_iSup_of_le htop ?_))
  rw [ENNReal.ofReal_div_of_pos hd', ofReal_succ_pow]
  exact ENNReal.div_le_div hlo hup

end P0020Product
