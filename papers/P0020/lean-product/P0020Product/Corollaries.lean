module

public import P0020Product.ZeroSwap
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

namespace P0020Product

open B0076 B0076.Statements Filter Polynomial
open B0059.Statements (Op IsLOStar IsLOCCChannel TensorIndex)
open scoped ENNReal Matrix Topology ComplexOrder

theorem map_eq_zero_of_isEmpty {ι κ : Type} [IsEmpty κ] (N : Map ι κ) (X : Matrix ι ι ℂ) :
    N X = 0 :=
  Matrix.ext fun i _ => isEmptyElim i

theorem cost_eq_zero_of_isEmpty {ι κ : Type} [IsEmpty κ] (S : Map ι κ → Prop) (N : Map ι κ) :
    cost S N = 0 := by
  refine le_antisymm ?_ zero_le
  have h := cost_le_of_hasDecomposition
    ((hasDecomposition_zero (S := S) (le_refl (0 : ℝ))).congr (N' := N)
      fun X => map_eq_zero_of_isEmpty N X)
  rwa [ENNReal.ofReal_zero] at h

theorem cor_empty_target {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [Fintype B'] (hE : IsEmpty A' ∨ IsEmpty B')
    (N : Map (A × B) (A' × B')) :
    (∀ X, N X = 0) ∧ cost IsSignedLO N = 0 ∧ cost IsSEPStar N = 0 ∧
      cost IsSignedLO N ≤ (Fintype.card A * Fintype.card B : ℝ≥0∞) * cost IsSEPStar N ∧
      cost IsSignedLO N ≤
        16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B) * cost IsSEPStar N := by
  have : IsEmpty (A' × B') := isEmpty_prod.mpr hE
  have h1 := cost_eq_zero_of_isEmpty IsSignedLO N
  have h2 := cost_eq_zero_of_isEmpty IsSEPStar N
  refine ⟨map_eq_zero_of_isEmpty N, h1, h2, ?_, ?_⟩
  · rw [h1]
    exact zero_le
  · rw [h1]
    exact zero_le

theorem cor_elementary_needs_nonempty {A B A' B' : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype A'] [Fintype B'] (hAB : IsEmpty A ∨ IsEmpty B)
    (E : Matrix (A' × B') (A' × B') ℂ) (hE : E ≠ 0) :
    cost IsSignedLO (fun _ : Matrix (A × B) (A × B) ℂ => E) = ⊤ ∧
      (Fintype.card A * Fintype.card B : ℝ≥0∞) *
        cost IsSEPStar (fun _ : Matrix (A × B) (A × B) ℂ => E) = 0 ∧
      ¬ cost IsSignedLO (fun _ : Matrix (A × B) (A × B) ℂ => E) ≤
        (Fintype.card A * Fintype.card B : ℝ≥0∞) *
          cost IsSEPStar (fun _ : Matrix (A × B) (A × B) ℂ => E) := by
  have hc : (Fintype.card A * Fintype.card B : ℝ≥0∞) = 0 := by
    rcases hAB with hA | hB
    · rw [Fintype.card_eq_zero (α := A), Nat.cast_zero, zero_mul]
    · rw [Fintype.card_eq_zero (α := B), Nat.cast_zero, mul_zero]
  have h2 := (cor_cost_top (fun _ : Matrix (A × B) (A × B) ℂ => E) hE).2
  have h3 : (Fintype.card A * Fintype.card B : ℝ≥0∞) *
      cost IsSEPStar (fun _ : Matrix (A × B) (A × B) ℂ => E) = 0 := by
    rw [hc, zero_mul]
  refine ⟨h2, h3, ?_⟩
  rw [h2, h3]
  exact not_le.mpr ENNReal.zero_lt_top

theorem matrix_eq_zero_of_isEmpty {ι : Type} [IsEmpty ι] (X : Matrix ι ι ℂ) : X = 0 :=
  Matrix.ext fun i _ => isEmptyElim i

theorem sum_card_ne_zero (A B : Type) [Fintype A] [Fintype B] (hAB : Nonempty A ∨ Nonempty B) :
    16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B) ≠ 0 := by
  refine mul_ne_zero (by norm_num) (ne_of_gt ?_)
  rcases hAB with hA | hB
  · exact (Nat.cast_pos.mpr Fintype.card_pos).trans_le le_self_add
  · exact (Nat.cast_pos.mpr Fintype.card_pos).trans_le le_add_self

theorem product_bound_of_isEmpty_domain {A B A' B' : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype A'] [Fintype B'] [IsEmpty (A × B)]
    (N : Map (A × B) (A' × B')) (hpos : 16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B) ≠ 0) :
    cost IsSignedLO N ≤
      16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B) * cost IsSEPStar N := by
  by_cases h0 : N 0 = 0
  · have hz : cost IsSignedLO N = 0 := by
      refine le_antisymm ?_ zero_le
      have h := cost_le_of_hasDecomposition
        ((hasDecomposition_zero (S := IsSignedLO) (le_refl (0 : ℝ))).congr (N' := N)
          fun X => by rw [matrix_eq_zero_of_isEmpty X]; exact h0)
      rwa [ENNReal.ofReal_zero] at h
    rw [hz]
    exact zero_le
  · rw [(cor_cost_top N h0).1, ENNReal.mul_top hpos]
    exact le_top

theorem cor_product_bound_of_nonempty {A B A' B' : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype A'] [Fintype B'] (hAB : Nonempty A ∨ Nonempty B)
    (N : Map (A × B) (A' × B')) :
    cost IsSignedLO N ≤
      16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B) * cost IsSEPStar N := by
  by_cases hA : Nonempty A
  · by_cases hB : Nonempty B
    · exact thm_product_cost_bound A B A' B' N
    · have : IsEmpty B := not_nonempty_iff.mp hB
      have : IsEmpty (A × B) := isEmpty_prod.mpr (Or.inr this)
      exact product_bound_of_isEmpty_domain N (sum_card_ne_zero A B hAB)
  · have : IsEmpty A := not_nonempty_iff.mp hA
    have : IsEmpty (A × B) := isEmpty_prod.mpr (Or.inl this)
    exact product_bound_of_isEmpty_domain N (sum_card_ne_zero A B hAB)

theorem cor_local_ratio_all {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (N : Op (A × B)) :
    cost IsLOStar N ≤ 16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B) *
      cost IsLOCCChannel N := by
  by_cases hA : Nonempty A
  · by_cases hB : Nonempty B
    · exact thm_local_cost_ratio.1 A B N
    · have : IsEmpty B := not_nonempty_iff.mp hB
      have : IsEmpty (A × B) := isEmpty_prod.mpr (Or.inr this)
      rw [cost_eq_zero_of_isEmpty IsLOStar N]
      exact zero_le
  · have : IsEmpty A := not_nonempty_iff.mp hA
    have : IsEmpty (A × B) := isEmpty_prod.mpr (Or.inl this)
    rw [cost_eq_zero_of_isEmpty IsLOStar N]
    exact zero_le

theorem exists_summand_root_bound_of_ne {n σ : Type} [Fintype n] [DecidableEq n] [Fintype σ]
    [DecidableEq σ] [Nonempty n] {A : σ → Matrix n n ℂ} (i₀ : σ)
    (hA : ∀ j, j ≠ i₀ → (A j).PosSemidef) {L : List σ} (hL : i₀ ∉ L) {Ω : Type} [Fintype Ω]
    {t : Ω → ℝ} (ht : ∀ ω, 0 ≤ t ω) (ht1 : ∑ ω, t ω = 1) {B : Ω → Matrix n n ℂ}
    (hB : ∀ ω, (B ω).PosSemidef) {ρ : ℝ}
    (hρ : ∀ x : ℝ, ρ < x → evalAt (prodOneSubPderiv (i₀ :: L)
      (detPoly 0 (Function.update A i₀ (∑ ω, (t ω : ℂ) • B ω)))) x 0 ≠ 0) :
    ∃ ω, 0 < t ω ∧ ∀ x : ℝ, ρ < x →
      evalAt (prodOneSubPderiv (i₀ :: L) (detPoly 0 (Function.update A i₀ (B ω)))) x 0 ≠ 0 := by
  have hA' : ∀ j, (Function.update A i₀ 0 j).PosSemidef := by
    intro j
    by_cases hj : j = i₀
    · subst hj
      rw [Function.update_self]
      exact Matrix.PosSemidef.zero
    · rw [Function.update_of_ne hj]
      exact hA j hj
  have hρ' : ∀ x : ℝ, ρ < x → evalAt (prodOneSubPderiv (i₀ :: L)
      (detPoly 0 (Function.update (Function.update A i₀ 0) i₀
        (∑ ω, (t ω : ℂ) • B ω)))) x 0 ≠ 0 := by
    simp only [Function.update_idem]
    exact hρ
  obtain ⟨ω, hω, h⟩ := exists_summand_root_bound hA' i₀ hL ht ht1 hB hρ'
  refine ⟨ω, hω, ?_⟩
  simp only [Function.update_idem] at h
  exact h

theorem leadingCoeff_mul_re_neg {a b : ℂ[X]} (hratio : IsProperPosition a b) (ha : a ≠ 0)
    (hb : b ≠ 0) (har : IsRealPolynomial a) (hbr : IsRealPolynomial b)
    (hd : a.natDegree = b.natDegree + 1) : (a.leadingCoeff * b.leadingCoeff).re < 0 := by
  have h := (hratio.natDegree_le ha hb har hbr).2 hd
  have hA : a.leadingCoeff.re ≠ 0 := fun h0 => leadingCoeff_ne_zero.mpr ha
    (by rw [har.leadingCoeff_eq, h0, Complex.ofReal_zero])
  have hB : b.leadingCoeff.re ≠ 0 := fun h0 => leadingCoeff_ne_zero.mpr hb
    (by rw [hbr.leadingCoeff_eq, h0, Complex.ofReal_zero])
  have hai : a.leadingCoeff.im = 0 := by
    rw [har.leadingCoeff_eq, Complex.ofReal_im]
  have hbi : b.leadingCoeff.im = 0 := by
    rw [hbr.leadingCoeff_eq, Complex.ofReal_im]
  rw [Complex.mul_re, hai, hbi, mul_zero, sub_zero] at h ⊢
  exact lt_of_le_of_ne h (mul_ne_zero hA hB)

theorem loStar_zeroSwap_root_ge (d k : ℕ) (hk : 1 ≤ k) :
    (d : ℝ≥0∞) ^ 2 ≤ cost IsLOStar (zeroSwapChannel d k) ^ ((k : ℝ)⁻¹) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have e : ((d : ℝ≥0∞) ^ (2 * k)) ^ ((k : ℝ)⁻¹) = (d : ℝ≥0∞) ^ 2 := by
    rw [pow_mul, ← ENNReal.rpow_natCast ((d : ℝ≥0∞) ^ 2) k, ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hk0, ENNReal.rpow_one]
  rw [← e]
  exact ENNReal.rpow_le_rpow (cost_loStar_zeroSwapChannel_ge d k) (by positivity)

theorem locc_zeroSwap_root_le (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    cost IsLOCCChannel (zeroSwapChannel d k) ^ ((k : ℝ)⁻¹) ≤
      ENNReal.ofReal (2 ^ ((k : ℝ)⁻¹) * (4 * d)) := by
  have hk0 : k ≠ 0 := by omega
  have h4 : (0 : ℝ) ≤ 4 * d := by positivity
  have hle : cost IsLOCCChannel (zeroSwapChannel d k) ≤
      ENNReal.ofReal (2 * (4 * (d : ℝ)) ^ k) :=
    (cor_zeroSwap_costs d k hd).1.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have e : (2 * (4 * (d : ℝ)) ^ k) ^ ((k : ℝ)⁻¹) = 2 ^ ((k : ℝ)⁻¹) * (4 * d) := by
    rw [Real.mul_rpow (by norm_num) (pow_nonneg h4 k), Real.pow_rpow_inv_natCast h4 hk0]
  calc cost IsLOCCChannel (zeroSwapChannel d k) ^ ((k : ℝ)⁻¹)
      ≤ ENNReal.ofReal (2 * (4 * (d : ℝ)) ^ k) ^ ((k : ℝ)⁻¹) :=
        ENNReal.rpow_le_rpow hle (by positivity)
    _ = ENNReal.ofReal (2 ^ ((k : ℝ)⁻¹) * (4 * d)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), e]

theorem tendsto_two_rpow_inv (d : ℕ) :
    Tendsto (fun k : ℕ => ENNReal.ofReal (2 ^ ((k : ℝ)⁻¹) * (4 * d))) atTop
      (𝓝 (4 * (d : ℝ≥0∞))) := by
  have h0 : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h1 : Tendsto (fun k : ℕ => (2 : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 ((2 : ℝ) ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow (by norm_num)).tendsto.comp h0
  rw [Real.rpow_zero] at h1
  have h2 := ENNReal.tendsto_ofReal (h1.mul_const (4 * (d : ℝ)))
  have e : ENNReal.ofReal (1 * (4 * (d : ℝ))) = 4 * (d : ℝ≥0∞) := by
    rw [one_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rwa [e] at h2

theorem cor_zeroSwap_regularised (d : ℕ) (hd : 5 ≤ d) :
    (d : ℝ≥0∞) ^ 2 ≤
        liminf (fun k : ℕ => cost IsLOStar (zeroSwapChannel d k) ^ ((k : ℝ)⁻¹)) atTop ∧
      limsup (fun k : ℕ => cost IsLOCCChannel (zeroSwapChannel d k) ^ ((k : ℝ)⁻¹)) atTop ≤
        4 * (d : ℝ≥0∞) ∧
      4 * (d : ℝ≥0∞) < (d : ℝ≥0∞) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine le_liminf_of_le (h := ?_)
    exact eventually_atTop.mpr ⟨1, fun k hk => loStar_zeroSwap_root_ge d k hk⟩
  · calc limsup (fun k : ℕ => cost IsLOCCChannel (zeroSwapChannel d k) ^ ((k : ℝ)⁻¹)) atTop
        ≤ limsup (fun k : ℕ => ENNReal.ofReal (2 ^ ((k : ℝ)⁻¹) * (4 * d))) atTop :=
          limsup_le_limsup (eventually_atTop.mpr
            ⟨1, fun k hk => locc_zeroSwap_root_le d k (by omega) hk⟩)
      _ = 4 * (d : ℝ≥0∞) := (tendsto_two_rpow_inv d).limsup_eq
  · have h : 4 * d < d ^ 2 := by nlinarith
    exact_mod_cast h

end P0020Product
