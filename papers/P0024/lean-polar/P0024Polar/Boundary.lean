module

public import P0024Polar.Channel
public import P0024Polar.BitErrors

@[expose] public section

namespace P0024Polar

open Finset Real Matrix B0061 B0139 Filter Topology

section Modular

theorem card_insert_sub_card_erase {n : ℕ} (x : Fin n) (S : Finset (Fin n)) :
    ((insert x S).card : ℝ) - (S.erase x).card = 1 := by
  by_cases hx : x ∈ S
  · rw [insert_eq_of_mem hx, ← card_erase_add_one hx]
    push_cast
    ring
  · rw [erase_eq_of_notMem hx, card_insert_of_notMem hx]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]

theorem means_of_modular (A : Matrix (Fin d) (Fin d) (ZMod p)) (μ : ZMod p × 𝒴 → ℝ) (k : ℕ)
    (H : ℝ) (hd : 0 < d)
    (hf : ∀ S, outputEntropy μ (B0061.Statements.kronPow A k) S = S.card * H) (s : ℝ) :
    B0139.Statements.meanOutputEntropy p A μ k s = s * H ∧
      B0139.Statements.meanConditionalOutputEntropy p A μ k s = H := by
  have hN : (0 : ℝ) < (d : ℝ) ^ k := pow_pos (Nat.cast_pos.2 hd) k
  have hfun : outputEntropy μ (B0061.Statements.kronPow A k) = fun S => (S.card : ℝ) * H :=
    funext hf
  have hgrad : ∀ x, grad (outputEntropy μ (B0061.Statements.kronPow A k)) x = fun _ => H :=
    fun x => funext fun S => by
      rw [grad, hf, hf, ← sub_mul, card_insert_sub_card_erase, one_mul]
  constructor
  · rw [meanOutputEntropy_eq_bern, hfun, bern_mul_const, bern_card, card_univ, Fintype.card_fin,
      Nat.cast_pow, mul_assoc, mul_comm ((d : ℝ) ^ k), ← mul_assoc, mul_div_assoc,
      div_self hN.ne', mul_one]
  · rw [meanConditionalOutputEntropy_eq_grad]
    simp only [hgrad, bern_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow]
    rw [mul_div_cancel_left₀ _ hN.ne']

theorem cor_entropy_zero (A : Matrix (Fin d) (Fin d) (ZMod p)) (μ : ZMod p × 𝒴 → ℝ)
    (hd : 0 < d) (hA : IsUnit A) (hμ : B0139.Statements.IsProbability μ)
    (hH : B0139.Statements.condEntropy p μ Prod.fst Prod.snd = 0) (k : ℕ) (s : ℝ) :
    B0139.Statements.meanOutputEntropy p A μ k s = 0 ∧
      B0139.Statements.meanConditionalOutputEntropy p A μ k s = 0 := by
  have hμ' : IsLaw μ := hμ
  have hf := isPolymatroid_outputEntropy hμ' (kronPow_isUnit hA k)
  rw [← condEntropy_fst_snd, hH] at hf
  have h := means_of_modular A μ k 0 hd (fun S => by
    rw [mul_zero]
    refine le_antisymm ?_ (hf.nonneg S)
    have h1 := hf.monotone (subset_univ S)
    rwa [hf.univ_eq, mul_zero] at h1) s
  rwa [mul_zero] at h

theorem cor_entropy_one (A : Matrix (Fin d) (Fin d) (ZMod p)) (μ : ZMod p × 𝒴 → ℝ)
    (hd : 0 < d) (hA : IsUnit A) (hμ : B0139.Statements.IsProbability μ)
    (hH : B0139.Statements.condEntropy p μ Prod.fst Prod.snd = 1) (k : ℕ) (s : ℝ) :
    B0139.Statements.meanOutputEntropy p A μ k s = s ∧
      B0139.Statements.meanConditionalOutputEntropy p A μ k s = 1 := by
  have hμ' : IsLaw μ := hμ
  have hf := isPolymatroid_outputEntropy hμ' (kronPow_isUnit hA k)
  rw [← condEntropy_fst_snd, hH] at hf
  have h := means_of_modular A μ k 1 hd (fun S => by
    rw [mul_one]
    have h1 := sub_le_card_of_polymatroid hf ∅ S
    have h2 := sub_le_card_sub hf (subset_univ S)
    rw [empty_union, hf.empty_eq, sub_zero] at h1
    rw [hf.univ_eq, mul_one, card_univ] at h2
    linarith) s
  rwa [mul_one] at h

theorem cor_level_zero (A : Matrix (Fin d) (Fin d) (ZMod p)) (μ : ZMod p × 𝒴 → ℝ)
    (hd : 0 < d) (hA : IsUnit A) (hμ : B0139.Statements.IsProbability μ) (s : ℝ) :
    B0139.Statements.meanOutputEntropy p A μ 0 s =
        s * B0139.Statements.condEntropy p μ Prod.fst Prod.snd ∧
      B0139.Statements.meanConditionalOutputEntropy p A μ 0 s =
        B0139.Statements.condEntropy p μ Prod.fst Prod.snd := by
  have hμ' : IsLaw μ := hμ
  have hf := isPolymatroid_outputEntropy hμ' (kronPow_isUnit hA 0)
  rw [← condEntropy_fst_snd] at hf
  refine means_of_modular A μ 0 _ hd (fun S => ?_) s
  have hc : Fintype.card (Fin (d ^ 0)) = 1 := by simp
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, hf.empty_eq, card_empty, Nat.cast_zero, zero_mul]
  · have hS : S = univ := eq_univ_of_forall fun y => by
      have : y = x := Fin.ext (by have := y.2; have := x.2; simp at *; omega)
      rw [this]
      exact hx
    rw [hS, hf.univ_eq, card_univ, hc]

end Modular

section Capacity

variable {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]

theorem cor_capacity_uniform (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) :
    B0139.Statements.capacity C = B0139.Statements.mutualInformation C (fun _ => 1 / 2) :=
  le_antisymm (capacity_le_uniform C) (le_csSup
    ⟨B0139.Statements.mutualInformation C (fun _ => 1 / 2), by
      rintro _ ⟨⟨ν, hν⟩, rfl⟩
      exact mutualInformation_le_uniform C hν⟩
    ⟨⟨fun _ => 1 / 2, isProbability_uniform⟩, rfl⟩)

theorem cor_uniform_source_entropy (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) :
    B0139.Statements.condEntropy ((2 : ℕ) : ℝ) (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2)
      Prod.fst Prod.snd = 1 - B0139.Statements.capacity C := by
  rw [condEntropy_fst_snd, sourceEntropy_uniform, cor_capacity_uniform]

end Capacity

section Rate

theorem card_code {N : ℕ} {B : Matrix (Fin N) (Fin N) (ZMod 2)} (hB : IsUnit B)
    (F : Finset (Fin N)) :
    (univ.filter fun x : Fin N → ZMod 2 => ∀ l ∈ F, (B *ᵥ x) l = 0).card = 2 ^ (N - F.card) := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
  let e : (Fin N → ZMod 2) ≃ (Fin N → ZMod 2) :=
    { toFun := fun x => B *ᵥ x
      invFun := fun y => B⁻¹ *ᵥ y
      left_inv := fun x => by
        simp only [mulVec_mulVec, nonsing_inv_mul B hdet, one_mulVec]
      right_inv := fun y => by
        simp only [mulVec_mulVec, mul_nonsing_inv B hdet, one_mulVec] }
  have h1 : (univ.filter fun x : Fin N → ZMod 2 => ∀ l ∈ F, (B *ᵥ x) l = 0).card =
      (univ.filter fun y : Fin N → ZMod 2 => ∀ l ∈ F, y l = 0).card := by
    rw [card_filter, card_filter]
    exact Equiv.sum_comp e (fun y => if ∀ l ∈ F, y l = 0 then 1 else 0)
  have h2 : (univ.filter fun y : Fin N → ZMod 2 => ∀ l ∈ F, y l = 0) =
      Fintype.piFinset (fun l => if l ∈ F then ({0} : Finset (ZMod 2)) else univ) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun l => ?_
    by_cases hl : l ∈ F <;> simp [hl]
  have h3 : ∀ l : Fin N, (if l ∈ F then ({0} : Finset (ZMod 2)) else univ).card =
      if l ∈ F then 1 else 2 := fun l => by
    by_cases hl : l ∈ F <;> simp [hl]
  have h4 : (univ.filter fun l : Fin N => l ∉ F) = Fᶜ := by
    ext l
    simp
  rw [h1, h2, Fintype.card_piFinset, prod_congr rfl fun l _ => h3 l, prod_ite, prod_const_one,
    prod_const, one_mul, h4, card_compl, Fintype.card_fin]

theorem cor_rate {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Tendsto (fun k : ℕ => ((2 ^ k - ⌈s * 2 ^ k⌉₊ : ℕ) : ℝ) / 2 ^ k) atTop (𝓝 (1 - s)) := by
  have hlow : Tendsto (fun k : ℕ => 1 - s - (1 / 2 : ℝ) ^ k) atTop (𝓝 (1 - s)) := by
    have h := (tendsto_const_nhds (x := 1 - s)).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
    rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k => ?_)
    (fun k => ?_)
  · have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hm : ((⌈s * 2 ^ k⌉₊ : ℕ) : ℝ) < s * 2 ^ k + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hs0 h2k.le)
    have hp : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    show 1 - s - (1 / 2 : ℝ) ^ k ≤ ((2 ^ k - ⌈s * 2 ^ k⌉₊ : ℕ) : ℝ) / 2 ^ k
    rw [Nat.cast_sub (ceil_le_two_pow hs1 k), le_div_iff₀ h2k]
    push_cast
    nlinarith
  · have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hm : s * 2 ^ k ≤ ((⌈s * 2 ^ k⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    show ((2 ^ k - ⌈s * 2 ^ k⌉₊ : ℕ) : ℝ) / 2 ^ k ≤ 1 - s
    rw [Nat.cast_sub (ceil_le_two_pow hs1 k), div_le_iff₀ h2k]
    push_cast
    nlinarith

theorem cor_code_rate {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (F : (k : ℕ) → Finset (Fin (2 ^ k)))
    (hF : ∀ k, (F k).card = ⌈s * 2 ^ k⌉₊) :
    Tendsto (fun k : ℕ => Real.logb 2 ((univ.filter fun x : Fin (2 ^ k) → ZMod 2 =>
        ∀ l ∈ F k, (B0061.Statements.kronPow !![(1 : ZMod 2), 0; 1, 1] k *ᵥ x) l = 0).card : ℝ) /
        2 ^ k) atTop (𝓝 (1 - s)) := by
  refine (cor_rate hs0 hs1).congr fun k => ?_
  rw [card_code (kronPow_isUnit isUnit_polarKernel k), hF k, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

end Rate

end P0024Polar
