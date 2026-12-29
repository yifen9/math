module

public import P0024Polar.Theorems

@[expose] public section

namespace P0024Polar

open Finset Real Matrix B0061 B0139 Filter Topology

section Bounds

variable {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {N : ℕ}

omit [DecidableEq 𝒴] in
theorem channelProd_nonneg (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴)
    (x : Fin N → ZMod 2) (y : Fin N → 𝒴) : 0 ≤ channelProd C x y :=
  prod_nonneg fun _ _ => C.nonneg _ _

omit [DecidableEq 𝒴] in
theorem bitError_nonneg (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴)
    (B : Matrix (Fin N) (Fin N) (ZMod 2)) (F : Finset (Fin N)) (i : Fin N) :
    0 ≤ bitError C B F i :=
  sum_nonneg fun _ _ => le_min
    (sum_nonneg fun _ _ => div_nonneg (channelProd_nonneg C _ _) (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ => div_nonneg (channelProd_nonneg C _ _) (Nat.cast_nonneg _))

omit [DecidableEq 𝒴] in
theorem bitError_le_one (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴)
    (B : Matrix (Fin N) (Fin N) (ZMod 2)) (F : Finset (Fin N)) (i : Fin N) :
    bitError C B F i ≤ 1 := by
  unfold bitError
  set D := univ.filter (fun x : Fin N → ZMod 2 => ∀ l ∈ F, (B *ᵥ x) l = 0)
  set S := univ.filter (fun x : Fin N → ZMod 2 => (∀ l ∈ F, (B *ᵥ x) l = 0) ∧ (B *ᵥ x) i = 0)
  have hSD : S ⊆ D := fun x hx => mem_filter.2 ⟨mem_univ x, (mem_filter.1 hx).2.1⟩
  calc _ ≤ ∑ y, ∑ x ∈ S, channelProd C x y / (D.card : ℝ) :=
        sum_le_sum fun y _ => min_le_left _ _
    _ = ∑ x ∈ S, ∑ y, channelProd C x y / (D.card : ℝ) := sum_comm
    _ = ∑ _x ∈ S, 1 / (D.card : ℝ) := by simp only [← sum_div, sum_channelProd]
    _ = (S.card : ℝ) / D.card := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (card_le_card hSD)) (Nat.cast_nonneg _)

end Bounds

section Average

variable {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]

noncomputable def avgError (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) (k : ℕ)
    (F : Finset (Fin (2 ^ k))) : ℝ :=
  (∑ i ∈ Fᶜ, B0139.Statements.bitMAPError C k F i) / (Fᶜ.card : ℝ)

noncomputable def badFraction (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) (k : ℕ)
    (τ : ℝ) (F : Finset (Fin (2 ^ k))) : ℝ :=
  ((Fᶜ.filter fun i => τ < B0139.Statements.bitMAPError C k F i).card : ℝ) / (Fᶜ.card : ℝ)

theorem bitMAPError_nonneg (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) (k : ℕ)
    (F : Finset (Fin (2 ^ k))) (i : Fin (2 ^ k)) :
    0 ≤ B0139.Statements.bitMAPError C k F i :=
  bitError_nonneg C _ F i

theorem bitMAPError_le_one (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) (k : ℕ)
    (F : Finset (Fin (2 ^ k))) (i : Fin (2 ^ k)) :
    B0139.Statements.bitMAPError C k F i ≤ 1 :=
  bitError_le_one C _ F i

theorem avgError_nonneg (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) (k : ℕ)
    (F : Finset (Fin (2 ^ k))) : 0 ≤ avgError C k F :=
  div_nonneg (sum_nonneg fun i _ => bitMAPError_nonneg C k F i) (Nat.cast_nonneg _)

theorem avgError_le_one (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) (k : ℕ)
    (F : Finset (Fin (2 ^ k))) : avgError C k F ≤ 1 := by
  unfold avgError
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc ∑ i ∈ Fᶜ, B0139.Statements.bitMAPError C k F i ≤ ∑ _i ∈ Fᶜ, (1 : ℝ) :=
        sum_le_sum fun i _ => bitMAPError_le_one C k F i
    _ = (Fᶜ.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]

theorem badFraction_nonneg (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) (k : ℕ)
    (τ : ℝ) (F : Finset (Fin (2 ^ k))) : 0 ≤ badFraction C k τ F :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem mul_badFraction_le (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) (k : ℕ)
    (τ : ℝ) (F : Finset (Fin (2 ^ k))) : τ * badFraction C k τ F ≤ avgError C k F := by
  unfold badFraction avgError
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc τ * ((Fᶜ.filter fun i => τ < B0139.Statements.bitMAPError C k F i).card : ℝ)
      = ∑ _i ∈ Fᶜ.filter (fun i => τ < B0139.Statements.bitMAPError C k F i), τ := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ Fᶜ.filter (fun i => τ < B0139.Statements.bitMAPError C k F i),
          B0139.Statements.bitMAPError C k F i :=
        sum_le_sum fun i hi => (mem_filter.1 hi).2.le
    _ ≤ ∑ i ∈ Fᶜ, B0139.Statements.bitMAPError C k F i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun i _ _ => bitMAPError_nonneg C k F i

end Average

section Mean

variable {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]

theorem ceil_le_two_pow {s : ℝ} (hs1 : s ≤ 1) (k : ℕ) : ⌈s * 2 ^ k⌉₊ ≤ 2 ^ k := by
  have hN : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_num
  rw [Nat.ceil_le, hN]
  exact mul_le_of_le_one_left (by positivity) hs1

theorem cor_mean_error (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) {s : ℝ}
    (hs : 1 - B0139.Statements.capacity C < s) (hs1 : s < 1) :
    Tendsto (fun k : ℕ => (∑ F ∈ powersetCard ⌈s * 2 ^ k⌉₊ (univ : Finset (Fin (2 ^ k))),
        avgError C k F) / ((2 ^ k).choose ⌈s * 2 ^ k⌉₊ : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.1 (thm_frozen 𝒴 C s (ε / 2) hs hs1 (by linarith))
    (ε / 2) (by linarith)
  refine ⟨k₀, fun k hk => ?_⟩
  have hb := hk₀ k hk
  rw [Real.dist_eq, sub_zero] at hb ⊢
  have hc : (0 : ℝ) < ((2 ^ k).choose ⌈s * 2 ^ k⌉₊ : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (ceil_le_two_pow hs1.le k))
  have hpt : ∀ F ∈ powersetCard ⌈s * 2 ^ k⌉₊ (univ : Finset (Fin (2 ^ k))),
      avgError C k F ≤ ε / 2 + (if ε / 2 < avgError C k F then (1 : ℝ) else 0) := by
    intro F _
    split_ifs with h
    · linarith [avgError_le_one C k F]
    · linarith [not_lt.1 h]
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_boole] at hsum
  have hT : (((powersetCard ⌈s * 2 ^ k⌉₊ (univ : Finset (Fin (2 ^ k)))).filter
      fun F => ε / 2 < avgError C k F).card : ℝ) ≤
      ((univ.filter (fun F : Finset (Fin (2 ^ k)) => F.card = ⌈s * 2 ^ k⌉₊ ∧
        ε / 2 < (∑ i ∈ Fᶜ, B0139.Statements.bitMAPError C k F i) / (Fᶜ.card : ℝ))).card : ℝ) := by
    refine Nat.cast_le.2 (card_le_card fun F hF => ?_)
    rw [mem_filter, mem_powersetCard] at hF
    exact mem_filter.2 ⟨mem_univ F, hF.1.2, hF.2⟩
  have hb' := (div_lt_iff₀ hc).1 ((le_abs_self _).trans_lt hb)
  rw [abs_of_nonneg (div_nonneg (sum_nonneg fun F _ => avgError_nonneg C k F) hc.le),
    div_lt_iff₀ hc]
  linarith

theorem cor_unreliable_mean (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) {s τ : ℝ}
    (hs : 1 - B0139.Statements.capacity C < s) (hs1 : s < 1) (hτ : 0 < τ) :
    Tendsto (fun k : ℕ => (∑ F ∈ powersetCard ⌈s * 2 ^ k⌉₊ (univ : Finset (Fin (2 ^ k))),
        badFraction C k τ F) / ((2 ^ k).choose ⌈s * 2 ^ k⌉₊ : ℝ)) atTop (𝓝 0) := by
  have h := (cor_mean_error C hs hs1).div_const τ
  rw [zero_div] at h
  refine squeeze_zero (fun k => div_nonneg (sum_nonneg fun F _ => badFraction_nonneg C k τ F)
    (Nat.cast_nonneg _)) (fun k => ?_) h
  calc (∑ F ∈ powersetCard ⌈s * 2 ^ k⌉₊ (univ : Finset (Fin (2 ^ k))), badFraction C k τ F) /
        ((2 ^ k).choose ⌈s * 2 ^ k⌉₊ : ℝ) ≤
      (∑ F ∈ powersetCard ⌈s * 2 ^ k⌉₊ (univ : Finset (Fin (2 ^ k))), avgError C k F / τ) /
        ((2 ^ k).choose ⌈s * 2 ^ k⌉₊ : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum fun F _ => (le_div_iff₀ hτ).2 (by
          rw [mul_comm]
          exact mul_badFraction_le C k τ F)) (Nat.cast_nonneg _)
    _ = (∑ F ∈ powersetCard ⌈s * 2 ^ k⌉₊ (univ : Finset (Fin (2 ^ k))), avgError C k F) /
        ((2 ^ k).choose ⌈s * 2 ^ k⌉₊ : ℝ) / τ := by
        rw [← sum_div, div_right_comm]

theorem cor_unreliable_prob (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) {s τ η : ℝ}
    (hs : 1 - B0139.Statements.capacity C < s) (hs1 : s < 1) (hτ : 0 < τ) (hη : 0 < η) :
    Tendsto (fun k : ℕ => ((univ.filter (fun F : Finset (Fin (2 ^ k)) =>
        F.card = ⌈s * 2 ^ k⌉₊ ∧ η < badFraction C k τ F)).card : ℝ) /
        ((2 ^ k).choose ⌈s * 2 ^ k⌉₊ : ℝ)) atTop (𝓝 0) := by
  have h := thm_frozen 𝒴 C s (τ * η) hs hs1 (mul_pos hτ hη)
  refine squeeze_zero (fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun k => ?_) h
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun F hF => ?_))
    (Nat.cast_nonneg _)
  rw [mem_filter] at hF ⊢
  refine ⟨hF.1, hF.2.1, ?_⟩
  exact (mul_lt_mul_of_pos_left hF.2.2 hτ).trans_le (mul_badFraction_le C k τ F)

end Mean

section Prescribed

variable {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {N : ℕ}

noncomputable def bitErrorAt (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴)
    (B : Matrix (Fin N) (Fin N) (ZMod 2)) (F : Finset (Fin N)) (z : Fin N → ZMod 2)
    (i : Fin N) : ℝ :=
  ∑ y : Fin N → 𝒴, min
    (∑ x ∈ univ.filter (fun x : Fin N → ZMod 2 => (∀ l ∈ F, (B *ᵥ x) l = z l) ∧ (B *ᵥ x) i = 0),
      channelProd C x y / (univ.filter (fun x : Fin N → ZMod 2 => ∀ l ∈ F, (B *ᵥ x) l = z l)).card)
    (∑ x ∈ univ.filter (fun x : Fin N → ZMod 2 => (∀ l ∈ F, (B *ᵥ x) l = z l) ∧ (B *ᵥ x) i = 1),
      channelProd C x y / (univ.filter (fun x : Fin N → ZMod 2 => ∀ l ∈ F, (B *ᵥ x) l = z l)).card)

omit [DecidableEq 𝒴] in
theorem bitErrorAt_eq (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴)
    {B : Matrix (Fin N) (Fin N) (ZMod 2)} (hB : IsUnit B) (F : Finset (Fin N))
    (z : Fin N → ZMod 2) (i : Fin N) : bitErrorAt C B F z i = bitError C B F i := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
  have hBx : B *ᵥ (B⁻¹ *ᵥ z) = z := by
    rw [mulVec_mulVec, mul_nonsing_inv B hdet, one_mulVec]
  have hP : ∀ x : Fin N → ZMod 2, (∀ l ∈ F, (B *ᵥ (x + B⁻¹ *ᵥ z)) l = z l) ↔
      (∀ l ∈ F, (B *ᵥ x) l = 0) := fun x => by
    simp only [mulVec_add, hBx, Pi.add_apply, add_eq_right]
  have hQ : ∀ (x : Fin N → ZMod 2) (a : ZMod 2), (B *ᵥ (x + B⁻¹ *ᵥ z)) i = a ↔
      (B *ᵥ x) i = a + z i := fun x a => by
    rw [mulVec_add, hBx, Pi.add_apply, zmod_two_add_eq_iff]
  have hcard : ((univ.filter (fun x : Fin N → ZMod 2 => ∀ l ∈ F, (B *ᵥ x) l = z l)).card : ℝ) =
      (univ.filter (fun x : Fin N → ZMod 2 => ∀ l ∈ F, (B *ᵥ x) l = 0)).card := by
    rw [card_filter, card_filter, ← Equiv.sum_comp (Equiv.addRight (B⁻¹ *ᵥ z))]
    refine congrArg Nat.cast (sum_congr rfl fun x _ => ?_)
    simp only [Equiv.coe_addRight]
    exact if_congr (hP x) rfl rfl
  have hS : ∀ (a : ZMod 2) (y : Fin N → 𝒴),
      ∑ x ∈ univ.filter (fun x : Fin N → ZMod 2 => (∀ l ∈ F, (B *ᵥ x) l = z l) ∧ (B *ᵥ x) i = a),
        channelProd C x (flipOutputs C (B⁻¹ *ᵥ z) y) =
      ∑ x ∈ univ.filter (fun x : Fin N → ZMod 2 => (∀ l ∈ F, (B *ᵥ x) l = 0) ∧
        (B *ᵥ x) i = a + z i), channelProd C x y := by
    intro a y
    rw [sum_filter, sum_filter, ← Equiv.sum_comp (Equiv.addRight (B⁻¹ *ᵥ z))]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight]
    rw [channelProd_flip]
    exact if_congr (and_congr (hP x) (hQ x a)) rfl rfl
  unfold bitErrorAt bitError
  rw [← Equiv.sum_comp (flipOutputs C (B⁻¹ *ᵥ z))]
  simp only [← sum_div, hS, hcard]
  rcases zmod_two_cases (z i) with h | h
  · rw [h, add_zero, add_zero]
  · rw [h, show (0 : ZMod 2) + 1 = 1 by decide, show (1 : ZMod 2) + 1 = 0 by decide]
    exact sum_congr rfl fun y _ => min_comm _ _

end Prescribed

section Assignment

variable {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]

theorem isUnit_polarKernel : IsUnit !![(1 : ZMod 2), 0; 1, 1] := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  simp

theorem cor_prescribed (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) {s ε : ℝ}
    (hs : 1 - B0139.Statements.capacity C < s) (hs1 : s < 1) (hε : 0 < ε)
    (z : (k : ℕ) → Finset (Fin (2 ^ k)) → Fin (2 ^ k) → ZMod 2) :
    Tendsto (fun k : ℕ => ((univ.filter (fun F : Finset (Fin (2 ^ k)) =>
        F.card = ⌈s * 2 ^ k⌉₊ ∧ ε < (∑ i ∈ Fᶜ, bitErrorAt C
          (B0061.Statements.kronPow !![(1 : ZMod 2), 0; 1, 1] k) F (z k F) i) /
            (Fᶜ.card : ℝ))).card : ℝ) / ((2 ^ k).choose ⌈s * 2 ^ k⌉₊ : ℝ)) atTop (𝓝 0) := by
  refine Tendsto.congr (fun k => ?_) (thm_frozen 𝒴 C s ε hs hs1 hε)
  have e : ∀ (F : Finset (Fin (2 ^ k))) (i : Fin (2 ^ k)),
      bitErrorAt C (B0061.Statements.kronPow !![(1 : ZMod 2), 0; 1, 1] k) F (z k F) i =
        B0139.Statements.bitMAPError C k F i :=
    fun F i => bitErrorAt_eq C (kronPow_isUnit isUnit_polarKernel k) F (z k F) i
  simp only [e]

end Assignment

end P0024Polar
