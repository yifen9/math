module

public import P0024Polar.Layers
public import P0024Polar.FrozenValues
public import P0024Polar.BitErrors
public import P0024Polar.Marginal

@[expose] public section

namespace P0024Polar

open Finset Real Matrix B0061 B0139

section Gap

theorem layer_diff_le_of_gap {n : ℕ} {f : Finset (Fin n) → ℝ} {H : ℝ} (hf : IsPolymatroid f H)
    {m₀ m : ℕ} (h₀ : (n : ℝ) * H ≤ m₀) (hm₀ : m₀ < m) (hm : m < n) {w : ℝ}
    (hw : min ((m₀ : ℝ) / n) H - bern ((m₀ : ℝ) / n) univ f / n ≤ w) :
    layerAvg f (m + 1) - layerAvg f m ≤ n * w / ((m : ℝ) - m₀) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hline := layerAvg_le_line hf.submodular hm (r := m₀) (by omega)
  have hJ := bern_le_layerAvg hf.submodular (m := m₀) (by omega)
  have hAm : layerAvg f m ≤ n * H := (layerAvg_le_card_min hf hm.le).trans (min_le_right _ _)
  have hH : H ≤ (m₀ : ℝ) / n := by
    rw [le_div_iff₀ hn]
    linarith
  rw [min_eq_right hH] at hw
  have hb : (n : ℝ) * H - n * w ≤ bern ((m₀ : ℝ) / n) univ f := by
    have h1 : (n : ℝ) * (H - w) ≤ n * (bern ((m₀ : ℝ) / n) univ f / n) :=
      mul_le_mul_of_nonneg_left (by linarith) hn.le
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hn.ne'] at h1
    linarith
  have hmm : (0 : ℝ) < (m : ℝ) - m₀ := sub_pos.2 (by exact_mod_cast hm₀)
  rw [le_div_iff₀ hmm]
  linarith

end Gap

section Layer

variable {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {N : ℕ}

theorem layer_mean_bitError_le (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴)
    {B : Matrix (Fin N) (Fin N) (ZMod 2)} (hB : IsUnit B) {m : ℕ} (hm : m < N) :
    (∑ F ∈ powersetCard m (univ : Finset (Fin N)),
        (∑ i ∈ Fᶜ, bitError C B F i) / (Fᶜ.card : ℝ)) / (N.choose m : ℝ) ≤
      (layerAvg (outputEntropy (p := 2) (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) B) (m + 1) -
        layerAvg (outputEntropy (p := 2) (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) B) m) /
          2 := by
  set f := outputEntropy (p := 2) (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) B
  have hNm : (0 : ℝ) < ((N - m : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hC : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hm.le)
  have h1 : ∀ F ∈ powersetCard m (univ : Finset (Fin N)),
      (∑ i ∈ Fᶜ, bitError C B F i) / (Fᶜ.card : ℝ) ≤
        gradSumCompl f F / 2 / ((N - m : ℕ) : ℝ) := by
    intro F hF
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hF).2]
    refine div_le_div_of_nonneg_right ?_ hNm.le
    unfold gradSumCompl
    rw [sum_div]
    exact sum_le_sum fun i hi => cor_frozen_values C hB (mem_compl.1 hi)
  calc _ ≤ (∑ F ∈ powersetCard m (univ : Finset (Fin N)),
          gradSumCompl f F / 2 / ((N - m : ℕ) : ℝ)) / (N.choose m : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum h1) hC.le
    _ = (layerAvg f (m + 1) - layerAvg f m) / 2 := by
      rw [← sum_div, ← sum_div, sum_gradSumCompl f hm, div_div, div_div,
        div_eq_div_iff (mul_ne_zero two_ne_zero (mul_pos hNm hC).ne') two_ne_zero]
      ring

end Layer

section Frozen

variable {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]

theorem cor_fixed_layer_mean (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) (k : ℕ) {m : ℕ}
    (hm : m < 2 ^ k) :
    (∑ F ∈ powersetCard m (univ : Finset (Fin (2 ^ k))), avgError C k F) /
        ((2 ^ k).choose m : ℝ) ≤
      (layerEntropy 2 !![(1 : ZMod 2), 0; 1, 1] (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) k
          (m + 1) -
        layerEntropy 2 !![(1 : ZMod 2), 0; 1, 1] (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) k
          m) / 2 := by
  rw [layerEntropy_eq, layerEntropy_eq]
  exact layer_mean_bitError_le C (kronPow_isUnit isUnit_polarKernel k) hm

theorem cor_fixed_layer_rate (C : B0139.Statements.BinaryInputSymmetricChannel 𝒴) (k : ℕ)
    {m : ℕ} {w : ℝ}
    (hw : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      min s (B0139.Statements.condEntropy 2 (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2)
          Prod.fst Prod.snd) -
        B0139.Statements.meanOutputEntropy 2 !![(1 : ZMod 2), 0; 1, 1]
          (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) k s ≤ w)
    (h₀ : ⌈(2 : ℝ) ^ k * B0139.Statements.condEntropy 2
      (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) Prod.fst Prod.snd⌉₊ < m)
    (hm : m < 2 ^ k) :
    (∑ F ∈ powersetCard m (univ : Finset (Fin (2 ^ k))), avgError C k F) /
        ((2 ^ k).choose m : ℝ) ≤
      (2 : ℝ) ^ k * w / (2 * ((m : ℝ) - ⌈(2 : ℝ) ^ k * B0139.Statements.condEntropy 2
        (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) Prod.fst Prod.snd⌉₊)) := by
  set μ := fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2
  set H := B0139.Statements.condEntropy 2 μ Prod.fst Prod.snd
  set m₀ := ⌈(2 : ℝ) ^ k * H⌉₊
  have h1 := cor_fixed_layer_mean C k hm
  rw [layerEntropy_eq, layerEntropy_eq] at h1
  have hf := isPolymatroid_outputEntropy (isLaw_uniformSource C)
    (kronPow_isUnit isUnit_polarKernel k)
  rw [← condEntropy_fst_snd] at hf
  have hN : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hm₀m : (m₀ : ℝ) ≤ (2 : ℝ) ^ k := by
    have : m₀ ≤ 2 ^ k := by omega
    exact_mod_cast this
  have hs := hw ((m₀ : ℝ) / (2 : ℝ) ^ k) (div_nonneg (Nat.cast_nonneg _) hN.le)
    ((div_le_one hN).2 hm₀m)
  rw [meanOutputEntropy_eq_bern] at hs
  push_cast at hs
  have h2 := layer_diff_le_of_gap hf (m₀ := m₀) (m := m) (by push_cast; exact Nat.le_ceil _)
    h₀ hm (w := w) (by push_cast; exact hs)
  push_cast at h2
  calc _ ≤ _ := h1
    _ ≤ (2 : ℝ) ^ k * w / ((m : ℝ) - m₀) / 2 := div_le_div_of_nonneg_right h2 two_pos.le
    _ = _ := by rw [div_div, mul_comm ((m : ℝ) - m₀) 2]

end Frozen

end P0024Polar
