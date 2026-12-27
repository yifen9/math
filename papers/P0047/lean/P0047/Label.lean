module

public import P0047.Theorems
public import P0047.Limit

public section

namespace P0047

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set B0142
open scoped Topology ENNReal

def labelInformationValues (n : ℕ) (m : Fin n → ℝ) (budget : ℝ≥0∞ → ℝ≥0∞ → ℝ → Prop)
    (ε : ℝ) : Set ℝ :=
  {r | ∃ (d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (B : Ω → Fin n) (X G : Ω → EuclideanSpace ℝ (Fin d)), Measurable B ∧ Measurable X ∧
    Measurable G ∧ (∀ i, P (B ⁻¹' {i}) = ENNReal.ofReal (m i)) ∧
    P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) ∧ IndepFun G (fun ω ↦ (B ω, X ω)) P ∧
    budget (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)))
      (klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d)))) ε ∧
    r = (mutualInformation P B (X + G)).toReal}

theorem labelInformationValues_bounds {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hm1 : ∑ i, m i = 1) {budget : ℝ≥0∞ → ℝ≥0∞ → ℝ → Prop}
    (hb1 : ∀ a b ε, budget a b ε → a ≤ ENNReal.ofReal ε ∨ b ≤ ENNReal.ofReal ε)
    (hb2 : ∀ a b ε, a ≤ ENNReal.ofReal ε → b ≤ ENNReal.ofReal ε → budget a b ε)
    {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (1 - η) * √(((n : ℝ) - 1) * ε) ≤ sSup (labelInformationValues n m budget ε) ∧
      sSup (labelInformationValues n m budget ε) ≤ (1 + η) * √(((n : ℝ) - 1) * ε) := by
  obtain ⟨δ, hδ, h⟩ := thm_label n hn m hm hm1 η hη
  refine ⟨δ, hδ, fun ε hε hεδ ↦ ?_⟩
  obtain ⟨hup, x, ⟨Ω0, _, P0, _, B0, G0, hB0, hG0, hm0, hGl0, hind0⟩, hlow⟩ := h ε hε hεδ
  have hs0 : 0 ≤ (1 + η) * √(((n : ℝ) - 1) * ε) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hupper : ∀ r ∈ labelInformationValues n m budget ε,
      r ≤ (1 + η) * √(((n : ℝ) - 1) * ε) := by
    rintro r ⟨d, Ω, _, P, _, B, X, G, hB, hX, hG, hBm, hGl, hind, hbud, rfl⟩
    exact ENNReal.toReal_le_of_le_ofReal hs0
      (hup d Ω P B X G hB hX hG hBm hGl hind (hb1 _ _ _ hbud))
  set X0 : Ω0 → EuclideanSpace ℝ (Fin (n - 1)) := fun ω ↦ x (B0 ω)
  have hX0m : Measurable X0 := Measurable.of_discrete.comp hB0
  have hind' : IndepFun G0 (fun ω ↦ (B0 ω, X0 ω)) P0 :=
    hind0.comp measurable_id (Measurable.of_discrete : Measurable fun b : Fin n ↦ (b, x b))
  have hw := hlow Ω0 P0 B0 G0 hB0 hG0 hm0 hGl0 hind0
  simp only at hw
  obtain ⟨hl1, hl2, hl3⟩ := hw
  have hupw := hup (n - 1) Ω0 P0 B0 X0 G0 hB0 hX0m hG0 hm0 hGl0 hind' (Or.inl hl1)
  have hne : mutualInformation P0 B0 (X0 + G0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupw
  have hmem : (mutualInformation P0 B0 (X0 + G0)).toReal ∈ labelInformationValues n m budget ε :=
    ⟨n - 1, Ω0, inferInstance, P0, inferInstance, B0, X0, G0, hB0, hX0m, hG0, hm0, hGl0, hind',
      hb2 _ _ _ hl1 hl2, rfl⟩
  have hbdd : BddAbove (labelInformationValues n m budget ε) := ⟨_, hupper⟩
  refine ⟨?_, csSup_le ⟨_, hmem⟩ hupper⟩
  exact ((ENNReal.ofReal_le_iff_le_toReal hne).1 hl3).trans (le_csSup hbdd hmem)

theorem cor_label_sup {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hm1 : ∑ i, m i = 1) {budget : ℝ≥0∞ → ℝ≥0∞ → ℝ → Prop}
    (hb1 : ∀ a b ε, budget a b ε → a ≤ ENNReal.ofReal ε ∨ b ≤ ENNReal.ofReal ε)
    (hb2 : ∀ a b ε, a ≤ ENNReal.ofReal ε → b ≤ ENNReal.ofReal ε → budget a b ε) :
    Tendsto (fun ε ↦ sSup (labelInformationValues n m budget ε) / √(((n : ℝ) - 1) * ε))
      (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_one_of_bounds fun η hη _ ↦ ?_
  obtain ⟨δ, hδ, h⟩ := labelInformationValues_bounds hn hm hm1 hb1 hb2 hη
  filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < √(((n : ℝ) - 1) * ε) := Real.sqrt_pos.2 (mul_pos (by linarith) hε.1)
  obtain ⟨h1, h2⟩ := h ε hε.1 hε.2
  exact ⟨(le_div_iff₀ hs).2 h1, (div_le_iff₀ hs).2 h2⟩

theorem cor_label_sup_conventions {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hm1 : ∑ i, m i = 1) :
    Tendsto (fun ε ↦ sSup (labelInformationValues n m (fun a _ ε ↦ a ≤ ENNReal.ofReal ε) ε) /
      √(((n : ℝ) - 1) * ε)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε ↦ sSup (labelInformationValues n m (fun _ b ε ↦ b ≤ ENNReal.ofReal ε) ε) /
      √(((n : ℝ) - 1) * ε)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε ↦ sSup (labelInformationValues n m
      (fun a b ε ↦ a ≤ ENNReal.ofReal ε ∨ b ≤ ENNReal.ofReal ε) ε) /
      √(((n : ℝ) - 1) * ε)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε ↦ sSup (labelInformationValues n m
      (fun a b ε ↦ a ≤ ENNReal.ofReal ε ∧ b ≤ ENNReal.ofReal ε) ε) /
      √(((n : ℝ) - 1) * ε)) (𝓝[>] 0) (𝓝 1) :=
  ⟨cor_label_sup hn hm hm1 (fun _ _ _ h ↦ Or.inl h) (fun _ _ _ h _ ↦ h),
    cor_label_sup hn hm hm1 (fun _ _ _ h ↦ Or.inr h) (fun _ _ _ _ h ↦ h),
    cor_label_sup hn hm hm1 (fun _ _ _ h ↦ h) (fun _ _ _ h _ ↦ Or.inl h),
    cor_label_sup hn hm hm1 (fun _ _ _ h ↦ Or.inl h.1) (fun _ _ _ h h' ↦ ⟨h, h'⟩)⟩

end P0047
