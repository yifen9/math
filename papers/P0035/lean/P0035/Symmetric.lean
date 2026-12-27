module

public import P0035.Representations
public import P0035.Corollaries

@[expose] public section

namespace P0035

open Finset Matrix B0088
open scoped ComplexOrder

theorem cor_cayley_symmetric_loewner {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (hN : 2 ≤ Fintype.card G) {m : ℕ} (s : Fin m → G) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (σ : Fin m → Fin m) (hσ : ∀ i, σ (σ i) = i) (hsσ : ∀ i, s (σ i) = (s i)⁻¹)
    (hwσ : ∀ i, w (σ i) = w i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Fin m → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      (∀ i, w' (σ i) = w' i) ∧
      ((univ.filter fun i => w' i ≠ 0).card : ℝ) ≤
        2 ^ 77 * Real.log (Fintype.card G) / ε ^ 2 ∧
      (cayleySum s w' - (1 - ε) • cayleySum s w).PosSemidef ∧
      ((1 + ε) • cayleySum s w - cayleySum s w').PosSemidef := by
  obtain ⟨w', h0, hs, hσ', hc, hd⟩ := cor_cayley_symmetric hN s w hw σ hσ hsσ hwσ hε0 hε1
  exact ⟨w', h0, hs, hσ', hc, cayley_loewner_of_representations s w w' hd⟩

theorem cor_cayley_symmetric_orbits {G : Type} [Group G] [Fintype G] (hN : 2 ≤ Fintype.card G)
    {m : ℕ} (s : Fin m → G) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (σ : Fin m → Fin m)
    (hσ : ∀ i, σ (σ i) = i) (hsσ : ∀ i, s (σ i) = (s i)⁻¹) (hwσ : ∀ i, w (σ i) = w i)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Fin m → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      (∀ i, w' (σ i) = w' i) ∧
      ((univ.filter fun i => w' i ≠ 0).card : ℝ) ≤
        2 ^ 77 * Real.log (Fintype.card G) / ε ^ 2 ∧
      (((univ.filter fun i => w' i ≠ 0).image fun i => ({i, σ i} : Finset (Fin m))).card : ℝ) ≤
        2 ^ 76 * Real.log (Fintype.card G) / ε ^ 2 ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : G →* H ≃ₗᵢ[ℂ] H) (v : H),
        (1 - ε) * (∑ i, w i * ‖π (s i) v - v‖ ^ 2) ≤ ∑ i, w' i * ‖π (s i) v - v‖ ^ 2 ∧
        ∑ i, w' i * ‖π (s i) v - v‖ ^ 2 ≤ (1 + ε) * (∑ i, w i * ‖π (s i) v - v‖ ^ 2) := by
  classical
  obtain ⟨u, hu0, hus, huc, hud⟩ := thm_cayley_sparsifiers G hN m s w hw ε hε0 hε1
  let e : Equiv.Perm (Fin m) := Function.Involutive.toPerm σ hσ
  refine ⟨fun i => (u i + u (σ i)) / 2, fun i => div_nonneg (add_nonneg (hu0 i) (hu0 (σ i)))
    zero_le_two, fun i hi => ?_, fun i => ?_, ?_, ?_, fun H _ _ _ π v => ?_⟩
  · show (u i + u (σ i)) / 2 = 0
    rw [hus i hi, hus (σ i) ((hwσ i).trans hi)]
    norm_num
  · show (u (σ i) + u (σ (σ i))) / 2 = (u i + u (σ i)) / 2
    rw [hσ i, add_comm]
  · have hsub : (univ.filter fun i => (u i + u (σ i)) / 2 ≠ 0) ⊆
        (univ.filter fun i => u i ≠ 0) ∪ (univ.filter fun i => u i ≠ 0).image σ := by
      intro i hi
      have hne := (mem_filter.mp hi).2
      by_cases h : u i = 0
      · refine mem_union_right _ (mem_image.mpr ⟨σ i, mem_filter.mpr ⟨mem_univ _, ?_⟩, hσ i⟩)
        intro h'
        rw [h, h'] at hne
        norm_num at hne
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (univ.filter fun i => u i ≠ 0)
      ((univ.filter fun i => u i ≠ 0).image σ)
    have h3 := card_image_le (s := univ.filter fun i => u i ≠ 0) (f := σ)
    have h4 : (univ.filter fun i => (u i + u (σ i)) / 2 ≠ 0).card ≤
        (univ.filter fun i => u i ≠ 0).card + (univ.filter fun i => u i ≠ 0).card := by
      omega
    have h5 : ((univ.filter fun i => (u i + u (σ i)) / 2 ≠ 0).card : ℝ) ≤
        ((univ.filter fun i => u i ≠ 0).card : ℝ) + (univ.filter fun i => u i ≠ 0).card := by
      exact_mod_cast h4
    calc ((univ.filter fun i => (u i + u (σ i)) / 2 ≠ 0).card : ℝ)
        ≤ 2 * (2 ^ 76 * Real.log (Fintype.card G) / ε ^ 2) := by linarith
      _ = 2 ^ 77 * Real.log (Fintype.card G) / ε ^ 2 := by ring
  · have hsub : ((univ.filter fun i => (u i + u (σ i)) / 2 ≠ 0).image
          fun i => ({i, σ i} : Finset (Fin m))) ⊆
        (univ.filter fun i => u i ≠ 0).image fun i => ({i, σ i} : Finset (Fin m)) := by
      intro o ho
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ho
      have hne := (mem_filter.mp hi).2
      by_cases h : u i = 0
      · refine mem_image.mpr ⟨σ i, mem_filter.mpr ⟨mem_univ _, fun h' => ?_⟩, ?_⟩
        · rw [h, h'] at hne
          norm_num at hne
        · rw [hσ i, pair_comm]
      · exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
    have h1 : (((univ.filter fun i => (u i + u (σ i)) / 2 ≠ 0).image
          fun i => ({i, σ i} : Finset (Fin m))).card : ℝ) ≤
        ((univ.filter fun i => u i ≠ 0).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_image_le
    exact h1.trans huc
  · have hinv : ∀ g : G, ‖π g⁻¹ v - v‖ = ‖π g v - v‖ := by
      intro g
      have h1 : π g (π g⁻¹ v) = v := by
        rw [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
      calc ‖π g⁻¹ v - v‖ = ‖π g (π g⁻¹ v - v)‖ := ((π g).norm_map _).symm
        _ = ‖π g v - v‖ := by rw [map_sub, h1, norm_sub_rev]
    have hre : ∑ i, u (σ i) * ‖π (s i) v - v‖ ^ 2 = ∑ i, u i * ‖π (s i) v - v‖ ^ 2 := by
      rw [← Equiv.sum_comp e (fun i => u (σ i) * ‖π (s i) v - v‖ ^ 2)]
      refine sum_congr rfl fun i _ => ?_
      show u (σ (σ i)) * ‖π (s (σ i)) v - v‖ ^ 2 = u i * ‖π (s i) v - v‖ ^ 2
      rw [hσ i, hsσ i, hinv]
    have heq : ∑ i, (u i + u (σ i)) / 2 * ‖π (s i) v - v‖ ^ 2 =
        ∑ i, u i * ‖π (s i) v - v‖ ^ 2 := by
      have h : ∑ i, (u i + u (σ i)) / 2 * ‖π (s i) v - v‖ ^ 2 =
          (∑ i, u i * ‖π (s i) v - v‖ ^ 2 + ∑ i, u (σ i) * ‖π (s i) v - v‖ ^ 2) / 2 := by
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun i _ => by ring
      rw [h, hre]
      ring
    simp only [heq]
    exact hud H π v

end P0035
