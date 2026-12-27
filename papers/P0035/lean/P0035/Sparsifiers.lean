module

public import P0035.Theorems

@[expose] public section

universe u v

namespace P0035

open Finset B0088

theorem cor_negative_type {G : Type u} [Group G] [Fintype G] (hN : 2 ≤ Fintype.card G) {m : ℕ}
    (s : Fin m → G) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Fin m → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      ((univ.filter fun i => w' i ≠ 0).card : ℝ) ≤
        2 ^ 76 * Real.log (Fintype.card G) / ε ^ 2 ∧
      ∀ d : G → ℝ, IsNegativeType d →
        (1 - ε) * ∑ i, w i * d (s i) ≤ ∑ i, w' i * d (s i) ∧
        ∑ i, w' i * d (s i) ≤ (1 + ε) * ∑ i, w i * d (s i) :=
  exists_sparsifier hN hε0 hε1 s w hw

theorem cor_representations {G : Type u} [Group G] [Fintype G] (hN : 2 ≤ Fintype.card G)
    {m : ℕ} (s : Fin m → G) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ w' : Fin m → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      ((univ.filter fun i => w' i ≠ 0).card : ℝ) ≤
        2 ^ 76 * Real.log (Fintype.card G) / ε ^ 2 ∧
      ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : G →* H ≃ₗᵢ[ℂ] H)
        (v : H),
        (1 - ε) * ∑ i, w i * ‖π (s i) v - v‖ ^ 2 ≤ ∑ i, w' i * ‖π (s i) v - v‖ ^ 2 ∧
        ∑ i, w' i * ‖π (s i) v - v‖ ^ 2 ≤ (1 + ε) * ∑ i, w i * ‖π (s i) v - v‖ ^ 2 := by
  obtain ⟨w', h0, hs, hc, hd⟩ := cor_negative_type hN s w hw hε0 hε1
  refine ⟨w', h0, hs, hc, ?_⟩
  intro H _ _ π v
  exact hd _ (isNegativeType_representation π v)

theorem sum_norm_sub_sq_eq {G : Type u} [Group G] [Fintype G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : G →* H ≃ₗᵢ[ℂ] H)
    (hπ : ∀ u : H, (∀ g, π g u = u) → u = 0) (v : H) :
    ∑ g, ‖π g v - v‖ ^ 2 = 2 * Fintype.card G * ‖v‖ ^ 2 := by
  have hu : ∑ g, π g v = 0 := by
    refine hπ _ fun h => ?_
    rw [map_sum]
    have := Equiv.sum_comp (Equiv.mulLeft h) fun g => π g v
    simp only [Equiv.coe_mulLeft] at this
    rw [← this]
    refine sum_congr rfl fun g _ => ?_
    rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  have hg : ∀ g, ‖π g v - v‖ ^ 2 = 2 * ‖v‖ ^ 2 - 2 * RCLike.re (inner ℂ (π g v) v) := by
    intro g
    rw [norm_sub_sq (𝕜 := ℂ), LinearIsometryEquiv.norm_map]
    ring
  have hre : ∑ g, RCLike.re (inner ℂ (π g v) v) = 0 := by
    rw [← map_sum, ← sum_inner, hu, inner_zero_left, map_zero]
  have h2 : ∑ g, (2 * ‖v‖ ^ 2 - 2 * RCLike.re (inner ℂ (π g v) v)) =
      Fintype.card G * (2 * ‖v‖ ^ 2) - 2 * ∑ g, RCLike.re (inner ℂ (π g v) v) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sum]
  rw [sum_congr rfl fun g _ => hg g, h2, hre]
  ring

theorem cor_alon_roichman {G : Type u} [Group G] [Fintype G] (hN : 2 ≤ Fintype.card G) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : G → ℝ, (∀ g, 0 ≤ w' g) ∧
      ((univ.filter fun g => w' g ≠ 0).card : ℝ) ≤
        2 ^ 76 * Real.log (Fintype.card G) / ε ^ 2 ∧
      ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : G →* H ≃ₗᵢ[ℂ] H),
        (∀ u : H, (∀ g, π g u = u) → u = 0) → ∀ v : H,
          (1 - ε) * (2 * Fintype.card G * ‖v‖ ^ 2) ≤ ∑ g, w' g * ‖π g v - v‖ ^ 2 ∧
          ∑ g, w' g * ‖π g v - v‖ ^ 2 ≤ (1 + ε) * (2 * Fintype.card G * ‖v‖ ^ 2) := by
  classical
  set e := (Fintype.equivFin G).symm
  obtain ⟨u, hu0, -, huc, hud⟩ := cor_negative_type hN (fun i => e i) (fun _ => 1)
    (fun _ => zero_le_one) hε0 hε1
  refine ⟨fun g => u (e.symm g), fun g => hu0 _, ?_, ?_⟩
  · have hc : ((univ.filter fun g => u (e.symm g) ≠ 0).card : ℝ) =
        (univ.filter fun i => u i ≠ 0).card := by
      rw [natCast_card_filter, natCast_card_filter, ← Equiv.sum_comp e]
      simp
    rw [hc]
    exact huc
  · intro H _ _ π hπ v
    have h := hud _ (isNegativeType_representation π v)
    have e1 : ∑ i, (1 : ℝ) * ‖π (e i) v - v‖ ^ 2 = ∑ g, ‖π g v - v‖ ^ 2 := by
      simp only [one_mul]
      exact Equiv.sum_comp e fun g => ‖π g v - v‖ ^ 2
    have e2 : ∑ i, u i * ‖π (e i) v - v‖ ^ 2 = ∑ g, u (e.symm g) * ‖π g v - v‖ ^ 2 := by
      have := Equiv.sum_comp e (fun g => u (e.symm g) * ‖π g v - v‖ ^ 2)
      simp only [Equiv.symm_apply_apply] at this
      exact this
    beta_reduce at h
    rw [e1, e2, sum_norm_sub_sq_eq π hπ v] at h
    exact h

theorem cor_partial_coloring {G : Type u} [Group G] [Fintype G] (hN : 2 ≤ Fintype.card G)
    {m : ℕ} (s : Fin m → G) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hk : 2 ≤ (univ.filter fun i => w i ≠ 0).card) :
    ∃ y : Fin m → ℝ, (∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1) ∧ (∀ i, w i = 0 → y i = 0) ∧
      ((univ.filter fun i => w i ≠ 0).card : ℝ) / 128 ≤
        ((univ.filter fun i => y i = -1).card : ℝ) ∧
      ∀ d : G → ℝ, IsNegativeType d →
        |∑ i, y i * (w i * d (s i))| ≤
          2 ^ 27 * √(Real.log (Fintype.card G) / (univ.filter fun i => w i ≠ 0).card) *
            ∑ i, w i * d (s i) := by
  classical
  set T := univ.filter fun i => w i ≠ 0
  set e := T.equivFin.symm with he
  have hpos : ∀ j, 0 < w (e j) := fun j => by
    have h := (mem_filter.mp (e j).2).2
    exact lt_of_le_of_ne (hw _) (Ne.symm h)
  obtain ⟨x, hx, hxc, hxd⟩ := exists_step hk (fun j => s (e j)) hpos hN
  set y : Fin m → ℝ := fun i => if h : i ∈ T then x (T.equivFin ⟨i, h⟩) else 0 with hy
  have hye : ∀ j, y (e j) = x j := fun j => by
    simp only [hy, he]
    simp
  have hoff : ∀ i, i ∉ T → w i = 0 := fun i h => by
    by_contra hne
    exact h (mem_filter.mpr ⟨mem_univ _, hne⟩)
  have hyoff : ∀ i, i ∉ T → y i = 0 := fun i h => by
    simp only [hy, h, dite_false]
  have hsumT : ∀ f : Fin m → ℝ, (∀ i, i ∉ T → f i = 0) →
      ∑ i, f i = ∑ j : Fin T.card, f (e j) := fun f hf =>
    (sum_subset (subset_univ T) fun i _ hi => hf i hi).symm.trans
      (sum_finset_eq_sum_equivFin T f)
  refine ⟨y, fun i => ?_, fun i hi => hyoff i fun hm => (mem_filter.mp hm).2 hi, ?_,
    fun d hd => ?_⟩
  · by_cases h : i ∈ T
    · simp only [hy, h, dite_true]
      exact hx _
    · simp only [hy, h, dite_false]
      norm_num
  · have hcard : (univ.filter fun j : Fin T.card => x j = -1).card ≤
        (univ.filter fun i => y i = -1).card := by
      refine card_le_card_of_injOn (fun j => (e j : Fin m)) ?_ ?_
      · intro j hj
        have hj' := (mem_filter.mp hj).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hye]
        exact hj'
      · intro a _ b _ hab
        exact e.injective (Subtype.ext hab)
    have hcard' : ((univ.filter fun j : Fin T.card => x j = -1).card : ℝ) ≤
        (univ.filter fun i => y i = -1).card := by
      exact_mod_cast hcard
    linarith
  · have hE : ∑ i, y i * (w i * d (s i)) = ∑ j : Fin T.card, x j * (w (e j) * d (s (e j))) := by
      rw [hsumT _ fun i hi => by simp [hyoff i hi]]
      exact sum_congr rfl fun j _ => by rw [hye j]
    have hW : ∑ i, w i * d (s i) = ∑ j : Fin T.card, w (e j) * d (s (e j)) :=
      hsumT _ fun i hi => by simp [hoff i hi]
    rw [hE, hW]
    exact hxd d hd

end P0035
