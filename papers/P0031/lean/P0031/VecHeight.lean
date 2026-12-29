module

public import P0031.Theorems

@[expose] public section

namespace P0031

open Finset B0034 NumberField

noncomputable def vecHeight {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [Nonempty ι] (x : ι → K) : ℝ :=
  ((∑ σ : K →+* ℂ, Real.log (∑ i, ‖σ (x i)‖ ^ 2)) / 2 +
      ∑ᶠ v : FinitePlace K, Real.log (univ.sup' univ_nonempty fun i => v (x i))) /
    Module.finrank ℚ K

theorem vecHeight_eq_zero {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [Nonempty ι] (x : ι → K) (hx : ∀ i, x i = 0) : vecHeight x = 0 := by
  have h1 : ∀ σ : K →+* ℂ, Real.log (∑ i, ‖σ (x i)‖ ^ 2) = 0 := fun σ => by
    simp [hx]
  have h2 : ∀ v : FinitePlace K,
      Real.log (univ.sup' univ_nonempty fun i => v (x i)) = 0 := fun v => by
    simp [hx, sup'_const]
  unfold vecHeight
  simp [h1, h2]

theorem log_card_div_two_le_vecHeight {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] [Nonempty ι] (x : ι → K) :
    Real.log (Nat.card {i // x i ≠ 0}) / 2 ≤ vecHeight x := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Finset ι, P = univ.filter fun i => x i ≠ 0 := ⟨_, rfl⟩
  have hmemP : ∀ i, i ∈ P ↔ x i ≠ 0 := fun i => by
    rw [hP, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hm : (Nat.card {i // x i ≠ 0} : ℝ) = P.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hP]
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · have hx : ∀ i, x i = 0 := fun i => by
      by_contra h
      have := (hmemP i).mpr h
      simp [hPe] at this
    have h0 := vecHeight_eq_zero x hx
    rw [hm, hPe, card_empty, Nat.cast_zero, Real.log_zero, zero_div]
    exact h0.symm.le
  have hP1 : 1 ≤ P.card := hPne.card_pos
  have hm1 : (1 : ℝ) ≤ P.card := by exact_mod_cast hP1
  have hmpos : (0 : ℝ) < P.card := by linarith
  have hσ : ∀ σ : K →+* ℂ, Real.log P.card +
      2 / P.card * ∑ i ∈ P, Real.log ‖σ (x i)‖ ≤ Real.log (∑ i, ‖σ (x i)‖ ^ 2) := by
    intro σ
    have hpos : ∀ i ∈ P, 0 < ‖σ (x i)‖ ^ 2 := fun i hi => by
      have : σ (x i) ≠ 0 := (map_ne_zero σ).mpr ((hmemP i).mp hi)
      positivity
    have hdet : ∑ i ∈ P, ‖σ (x i)‖ ^ 2 ≤ ∑ i, ‖σ (x i)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ P) fun i _ _ => sq_nonneg _
    have hSpos : 0 < ∑ i ∈ P, ‖σ (x i)‖ ^ 2 := sum_pos hpos hPne
    have hw : ∑ _i ∈ P, (1 / P.card : ℝ) = 1 := by
      rw [sum_const, nsmul_eq_mul]
      field_simp
    have hjensen := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := P)
      (w := fun _ => 1 / (P.card : ℝ)) (p := fun i => ‖σ (x i)‖ ^ 2)
      (fun _ _ => by positivity) hw (fun i hi => Set.mem_Ioi.mpr (hpos i hi))
    simp only [smul_eq_mul] at hjensen
    rw [← mul_sum, ← mul_sum] at hjensen
    have hlog : Real.log (1 / P.card * ∑ i ∈ P, ‖σ (x i)‖ ^ 2) =
        Real.log (∑ i ∈ P, ‖σ (x i)‖ ^ 2) - Real.log P.card := by
      rw [Real.log_mul (by positivity) hSpos.ne', one_div, Real.log_inv]
      ring
    have hsq : ∀ i ∈ P, Real.log (‖σ (x i)‖ ^ 2) = 2 * Real.log ‖σ (x i)‖ := fun i _ => by
      rw [Real.log_pow]
      norm_num
    rw [sum_congr rfl hsq, hlog] at hjensen
    have hmono := Real.log_le_log hSpos hdet
    have h2 : 2 / (P.card : ℝ) * ∑ i ∈ P, Real.log ‖σ (x i)‖ =
        1 / P.card * ∑ i ∈ P, 2 * Real.log ‖σ (x i)‖ := by
      rw [← mul_sum]
      ring
    rw [h2]
    linarith
  have hv : ∀ v : FinitePlace K, 1 / (P.card : ℝ) * ∑ i ∈ P, Real.log (v (x i)) ≤
      Real.log (univ.sup' univ_nonempty fun i => v (x i)) := by
    intro v
    have h1 : ∀ i ∈ P, Real.log (v (x i)) ≤
        Real.log (univ.sup' univ_nonempty fun i => v (x i)) := fun i hi =>
      Real.log_le_log (FinitePlace.pos_iff.mpr ((hmemP i).mp hi))
        (le_sup' (fun i => v (x i)) (mem_univ i))
    have h2 := sum_le_sum h1
    rw [sum_const, nsmul_eq_mul] at h2
    calc 1 / (P.card : ℝ) * ∑ i ∈ P, Real.log (v (x i))
        ≤ 1 / P.card * (P.card * Real.log (univ.sup' univ_nonempty fun i => v (x i))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Real.log (univ.sup' univ_nonempty fun i => v (x i)) := by
          field_simp
  have hfin : ∀ i ∈ P, (Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    fun i hi => FinitePlace.hasFiniteMulSupport ((hmemP i).mp hi)
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace K),
      ∀ i ∈ P, ∀ v : FinitePlace K, v (x i) ≠ 1 → v ∈ S := by
    refine ⟨P.attach.biUnion fun i => (hfin i.1 i.2).toFinset, fun i hi v hv => ?_⟩
    rw [mem_biUnion]
    exact ⟨⟨i, hi⟩, mem_attach _ _, (Set.Finite.mem_toFinset _).mpr hv⟩
  obtain ⟨i₀, hi₀⟩ := hPne
  have hmax1 : ∀ v : FinitePlace K, v ∉ S →
      univ.sup' univ_nonempty (fun i => v (x i)) = 1 := by
    intro v hvS
    apply le_antisymm
    · refine sup'_le _ _ fun i _ => ?_
      show v (x i) ≤ 1
      by_cases hi : i ∈ P
      · by_contra hlt
        exact hvS (hS i hi v fun h => hlt (le_of_eq h))
      · rw [not_not.mp ((hmemP i).not.mp hi), map_zero]
        exact zero_le_one
    · have h1 : v (x i₀) = 1 := by
        by_contra h
        exact hvS (hS i₀ hi₀ v h)
      exact (le_of_eq h1.symm).trans (le_sup' (fun i => v (x i)) (mem_univ i₀))
  have hsupp_max : Function.support (fun v : FinitePlace K =>
      Real.log (univ.sup' univ_nonempty fun i => v (x i))) ⊆ ↑S := by
    intro v hv
    by_contra hvS
    exact hv (by show Real.log _ = 0; rw [hmax1 v hvS, Real.log_one])
  have hsupp_p : ∀ i ∈ P,
      Function.support (fun v : FinitePlace K => Real.log (v (x i))) ⊆ ↑S := by
    intro i hi v hv
    by_contra hvS
    have h1 : v (x i) = 1 := by
      by_contra h1
      exact hvS (hS i hi v h1)
    exact hv (by show Real.log (v (x i)) = 0; rw [h1, Real.log_one])
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hcard : (Fintype.card (K →+* ℂ) : ℝ) = Module.finrank ℚ K := by
    exact_mod_cast NumberField.Embeddings.card K ℂ
  have hemb := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (K →+* ℂ))) => hσ σ
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, ← mul_sum, sum_comm] at hemb
  have hplace : 1 / (P.card : ℝ) * ∑ i ∈ P, ∑ᶠ v : FinitePlace K, Real.log (v (x i)) ≤
      ∑ᶠ v : FinitePlace K, Real.log (univ.sup' univ_nonempty fun i => v (x i)) := by
    rw [finsum_eq_sum_of_support_subset _ hsupp_max]
    have h1 : ∀ i ∈ P, ∑ᶠ v : FinitePlace K, Real.log (v (x i)) =
        ∑ v ∈ S, Real.log (v (x i)) :=
      fun i hi => finsum_eq_sum_of_support_subset _ (hsupp_p i hi)
    rw [sum_congr rfl h1, sum_comm, mul_sum]
    exact sum_le_sum fun v _ => hv v
  have hsum0 : ∑ i ∈ P, ∑ σ : K →+* ℂ, Real.log ‖σ (x i)‖ =
      - ∑ i ∈ P, ∑ᶠ v : FinitePlace K, Real.log (v (x i)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := sum_log_embeddings_add_finsum_log _ ((hmemP i).mp hi)
    linarith
  have hlin : 2 / (P.card : ℝ) * ∑ i ∈ P, ∑ σ : K →+* ℂ, Real.log ‖σ (x i)‖ =
      - (2 * (1 / (P.card : ℝ) * ∑ i ∈ P, ∑ᶠ v : FinitePlace K, Real.log (v (x i)))) := by
    rw [hsum0]
    ring
  unfold vecHeight
  rw [le_div_iff₀ hd, hm]
  linarith

theorem cor_vecHeight {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [Nonempty ι] (x : ι → K) :
    Real.log (Nat.card {i // x i ≠ 0}) / 2 ≤
      ((∑ σ : K →+* ℂ, Real.log (∑ i, ‖σ (x i)‖ ^ 2)) / 2 +
        ∑ᶠ v : FinitePlace K, Real.log (univ.sup' univ_nonempty fun i => v (x i))) /
      Module.finrank ℚ K :=
  log_card_div_two_le_vecHeight x

end P0031
