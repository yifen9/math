module

public import P0019.Antisymmetric
public import P0019.Choi
public import P0019.Cost

@[expose] public section

namespace P0019

open B0077 Matrix
open scoped symmDiff ComplexOrder

theorem cor_entropy_nonneg_of_card {n : ℕ} (e : Finset (Fin n) → Finset (Fin n) → ℝ)
    (h : ∀ I J, |(I.card : ℝ) - J.card| ≤ e I J) (I J : Finset (Fin n)) : 0 ≤ e I J :=
  (abs_nonneg _).trans (h I J)

theorem cor_one_site_trivial {m : ℕ} {D : Fin (m + 1) → ℕ} (ψ : (∀ i, Fin (D i)) → ℂ)
    (B : Matrix (Fin (D 0)) (Fin (D 0)) ℂ) :
    (∀ z, 0 ≤ measurementProbability ψ B z) ∧
    ∀ z₁, 1 ≤ 500 * (averageEntanglementEntropy ψ - ∑ z, measurementProbability ψ B z *
        averageEntanglementEntropy (normalizedVector (postMeasurementVector ψ B z))) →
      1 - measurementProbability ψ B z₁ ≤ 500 * (averageEntanglementEntropy ψ -
        ∑ z, measurementProbability ψ B z *
          averageEntanglementEntropy (normalizedVector (postMeasurementVector ψ B z))) := by
  have h0 : ∀ z, 0 ≤ measurementProbability ψ B z := fun z => re_star_dotProduct_self_nonneg _
  refine ⟨h0, fun z₁ h => ?_⟩
  have := h0 z₁
  linarith

theorem cor_group_basis_trivial {m : ℕ} {D : Fin (m + 1) → ℕ} (ψ : (∀ i, Fin (D i)) → ℂ)
    (C : Fin (D 0 / 2) → Matrix (Fin 2) (Fin 2) ℂ) (g : Fin (D 0 / 2))
    (hg : sortedEigenvalue ψ (2 * g + 1) = 0) :
    2 ^ m * sortedEigenvalue ψ (2 * g + 1) / 180 ≤
      Real.log 2 * ∑ A : Finset (Fin m), groupHolevoQuantity ψ C g A := by
  rw [hg, mul_zero, zero_div]
  exact mul_nonneg (Real.log_nonneg one_le_two)
    (Finset.sum_nonneg fun A _ => groupHolevoQuantity_nonneg ψ C g A)

theorem cor_composite_basis_trivial {m : ℕ} {D : Fin (m + 1) → ℕ} {ψ : (∀ i, Fin (D i)) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hD : D 0 = 1) (C : Fin (D 0 / 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    sortedEigenvalue ψ 0 = 1 ∧ 2 ^ m * (1 - sortedEigenvalue ψ 0) / 360 ≤
      Real.log 2 * ∑ A : Finset (Fin m), ∑ g, groupHolevoQuantity ψ C g A := by
  have h := sum_sortedEigenvalue ψ hψ
  have hr : Finset.range (D 0) = Finset.range 1 := by rw [hD]
  rw [hr, Finset.sum_range_one] at h
  refine ⟨h, ?_⟩
  rw [h, sub_self, mul_zero, zero_div]
  exact mul_nonneg (Real.log_nonneg one_le_two) (Finset.sum_nonneg fun A _ =>
    Finset.sum_nonneg fun g _ => groupHolevoQuantity_nonneg ψ C g A)

theorem cor_parity_range {n : ℕ} (S : Fin n → Finset (Fin n)) (c : ℝ) :
    (c < 0 → ¬ ∀ K, |((parityMap S K).card : ℝ) - K.card| ≤ c) ∧
    ((n : ℝ) / 11 ≤ c → ∀ (σ : Equiv.Perm (Fin n)) (K : Finset (Fin n)),
      ((parityMap S K ∆ K.map σ.toEmbedding).card : ℝ) ≤ 11 * c) := by
  refine ⟨fun hc h => ?_, fun hc σ K => ?_⟩
  · have := (abs_nonneg _).trans (h ∅)
    linarith
  · have h1 : (parityMap S K ∆ K.map σ.toEmbedding).card ≤ n := by
      simpa using Finset.card_le_univ (parityMap S K ∆ K.map σ.toEmbedding)
    have h2 : ((parityMap S K ∆ K.map σ.toEmbedding).card : ℝ) ≤ n := by exact_mod_cast h1
    linarith

theorem cor_product_operator_overlap_le {n q : ℕ} (hq : 0 < q)
    {W : Fin n → Matrix (Fin q) (Fin q) ℂ} (hW : ∀ i, ∑ y, ∑ x, ‖W i y x‖ ^ 2 = q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin q) ℂ) :
    ‖(∑ y, ∑ x, star (productOperator W y x) * U y x) / (q : ℂ) ^ n‖ ^ 2 ≤ 1 ∧
      ∀ h : ℝ, h < 0 → ¬ Real.exp (-h) ≤
        ‖(∑ y, ∑ x, star (productOperator W y x) * U y x) / (q : ℂ) ^ n‖ ^ 2 := by
  choose A hA B hB s hs0 hsq hWeq using fun i => exists_singularValueDecomposition (W i)
  have hsq' : ∀ i, ∑ k, s i k ^ 2 = q := fun i => (hsq i).trans (hW i)
  have hPW : productOperator W =
      productOperator (fun i => A i * diagonal (fun k => (s i k : ℂ)) * (B i)ᴴ) := by
    congr 1
    funext i
    exact hWeq i
  have hnorm := norm_sum_star_productOperator_mul_le hA hB (fun i k => hs0 i k) hU
  rw [← hPW] at hnorm
  have hcf : ‖(∑ y, ∑ x, star (productOperator W y x) * U y x) / (q : ℂ) ^ n‖ ≤ 1 := by
    rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity), one_mul]
    calc _ ≤ ∏ i, ∑ k, s i k := hnorm
      _ ≤ ∏ _i : Fin n, (q : ℝ) := Finset.prod_le_prod₀
          (fun i _ => Finset.sum_nonneg fun k _ => hs0 i k)
          fun i _ => sum_le_of_sum_sq_eq (hsq' i)
      _ = (q : ℝ) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ‖(∑ y, ∑ x, star (productOperator W y x) * U y x) / (q : ℂ) ^ n‖ ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hcf 2
    rwa [one_pow] at this
  refine ⟨h1, fun h hh hc => ?_⟩
  have := Real.add_one_le_exp (-h)
  linarith

theorem cor_product_approximation_zero {n : ℕ} {D : Fin n → ℕ} (ψ : (∀ i, Fin (D i)) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    (∀ w : Fin 0 → ∀ i, Fin (D i) → ℂ, euclideanNorm (ψ - ∑ k, productVector (w k)) ^ 2 = 1) ∧
    ∀ t b : ℝ, 1 ≤ b → ∃ (K : ℕ) (w : Fin K → ∀ i, Fin (D i) → ℂ), K = 0 ∧ (K : ℝ) ≤ 2 ^ t ∧
      euclideanNorm (ψ - ∑ k, productVector (w k)) ^ 2 ≤ b := by
  have e : ∀ w : Fin 0 → ∀ i, Fin (D i) → ℂ,
      euclideanNorm (ψ - ∑ k, productVector (w k)) ^ 2 = 1 := by
    intro w
    rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, euclideanNorm_sq_eq_re, hψ,
      Complex.one_re]
  refine ⟨e, fun t b hb => ⟨0, Fin.elim0, rfl, ?_, (e Fin.elim0).le.trans hb⟩⟩
  rw [Nat.cast_zero]
  positivity

theorem sum_norm_sq_productVector {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    (u : ∀ i, Fin (D i) → ℂ) :
    ∑ x, ‖productVector u x‖ ^ 2 = ∏ i, ∑ k, ‖u i k‖ ^ 2 := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [productVector, norm_prod, Finset.prod_pow]

theorem cor_antisymmetric_one (ψ : (Fin 1 × Fin 1 → Fin 2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (∀ u : Fin 1 × Fin 1 → Fin 2 → ℂ, ∏ p, ∑ k, ‖u p k‖ ^ 2 = 1 →
      ‖star (productVector (D := fun _ => 2) u) ⬝ᵥ ψ‖ ^ 2 ≤ 1 / (Nat.factorial 1 : ℝ)) ∧
    (∀ u : (Fin 1 × Fin 1 → Fin 2) → Fin 1 × Fin 1 → Fin 2 → ℂ,
      (∀ x y, star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
          productVector (D := fun _ => 2) (u y) = if x = y then 1 else 0) →
        Real.logb 2 (Nat.factorial 1 : ℝ) ≤ shannonEntropy (fun x =>
          ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ ψ‖ ^ 2)) ∧
    ∀ A : Finset (Fin 1 × Fin 1), vonNeumannEntropy (reducedState (D := fun _ => 2) ψ A) ≤
      Real.logb 2 ((min (Nat.factorial 1) ((2 * 1).choose 1) : ℕ) : ℝ) := by
  have hψn : euclideanNorm ψ ^ 2 = 1 := by rw [euclideanNorm_sq_eq_re, hψ, Complex.one_re]
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun A => ?_⟩
  · have hv : euclideanNorm (productVector (D := fun _ => 2) u) ^ 2 = 1 := by
      rw [euclideanNorm_sq, sum_norm_sq_productVector, hu]
    have h1 := norm_dotProduct_le (productVector (D := fun _ => 2) u) ψ
    have h2 : ‖star (productVector (D := fun _ => 2) u) ⬝ᵥ ψ‖ ^ 2 ≤
        (euclideanNorm (productVector (D := fun _ => 2) u) * euclideanNorm ψ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, hv, hψn, one_mul] at h2
    rw [Nat.factorial_one, Nat.cast_one, div_one]
    exact h2
  · have hp1 : ∑ x, ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ ψ‖ ^ 2 = 1 := by
      have e := sum_norm_sq_inner_eq (fun x => productVector (D := fun _ => 2) (u x)) hu ψ
      rw [hψ] at e
      exact_mod_cast e
    have hle : ∀ x, ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ ψ‖ ^ 2 ≤ 1 := fun x => by
      rw [← hp1]
      exact Finset.single_le_sum
        (f := fun y => ‖star (productVector (D := fun _ => 2) (u y)) ⬝ᵥ ψ‖ ^ 2)
        (fun y _ => sq_nonneg _) (Finset.mem_univ x)
    rw [Nat.factorial_one, Nat.cast_one, Real.logb_one, shannonEntropy]
    exact Finset.sum_nonneg fun x _ =>
      div_nonneg (Real.negMulLog_nonneg (sq_nonneg _) (hle x)) (Real.log_nonneg one_le_two)
  · have h1 := vonNeumannEntropy_reducedState_le_card_two ψ hψ A
    have h2 := vonNeumannEntropy_reducedState_le_card_two ψ hψ Aᶜ
    rw [vonNeumannEntropy_reducedState_compl] at h2
    have hc : A.card + Aᶜ.card = 1 := by
      rw [Finset.card_add_card_compl]
      simp
    have hm : min (Nat.factorial 1) ((2 * 1).choose 1) = 1 := by decide
    rw [hm, Nat.cast_one, Real.logb_one]
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · rw [h0, Nat.cast_zero] at h1
      exact h1
    · have h0' : Aᶜ.card = 0 := by omega
      rw [h0', Nat.cast_zero] at h2
      exact h2

theorem productVector_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    (x : ∀ i, Fin (D i)) :
    productVector (fun i (k : Fin (D i)) => if x i = k then (1 : ℂ) else 0) =
      fun w => if w = x then 1 else 0 := by
  funext w
  simp only [productVector]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ x i := by
      by_contra hc
      exact h (funext fun i => by
        by_contra hne
        exact hc ⟨i, hne⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi])

theorem star_indicator_dotProduct {κ : Type*} [Fintype κ] [DecidableEq κ] (x : κ)
    (v : κ → ℂ) : star (fun w => if w = x then (1 : ℂ) else 0) ⬝ᵥ v = v x := by
  rw [dotProduct, Finset.sum_eq_single x (fun w _ hw => by simp [hw])
    (fun h => absurd (Finset.mem_univ x) h)]
  simp

theorem cor_antisymmetric_standard_basis (r : ℕ) (hr : 1 ≤ r) :
    (∃ u : (Fin r × Fin r → Fin 2) → Fin r × Fin r → Fin 2 → ℂ,
      (∀ x y, star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
          productVector (D := fun _ => 2) (u y) = if x = y then 1 else 0) ∧
      shannonEntropy (fun x =>
          ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ permutationMatrixState r‖ ^ 2) =
        Real.logb 2 r.factorial) ∧
    ∀ u : (Fin r × Fin r → Fin 2) → Fin r × Fin r → Fin 2 → ℂ,
      (∀ x y, star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
          productVector (D := fun _ => 2) (u y) = if x = y then 1 else 0) →
      Real.logb 2 r.factorial ≤ shannonEntropy (fun x =>
          ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ permutationMatrixState r‖ ^ 2) := by
  refine ⟨?_, (thm_antisymmetric_state r hr).2.2.2⟩
  have hF : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hpv : ∀ x : Fin r × Fin r → Fin 2,
      productVector (D := fun _ => 2) (fun p (k : Fin 2) => if x p = k then (1 : ℂ) else 0) =
        fun w => if w = x then 1 else 0 := fun x => productVector_indicator x
  refine ⟨fun x p k => if x p = k then 1 else 0, fun x y => ?_, ?_⟩
  · rw [hpv x, hpv y, star_indicator_dotProduct]
  · simp only [hpv, star_indicator_dotProduct]
    have hzero : ∀ x, (∀ σ, x ≠ permutationMatrix σ) → permutationMatrixState r x = 0 :=
      fun x hx => by
        rw [permutationMatrixState_eq]
        exact Finset.sum_eq_zero fun σ _ => by simp [hx σ]
    have hval : ∀ σ : Equiv.Perm (Fin r),
        ‖permutationMatrixState r (permutationMatrix σ)‖ ^ 2 = 1 / r.factorial := by
      intro σ
      rw [permutationMatrixState_permutationMatrix, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, div_pow, Real.sq_sqrt hF.le, one_pow]
    have himg : ∑ x ∈ Finset.univ.image permutationMatrix,
        Real.negMulLog (‖permutationMatrixState r x‖ ^ 2) =
          ∑ σ : Equiv.Perm (Fin r),
            Real.negMulLog (‖permutationMatrixState r (permutationMatrix σ)‖ ^ 2) :=
      Finset.sum_image fun σ _ τ _ h => permutationMatrix_injective h
    have hsub : ∑ x ∈ Finset.univ.image permutationMatrix,
        Real.negMulLog (‖permutationMatrixState r x‖ ^ 2) =
          ∑ x, Real.negMulLog (‖permutationMatrixState r x‖ ^ 2) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have hx' : ∀ σ, x ≠ permutationMatrix σ := fun σ h =>
        hx (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, h.symm⟩)
      rw [hzero x hx', norm_zero]
      simp
    rw [shannonEntropy, ← Finset.sum_div, ← hsub, himg]
    simp only [hval]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      Real.negMulLog, one_div, Real.log_inv, Real.logb]
    congr 1
    field_simp

theorem cor_geometric_measure (n d : ℕ) (hd : 2 ≤ d) (D : Fin n → ℕ)
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ w : ∀ i, Fin (D i) → ℂ, (∀ i, star (w i) ⬝ᵥ w i = 1) ∧
      (2 : ℝ) ^ (-(n * (Real.binEntropy (min (1 - 1 / (d : ℝ))
          (500 * averageEntanglementEntropy ψ / n)) / Real.log 2 +
        min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n) *
          Real.logb 2 ((d : ℝ) - 1)))) ≤ ‖star (productVector w) ⬝ᵥ ψ‖ ^ 2 := by
  obtain ⟨u, hu, -, h3, hH⟩ := cor_adaptive_basis n d hd D hD ψ hψ
  set p : (∀ i, Fin (D i)) → ℝ := fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2 with hpdef
  have hp0 : ∀ x, 0 ≤ p x := fun x => sq_nonneg _
  have hp1 : ∑ x, p x = 1 := by
    have e := sum_norm_sq_inner_eq (fun x => productVector (u x)) hu ψ
    rw [hψ] at e
    exact_mod_cast e
  have : Nonempty (∀ i, Fin (D i)) := ⟨fun i => ⟨0, (hD i).1⟩⟩
  obtain ⟨x₀, hmax⟩ := Finite.exists_max p
  have hpos : 0 < p x₀ := by
    rcases (hp0 x₀).eq_or_lt with h | h
    · exfalso
      have : ∑ x, p x = 0 := Finset.sum_eq_zero fun x _ =>
        le_antisymm ((hmax x).trans h.symm.le) (hp0 x)
      linarith
    · exact h
  refine ⟨u x₀, fun i => ?_, ?_⟩
  · have h := h3 x₀ i (x₀ i) (x₀ i)
    simpa using h
  · show (2 : ℝ) ^ _ ≤ p x₀
    rw [← Real.le_logb_iff_rpow_le one_lt_two hpos, neg_le]
    have key : ∀ x, -(p x * Real.log (p x₀)) ≤ Real.negMulLog (p x) := fun x => by
      rcases (hp0 x).eq_or_lt with h | h
      · rw [← h]
        simp
      · rw [Real.negMulLog, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log h (hmax x)) (hp0 x)
    have hsum : -Real.log (p x₀) ≤ ∑ x, Real.negMulLog (p x) := by
      calc -Real.log (p x₀) = ∑ x, -(p x * Real.log (p x₀)) := by
            rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hp1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun x _ => key x
    have hl := Real.log_pos one_lt_two
    refine le_trans ?_ hH
    rw [shannonEntropy, ← Finset.sum_div, Real.logb, ← neg_div]
    exact div_le_div_of_nonneg_right hsum hl.le

theorem cor_basis_regime_log (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (D : Fin n → ℕ)
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hE : 500 * averageEntanglementEntropy ψ / n ≤ 1 - 1 / (d : ℝ))
    (hE0 : 0 < averageEntanglementEntropy ψ) :
    ∃ u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ,
      (∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0) ∧
      shannonEntropy (fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) ≤
        500 * averageEntanglementEntropy ψ *
            Real.logb 2 (Real.exp 1 * n / (500 * averageEntanglementEntropy ψ)) +
          500 * averageEntanglementEntropy ψ * Real.logb 2 ((d : ℝ) - 1) := by
  obtain ⟨u, hu, hH⟩ := cor_basis_regime n d hn hd D hD ψ hψ hE
  refine ⟨u, hu, hH.trans ?_⟩
  set E := averageEntanglementEntropy ψ with hEdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h500 : 0 < 500 * E := mul_pos (by norm_num) hE0
  set α := 500 * E / n with hα
  have hα0 : 0 < α := div_pos h500 hn0
  have hα1 : α < 1 := by
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  have hb : Real.binEntropy α ≤ α * (1 - Real.log α) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr hα1))
    rw [Real.log_inv] at h1
    have h2 : (1 - α) * ((1 - α)⁻¹ - 1) = α := by
      rw [mul_sub, mul_inv_cancel₀ (sub_pos.mpr hα1).ne', mul_one]
      ring
    have h3 : (1 - α) * (-Real.log (1 - α)) ≤ (1 - α) * ((1 - α)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hα1).le
    linarith
  have hl := Real.log_pos one_lt_two
  have hlog : Real.log (Real.exp 1 * n / (500 * E)) = 1 - Real.log α := by
    rw [hα, Real.log_div (mul_pos (Real.exp_pos 1) hn0).ne' h500.ne',
      Real.log_mul (Real.exp_pos 1).ne' hn0.ne', Real.log_exp, Real.log_div h500.ne' hn0.ne']
    ring
  have hnα : (n : ℝ) * α = 500 * E := by
    rw [hα]
    field_simp
  have h4 : (n : ℝ) * Real.binEntropy α ≤ 500 * E * (1 - Real.log α) := by
    calc (n : ℝ) * Real.binEntropy α ≤ n * (α * (1 - Real.log α)) :=
          mul_le_mul_of_nonneg_left hb hn0.le
      _ = 500 * E * (1 - Real.log α) := by rw [← mul_assoc, hnα]
  have h5 : (n : ℝ) * Real.binEntropy α / Real.log 2 ≤ 500 * E * (1 - Real.log α) / Real.log 2 :=
    div_le_div_of_nonneg_right h4 hl.le
  have hlb : Real.logb 2 (Real.exp 1 * n / (500 * E)) = (1 - Real.log α) / Real.log 2 := by
    rw [Real.logb, hlog]
  rw [hlb]
  have e : 500 * E * ((1 - Real.log α) / Real.log 2) = 500 * E * (1 - Real.log α) / Real.log 2 :=
    by ring
  linarith

theorem truncatedQaryEntropy_of_le {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 1 - 1 / (d : ℝ) ≤ x) :
    truncatedQaryEntropy d x = Real.log d := by
  rw [truncatedQaryEntropy, min_eq_left hx, qaryEntropy_eq]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hd1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hlα : Real.log (1 - 1 / (d : ℝ)) = Real.log ((d : ℝ) - 1) - Real.log d := by
    rw [one_sub_div hd0, Real.log_div hd1 hd0]
  have hl1 : Real.log (1 - (1 - 1 / (d : ℝ))) = -Real.log d := by
    rw [sub_sub_cancel, one_div, Real.log_inv]
  push_cast
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, hlα,
    hl1]
  ring

theorem cor_product_basis_trivial (m d : ℕ) (hd : 2 ≤ d) (D : Fin m → ℕ)
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ)
    (hu : ∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0) :
    (1 - 1 / (d : ℝ) ≤ 500 * averageEntanglementEntropy ψ / m →
      ∑ x, Real.negMulLog (‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) ≤
        m * truncatedQaryEntropy d (500 * averageEntanglementEntropy ψ / m)) ∧
    (m = 0 → ∑ x, Real.negMulLog (‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) = 0 ∧
      (m : ℝ) * truncatedQaryEntropy d (500 * averageEntanglementEntropy ψ / m) = 0) := by
  refine ⟨fun h => ?_, fun hm => ?_⟩
  · rw [truncatedQaryEntropy_of_le hd h]
    have hl := Real.log_pos one_lt_two
    have hs := cor_shannon_le m d D hD ψ hψ u hu
    rw [shannonEntropy, ← Finset.sum_div, Real.logb, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hl] at hs
    exact hs
  · subst hm
    have hp1 : ∑ x, ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2 = 1 := by
      have e := sum_norm_sq_inner_eq (fun x => productVector (u x)) hu ψ
      rw [hψ] at e
      exact_mod_cast e
    rw [Fintype.sum_unique] at hp1
    refine ⟨?_, by simp⟩
    rw [Fintype.sum_unique, hp1, Real.negMulLog_one]

theorem cor_relabelling_choi_trivial {n q : ℕ} (hq : 0 < q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin q) ℂ)
    (h : n * Real.logb 2 q / 156 ≤ (∑ I : Finset (Fin n), ⨅ J : Finset (Fin n),
      vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))) / 2 ^ n)
    (σ : Equiv.Perm (Fin n)) (K : Finset (Fin n)) :
    vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
      (K.disjSum (K.map σ.toEmbedding))) ≤
      312 * ((∑ I : Finset (Fin n), ⨅ J : Finset (Fin n),
        vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))) /
          2 ^ n) := by
  have h1 := B0077.vonNeumannEntropy_reducedState_le_card (q := q) (choiVector U)
    (choiVector_norm hq hU) (K.disjSum (K.map σ.toEmbedding))
  rw [Finset.card_disjSum, Finset.card_map] at h1
  have hK1 : K.card ≤ n := by simpa using Finset.card_le_univ K
  have hK : (K.card : ℝ) ≤ n := by exact_mod_cast hK1
  have hl : 0 ≤ Real.logb 2 q := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hq)
  have h2 : (K.card : ℝ) * Real.logb 2 q ≤ n * Real.logb 2 q := mul_le_mul_of_nonneg_right hK hl
  push_cast at h1
  linarith

theorem frobeniusNorm_of_mem_unitaryGroup {n q : ℕ}
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin q) ℂ) :
    frobeniusNorm U = Real.sqrt (q ^ n) := by
  have hcard : ((Fintype.card (Fin n → Fin q) : ℕ) : ℝ) = (q : ℝ) ^ n := by
    rw [Fintype.card_pi]
    simp
  rw [← hcard, ← frobeniusNorm_sq_of_mem_unitaryGroup hU, Real.sqrt_sq (frobeniusNorm_nonneg U)]

theorem cor_unitary_approximation_trivial {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin q) ℂ)
    (h : (n : ℝ) * (1 - 1 / ((q * q : ℕ) : ℝ)) ≤ 156000 * ((∑ I : Finset (Fin n),
      ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
        (I.disjSum J))) / 2 ^ n)) :
    ∃ (σ : Equiv.Perm (Fin n)) (M : ℕ) (c : Fin M → ℂ)
      (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ) (H : ℝ),
      M = 0 ∧ H = n * Real.log ((q * q : ℕ) : ℝ) ∧
      (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧ 0 ≤ H ∧
      H ≤ n * truncatedQaryEntropy (q * q) (500 * (312 * ((∑ I : Finset (Fin n),
        ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
          (I.disjSum J))) / 2 ^ n)) / n) ∧
      (M : ℝ) ≤ n * Real.exp (n * Real.sqrt (H / n + 1 / n) +
          Real.sqrt (n * q * (n * Real.sqrt (H / n + 1 / n)))) ^ 2 + 2 ∧
      ∑ a, ‖c a‖ ≤ Real.exp (n * Real.sqrt (H / n + 1 / n) +
          Real.sqrt (n * q * (n * Real.sqrt (H / n + 1 / n)))) ∧
      frobeniusNorm (U - permutationOperator σ * ∑ a, c a • productOperator (V a)) /
          Real.sqrt (q ^ n) ≤ Real.sqrt (Real.sqrt (H / n)) + Real.sqrt (1 / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hqq : 2 ≤ q * q := le_trans hq (Nat.le_mul_of_pos_right q (by omega))
  have hq4 : (4 : ℝ) ≤ ((q * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hq hq
  have hlog1 : 1 ≤ Real.log ((q * q : ℕ) : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ ((q * q : ℕ) : ℝ) by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h1
  have hT : truncatedQaryEntropy (q * q) (500 * (312 * ((∑ I : Finset (Fin n),
      ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
        (I.disjSum J))) / 2 ^ n)) / n) = Real.log ((q * q : ℕ) : ℝ) := by
    refine truncatedQaryEntropy_of_le hqq ?_
    rw [le_div_iff₀ hn0]
    linarith
  refine ⟨1, 0, Fin.elim0, Fin.elim0, n * Real.log ((q * q : ℕ) : ℝ), rfl, rfl,
    fun a => a.elim0, by positivity, by rw [hT], by rw [Nat.cast_zero]; positivity, ?_, ?_⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact (Real.exp_pos _).le
  · rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_zero,
      frobeniusNorm_of_mem_unitaryGroup hU, div_self (Real.sqrt_pos.mpr (by positivity)).ne']
    have e : (n : ℝ) * Real.log ((q * q : ℕ) : ℝ) / n = Real.log ((q * q : ℕ) : ℝ) := by
      field_simp
    rw [e]
    have h1 : 1 ≤ Real.sqrt (Real.log ((q * q : ℕ) : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hlog1
    have h2 : 1 ≤ Real.sqrt (Real.sqrt (Real.log ((q * q : ℕ) : ℝ))) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt h1
    have h3 := Real.sqrt_nonneg (1 / (n : ℝ))
    linarith

theorem cor_converse_trivial {n q : ℕ} (hq : 0 < q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin q) ℂ)
    (π : Equiv.Perm (Fin n)) {M : ℕ} (c : Fin M → ℂ)
    (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ) (I : Finset (Fin n))
    (h : 1 / Real.sqrt 2 ≤ frobeniusNorm (U - permutationOperator π *
      ∑ a, c a • productOperator (V a)) / Real.sqrt (q ^ n)) :
    ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
      (I.disjSum J)) ≤ I.card * Real.logb 2 q ∧
    (I.card : ℝ) * Real.logb 2 q ≤ 1 + Real.logb 2 M + (frobeniusNorm (U - permutationOperator π *
      ∑ a, c a • productOperator (V a)) / Real.sqrt (q ^ n)) ^ 2 * (2 * n * Real.logb 2 q) := by
  have h1 : ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q)
      (choiVector U) (I.disjSum J)) ≤ vonNeumannEntropy (reducedState (D := fun _ => q)
        (choiVector U) (I.disjSum ∅)) :=
    ciInf_le (Set.finite_range _).bddBelow _
  rw [vonNeumannEntropy_choiVector_inputs hq hU I] at h1
  refine ⟨h1, ?_⟩
  set ε := frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
    Real.sqrt (q ^ n)
  have hε : 1 / 2 ≤ ε ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at this
  have hl : 0 ≤ Real.logb 2 q := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hq)
  have hM : 0 ≤ Real.logb 2 M := div_nonneg (Real.log_natCast_nonneg M) (Real.log_nonneg one_le_two)
  have hK1 : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hK : (I.card : ℝ) ≤ n := by exact_mod_cast hK1
  have h2 : (I.card : ℝ) * Real.logb 2 q ≤ n * Real.logb 2 q := mul_le_mul_of_nonneg_right hK hl
  have h3 : 1 / 2 * (2 * n * Real.logb 2 q) ≤ ε ^ 2 * (2 * n * Real.logb 2 q) :=
    mul_le_mul_of_nonneg_right hε (by positivity)
  linarith

theorem cor_overlap_le_two_pow {r : ℕ} (hr : 2 ≤ r)
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1))
    (π : Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1))))
    (V : Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ)
    (hV : ∀ i, V i ∈ unitaryGroup (Fin 2) ℂ) :
    ‖∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator V) y x) *
      determinantOperator (r := r) hn y x‖ ≤ 2 ^ (r ^ 10 * (r ^ 2 + 1)) ∧
    (1 ≤ (r : ℝ) ^ 5 * 2 ^ r * (r.factorial : ℝ) ^ (-(1 / 16 : ℝ)) →
      ‖∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator V) y x) *
        determinantOperator (r := r) hn y x‖ ≤
        2 ^ (r ^ 10 * (r ^ 2 + 1)) *
          ((r : ℝ) ^ 5 * 2 ^ r * (r.factorial : ℝ) ^ (-(1 / 16 : ℝ)))) := by
  have hP := Submonoid.mul_mem _ (permutationOperator_mem_unitaryGroup (q := 2) π)
    (productOperator_mem_unitaryGroup hV)
  have h1 := norm_sum_star_mul_le_frobeniusNorm
    (permutationOperator (q := 2) π * productOperator V) (determinantOperator (r := r) hn)
  rw [frobeniusNorm_of_mem_unitaryGroup hP, frobeniusNorm_determinantOperator hr hn] at h1
  push_cast at h1
  rw [Real.mul_self_sqrt (by positivity)] at h1
  refine ⟨h1, fun hc => h1.trans (le_mul_of_one_le_right (by positivity) hc)⟩

theorem cor_cut_entropy_le_card {r : ℕ} (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1))
    (A : Finset (Fin (r ^ 10 * (r ^ 2 + 1)))) :
    vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector (determinantUnitary hn))
      (A.disjSum A)) ≤ 2 * ((min A.card (r ^ 10 * (r ^ 2 + 1) - A.card) : ℕ) : ℝ) := by
  have hψ := choiVector_norm two_pos (determinantUnitary_mem_unitaryGroup hn)
  have hl : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_ofNat]
    exact Real.logb_self_eq_one one_lt_two
  have h1 := B0077.vonNeumannEntropy_reducedState_le_card (q := 2) _ hψ (A.disjSum A)
  have h2 := B0077.vonNeumannEntropy_reducedState_le_card (q := 2) _ hψ (A.disjSum A)ᶜ
  rw [vonNeumannEntropy_reducedState_compl] at h2
  rw [Finset.card_compl, Fintype.card_sum, Fintype.card_fin, Finset.card_disjSum, hl,
    mul_one] at h2
  rw [Finset.card_disjSum, hl, mul_one] at h1
  have hA : A.card ≤ r ^ 10 * (r ^ 2 + 1) := by simpa using Finset.card_le_univ A
  have e : r ^ 10 * (r ^ 2 + 1) + r ^ 10 * (r ^ 2 + 1) - (A.card + A.card) =
      2 * (r ^ 10 * (r ^ 2 + 1) - A.card) := by omega
  rw [e] at h2
  rcases le_total A.card (r ^ 10 * (r ^ 2 + 1) - A.card) with h | h
  · rw [min_eq_left h]
    push_cast at h1
    linarith
  · rw [min_eq_right h]
    push_cast at h2 ⊢
    linarith

theorem logb_card_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ} {d : ℕ}
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (A : Finset ι) :
    Real.logb 2 (Fintype.card (∀ i : {i // i ∈ A}, Fin (D i))) ≤ A.card * Real.logb 2 d := by
  have hcard : Fintype.card (∀ i : {i // i ∈ A}, Fin (D i)) ≤ d ^ A.card := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    have h := Finset.prod_le_pow_card (Finset.univ : Finset {i // i ∈ A}) (fun i => D i) d
      fun i _ => (hD i).2
    rwa [Finset.card_univ, Fintype.card_coe] at h
  have hpos : 0 < Fintype.card (∀ i : {i // i ∈ A}, Fin (D i)) := by
    rw [Fintype.card_pi]
    exact Finset.prod_pos fun i _ => by rw [Fintype.card_fin]; exact (hD i).1
  calc Real.logb 2 (Fintype.card (∀ i : {i // i ∈ A}, Fin (D i)))
      ≤ Real.logb 2 ((d : ℝ) ^ A.card) :=
        Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hpos) (by exact_mod_cast hcard)
    _ = _ := by rw [Real.logb_pow]

theorem sum_card_finset (n : ℕ) : ∑ A : Finset (Fin n), (A.card : ℝ) = n / 2 * 2 ^ n := by
  have h1 : ∑ A : Finset (Fin n), (Aᶜ.card : ℝ) = ∑ A : Finset (Fin n), (A.card : ℝ) :=
    Fintype.sum_bijective compl compl_involutive.bijective _ _ fun A => rfl
  have h2 : ∑ A : Finset (Fin n), ((A.card : ℝ) + Aᶜ.card) = n * 2 ^ n := by
    have hc : ∀ A : Finset (Fin n), (A.card : ℝ) + Aᶜ.card = n := fun A => by
      have h := Finset.card_add_card_compl A
      rw [Fintype.card_fin] at h
      exact_mod_cast h
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_add_distrib, h1] at h2
  linarith

theorem cor_entropy_le_of_sum_card (n d K : ℕ) (D : Fin n → ℕ)
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (u : Fin K → ∀ i, Fin (D i) → ℂ) :
    (∀ A : Finset (Fin n), vonNeumannEntropy (reducedState ψ A) ≤ 1 + Real.logb 2 K +
      euclideanNorm (ψ - ∑ k, productVector (u k)) ^ 2 * (A.card * Real.logb 2 d)) ∧
    averageEntanglementEntropy ψ ≤ 1 + Real.logb 2 K +
      euclideanNorm (ψ - ∑ k, productVector (u k)) ^ 2 * (n / 2 * Real.logb 2 d) := by
  set ε := euclideanNorm (ψ - ∑ k, productVector (u k))
  have hA : ∀ A : Finset (Fin n), vonNeumannEntropy (reducedState ψ A) ≤ 1 + Real.logb 2 K +
      ε ^ 2 * (A.card * Real.logb 2 d) := fun A => by
    have h := vonNeumannEntropy_reducedState_le_of_sum hψ u A
    have hc := logb_card_le_card hD A
    have := mul_le_mul_of_nonneg_left hc (sq_nonneg ε)
    linarith
  refine ⟨hA, ?_⟩
  rw [averageEntanglementEntropy, div_le_iff₀ (by positivity), Fintype.card_fin]
  calc ∑ A : Finset (Fin n), vonNeumannEntropy (reducedState ψ A)
      ≤ ∑ A : Finset (Fin n), ((1 + Real.logb 2 K) + ε ^ 2 * Real.logb 2 d * A.card) :=
        Finset.sum_le_sum fun A _ => by have := hA A; linarith
    _ = ∑ _A : Finset (Fin n), (1 + Real.logb 2 K) +
          ε ^ 2 * Real.logb 2 d * ∑ A : Finset (Fin n), (A.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (1 + Real.logb 2 K + ε ^ 2 * (n / 2 * Real.logb 2 d)) * 2 ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, sum_card_finset]
        push_cast
        ring

theorem vonNeumannEntropy_choiVector_le_card {n q : ℕ} (hq : 0 < q)
    (U Y : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ)
    (hU : star (choiVector U) ⬝ᵥ choiVector U = 1)
    (A : Finset (Fin n)) {f : (Fin n → Fin q × Fin q) → ℂ} {R : ℕ} (hf : SchmidtRankLE A f R)
    (hY : ∀ y x, Y y x = f (pairConfiguration y x)) :
    vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (A.disjSum A)) ≤
      1 + Real.logb 2 R + (frobeniusNorm (U - Y) / Real.sqrt (q ^ n)) ^ 2 *
        (2 * A.card * Real.logb 2 q) := by
  have hM : (matricization (D := fun _ => q) (choiVector U) (A.disjSum A) *
      (matricization (D := fun _ => q) (choiVector U) (A.disjSum A))ᴴ).trace = 1 := by
    rw [← reducedState_eq_mul_conjTranspose, trace_reducedState, hU]
  have h := vonNeumannEntropy_le_of_rank _ _ hM (rank_matricization_choiVector_le hq Y A hf hY)
  rw [← matricization_sub, frobeniusNorm_matricization, ← reducedState_eq_mul_conjTranspose,
    ← choiVector_sub, euclideanNorm_choiVector] at h
  refine h.trans ?_
  gcongr
  have hc := logb_card_le_card (D := fun _ : Fin n ⊕ Fin n => q) (fun _ => ⟨hq, le_rfl⟩)
    (A.disjSum A)
  rw [Finset.card_disjSum] at hc
  calc _ ≤ ((A.card + A.card : ℕ) : ℝ) * Real.logb 2 q := hc
    _ = 2 * A.card * Real.logb 2 q := by push_cast; ring

theorem iInf_vonNeumannEntropy_choiVector_le_card {n q : ℕ} (hq : 0 < q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin q) ℂ)
    (π : Equiv.Perm (Fin n)) {M : ℕ} (c : Fin M → ℂ)
    (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ) (I : Finset (Fin n)) :
    ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
      (I.disjSum J)) ≤ 1 + Real.logb 2 M + (frobeniusNorm (U - permutationOperator π *
        ∑ a, c a • productOperator (V a)) / Real.sqrt (q ^ n)) ^ 2 *
          (2 * I.card * Real.logb 2 q) := by
  set U' := permutationOperator π⁻¹ * U
  have hU' : U' ∈ unitaryGroup (Fin n → Fin q) ℂ :=
    Submonoid.mul_mem _ (permutationOperator_mem_unitaryGroup _) hU
  have hUU' : permutationOperator π * U' = U :=
    permutationOperator_mul_permutationOperator_inv_mul π U
  set Y := ∑ a, c a • productOperator (V a) with hYdef
  have h1 : ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q)
      (choiVector U) (I.disjSum J)) ≤ vonNeumannEntropy (reducedState (D := fun _ => q)
        (choiVector U) (I.disjSum (I.map π.toEmbedding))) :=
    ciInf_le (Set.finite_range _).bddBelow _
  have h2 := vonNeumannEntropy_choiVector_permutationOperator_mul π U' I I
  rw [hUU'] at h2
  have hf : SchmidtRankLE I (fun w : Fin n → Fin q × Fin q =>
      ∑ a, c a * ∏ i, V a i (w i).1 (w i).2) (M * 1) :=
    SchmidtRankLE.sum fun a =>
      (SchmidtRankLE.prod_apply (fun i (p : Fin q × Fin q) => V a i p.1 p.2)).const_mul (c a)
  have hY : ∀ y x, Y y x = (fun w : Fin n → Fin q × Fin q =>
      ∑ a, c a * ∏ i, V a i (w i).1 (w i).2) (pairConfiguration y x) := fun y x => by
    simp [hYdef, productOperator, pairConfiguration, Matrix.sum_apply]
  have h3 := vonNeumannEntropy_choiVector_le_card hq U' Y (choiVector_norm hq hU') I hf hY
  have hfr : frobeniusNorm (U' - Y) = frobeniusNorm (U - permutationOperator π * Y) := by
    rw [← frobeniusNorm_permutationOperator_mul π (U' - Y), Matrix.mul_sub, hUU']
  rw [hfr, mul_one] at h3
  rw [h2] at h1
  exact h1.trans h3

theorem cor_choi_entropy_le_card {n q M : ℕ} (hq : 0 < q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin q) ℂ) (π : Equiv.Perm (Fin n)) (c : Fin M → ℂ)
    (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ) :
    (∑ I : Finset (Fin n), ⨅ J : Finset (Fin n), vonNeumannEntropy
      (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))) / 2 ^ n ≤
        1 + Real.logb 2 M + (frobeniusNorm (U - permutationOperator π *
          ∑ a, c a • productOperator (V a)) / Real.sqrt (q ^ n)) ^ 2 * (n * Real.logb 2 q) := by
  set ε := frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
    Real.sqrt (q ^ n)
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ I : Finset (Fin n), ((1 + Real.logb 2 M) + 2 * ε ^ 2 * Real.logb 2 q * I.card) :=
        Finset.sum_le_sum fun I _ => by
          have := iInf_vonNeumannEntropy_choiVector_le_card hq hU π c V I
          linarith
    _ = ∑ _I : Finset (Fin n), (1 + Real.logb 2 M) +
          2 * ε ^ 2 * Real.logb 2 q * ∑ I : Finset (Fin n), (I.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, sum_card_finset]
        push_cast
        ring

theorem sum_vecMulVec_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ] (V : κ → κ → ℂ)
    (hV : ∀ x y, star (V x) ⬝ᵥ V y = if x = y then 1 else 0) :
    ∑ x, vecMulVec (V x) (star (V x)) = 1 := by
  let W : Matrix κ κ ℂ := Matrix.of fun a x => V x a
  have h1 : Wᴴ * W = 1 := by
    ext x y
    simpa [W, Matrix.mul_apply, dotProduct, Matrix.one_apply] using hV x y
  have h2 : W * Wᴴ = 1 := mul_eq_one_comm.mp h1
  ext a b
  have h := congrFun (congrFun h2 a) b
  rw [Matrix.sum_apply]
  simpa [W, Matrix.mul_apply, vecMulVec_apply] using h

theorem vecMulVec_mul_vecMulVec_star {κ : Type*} [Fintype κ] (v w : κ → ℂ) :
    vecMulVec v (star v) * vecMulVec w (star w) = (star v ⬝ᵥ w) • vecMulVec v (star w) := by
  ext a b
  simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem pow_sum_smul_vecMulVec {κ : Type*} [Fintype κ] [DecidableEq κ] (V : κ → κ → ℂ)
    (hV : ∀ x y, star (V x) ⬝ᵥ V y = if x = y then 1 else 0) (p : κ → ℝ) (k : ℕ) :
    (∑ x, p x • vecMulVec (V x) (star (V x))) ^ k =
      ∑ x, (p x ^ k) • vecMulVec (V x) (star (V x)) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_smul]
    exact (sum_vecMulVec_eq_one V hV).symm
  | succ k ih =>
    rw [pow_succ, ih, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [smul_mul_smul_comm, vecMulVec_mul_vecMulVec_star, hV x x, ite_eq_left rfl, one_smul,
        pow_succ]
    · intro y _ hy
      rw [smul_mul_smul_comm, vecMulVec_mul_vecMulVec_star, hV x y, ite_eq_right (Ne.symm hy),
        zero_smul, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ x) h

theorem aeval_sum_smul_vecMulVec {κ : Type*} [Fintype κ] [DecidableEq κ] (V : κ → κ → ℂ)
    (hV : ∀ x y, star (V x) ⬝ᵥ V y = if x = y then 1 else 0) (p : κ → ℝ)
    (P : Polynomial ℝ) :
    Polynomial.aeval (∑ x, p x • vecMulVec (V x) (star (V x))) P =
      ∑ x, P.eval (p x) • vecMulVec (V x) (star (V x)) := by
  rw [Polynomial.aeval_eq_sum_range]
  simp only [pow_sum_smul_vecMulVec V hV, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Polynomial.eval_eq_sum_range, Finset.sum_smul]

theorem cfc_sum_smul_vecMulVec {κ : Type*} [Fintype κ] [DecidableEq κ] (V : κ → κ → ℂ)
    (hV : ∀ x y, star (V x) ⬝ᵥ V y = if x = y then 1 else 0) (p : κ → ℝ)
    (hω : (∑ x, p x • vecMulVec (V x) (star (V x))).IsHermitian) (f : ℝ → ℝ) :
    hω.cfc f = ∑ x, f (p x) • vecMulVec (V x) (star (V x)) := by
  obtain ⟨P, hP⟩ := exists_polynomial_eval_eq
    (Finset.univ.image p ∪ Finset.univ.image hω.eigenvalues) f
  rw [cfc_eq_aeval _ hω (fun k => by simp) hP, aeval_sum_smul_vecMulVec V hV p P]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hP _ (by simp)]

theorem trace_vecMulVec_mul_vecMulVec {κ : Type*} [Fintype κ] (ψ v : κ → ℂ) :
    (vecMulVec ψ (star ψ) * vecMulVec v (star v)).trace = star (star v ⬝ᵥ ψ) * (star v ⬝ᵥ ψ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply,
    dotProduct, star_sum, star_mul', star_star, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

def IsSeparableState {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    (ω : Matrix (∀ i, Fin (D i)) (∀ i, Fin (D i)) ℂ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (p : κ → ℝ) (v : κ → ∀ i, Fin (D i) → ℂ),
    (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ (∀ k i, star (v k i) ⬝ᵥ v k i = 1) ∧
      ω = ∑ k, p k • vecMulVec (productVector (v k)) (star (productVector (v k)))

theorem isHermitian_vecMulVec_star {κ : Type*} [Fintype κ] (v : κ → ℂ) :
    (vecMulVec v (star v)).IsHermitian := by
  show (vecMulVec v (star v))ᴴ = vecMulVec v (star v)
  ext a b
  simp [vecMulVec_apply, mul_comm]

theorem cor_relative_entropy_entanglement (n d : ℕ) (hd : 2 ≤ d) (D : Fin n → ℕ)
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ,
      (∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0) ∧
      ∃ hω : (∑ x, ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2 •
          vecMulVec (productVector (u x)) (star (productVector (u x)))).IsHermitian,
        IsSeparableState (∑ x, ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2 •
          vecMulVec (productVector (u x)) (star (productVector (u x)))) ∧
        relativeEntropy (isHermitian_vecMulVec_star ψ) hω = Real.log 2 *
          shannonEntropy (fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) ∧
        relativeEntropy (isHermitian_vecMulVec_star ψ) hω ≤ Real.log 2 *
          (n * (Real.binEntropy (min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n)) /
              Real.log 2 +
            min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n) *
              Real.logb 2 ((d : ℝ) - 1))) := by
  have hρ : (vecMulVec ψ (star ψ)).IsHermitian := isHermitian_vecMulVec_star ψ
  obtain ⟨u, hu, -, h3, hH⟩ := cor_adaptive_basis n d hd D hD ψ hψ
  have hunit : ∀ x i, star (u x i) ⬝ᵥ u x i = 1 := fun x i => by
    have h := h3 x i (x i) (x i)
    simpa using h
  set p : (∀ i, Fin (D i)) → ℝ := fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2 with hpdef
  have hp0 : ∀ x, 0 ≤ p x := fun x => sq_nonneg _
  have hp1 : ∑ x, p x = 1 := by
    have e := sum_norm_sq_inner_eq (fun x => productVector (u x)) hu ψ
    rw [hψ] at e
    exact_mod_cast e
  have hPH : ∀ x, (vecMulVec (productVector (u x)) (star (productVector (u x))))ᴴ =
      vecMulVec (productVector (u x)) (star (productVector (u x))) := fun x => by
    ext a b
    simp [vecMulVec_apply, mul_comm]
  have hω : (∑ x, p x • vecMulVec (productVector (u x)) (star (productVector (u x)))).IsHermitian
      := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_smul, hPH, star_trivial]
  refine ⟨u, hu, hω, ⟨(∀ i, Fin (D i)), inferInstance, p, u, hp0, hp1, hunit, rfl⟩, ?_⟩
  let M : Matrix (∀ i, Fin (D i)) Unit ℂ := Matrix.of fun a _ => ψ a
  have hρeq : vecMulVec ψ (star ψ) = M * Mᴴ := by
    ext a b
    simp [M, Matrix.mul_apply, vecMulVec_apply]
  have hpsd : (vecMulVec ψ (star ψ)).PosSemidef := by
    rw [hρeq]
    exact Matrix.posSemidef_self_mul_conjTranspose M
  have htr : (vecMulVec ψ (star ψ)).trace = 1 := by
    rw [← hψ, Matrix.trace, dotProduct]
    exact Finset.sum_congr rfl fun a _ => by simp [vecMulVec_apply, mul_comm]
  have hrank : (vecMulVec ψ (star ψ)).rank ≤ 1 := by
    rw [hρeq]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
  have hS0 := vonNeumannEntropy_le_logb_rank hpsd htr hrank
  have hS1 := vonNeumannEntropy_nonneg hpsd htr
  rw [Nat.cast_one, Real.logb_one] at hS0
  rw [vonNeumannEntropy_eq hρ, ← Finset.sum_div] at hS0 hS1
  have hl := Real.log_pos one_lt_two
  have hsum0 : ∑ j, Real.negMulLog (hρ.eigenvalues j) = 0 := by
    have h2 : ∑ j, Real.negMulLog (hρ.eigenvalues j) ≤ 0 := by
      have := mul_le_mul_of_nonneg_right hS0 hl.le
      rwa [div_mul_cancel₀ _ hl.ne', zero_mul] at this
    have h3 : 0 ≤ ∑ j, Real.negMulLog (hρ.eigenvalues j) := by
      have := mul_le_mul_of_nonneg_right hS1 hl.le
      rwa [div_mul_cancel₀ _ hl.ne', zero_mul] at this
    linarith
  have htrace : ∀ x, (vecMulVec ψ (star ψ) *
      vecMulVec (productVector (u x)) (star (productVector (u x)))).trace.re = p x := fun x => by
    rw [trace_vecMulVec_mul_vecMulVec, star_mul_self_eq, Complex.ofReal_re]
  have hrel : relativeEntropy hρ hω = Real.log 2 * shannonEntropy p := by
    have hl0 : Real.log 2 ≠ 0 := hl.ne'
    have e1 : Real.log 2 * shannonEntropy p = ∑ x, Real.negMulLog (p x) := by
      rw [shannonEntropy, ← Finset.sum_div]
      field_simp
    rw [e1, relativeEntropy_eq hρ hω,
      cfc_sum_smul_vecMulVec (fun x => productVector (u x)) hu p hω, Matrix.mul_sum,
      Matrix.trace_sum, Complex.re_sum, hsum0]
    simp only [mul_smul_comm, Matrix.trace_smul, Complex.smul_re, htrace, smul_eq_mul,
      Real.negMulLog]
    rw [neg_zero, zero_sub, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  refine ⟨hrel, ?_⟩
  rw [hrel]
  exact mul_le_mul_of_nonneg_left hH hl.le

noncomputable def plusVector : Fin 2 → ℂ := fun _ => ((Real.sqrt 2)⁻¹ : ℝ)

def oneVector : Fin 2 → ℂ := fun k => if k = 1 then 1 else 0

noncomputable def plusMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  fun b c => if c = 0 then plusVector b else oneVector b

def siteProduct (r : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin r × Fin r → Fin 2) (Fin r × Fin r → Fin 2) ℂ :=
  fun y x => ∏ p, A (y p) (x p)

noncomputable def permutationProductState (r : ℕ) : (Fin r × Fin r → Fin 2) → ℂ :=
  ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
    productVector (D := fun _ => 2) (fun p => if σ p.1 = p.2 then oneVector else plusVector)

theorem plusMatrix_det : plusMatrix.det = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp [plusMatrix, plusVector, oneVector]

theorem plusMatrix_conjTranspose_mul_ne_one : plusMatrixᴴ * plusMatrix ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h01
  simp [plusMatrix, plusVector, oneVector] at h01

theorem cor_permutationProductState (r : ℕ) :
    permutationProductState r =
      (Real.sqrt r.factorial : ℂ) • (siteProduct r plusMatrix *ᵥ permutationMatrixState r) := by
  funext y
  have hF0 : (0 : ℝ) < Real.sqrt r.factorial :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos r)
  have hF : (Real.sqrt r.factorial : ℂ) ≠ 0 := by exact_mod_cast hF0.ne'
  simp only [permutationProductState, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  rw [sum_mul_permutationMatrixState (fun x => siteProduct r plusMatrix y x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp : siteProduct r plusMatrix y (permutationMatrix σ) = productVector (D := fun _ => 2)
      (fun p => if σ p.1 = p.2 then oneVector else plusVector) y := by
    simp only [siteProduct, productVector, permutationMatrix]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases h : σ p.1 = p.2 <;> simp [h, plusMatrix]
  rw [hp]
  field_simp

theorem cor_entropy_le_of_sum_card_trivial (n d K : ℕ) (D : Fin n → ℕ)
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (u : Fin K → ∀ i, Fin (D i) → ℂ) (hε : 1 ≤ euclideanNorm (ψ - ∑ k, productVector (u k))) :
    (∀ A : Finset (Fin n), vonNeumannEntropy (reducedState ψ A) ≤ A.card * Real.logb 2 d ∧
      (A.card : ℝ) * Real.logb 2 d ≤ 1 + Real.logb 2 K +
        euclideanNorm (ψ - ∑ k, productVector (u k)) ^ 2 * (A.card * Real.logb 2 d)) ∧
    averageEntanglementEntropy ψ ≤ n / 2 * Real.logb 2 d ∧
    (n : ℝ) / 2 * Real.logb 2 d ≤ 1 + Real.logb 2 K +
      euclideanNorm (ψ - ∑ k, productVector (u k)) ^ 2 * (n / 2 * Real.logb 2 d) := by
  set ε := euclideanNorm (ψ - ∑ k, productVector (u k))
  have hd : 0 ≤ Real.logb 2 d :=
    div_nonneg (Real.log_natCast_nonneg d) (Real.log_nonneg one_le_two)
  have hK : 0 ≤ Real.logb 2 K :=
    div_nonneg (Real.log_natCast_nonneg K) (Real.log_nonneg one_le_two)
  have hε2 : 1 ≤ ε ^ 2 := one_le_pow₀ hε
  have hmul : ∀ x : ℝ, 0 ≤ x → x ≤ 1 + Real.logb 2 K + ε ^ 2 * x := fun x hx => by
    have := mul_le_mul_of_nonneg_right hε2 hx
    linarith
  have hA : ∀ A : Finset (Fin n),
      vonNeumannEntropy (reducedState ψ A) ≤ A.card * Real.logb 2 d := fun A => by
    have h := vonNeumannEntropy_le_logb_rank (posSemidef_reducedState ψ A)
      ((trace_reducedState ψ A).trans hψ) (Matrix.rank_le_card_width _)
    exact h.trans (logb_card_le_card hD A)
  refine ⟨fun A => ⟨hA A, hmul _ (mul_nonneg (Nat.cast_nonneg _) hd)⟩, ?_,
    hmul _ (mul_nonneg (by positivity) hd)⟩
  rw [averageEntanglementEntropy, div_le_iff₀ (by positivity), Fintype.card_fin]
  calc ∑ A : Finset (Fin n), vonNeumannEntropy (reducedState ψ A)
      ≤ ∑ A : Finset (Fin n), Real.logb 2 d * A.card :=
        Finset.sum_le_sum fun A _ => by have := hA A; linarith
    _ = n / 2 * Real.logb 2 d * 2 ^ n := by
        rw [← Finset.mul_sum, sum_card_finset]
        ring

theorem cor_choi_entropy_le_card_trivial {n q M : ℕ} (hq : 0 < q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin q) ℂ) (π : Equiv.Perm (Fin n)) (c : Fin M → ℂ)
    (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ)
    (h : 1 / Real.sqrt 2 ≤ frobeniusNorm (U - permutationOperator π *
      ∑ a, c a • productOperator (V a)) / Real.sqrt (q ^ n)) :
    (∑ I : Finset (Fin n), ⨅ J : Finset (Fin n), vonNeumannEntropy
      (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))) / 2 ^ n ≤
        n / 2 * Real.logb 2 q ∧
    (n : ℝ) / 2 * Real.logb 2 q ≤ 1 + Real.logb 2 M + (frobeniusNorm (U - permutationOperator π *
      ∑ a, c a • productOperator (V a)) / Real.sqrt (q ^ n)) ^ 2 * (n * Real.logb 2 q) := by
  have hconv := fun I => (cor_converse_trivial hq hU π c V I h).1
  set ε := frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
    Real.sqrt (q ^ n)
  have hl : 0 ≤ Real.logb 2 q := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hq)
  have hM : 0 ≤ Real.logb 2 M :=
    div_nonneg (Real.log_natCast_nonneg M) (Real.log_nonneg one_le_two)
  have hε : 1 / 2 ≤ ε ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at this
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    calc _ ≤ ∑ I : Finset (Fin n), Real.logb 2 q * I.card :=
          Finset.sum_le_sum fun I _ => by
            have := hconv I
            linarith
      _ = n / 2 * Real.logb 2 q * 2 ^ n := by
          rw [← Finset.mul_sum, sum_card_finset]
          ring
  · have hnl : 0 ≤ (n : ℝ) * Real.logb 2 q := mul_nonneg (Nat.cast_nonneg n) hl
    have h3 : 1 / 2 * (n * Real.logb 2 q) ≤ ε ^ 2 * (n * Real.logb 2 q) :=
      mul_le_mul_of_nonneg_right hε hnl
    linarith

theorem cor_trivial_cost_range {m : ℕ} (c : Fin m → ℂ) {ε : ℝ} (hε : 1 ≤ ε) :
    1 - ε ≤ ∑ j, ‖c j‖ := by
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (c j)
  linarith

theorem cor_choi_rank_bound_trivial {n q : ℕ} (hq : 0 < q)
    (U Y : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ)
    (hU : star (choiVector U) ⬝ᵥ choiVector U = 1) (A : Finset (Fin n)) (R : ℕ) :
    vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (A.disjSum A)) ≤
      2 * A.card * Real.logb 2 q ∧
    (2 * A.card * Real.logb 2 q ≤ 1 + Real.logb 2 R +
        (frobeniusNorm (U - Y) / Real.sqrt (q ^ n)) ^ 2 * (2 * n * Real.logb 2 q) →
      vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (A.disjSum A)) ≤
        1 + Real.logb 2 R +
          (frobeniusNorm (U - Y) / Real.sqrt (q ^ n)) ^ 2 * (2 * n * Real.logb 2 q)) ∧
    ((q : ℝ) ^ n ≤ frobeniusNorm (U - Y) ^ 2 → 2 * A.card * Real.logb 2 q ≤ 1 + Real.logb 2 R +
        (frobeniusNorm (U - Y) / Real.sqrt (q ^ n)) ^ 2 * (2 * n * Real.logb 2 q)) ∧
    (A = ∅ → 2 * A.card * Real.logb 2 q ≤ 1 + Real.logb 2 R +
        (frobeniusNorm (U - Y) / Real.sqrt (q ^ n)) ^ 2 * (2 * n * Real.logb 2 q)) := by
  have h1 := B0077.vonNeumannEntropy_reducedState_le_card (q := q) (choiVector U) hU (A.disjSum A)
  rw [Finset.card_disjSum] at h1
  push_cast at h1
  have hpos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (by exact_mod_cast hq) n
  have hε1 : (q : ℝ) ^ n ≤ frobeniusNorm (U - Y) ^ 2 →
      1 ≤ (frobeniusNorm (U - Y) / Real.sqrt (q ^ n)) ^ 2 := fun h => by
    rw [div_pow, Real.sq_sqrt hpos.le, le_div_iff₀ hpos, one_mul]
    exact h
  set ε := frobeniusNorm (U - Y) / Real.sqrt (q ^ n)
  have hl : 0 ≤ Real.logb 2 q := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hq)
  have hR : 0 ≤ Real.logb 2 R :=
    div_nonneg (Real.log_natCast_nonneg R) (Real.log_nonneg one_le_two)
  have hA1 : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hA : (A.card : ℝ) ≤ n := by exact_mod_cast hA1
  have h2nl : 0 ≤ 2 * (n : ℝ) * Real.logb 2 q := mul_nonneg (by positivity) hl
  have hS : vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (A.disjSum A)) ≤
      2 * A.card * Real.logb 2 q := by linarith
  refine ⟨hS, fun h => hS.trans h, fun h => ?_, fun h => ?_⟩
  · have he := hε1 h
    have h3 := mul_le_mul_of_nonneg_right he h2nl
    have h4 := mul_le_mul_of_nonneg_right hA hl
    linarith
  · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul]
    have := mul_nonneg (sq_nonneg ε) h2nl
    linarith

theorem cor_overlap_cases_trivial {r K n : ℕ} (hn : K * (r * r) + K = n)
    (π : Equiv.Perm (Fin n)) (V : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hV : ∀ i, V i ∈ unitaryGroup (Fin 2) ℂ) (S : Finset (Fin n)) (_hS : ∀ i ∈ S, π i ∉ S) :
    ‖∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator V) y x) *
      determinantOperator (r := r) hn y x‖ ≤
        Real.sqrt (2 ^ n) * frobeniusNorm (determinantOperator (r := r) hn) ∧
    ((2 : ℝ) ^ n ≤ ((K * (2 * r).choose r : ℕ) : ℝ) * 2 ^ (freeSet π S).card →
      Real.sqrt (2 ^ n) * frobeniusNorm (determinantOperator (r := r) hn) ≤
        2 ^ n * (Real.sqrt (((K * (2 * r).choose r : ℕ) : ℝ)) *
          Real.sqrt ((2 : ℝ) ^ (freeSet π S).card / 2 ^ n) *
          (frobeniusNorm (determinantOperator (r := r) hn) / Real.sqrt (2 ^ n)))) ∧
    (0 < K → (2 : ℝ) ^ n ≤
      ((K * (2 * r).choose r : ℕ) : ℝ) * 2 ^ (freeSet π (∅ : Finset (Fin n))).card) ∧
    (0 < K → frobeniusNorm (determinantOperator (r := r) hn) = Real.sqrt (2 ^ n) ∧
      (Real.sqrt r.factorial ≤ 2 ^ (movedSet π).card * Real.sqrt K →
        Real.sqrt (2 ^ n) * frobeniusNorm (determinantOperator (r := r) hn) ≤
          2 ^ (movedSet π).card * (2 ^ n * Real.sqrt K / Real.sqrt r.factorial))) := by
  have hP := Submonoid.mul_mem _ (permutationOperator_mem_unitaryGroup (q := 2) π)
    (productOperator_mem_unitaryGroup hV)
  have h1 := norm_sum_star_mul_le_frobeniusNorm
    (permutationOperator (q := 2) π * productOperator V) (determinantOperator (r := r) hn)
  rw [frobeniusNorm_of_mem_unitaryGroup hP] at h1
  push_cast at h1
  have hs : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
  have hss : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = 2 ^ n :=
    Real.mul_self_sqrt (by positivity)
  have hF := frobeniusNorm_nonneg (determinantOperator (r := r) hn)
  refine ⟨h1, fun hc => ?_, fun hK => ?_, fun hK => ?_⟩
  · have hge : 1 ≤ Real.sqrt (((K * (2 * r).choose r : ℕ) : ℝ)) *
        Real.sqrt ((2 : ℝ) ^ (freeSet π S).card / 2 ^ n) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
      exact hc
    calc Real.sqrt ((2 : ℝ) ^ n) * frobeniusNorm (determinantOperator (r := r) hn)
        = Real.sqrt ((2 : ℝ) ^ n) * (frobeniusNorm (determinantOperator (r := r) hn) /
            Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n)) := by
          rw [div_mul_cancel₀ _ hs.ne']
      _ = (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n)) *
            (frobeniusNorm (determinantOperator (r := r) hn) / Real.sqrt ((2 : ℝ) ^ n)) := by
          ring
      _ = 2 ^ n * (frobeniusNorm (determinantOperator (r := r) hn) /
            Real.sqrt ((2 : ℝ) ^ n)) := by rw [hss]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (div_nonneg hF hs.le) hge) (by positivity)
  · have hfree : (freeSet π (∅ : Finset (Fin n))).card = n := by simp [freeSet]
    rw [hfree]
    have hKC : 1 ≤ K * (2 * r).choose r :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.choose_pos (by omega)).ne')
    have hKC' : (1 : ℝ) ≤ ((K * (2 * r).choose r : ℕ) : ℝ) := by exact_mod_cast hKC
    calc (2 : ℝ) ^ n = 1 * 2 ^ n := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hKC' (by positivity)
  · have hF2 := frobeniusNorm_sq_determinantOperator hn
    rw [sum_meanSquare hK, ← pow_mul, ← pow_add] at hF2
    have hexp : K + r * r * K = n := by rw [← hn]; ring
    rw [hexp] at hF2
    have hFeq : frobeniusNorm (determinantOperator (r := r) hn) = Real.sqrt (2 ^ n) := by
      rw [← hF2, Real.sqrt_sq hF]
    refine ⟨hFeq, fun hc => ?_⟩
    rw [hFeq, hss]
    have hfac : 0 < Real.sqrt (r.factorial : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos r)
    have hge : 1 ≤ 2 ^ (movedSet π).card * Real.sqrt K / Real.sqrt r.factorial := by
      rw [le_div_iff₀ hfac, one_mul]
      exact hc
    calc (2 : ℝ) ^ n = 2 ^ n * 1 := (mul_one _).symm
      _ ≤ 2 ^ n * (2 ^ (movedSet π).card * Real.sqrt K / Real.sqrt r.factorial) :=
          mul_le_mul_of_nonneg_left hge (by positivity)
      _ = _ := by ring

theorem cor_rank_entropy_trivial {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    (M N : Matrix κ κ' ℂ) (hM : (M * Mᴴ).trace = 1) (K : ℕ)
    (h : 1 ≤ frobeniusNorm (M - N) ∨ Fintype.card κ ≤ K) :
    vonNeumannEntropy (M * Mᴴ) ≤ Real.logb 2 (Fintype.card κ) ∧
    Real.logb 2 (Fintype.card κ) ≤
      1 + Real.logb 2 K + frobeniusNorm (M - N) ^ 2 * Real.logb 2 (Fintype.card κ) := by
  have hl : 0 ≤ Real.logb 2 (Fintype.card κ) :=
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg one_le_two)
  have hK : 0 ≤ Real.logb 2 K :=
    div_nonneg (Real.log_natCast_nonneg K) (Real.log_nonneg one_le_two)
  refine ⟨vonNeumannEntropy_le_logb_rank (Matrix.posSemidef_self_mul_conjTranspose M) hM
    (Matrix.rank_le_card_width _), ?_⟩
  rcases h with h | h
  · have h2 : 1 ≤ frobeniusNorm (M - N) ^ 2 := one_le_pow₀ h
    have := mul_le_mul_of_nonneg_right h2 hl
    linarith
  · have hlog : Real.logb 2 (Fintype.card κ) ≤ Real.logb 2 K := by
      rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.logb_zero]
        exact hK
      · exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast h0) (by exact_mod_cast h)
    have := mul_nonneg (sq_nonneg (frobeniusNorm (M - N))) hl
    linarith

theorem cor_rank_entropy_reducedState_trivial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ι → ℕ} {ψ : (∀ i, Fin (D i)) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K : ℕ}
    (u : Fin K → ∀ i, Fin (D i) → ℂ) (A : Finset ι)
    (h : 1 ≤ euclideanNorm (ψ - ∑ k, productVector (u k)) ∨
      Fintype.card (∀ i : {i // i ∈ A}, Fin (D i)) ≤ K) :
    vonNeumannEntropy (reducedState ψ A) ≤
      Real.logb 2 (Fintype.card (∀ i : {i // i ∈ A}, Fin (D i))) ∧
    Real.logb 2 (Fintype.card (∀ i : {i // i ∈ A}, Fin (D i))) ≤ 1 + Real.logb 2 K +
      euclideanNorm (ψ - ∑ k, productVector (u k)) ^ 2 *
        Real.logb 2 (Fintype.card (∀ i : {i // i ∈ A}, Fin (D i))) := by
  have hl : 0 ≤ Real.logb 2 (Fintype.card (∀ i : {i // i ∈ A}, Fin (D i))) :=
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg one_le_two)
  have hK : 0 ≤ Real.logb 2 K :=
    div_nonneg (Real.log_natCast_nonneg K) (Real.log_nonneg one_le_two)
  refine ⟨vonNeumannEntropy_le_logb_rank (posSemidef_reducedState ψ A)
    ((trace_reducedState ψ A).trans hψ) (Matrix.rank_le_card_width _), ?_⟩
  rcases h with h | h
  · have h2 : 1 ≤ euclideanNorm (ψ - ∑ k, productVector (u k)) ^ 2 := one_le_pow₀ h
    have := mul_le_mul_of_nonneg_right h2 hl
    linarith
  · have hlog : Real.logb 2 (Fintype.card (∀ i : {i // i ∈ A}, Fin (D i))) ≤
        Real.logb 2 K := by
      rcases Nat.eq_zero_or_pos (Fintype.card (∀ i : {i // i ∈ A}, Fin (D i))) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.logb_zero]
        exact hK
      · exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast h0) (by exact_mod_cast h)
    have := mul_nonneg (sq_nonneg (euclideanNorm (ψ - ∑ k, productVector (u k)))) hl
    linarith

theorem cor_dotProduct_eq_zero_of_dim_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ι → ℕ} {i : ι}
    (hi : D i = 0) (ψ : (∀ i, Fin (D i)) → ℂ) : star ψ ⬝ᵥ ψ = 0 := by
  have : IsEmpty (∀ i, Fin (D i)) := ⟨fun x => by
    have y := x i
    rw [hi] at y
    exact Fin.elim0 y⟩
  simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty]

theorem cor_entropy_symmDiff_le {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    (hD : ∀ i, 0 < D i) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (X Y : Finset ι) :
    vonNeumannEntropy (reducedState ψ (symmDiff X Y)) ≤
      vonNeumannEntropy (reducedState ψ X) + vonNeumannEntropy (reducedState ψ Y) := by
  have e : symmDiff X Y = (X \ Y) ∪ (Y \ X) := by
    ext i
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
  rw [e]
  exact (vonNeumannEntropy_union_le hD ψ hψ (X \ Y) (Y \ X)).trans
    (vonNeumannEntropy_sdiff_add_sdiff_le hD ψ X Y)

theorem cor_entropy_le_two_mul_average {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    (hD : ∀ i, 0 < D i) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (A : Finset ι) :
    vonNeumannEntropy (reducedState ψ A) ≤ 2 * averageEntanglementEntropy ψ := by
  have key : ∀ B : Finset ι, vonNeumannEntropy (reducedState ψ A) ≤
      vonNeumannEntropy (reducedState ψ B) +
        vonNeumannEntropy (reducedState ψ (symmDiff A B)) := by
    intro B
    have h := cor_entropy_symmDiff_le hD ψ hψ B (symmDiff A B)
    have e : symmDiff B (symmDiff A B) = A := by
      ext i
      simp only [Finset.mem_symmDiff]
      tauto
    rwa [e] at h
  have hinv : Function.Involutive (fun B : Finset ι => symmDiff A B) := by
    intro B
    ext i
    simp only [Finset.mem_symmDiff]
    tauto
  have hbij : ∑ B : Finset ι, vonNeumannEntropy (reducedState ψ (symmDiff A B)) =
      ∑ B : Finset ι, vonNeumannEntropy (reducedState ψ B) :=
    Fintype.sum_bijective _ hinv.bijective _ _ fun _ => rfl
  have hsum := Finset.sum_le_sum fun B (_ : B ∈ (Finset.univ : Finset (Finset ι))) => key B
  rw [Finset.sum_add_distrib, hbij, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
    nsmul_eq_mul] at hsum
  push_cast at hsum
  have hp : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  rw [averageEntanglementEntropy, mul_div_assoc', le_div_iff₀ hp]
  linarith

theorem relativeEntropy_eq_re_trace {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    relativeEntropy hX hY = (X * (hX.cfc Real.log - hY.cfc Real.log)).trace.re := by
  have h1 : (X * hX.cfc Real.log).trace.re = -∑ j, Real.negMulLog (hX.eigenvalues j) := by
    have h := B0077.cfc_mul_cfc hX (fun x => x) Real.log
    rw [B0077.cfc_id_eq] at h
    rw [h, B0077.IsHermitian.trace_cfc, Complex.re_sum]
    simp only [Complex.ofReal_re, Real.negMulLog, Finset.sum_neg_distrib, neg_mul, neg_neg]
  rw [relativeEntropy_eq hX hY, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, h1]

theorem vecMulVec_mulVec_eq_smul {κ : Type*} [Fintype κ] (a b v : κ → ℂ) :
    vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mulVec_sum_smul_vecMulVec {κ : Type*} [Fintype κ] (V : κ → κ → ℂ) (p : κ → ℝ)
    (v : κ → ℂ) :
    (∑ x, p x • vecMulVec (V x) (star (V x))) *ᵥ v =
      ∑ x, ((p x : ℂ) * (star (V x) ⬝ᵥ v)) • V x := by
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_mulVec, vecMulVec_mulVec_eq_smul]
  ext a
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

theorem support_sum_smul_vecMulVec {κ : Type*} [Fintype κ] [DecidableEq κ] (V : κ → κ → ℂ)
    (hV : ∀ x y, star (V x) ⬝ᵥ V y = if x = y then 1 else 0) (ψ : κ → ℂ) :
    (∀ x, (∑ y, ‖star (V y) ⬝ᵥ ψ‖ ^ 2 • vecMulVec (V y) (star (V y))) *ᵥ V x = 0 ↔
      star (V x) ⬝ᵥ ψ = 0) ∧
    ∀ v, (∑ y, ‖star (V y) ⬝ᵥ ψ‖ ^ 2 • vecMulVec (V y) (star (V y))) *ᵥ v = 0 →
      star v ⬝ᵥ ψ = 0 := by
  have hcoef : ∀ v x, star (V x) ⬝ᵥ
      ((∑ y, ‖star (V y) ⬝ᵥ ψ‖ ^ 2 • vecMulVec (V y) (star (V y))) *ᵥ v) =
      ((‖star (V x) ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ) * (star (V x) ⬝ᵥ v) := by
    intro v x
    rw [mulVec_sum_smul_vecMulVec, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul, hV]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h
      exact absurd (Finset.mem_univ x) h
  have hnz : ∀ x, ((‖star (V x) ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ) = 0 ↔ star (V x) ⬝ᵥ ψ = 0 := by
    intro x
    rw [Complex.ofReal_eq_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero]
  refine ⟨fun x => ⟨fun h => ?_, fun h => ?_⟩, fun v hv => ?_⟩
  · have e := hcoef (V x) x
    rw [h, dotProduct_zero, hV x x, ite_eq_left rfl, mul_one] at e
    exact (hnz x).mp e.symm
  · rw [mulVec_sum_smul_vecMulVec]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hxy : y = x
    · rw [hxy, (hnz x).mpr h, zero_mul, zero_smul]
    · rw [hV y x, ite_eq_right hxy, mul_zero, zero_smul]
  · have hexp : star v ⬝ᵥ ψ = ∑ y, star (star (V y) ⬝ᵥ v) * (star (V y) ⬝ᵥ ψ) := by
      have hone := sum_vecMulVec_eq_one V hV
      have e1 : star v ⬝ᵥ ψ = star v ⬝ᵥ ((∑ y, vecMulVec (V y) (star (V y))) *ᵥ ψ) := by
        rw [hone, Matrix.one_mulVec]
      rw [e1, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [vecMulVec_mulVec_eq_smul, dotProduct_smul, smul_eq_mul, mul_comm]
      congr 1
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hexp]
    refine Finset.sum_eq_zero fun y _ => ?_
    have e := hcoef v y
    rw [hv, dotProduct_zero] at e
    rcases mul_eq_zero.mp e.symm with h | h
    · rw [(hnz y).mp h, mul_zero]
    · rw [h, star_zero, zero_mul]

theorem cor_relative_entropy_support {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    (u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ)
    (hu : ∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0)
    (ψ : (∀ i, Fin (D i)) → ℂ) :
    (∀ x, (∑ y, ‖star (productVector (u y)) ⬝ᵥ ψ‖ ^ 2 •
        vecMulVec (productVector (u y)) (star (productVector (u y)))) *ᵥ
          productVector (u x) = 0 ↔ star (productVector (u x)) ⬝ᵥ ψ = 0) ∧
    ∀ v, (∑ y, ‖star (productVector (u y)) ⬝ᵥ ψ‖ ^ 2 •
        vecMulVec (productVector (u y)) (star (productVector (u y)))) *ᵥ v = 0 →
      star v ⬝ᵥ ψ = 0 :=
  support_sum_smul_vecMulVec (fun x => productVector (u x)) hu ψ

theorem oneVector_eq_val (k : Fin 2) : oneVector k = ((k : ℕ) : ℂ) := by
  fin_cases k <;> simp [oneVector]

theorem cor_determinant_amplitude (r : ℕ) :
    (fun x : Fin r × Fin r → Fin 2 => (Matrix.of fun i j => ((x (i, j) : ℕ) : ℂ)).det) =
      ((Real.sqrt 2 : ℂ) ^ (r ^ 2 - r) * (Real.sqrt r.factorial : ℂ)) •
        (siteProduct r plusMatrix *ᵥ permutationMatrixState r) := by
  rw [mul_smul, ← cor_permutationProductState]
  have hs : (Real.sqrt 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_inv]
    exact mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne')
  have hexp : r ^ 2 - r = (r - 1) * r := by rw [Nat.sub_one_mul, sq]
  funext x
  have hrow : ∀ (σ : Equiv.Perm (Fin r)) (i : Fin r), ∏ j : Fin r,
      (if σ i = j then oneVector else plusVector) (x (i, j)) =
        ((x (i, σ i) : ℕ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (r - 1) := by
    intro σ i
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ i)), ite_eq_left rfl, oneVector_eq_val]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    intro j hj
    rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm, plusVector]
  have hprod : ∀ σ : Equiv.Perm (Fin r), ∏ p : Fin r × Fin r,
      (if σ p.1 = p.2 then oneVector else plusVector) (x p) =
        (∏ i, ((x (i, σ i) : ℕ) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ((r - 1) * r) := by
    intro σ
    rw [Fintype.prod_prod_type]
    calc ∏ i, ∏ j, (if σ (i, j).1 = (i, j).2 then oneVector else plusVector) (x (i, j))
        = ∏ i, (((x (i, σ i) : ℕ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (r - 1)) :=
          Finset.prod_congr rfl fun i _ => hrow σ i
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← pow_mul]
  simp only [Pi.smul_apply, smul_eq_mul, permutationProductState, Finset.sum_apply,
    productVector]
  rw [Finset.mul_sum, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hprod σ, Units.smul_def, zsmul_eq_mul, hexp]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have hc : (Real.sqrt 2 : ℂ) ^ ((r - 1) * r) *
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ((r - 1) * r) = 1 := by
    rw [← mul_pow, hs, one_pow]
  linear_combination (-(((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, ((x (i, σ i) : ℕ) : ℂ))) * hc

theorem card_compl_eq_sub {n : ℕ} (A : Finset (Fin n)) : (Aᶜ.card : ℝ) = n - A.card := by
  have h := Finset.card_add_card_compl A
  rw [Fintype.card_fin] at h
  have h' : ((A.card + Aᶜ.card : ℕ) : ℝ) = n := by exact_mod_cast h
  push_cast at h'
  linarith

theorem cor_entropy_le_of_sum_min (n d K : ℕ) (D : Fin n → ℕ)
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (u : Fin K → ∀ i, Fin (D i) → ℂ) :
    (∀ A : Finset (Fin n), vonNeumannEntropy (reducedState ψ A) ≤ 1 + Real.logb 2 K +
      euclideanNorm (ψ - ∑ k, productVector (u k)) ^ 2 *
        (min (A.card : ℝ) (n - A.card) * Real.logb 2 d)) ∧
    averageEntanglementEntropy ψ ≤ 1 + Real.logb 2 K +
      euclideanNorm (ψ - ∑ k, productVector (u k)) ^ 2 * Real.logb 2 d *
        ((∑ A : Finset (Fin n), min (A.card : ℝ) (n - A.card)) / 2 ^ n) := by
  obtain ⟨hA, -⟩ := cor_entropy_le_of_sum_card n d K D hD ψ hψ u
  have hmin : ∀ A : Finset (Fin n), vonNeumannEntropy (reducedState ψ A) ≤ 1 + Real.logb 2 K +
      euclideanNorm (ψ - ∑ k, productVector (u k)) ^ 2 *
        (min (A.card : ℝ) (n - A.card) * Real.logb 2 d) := fun A => by
    have h1 := hA A
    have h2 := hA Aᶜ
    rw [vonNeumannEntropy_reducedState_compl, card_compl_eq_sub] at h2
    rcases le_total (A.card : ℝ) (n - A.card) with h | h
    · rw [min_eq_left h]
      exact h1
    · rw [min_eq_right h]
      exact h2
  refine ⟨hmin, ?_⟩
  set ε := euclideanNorm (ψ - ∑ k, productVector (u k))
  set S := ∑ A : Finset (Fin n), min (A.card : ℝ) (n - A.card)
  rw [averageEntanglementEntropy, Fintype.card_fin, div_le_iff₀ (by positivity)]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hinv : (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ = 1 := mul_inv_cancel₀ h2
  calc ∑ A : Finset (Fin n), vonNeumannEntropy (reducedState ψ A)
      ≤ ∑ A : Finset (Fin n), ((1 + Real.logb 2 K) +
          ε ^ 2 * Real.logb 2 d * min (A.card : ℝ) (n - A.card)) :=
        Finset.sum_le_sum fun A _ => by have := hmin A; linarith
    _ = ∑ _A : Finset (Fin n), (1 + Real.logb 2 K) + ε ^ 2 * Real.logb 2 d * S := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, div_eq_mul_inv]
        push_cast
        linear_combination (-(ε ^ 2 * Real.logb 2 d * S)) * hinv

theorem disjSum_compl {n : ℕ} (I J : Finset (Fin n)) : (I.disjSum J)ᶜ = Iᶜ.disjSum Jᶜ := by
  ext x
  cases x <;> simp

theorem iInf_vonNeumannEntropy_choiVector_compl {n q : ℕ}
    (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) (I : Finset (Fin n)) :
    ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
      (Iᶜ.disjSum J)) = ⨅ J : Finset (Fin n), vonNeumannEntropy
        (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J)) := by
  refine (compl_involutive.surjective.iInf_comp (fun J : Finset (Fin n) => vonNeumannEntropy
    (reducedState (D := fun _ => q) (choiVector U) (Iᶜ.disjSum J)))).symm.trans
      (iInf_congr fun J => ?_)
  show vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (Iᶜ.disjSum Jᶜ)) =
    vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))
  rw [← disjSum_compl, vonNeumannEntropy_reducedState_compl]

theorem cor_choi_entropy_le_min {n q M : ℕ} (hq : 0 < q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin q) ℂ) (π : Equiv.Perm (Fin n)) (c : Fin M → ℂ)
    (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ) :
    (∑ I : Finset (Fin n), ⨅ J : Finset (Fin n), vonNeumannEntropy
      (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))) / 2 ^ n ≤
        1 + Real.logb 2 M + (frobeniusNorm (U - permutationOperator π *
          ∑ a, c a • productOperator (V a)) / Real.sqrt (q ^ n)) ^ 2 * Real.logb 2 q *
            ((∑ I : Finset (Fin n), 2 * min (I.card : ℝ) (n - I.card)) / 2 ^ n) := by
  have hmin : ∀ I : Finset (Fin n), ⨅ J : Finset (Fin n), vonNeumannEntropy
      (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J)) ≤ 1 + Real.logb 2 M +
        (frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
          Real.sqrt (q ^ n)) ^ 2 * (2 * min (I.card : ℝ) (n - I.card) * Real.logb 2 q) :=
    fun I => by
      have h1 := iInf_vonNeumannEntropy_choiVector_le_card hq hU π c V I
      have h2 := iInf_vonNeumannEntropy_choiVector_le_card hq hU π c V Iᶜ
      rw [iInf_vonNeumannEntropy_choiVector_compl, card_compl_eq_sub] at h2
      rcases le_total (I.card : ℝ) (n - I.card) with h | h
      · rw [min_eq_left h]
        exact h1
      · rw [min_eq_right h]
        exact h2
  set ε := frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
    Real.sqrt (q ^ n)
  set S := ∑ I : Finset (Fin n), 2 * min (I.card : ℝ) (n - I.card)
  rw [div_le_iff₀ (by positivity)]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hinv : (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ = 1 := mul_inv_cancel₀ h2
  calc _ ≤ ∑ I : Finset (Fin n), ((1 + Real.logb 2 M) +
          ε ^ 2 * Real.logb 2 q * (2 * min (I.card : ℝ) (n - I.card))) :=
        Finset.sum_le_sum fun I _ => by have := hmin I; linarith
    _ = ∑ _I : Finset (Fin n), (1 + Real.logb 2 M) + ε ^ 2 * Real.logb 2 q * S := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, div_eq_mul_inv]
        push_cast
        linear_combination (-(ε ^ 2 * Real.logb 2 q * S)) * hinv

theorem cor_threshold_coefficient_sharp (c : ℝ) (hc : c < 1) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∃ (N : ℕ) (p : Fin N → ℝ), (∀ x, 0 ≤ p x) ∧
      ∑ x, p x = 1 ∧
      ∑ x ∈ Finset.univ.filter (fun x => ¬ (2 : ℝ) ^ (-t) ≤ p x), p x = 1 ∧
      c * shannonEntropy p / t < 1 := by
  have h1c : 0 < 1 - c := by linarith
  refine ⟨1 / (1 - c), div_pos one_pos h1c, fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (div_pos one_pos h1c) ht
  have hct : c < t * (1 - c) := by
    have : 1 ≤ t * (1 - c) := by rwa [div_le_iff₀ h1c] at ht
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊(2 : ℝ) ^ t⌋₊ + 1 := ⟨_, rfl⟩
  have hfl : (⌊(2 : ℝ) ^ t⌋₊ : ℝ) ≤ 2 ^ t := Nat.floor_le (by positivity)
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌊(2 : ℝ) ^ t⌋₊]
  have hN0 : (0 : ℝ) < N := by linarith
  have hNgt : (2 : ℝ) ^ t < N := by
    rw [hN]
    push_cast
    exact Nat.lt_floor_add_one _
  have hNle : (N : ℝ) ≤ 2 ^ (t + 1) := by
    have h1 : (1 : ℝ) ≤ 2 ^ t := Real.one_le_rpow (by norm_num) ht0.le
    rw [Real.rpow_add (by norm_num), Real.rpow_one, hN]
    push_cast
    linarith
  refine ⟨N, fun _ => 1 / N, fun _ => by positivity, ?_, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hN0.ne']
  · have hlt : ∀ x : Fin N, ¬ (2 : ℝ) ^ (-t) ≤ 1 / N := fun _ => by
      rw [not_le, Real.rpow_neg (by norm_num), one_div]
      exact (inv_lt_inv₀ hN0 (by positivity)).mpr hNgt
    rw [Finset.filter_true_of_mem fun x _ => hlt x, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hN0.ne']
  · have hH : shannonEntropy (fun _ : Fin N => 1 / (N : ℝ)) = Real.logb 2 N := by
      rw [shannonEntropy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.negMulLog, one_div, Real.log_inv, Real.logb, neg_mul_neg, ← mul_div_assoc,
        ← mul_assoc, mul_inv_cancel₀ hN0.ne', one_mul]
    have hlog : Real.logb 2 N ≤ t + 1 := by
      calc Real.logb 2 N ≤ Real.logb 2 ((2 : ℝ) ^ (t + 1)) :=
            Real.logb_le_logb_of_le (by norm_num) hN0 hNle
        _ = t + 1 := Real.logb_rpow (by norm_num) (by norm_num)
    have hlog0 : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) hN1
    rw [hH, div_lt_one ht0]
    rcases le_or_gt c 0 with hc0 | hc0
    · nlinarith [mul_le_mul_of_nonpos_left hlog0 hc0]
    · nlinarith [mul_le_mul_of_nonneg_left hlog hc0.le]

theorem trace_vecMulVec_star_self {κ : Type*} [Fintype κ] (v : κ → ℂ) :
    (vecMulVec v (star v)).trace = star v ⬝ᵥ v := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem conjTranspose_sum_smul_vecMulVec {κ : Type*} [Fintype κ] (V : κ → κ → ℂ)
    (w : κ → ℝ) :
    (∑ x, w x • vecMulVec (V x) (star (V x)))ᴴ = ∑ x, w x • vecMulVec (V x) (star (V x)) := by
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_smul, star_trivial, (isHermitian_vecMulVec_star (V x)).eq]

theorem trace_sum_smul_vecMulVec {κ : Type*} [Fintype κ] (V : κ → κ → ℂ)
    (hV : ∀ x, star (V x) ⬝ᵥ V x = 1) (w : κ → ℝ) :
    (∑ x, w x • vecMulVec (V x) (star (V x))).trace = ((∑ x, w x : ℝ) : ℂ) := by
  rw [Matrix.trace_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.trace_smul, trace_vecMulVec_star_self, hV x, Complex.real_smul, mul_one]

theorem mul_conjTranspose_sum_smul_vecMulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : κ → κ → ℂ) (hV : ∀ x y, star (V x) ⬝ᵥ V y = if x = y then 1 else 0) (w : κ → ℝ) :
    (∑ x, w x • vecMulVec (V x) (star (V x))) * (∑ x, w x • vecMulVec (V x) (star (V x)))ᴴ =
      ∑ x, (w x ^ 2) • vecMulVec (V x) (star (V x)) := by
  rw [conjTranspose_sum_smul_vecMulVec, ← sq, pow_sum_smul_vecMulVec V hV w 2]

theorem frobeniusNorm_sq_sum_smul_vecMulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : κ → κ → ℂ) (hV : ∀ x y, star (V x) ⬝ᵥ V y = if x = y then 1 else 0) (w : κ → ℝ) :
    frobeniusNorm (∑ x, w x • vecMulVec (V x) (star (V x))) ^ 2 = ∑ x, w x ^ 2 := by
  rw [frobeniusNorm_sq_eq_re_trace, conjTranspose_sum_smul_vecMulVec, ← sq,
    pow_sum_smul_vecMulVec V hV w 2,
    trace_sum_smul_vecMulVec V (fun x => by rw [hV x x, ite_eq_left rfl]), Complex.ofReal_re]

theorem vonNeumannEntropy_sum_smul_vecMulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : κ → κ → ℂ) (hV : ∀ x y, star (V x) ⬝ᵥ V y = if x = y then 1 else 0) (p : κ → ℝ) :
    vonNeumannEntropy (∑ x, p x • vecMulVec (V x) (star (V x))) = shannonEntropy p := by
  have hω : (∑ x, p x • vecMulVec (V x) (star (V x))).IsHermitian :=
    conjTranspose_sum_smul_vecMulVec V p
  rw [vonNeumannEntropy_eq hω]
  refine (sum_eigenvalues_eq_re_trace hω (fun t => Real.negMulLog t / Real.log 2)).trans ?_
  rw [cfc_sum_smul_vecMulVec V hV p hω,
    trace_sum_smul_vecMulVec V (fun x => by rw [hV x x, ite_eq_left rfl]), Complex.ofReal_re,
    shannonEntropy]

noncomputable def halfUniform (m : ℕ) (x : Fin (m + 1)) : ℝ :=
  if x = 0 then 1 / 2 else 1 / (2 * m)

theorem halfUniform_zero (m : ℕ) : halfUniform m 0 = 1 / 2 := by
  simp [halfUniform]

theorem halfUniform_succ {m : ℕ} (i : Fin m) : halfUniform m i.succ = 1 / (2 * m) := by
  simp [halfUniform, Fin.succ_ne_zero]

theorem halfUniform_nonneg (m : ℕ) (x : Fin (m + 1)) : 0 ≤ halfUniform m x := by
  unfold halfUniform
  split_ifs <;> positivity

theorem sum_halfUniform {m : ℕ} (hm : 0 < m) : ∑ x, halfUniform m x = 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Fin.sum_univ_succ, halfUniform_zero]
  simp only [halfUniform_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, mul_comm 2 (m : ℝ), div_mul_eq_div_div, div_self hm0.ne']
  norm_num

theorem sum_negMulLog_halfUniform {m : ℕ} (hm : 0 < m) :
    ∑ x, Real.negMulLog (halfUniform m x) = Real.log 2 + Real.log m / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Fin.sum_univ_succ, halfUniform_zero]
  simp only [halfUniform_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : Real.negMulLog (1 / 2) = Real.log 2 / 2 := by
    rw [Real.negMulLog, one_div, Real.log_inv, neg_mul_neg, div_eq_inv_mul]
  have h2 : Real.negMulLog (1 / (2 * m)) = (Real.log 2 + Real.log m) / (2 * m) := by
    rw [Real.negMulLog, one_div, Real.log_inv, Real.log_mul two_ne_zero hm0.ne', neg_mul_neg,
      div_eq_inv_mul]
  have h3 : (m : ℝ) * ((Real.log 2 + Real.log m) / (2 * m)) = (Real.log 2 + Real.log m) / 2 := by
    rw [mul_div_assoc', mul_comm 2 (m : ℝ), mul_div_mul_left _ _ hm0.ne']
  rw [h1, h2, h3]
  ring

theorem sum_sq_sqrt_halfUniform {m : ℕ} (hm : 0 < m) :
    ∑ x : Fin (m + 1), (if x = 0 then 0 else Real.sqrt (halfUniform m x)) ^ 2 = 1 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Fin.sum_univ_succ, ite_eq_left rfl]
  simp only [Fin.succ_ne_zero, ↓reduceIte, halfUniform_succ]
  rw [Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div, mul_comm 2 (m : ℝ), div_mul_eq_div_div, div_self hm0.ne']
  norm_num

theorem cor_rank_entropy_additive_constant (c : ℝ) (hc : c < 1) :
    ∃ (D : ℕ) (M N : Matrix (Fin D) (Fin D) ℂ), (M * Mᴴ).trace = 1 ∧ N.rank ≤ 1 ∧
      frobeniusNorm (M - N) ^ 2 = 1 / 2 ∧
      vonNeumannEntropy (M * Mᴴ) = 1 + Real.logb 2 ((D : ℝ) - 1) / 2 ∧
      Real.logb 2 1 + frobeniusNorm (M - N) ^ 2 * Real.logb 2 D + c <
        vonNeumannEntropy (M * Mᴴ) := by
  have h1c : 0 < 1 - c := by linarith
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌈1 / (1 - c)⌉₊ + 1 := ⟨_, rfl⟩
  have hm : 0 < m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmc : 1 / (1 - c) < m := by
    rw [hmdef]
    push_cast
    linarith [Nat.le_ceil (1 / (1 - c))]
  let V : Fin (m + 1) → Fin (m + 1) → ℂ := fun x a => if a = x then 1 else 0
  have hV : ∀ x y, star (V x) ⬝ᵥ V y = if x = y then 1 else 0 := fun x y =>
    star_indicator_dotProduct x (V y)
  let w : Fin (m + 1) → ℝ := fun x => if x = 0 then Real.sqrt (halfUniform m x) else 0
  let w' : Fin (m + 1) → ℝ := fun x => if x = 0 then 0 else Real.sqrt (halfUniform m x)
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      M = ∑ x, Real.sqrt (halfUniform m x) • vecMulVec (V x) (star (V x)) := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      N = ∑ x, w x • vecMulVec (V x) (star (V x)) := ⟨_, rfl⟩
  have hMM : M * Mᴴ = ∑ x, halfUniform m x • vecMulVec (V x) (star (V x)) := by
    rw [hMdef, mul_conjTranspose_sum_smul_vecMulVec V hV]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.sq_sqrt (halfUniform_nonneg m x)]
  have hMN : M - N = ∑ x, w' x • vecMulVec (V x) (star (V x)) := by
    rw [hMdef, hNdef, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sub_smul]
    congr 1
    by_cases hx : x = 0 <;> simp [w, w', hx]
  have hN : N = vecMulVec (fun a => (Real.sqrt (halfUniform m 0) : ℂ) * V 0 a) (star (V 0)) := by
    rw [hNdef, Finset.sum_eq_single 0 (fun x _ hx => by simp [w, hx])
      (fun h => absurd (Finset.mem_univ 0) h)]
    ext a b
    simp [w, vecMulVec_apply, Complex.real_smul, mul_assoc]
  have hfrob : frobeniusNorm (M - N) ^ 2 = 1 / 2 := by
    rw [hMN, frobeniusNorm_sq_sum_smul_vecMulVec V hV]
    exact sum_sq_sqrt_halfUniform hm
  have hS : vonNeumannEntropy (M * Mᴴ) = 1 + Real.logb 2 (((m + 1 : ℕ) : ℝ) - 1) / 2 := by
    rw [hMM, vonNeumannEntropy_sum_smul_vecMulVec V hV, shannonEntropy, ← Finset.sum_div,
      sum_negMulLog_halfUniform hm, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      Real.logb]
    have hl := Real.log_pos one_lt_two
    rw [add_div, div_self hl.ne', div_right_comm]
  refine ⟨m + 1, M, N, ?_, ?_, hfrob, hS, ?_⟩
  · rw [hMM, trace_sum_smul_vecMulVec V (fun x => by rw [hV x x, ite_eq_left rfl]),
      sum_halfUniform hm, Complex.ofReal_one]
  · rw [hN]
    exact Matrix.rank_vecMulVec_le _ _
  · rw [hfrob, hS, Real.logb_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.logb,
      Real.logb]
    have hl := Real.log_pos one_lt_two
    have hl2 := Real.log_two_gt_d9
    have hdiff : Real.log ((m : ℝ) + 1) - Real.log m ≤ 1 / m := by
      rw [← Real.log_div (by positivity : ((m : ℝ) + 1) ≠ 0) hm0.ne']
      have h := Real.log_le_sub_one_of_pos
        (div_pos (by positivity) hm0 : (0 : ℝ) < ((m : ℝ) + 1) / m)
      have e : ((m : ℝ) + 1) / m - 1 = 1 / m := by
        rw [add_div, div_self hm0.ne']
        ring
      linarith
    have h1m : 1 / (m : ℝ) < 1 - c := by
      rw [div_lt_iff₀ hm0]
      rw [div_lt_iff₀ h1c] at hmc
      linarith
    have hkey : (Real.log ((m : ℝ) + 1) - Real.log m) / Real.log 2 < 2 * (1 - c) := by
      rw [div_lt_iff₀ hl]
      have h3 : (1 - c) * 1 < (1 - c) * (2 * Real.log 2) :=
        mul_lt_mul_of_pos_left (by linarith) h1c
      linarith
    rw [sub_div] at hkey
    linarith

theorem vonNeumannEntropy_le_of_rank_binEntropy {κ κ' : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] (M N : Matrix κ κ' ℂ) (hM : (M * Mᴴ).trace = 1) {R : ℕ} (hN : N.rank ≤ R) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ frobeniusNorm (M - N) ^ 2 ∧
      vonNeumannEntropy (M * Mᴴ) ≤ Real.binEntropy p / Real.log 2 +
        (1 - p) * Real.logb 2 R + p * Real.logb 2 ((Fintype.card κ : ℝ) - R) := by
  classical
  have hNN := isHermitian_mul_conjTranspose_self N
  have hUU : (hNN.eigenvectorUnitary : Matrix κ κ ℂ) * (hNN.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ =
      1 := eigenvectorUnitary_mul_conjTranspose hNN
  obtain ⟨U, hU⟩ : ∃ U, U = (hNN.eigenvectorUnitary : Matrix κ κ ℂ) := ⟨_, rfl⟩
  rw [← hU] at hUU
  have hWW : (Uᴴ * M)ᴴ * (Uᴴ * M) = Mᴴ * M := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      hUU, Matrix.one_mul]
  have hS : vonNeumannEntropy (M * Mᴴ) = vonNeumannEntropy ((Uᴴ * M) * (Uᴴ * M)ᴴ) := by
    rw [vonNeumannEntropy_mul_conjTranspose_comm M,
      vonNeumannEntropy_mul_conjTranspose_comm (Uᴴ * M), hWW]
  have hX := posSemidef_self_mul_conjTranspose (Uᴴ * M)
  have hdiag := sum_negMulLog_eigenvalues_le hX
  have hq : ∀ j, (((Uᴴ * M) * (Uᴴ * M)ᴴ) j j).re = ∑ w, ‖(Uᴴ * M) j w‖ ^ 2 :=
    re_mul_conjTranspose_apply _
  simp only [hq] at hdiag
  set q : κ → ℝ := fun j => ∑ w, ‖(Uᴴ * M) j w‖ ^ 2
  have hq0 : ∀ j, 0 ≤ q j := fun j => Finset.sum_nonneg fun w _ => sq_nonneg _
  have hq1 : ∑ j, q j = 1 := by
    have h := frobeniusNorm_sq_eq_re_trace (Uᴴ * M)
    rw [frobeniusNorm_sq, hWW, trace_mul_comm, hM, Complex.one_re] at h
    exact h
  set T := Finset.univ.filter (fun j => hNN.eigenvalues j ≠ 0) with hTdef
  have hT : T.card ≤ R := by
    have h := hNN.rank_eq_card_non_zero_eigs
    rw [rank_self_mul_conjTranspose, Fintype.card_subtype] at h
    rw [hTdef, ← h]
    exact hN
  have hzero : ∀ j ∉ T, ∀ w, (Uᴴ * N) j w = 0 := by
    intro j hj w
    have hν : hNN.eigenvalues j = 0 := by
      simpa [hTdef] using hj
    have hd := congrFun (congrFun (conjTranspose_mul_mul_eigenvectorUnitary hNN) j) j
    rw [← hU, diagonal_apply_eq, hν, Complex.ofReal_zero] at hd
    have hr := re_mul_conjTranspose_apply (Uᴴ * N) j
    have e : (Uᴴ * N) * (Uᴴ * N)ᴴ = Uᴴ * (N * Nᴴ) * U := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e, hd, Complex.zero_re] at hr
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg ‖(Uᴴ * N) j w‖)).mp
      hr.symm w (Finset.mem_univ w)
    simpa using h0
  have htail : ∑ j ∈ Finset.univ.filter (fun j => ¬ hNN.eigenvalues j ≠ 0), q j ≤
      frobeniusNorm (M - N) ^ 2 := by
    rw [← frobeniusNorm_sq_conjTranspose_mul hUU (M - N), frobeniusNorm_sq]
    calc ∑ j ∈ Finset.univ.filter (fun j => ¬ hNN.eigenvalues j ≠ 0), q j
        = ∑ j ∈ Finset.univ.filter (fun j => ¬ hNN.eigenvalues j ≠ 0),
            ∑ w, ‖(Uᴴ * (M - N)) j w‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun w _ => ?_
          have hjT : j ∉ T := by
            rw [hTdef, Finset.mem_filter]
            exact fun h => (Finset.mem_filter.mp hj).2 h.2
          rw [Matrix.mul_sub, Matrix.sub_apply, hzero j hjT w, sub_zero]
      _ ≤ ∑ j, ∑ w, ‖(Uᴴ * (M - N)) j w‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ => Finset.sum_nonneg fun w _ => sq_nonneg _
  obtain ⟨S, hTS, hScard⟩ := Finset.exists_superset_card_eq (s := T)
    (n := min R (Fintype.card κ)) (le_min hT (Finset.card_le_univ T)) (min_le_right _ _)
  set Q₂ := ∑ j ∈ Sᶜ, q j with hQ₂
  have hQ₂0 : 0 ≤ Q₂ := Finset.sum_nonneg fun j _ => hq0 j
  have hQ₂le : Q₂ ≤ frobeniusNorm (M - N) ^ 2 := by
    refine le_trans ?_ htail
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hq0 j
    intro j hj
    rw [Finset.mem_compl] at hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, fun h => hj (hTS ?_)⟩
    rw [hTdef, Finset.mem_filter]
    exact ⟨Finset.mem_univ j, h⟩
  have hsplit := Finset.sum_add_sum_compl S (fun j => Real.negMulLog (q j))
  have hsplit1 := Finset.sum_add_sum_compl S q
  rw [hq1, ← hQ₂] at hsplit1
  have hQ₁ : ∑ j ∈ S, q j = 1 - Q₂ := by linarith
  have hg1 := sum_negMulLog_le_of_subset S q fun j _ => hq0 j
  have hg2 := sum_negMulLog_le_of_subset Sᶜ q fun j _ => hq0 j
  rw [hQ₁] at hg1
  rw [← hQ₂] at hg2
  have hQ₂1 : Q₂ ≤ 1 := by linarith [Finset.sum_nonneg fun j (_ : j ∈ S) => hq0 j]
  have hSR : S.card ≤ R := by
    rw [hScard]
    exact min_le_left _ _
  have hlogS : Real.log S.card ≤ Real.log R := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hSR)
  have hlast : Q₂ * Real.log Sᶜ.card = Q₂ * Real.log ((Fintype.card κ : ℝ) - R) := by
    rcases le_or_gt R (Fintype.card κ) with h | h
    · rw [min_eq_left h] at hScard
      have hc : Sᶜ.card = Fintype.card κ - R := by rw [Finset.card_compl, hScard]
      rw [hc, Nat.cast_sub h]
    · rw [min_eq_right h.le] at hScard
      have hSu : S = Finset.univ := Finset.eq_univ_of_card S hScard
      have h0 : Q₂ = 0 := by rw [hQ₂, hSu, Finset.compl_univ, Finset.sum_empty]
      rw [h0, zero_mul, zero_mul]
  have hsum : ∑ j, Real.negMulLog (q j) ≤ Real.binEntropy Q₂ + (1 - Q₂) * Real.log R +
      Q₂ * Real.log ((Fintype.card κ : ℝ) - R) := by
    rw [← hsplit, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← hlast]
    have h := mul_le_mul_of_nonneg_left hlogS (by linarith : (0 : ℝ) ≤ 1 - Q₂)
    linarith
  refine ⟨Q₂, hQ₂0, hQ₂le, ?_⟩
  have hl := Real.log_pos one_lt_two
  rw [hS, vonNeumannEntropy_eq hX.1, ← Finset.sum_div, Real.logb, Real.logb, div_le_iff₀ hl]
  have e : (Real.binEntropy Q₂ / Real.log 2 + (1 - Q₂) * (Real.log R / Real.log 2) +
      Q₂ * (Real.log ((Fintype.card κ : ℝ) - R) / Real.log 2)) * Real.log 2 =
      Real.binEntropy Q₂ + (1 - Q₂) * Real.log R + Q₂ * Real.log ((Fintype.card κ : ℝ) - R) := by
    rw [add_mul, add_mul, div_mul_cancel₀ _ hl.ne', mul_assoc, div_mul_cancel₀ _ hl.ne',
      mul_assoc, div_mul_cancel₀ _ hl.ne']
  rw [e]
  exact hdiag.trans hsum

theorem cor_entropy_le_of_sum_min_trivial (n d K : ℕ) (D : Fin n → ℕ)
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (u : Fin K → ∀ i, Fin (D i) → ℂ) :
    (∀ A : Finset (Fin n), vonNeumannEntropy (reducedState ψ A) ≤
      min (A.card : ℝ) (n - A.card) * Real.logb 2 d) ∧
    averageEntanglementEntropy ψ ≤ Real.logb 2 d *
      ((∑ A : Finset (Fin n), min (A.card : ℝ) (n - A.card)) / 2 ^ n) ∧
    (1 ≤ euclideanNorm (ψ - ∑ k, productVector (u k)) →
      (∀ A : Finset (Fin n), min (A.card : ℝ) (n - A.card) * Real.logb 2 d ≤
        1 + Real.logb 2 K + euclideanNorm (ψ - ∑ k, productVector (u k)) ^ 2 *
          (min (A.card : ℝ) (n - A.card) * Real.logb 2 d)) ∧
      Real.logb 2 d * ((∑ A : Finset (Fin n), min (A.card : ℝ) (n - A.card)) / 2 ^ n) ≤
        1 + Real.logb 2 K + euclideanNorm (ψ - ∑ k, productVector (u k)) ^ 2 * Real.logb 2 d *
          ((∑ A : Finset (Fin n), min (A.card : ℝ) (n - A.card)) / 2 ^ n)) := by
  have hd : 0 ≤ Real.logb 2 d :=
    div_nonneg (Real.log_natCast_nonneg d) (Real.log_nonneg one_le_two)
  have hA : ∀ A : Finset (Fin n),
      vonNeumannEntropy (reducedState ψ A) ≤ A.card * Real.logb 2 d := fun A => by
    have h := vonNeumannEntropy_le_logb_rank (posSemidef_reducedState ψ A)
      ((trace_reducedState ψ A).trans hψ) (Matrix.rank_le_card_width _)
    exact h.trans (logb_card_le_card hD A)
  have hmin : ∀ A : Finset (Fin n), vonNeumannEntropy (reducedState ψ A) ≤
      min (A.card : ℝ) (n - A.card) * Real.logb 2 d := fun A => by
    have h1 := hA A
    have h2 := hA Aᶜ
    rw [vonNeumannEntropy_reducedState_compl, card_compl_eq_sub] at h2
    rcases le_total (A.card : ℝ) (n - A.card) with h | h
    · rw [min_eq_left h]
      exact h1
    · rw [min_eq_right h]
      exact h2
  have hm0 : ∀ A : Finset (Fin n), 0 ≤ min (A.card : ℝ) (n - A.card) := fun A => by
    have hle1 : A.card ≤ n := by simpa using Finset.card_le_univ A
    have hle : (A.card : ℝ) ≤ n := by exact_mod_cast hle1
    exact le_min (Nat.cast_nonneg _) (by linarith)
  have hS : 0 ≤ (∑ A : Finset (Fin n), min (A.card : ℝ) (n - A.card)) / 2 ^ n :=
    div_nonneg (Finset.sum_nonneg fun A _ => hm0 A) (by positivity)
  refine ⟨hmin, ?_, fun hε => ?_⟩
  · rw [averageEntanglementEntropy, Fintype.card_fin, div_le_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    calc ∑ A : Finset (Fin n), vonNeumannEntropy (reducedState ψ A)
        ≤ ∑ A : Finset (Fin n), Real.logb 2 d * min (A.card : ℝ) (n - A.card) :=
          Finset.sum_le_sum fun A _ => by have := hmin A; linarith
      _ = Real.logb 2 d * ((∑ A : Finset (Fin n), min (A.card : ℝ) (n - A.card)) / 2 ^ n) *
          2 ^ n := by
          rw [← Finset.mul_sum, mul_assoc, div_mul_cancel₀ _ h2]
  · set ε := euclideanNorm (ψ - ∑ k, productVector (u k))
    have hε2 : 1 ≤ ε ^ 2 := one_le_pow₀ hε
    have hmul : ∀ x : ℝ, 0 ≤ x → x ≤ 1 + Real.logb 2 K + ε ^ 2 * x := fun x hx => by
      have := mul_le_mul_of_nonneg_right hε2 hx
      have hK : 0 ≤ Real.logb 2 K :=
        div_nonneg (Real.log_natCast_nonneg K) (Real.log_nonneg one_le_two)
      linarith
    refine ⟨fun A => hmul _ (mul_nonneg (hm0 A) hd), ?_⟩
    have := hmul _ (mul_nonneg hd hS)
    linarith

theorem cor_choi_entropy_le_min_trivial {n q M : ℕ} (hq : 0 < q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin q) ℂ) (π : Equiv.Perm (Fin n)) (c : Fin M → ℂ)
    (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ) :
    (∀ I : Finset (Fin n), ⨅ J : Finset (Fin n), vonNeumannEntropy
      (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J)) ≤
        min (I.card : ℝ) (n - I.card) * Real.logb 2 q) ∧
    (∑ I : Finset (Fin n), ⨅ J : Finset (Fin n), vonNeumannEntropy
      (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))) / 2 ^ n ≤
        Real.logb 2 q * ((∑ I : Finset (Fin n), min (I.card : ℝ) (n - I.card)) / 2 ^ n) ∧
    (1 / Real.sqrt 2 ≤ frobeniusNorm (U - permutationOperator π *
        ∑ a, c a • productOperator (V a)) / Real.sqrt (q ^ n) →
      (∀ I : Finset (Fin n), min (I.card : ℝ) (n - I.card) * Real.logb 2 q ≤
        1 + Real.logb 2 M + (frobeniusNorm (U - permutationOperator π *
          ∑ a, c a • productOperator (V a)) / Real.sqrt (q ^ n)) ^ 2 *
            (2 * I.card * Real.logb 2 q)) ∧
      Real.logb 2 q * ((∑ I : Finset (Fin n), min (I.card : ℝ) (n - I.card)) / 2 ^ n) ≤
        1 + Real.logb 2 M + (frobeniusNorm (U - permutationOperator π *
          ∑ a, c a • productOperator (V a)) / Real.sqrt (q ^ n)) ^ 2 * Real.logb 2 q *
            ((∑ I : Finset (Fin n), 2 * min (I.card : ℝ) (n - I.card)) / 2 ^ n)) := by
  have hl : 0 ≤ Real.logb 2 q := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hq)
  have hM : 0 ≤ Real.logb 2 M :=
    div_nonneg (Real.log_natCast_nonneg M) (Real.log_nonneg one_le_two)
  have hcard : ∀ I : Finset (Fin n), ⨅ J : Finset (Fin n), vonNeumannEntropy
      (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J)) ≤
        I.card * Real.logb 2 q := fun I => by
    have h1 : ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q)
        (choiVector U) (I.disjSum J)) ≤ vonNeumannEntropy (reducedState (D := fun _ => q)
          (choiVector U) (I.disjSum ∅)) :=
      ciInf_le (Set.finite_range _).bddBelow _
    rwa [vonNeumannEntropy_choiVector_inputs hq hU I] at h1
  have hmin : ∀ I : Finset (Fin n), ⨅ J : Finset (Fin n), vonNeumannEntropy
      (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J)) ≤
        min (I.card : ℝ) (n - I.card) * Real.logb 2 q := fun I => by
    have h1 := hcard I
    have h2 := hcard Iᶜ
    rw [iInf_vonNeumannEntropy_choiVector_compl, card_compl_eq_sub] at h2
    rcases le_total (I.card : ℝ) (n - I.card) with h | h
    · rw [min_eq_left h]
      exact h1
    · rw [min_eq_right h]
      exact h2
  have hm0 : ∀ I : Finset (Fin n), 0 ≤ min (I.card : ℝ) (n - I.card) := fun I => by
    have hle1 : I.card ≤ n := by simpa using Finset.card_le_univ I
    have hle : (I.card : ℝ) ≤ n := by exact_mod_cast hle1
    exact le_min (Nat.cast_nonneg _) (by linarith)
  have hS : 0 ≤ (∑ I : Finset (Fin n), min (I.card : ℝ) (n - I.card)) / 2 ^ n :=
    div_nonneg (Finset.sum_nonneg fun I _ => hm0 I) (by positivity)
  refine ⟨hmin, ?_, fun h => ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    calc _ ≤ ∑ I : Finset (Fin n), Real.logb 2 q * min (I.card : ℝ) (n - I.card) :=
          Finset.sum_le_sum fun I _ => by have := hmin I; linarith
      _ = Real.logb 2 q * ((∑ I : Finset (Fin n), min (I.card : ℝ) (n - I.card)) / 2 ^ n) *
          2 ^ n := by
          rw [← Finset.mul_sum, mul_assoc, div_mul_cancel₀ _ h2]
  · set ε := frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
      Real.sqrt (q ^ n)
    have hε : 1 / 2 ≤ ε ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at this
    refine ⟨fun I => ?_, ?_⟩
    · have h3 := mul_le_mul_of_nonneg_right hε
        (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg I.card)) hl)
      have h4 := mul_le_mul_of_nonneg_right (min_le_left (I.card : ℝ) (n - I.card)) hl
      linarith
    · rw [← Finset.mul_sum, mul_div_assoc]
      have h3 := mul_le_mul_of_nonneg_right hε (mul_nonneg hl (mul_nonneg zero_le_two hS))
      linarith

theorem cor_cut_entropy_general_trivial {r K n : ℕ} (hK : 0 < K) (hn : K * (r * r) + K = n)
    (hK3 : (K : ℝ) ^ 3 ≤ ((r : ℝ) + 1) ^ 12 + 1) (A : Finset (Fin n)) :
    vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector (determinantUnitary hn))
      (A.disjSum A)) ≤ 2 * A.card ∧
    (2 * A.card : ℝ) ≤ 2 * n ∧
    (2 * n : ℝ) ≤ 2 * ((r : ℝ) ^ 2 + 1) *
      ((((r : ℝ) + 1) ^ 12 + 1) / (K : ℝ) ^ 2 + 3 * ((r : ℝ) + 1) ^ 4 / K) ∧
    (2 * n : ℝ) ≤ 1 + Real.logb 2 ((1 + K * (((2 * r).choose r : ℕ) : ℝ) ^ 2) * K *
        (((2 * r).choose r : ℕ) : ℝ)) +
      2 * ((r : ℝ) ^ 2 + 1) *
        ((((r : ℝ) + 1) ^ 12 + 1) / (K : ℝ) ^ 2 + 3 * ((r : ℝ) + 1) ^ 4 / K) := by
  have hS := vonNeumannEntropy_reducedState_le_card_two (choiVector (determinantUnitary hn))
    (choiVector_norm two_pos (determinantUnitary_mem_unitaryGroup hn)) (A.disjSum A)
  rw [Finset.card_disjSum] at hS
  push_cast at hS
  have hA : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hA' : (A.card : ℝ) ≤ n := by exact_mod_cast hA
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hn' : (n : ℝ) = K * ((r : ℝ) ^ 2 + 1) := by
    rw [← hn]
    push_cast
    ring
  have h1 : (K : ℝ) ≤ (((r : ℝ) + 1) ^ 12 + 1) / (K : ℝ) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hK0 2)]
    have e : (K : ℝ) * (K : ℝ) ^ 2 = (K : ℝ) ^ 3 := by ring
    linarith
  have h2 : 0 ≤ 3 * ((r : ℝ) + 1) ^ 4 / K := by positivity
  have h3 : (2 * n : ℝ) ≤ 2 * ((r : ℝ) ^ 2 + 1) *
      ((((r : ℝ) + 1) ^ 12 + 1) / (K : ℝ) ^ 2 + 3 * ((r : ℝ) + 1) ^ 4 / K) := by
    rw [hn']
    have h4 := mul_le_mul_of_nonneg_left
      (by linarith : (K : ℝ) ≤ (((r : ℝ) + 1) ^ 12 + 1) / (K : ℝ) ^ 2 +
        3 * ((r : ℝ) + 1) ^ 4 / K)
      (by positivity : (0 : ℝ) ≤ 2 * ((r : ℝ) ^ 2 + 1))
    linarith
  have hC1 : (1 : ℝ) ≤ (((2 * r).choose r : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.choose_pos (by omega))
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hKC : (1 : ℝ) ≤ 1 + K * (((2 * r).choose r : ℕ) : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ K * (((2 * r).choose r : ℕ) : ℝ) ^ 2 := by positivity
    linarith
  have hlog := Real.logb_nonneg one_lt_two
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hKC hK1) hC1)
  exact ⟨by linarith, by linarith, h3, by linarith⟩

end P0019
