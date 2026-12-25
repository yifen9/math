module

public import P0019.Theorems

@[expose] public section

namespace P0019

open B0077 Matrix Real

theorem averageEntanglementEntropy_le_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ι → ℕ} (ψ : (∀ i, Fin (D i)) → ℂ) {b : ℝ}
    (h : ∀ A, vonNeumannEntropy (reducedState ψ A) ≤ b) : averageEntanglementEntropy ψ ≤ b := by
  rw [averageEntanglementEntropy, div_le_iff₀ (by positivity)]
  calc ∑ A : Finset ι, vonNeumannEntropy (reducedState ψ A) ≤ ∑ _A : Finset ι, b :=
        Finset.sum_le_sum fun A _ => h A
    _ = b * 2 ^ Fintype.card ι := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
        push_cast
        ring

theorem cor_qubit_basis (n : ℕ) (hn : 1 ≤ n) (D : Fin n → ℕ) (hD : ∀ i, 1 ≤ D i ∧ D i ≤ 2)
    (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ,
      (∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0) ∧
      shannonEntropy (fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) ≤
        n * (Real.binEntropy (min (1 / 2) (500 * averageEntanglementEntropy ψ / n)) /
          Real.log 2) := by
  obtain ⟨u, hu, hH⟩ := thm_product_basis_entropy n 2 hn le_rfl D hD ψ hψ
  refine ⟨u, hu, hH.trans (le_of_eq ?_)⟩
  norm_num

theorem cor_basis_regime (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (D : Fin n → ℕ)
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hE : 500 * averageEntanglementEntropy ψ / n ≤ 1 - 1 / (d : ℝ)) :
    ∃ u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ,
      (∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0) ∧
      shannonEntropy (fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) ≤
        n * Real.binEntropy (500 * averageEntanglementEntropy ψ / n) / Real.log 2 +
          500 * averageEntanglementEntropy ψ * Real.logb 2 ((d : ℝ) - 1) := by
  obtain ⟨u, hu, hH⟩ := thm_product_basis_entropy n d hn hd D hD ψ hψ
  refine ⟨u, hu, hH.trans (le_of_eq ?_)⟩
  rw [min_eq_right hE]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e : (n : ℝ) * (500 * averageEntanglementEntropy ψ / n) =
      500 * averageEntanglementEntropy ψ := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hn0
  linear_combination Real.logb 2 ((d : ℝ) - 1) * e

theorem cor_basis_bound_eq (n d : ℕ) (hd : 2 ≤ d) (E : ℝ)
    (hE : 1 - 1 / (d : ℝ) ≤ 500 * E / n) :
    1 ≤ n ∧ n * (Real.binEntropy (min (1 - 1 / (d : ℝ)) (500 * E / n)) / Real.log 2 +
      min (1 - 1 / (d : ℝ)) (500 * E / n) * Real.logb 2 ((d : ℝ) - 1)) =
        n * Real.logb 2 d := by
  refine ⟨Nat.one_le_iff_ne_zero.mpr fun hn => ?_, ?_⟩
  · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [hn, Nat.cast_zero, div_zero] at hE
    have : (1 : ℝ) / d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
    linarith
  rw [min_eq_left hE]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hd1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hlα : Real.log (1 - 1 / (d : ℝ)) = Real.log ((d : ℝ) - 1) - Real.log d := by
    rw [one_sub_div hd0, Real.log_div hd1 hd0]
  have hl1 : Real.log (1 - (1 - 1 / (d : ℝ))) = -Real.log d := by
    rw [sub_sub_cancel, one_div, Real.log_inv]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, hlα,
    hl1]
  simp only [Real.logb]
  ring

theorem cor_shannon_le (n d : ℕ) (D : Fin n → ℕ) (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d)
    (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ)
    (hu : ∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0) :
    shannonEntropy (fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) ≤ n * Real.logb 2 d := by
  have hl := Real.log_pos one_lt_two
  set p : (∀ i, Fin (D i)) → ℝ := fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2
  have hp0 : ∀ x, 0 ≤ p x := fun x => sq_nonneg _
  have hp1 : ∑ x, p x = 1 := by
    have e := sum_norm_sq_inner_eq (fun x => productVector (u x)) hu ψ
    rw [hψ] at e
    exact_mod_cast e
  have h := sum_negMulLog_le_of_subset Finset.univ p (fun k _ => hp0 k)
  rw [hp1, Real.negMulLog_one, one_mul, zero_add, Finset.card_univ] at h
  have hcard : Fintype.card (∀ i, Fin (D i)) ≤ d ^ n := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    have h2 := Finset.prod_le_pow_card (Finset.univ : Finset (Fin n)) (fun i => D i) d
      fun i _ => (hD i).2
    rwa [Finset.card_univ, Fintype.card_fin] at h2
  have hpos : 0 < Fintype.card (∀ i, Fin (D i)) := by
    rw [Fintype.card_pi]
    exact Finset.prod_pos fun i _ => by rw [Fintype.card_fin]; exact (hD i).1
  have hlog : Real.log (Fintype.card (∀ i, Fin (D i))) ≤ n * Real.log d := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hcard)
  rw [shannonEntropy, ← Finset.sum_div, Real.logb, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h.trans hlog) hl.le

theorem exists_sum_productVector_le {n : ℕ} (hn : 0 < n) {D : Fin n → ℕ}
    (u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ)
    (hu : ∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0)
    {ψ : (∀ i, Fin (D i)) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {t : ℝ} (ht : 0 < t) :
    ∃ (K : ℕ) (w : Fin K → ∀ i, Fin (D i) → ℂ), (K : ℝ) ≤ 2 ^ t ∧
      euclideanNorm (ψ - ∑ k, productVector (w k)) ^ 2 ≤
        shannonEntropy (fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) / t := by
  have hl := Real.log_pos one_lt_two
  set p : (∀ i, Fin (D i)) → ℝ := fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2
  have hp0 : ∀ x, 0 ≤ p x := fun x => sq_nonneg _
  have hp1 : ∑ x, p x = 1 := by
    have e := sum_norm_sq_inner_eq (fun x => productVector (u x)) hu ψ
    rw [hψ] at e
    exact_mod_cast e
  have hp1' : ∀ x, p x ≤ 1 := fun x => by
    rw [← hp1]
    exact Finset.single_le_sum (fun y _ => hp0 y) (Finset.mem_univ x)
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = t * Real.log 2 := ⟨_, rfl⟩
  have hh : 0 < h := by rw [hhdef]; exact mul_pos ht hl
  obtain ⟨L, hLdef⟩ : ∃ L : Finset (∀ i, Fin (D i)),
      L = Finset.univ.filter (fun x => Real.exp (-h) ≤ p x) := ⟨_, rfl⟩
  have hcard : (L.card : ℝ) ≤ 2 ^ t := by
    have e : Real.exp h = 2 ^ t := by
      rw [Real.rpow_def_of_pos two_pos, hhdef, mul_comm]
    rw [← e, hLdef]
    exact card_filter_le_exp p hp0 hp1 h
  have htail : ∑ x ∈ Finset.univ.filter (fun x => ¬ Real.exp (-h) ≤ p x), p x ≤
      shannonEntropy p / t := by
    refine (sum_filter_le_div p hp0 hp1' hh).trans (le_of_eq ?_)
    rw [shannonEntropy, ← Finset.sum_div, hhdef]
    ring
  have hnorm : euclideanNorm (ψ - ∑ x ∈ L, (star (productVector (u x)) ⬝ᵥ ψ) •
      productVector (u x)) ^ 2 =
        ∑ x ∈ Finset.univ.filter (fun x => ¬ Real.exp (-h) ≤ p x), p x := by
    have e := star_sub_sum_dotProduct (fun x => productVector (u x)) hu ψ L
    rw [star_dotProduct_self_eq] at e
    have e2 : ∀ x, star (star (productVector (u x)) ⬝ᵥ ψ) *
        (star (productVector (u x)) ⬝ᵥ ψ) = ((p x : ℝ) : ℂ) := fun x => by
      rw [star_mul_self_eq]
    simp only [e2, hψ] at e
    have e3 : ∑ w, ‖(ψ - ∑ x ∈ L, (star (productVector (u x)) ⬝ᵥ ψ) •
        productVector (u x)) w‖ ^ 2 = 1 - ∑ x ∈ L, p x := by
      exact_mod_cast e
    rw [euclideanNorm, Real.sq_sqrt (Finset.sum_nonneg fun w _ => sq_nonneg _), e3]
    have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => Real.exp (-h) ≤ p x) p
    rw [hp1, ← hLdef] at hs
    linarith
  refine ⟨L.card, fun k => fun (i : Fin n) (a : Fin (D i)) =>
    (if (i : ℕ) = 0 then star (productVector (u (L.equivFin.symm k).1)) ⬝ᵥ ψ else 1) *
      u (L.equivFin.symm k).1 i a, hcard, ?_⟩
  have hsum : ∑ k, productVector (fun (i : Fin n) (a : Fin (D i)) =>
      (if (i : ℕ) = 0 then star (productVector (u (L.equivFin.symm k).1)) ⬝ᵥ ψ else 1) *
        u (L.equivFin.symm k).1 i a) =
      ∑ x ∈ L, (star (productVector (u x)) ⬝ᵥ ψ) • productVector (u x) := by
    simp only [productVector_smul_first hn]
    rw [← Finset.sum_coe_sort L]
    exact Equiv.sum_comp L.equivFin.symm
      (fun x : L => (star (productVector (u x.1)) ⬝ᵥ ψ) • productVector (u x.1))
  rw [hsum, hnorm]
  exact htail

theorem cor_product_approximation (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (D : Fin n → ℕ)
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (t : ℝ) (ht : 0 < t) :
    ∃ (K : ℕ) (w : Fin K → ∀ i, Fin (D i) → ℂ), (K : ℝ) ≤ 2 ^ t ∧
      euclideanNorm (ψ - ∑ k, productVector (w k)) ^ 2 ≤
        n * (Real.binEntropy (min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n)) /
            Real.log 2 +
          min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n) *
            Real.logb 2 ((d : ℝ) - 1)) / t := by
  obtain ⟨u, hu, hH⟩ := thm_product_basis_entropy n d hn hd D hD ψ hψ
  obtain ⟨K, w, hK, hw⟩ := exists_sum_productVector_le (by omega) u hu hψ ht
  exact ⟨K, w, hK, hw.trans (div_le_div_of_nonneg_right hH ht.le)⟩

theorem cor_entropy_le_of_sum (n d K : ℕ) (hd : 1 ≤ d) (D : Fin n → ℕ)
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (u : Fin K → ∀ i, Fin (D i) → ℂ) :
    averageEntanglementEntropy ψ ≤ 1 + Real.logb 2 K +
      euclideanNorm (ψ - ∑ k, productVector (u k)) ^ 2 * (n * Real.logb 2 d) := by
  refine averageEntanglementEntropy_le_of_forall ψ fun A => ?_
  refine (vonNeumannEntropy_reducedState_le_of_sum hψ u A).trans ?_
  have hc := logb_card_le hd hD A
  rw [Fintype.card_fin] at hc
  have := mul_le_mul_of_nonneg_left hc
    (sq_nonneg (euclideanNorm (ψ - ∑ k, productVector (u k))))
  linarith

theorem exists_adaptiveProductBasis {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∀ D : Fin m → ℕ, (∀ i, 1 ≤ D i ∧ D i ≤ d) → ∀ ψ : (∀ i, Fin (D i)) → ℂ, star ψ ⬝ᵥ ψ = 1 →
      ∃ u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ,
        (∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0) ∧
        (∀ x y i, (∀ j, j ≤ i → x j = y j) → u x i = u y i) ∧
        (∀ (x : ∀ i, Fin (D i)) (i : Fin m) (a b : Fin (D i)),
          star (u (Function.update x i a) i) ⬝ᵥ u (Function.update x i b) i =
            if a = b then 1 else 0) ∧
        ∑ x, negMulLog (‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) ≤
          m * truncatedQaryEntropy d (500 * averageEntanglementEntropy ψ / m) := by
  induction m with
  | zero =>
    intro D _ ψ hψ
    have hpv : ∀ v : ∀ i : Fin 0, Fin (D i) → ℂ, productVector v = fun _ => 1 := fun v => by
      funext w
      simp [productVector]
    refine ⟨fun _ i => i.elim0, fun x y => ?_, fun _ _ i => (Nat.not_lt_zero _ i.isLt).elim,
      fun _ i => (Nat.not_lt_zero _ i.isLt).elim, ?_⟩
    · have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp [hpv, dotProduct]
    · have h2 : ∑ x, ‖ψ x‖ ^ 2 = 1 := by
        have h1 := star_dotProduct_self_eq ψ
        rw [hψ] at h1
        exact_mod_cast h1.symm
      rw [Fintype.sum_unique] at h2
      have hc : ∀ v : ∀ i : Fin 0, Fin (D i) → ℂ, ‖star (productVector v) ⬝ᵥ ψ‖ ^ 2 = 1 := by
        intro v
        have e : star (productVector v) ⬝ᵥ ψ = ψ default := by
          simp [hpv, dotProduct]
        rw [e, h2]
      simp [hc]
  | succ m ih =>
    intro D hD ψ hψ
    obtain ⟨B, hB, z₁, hz₁⟩ := exists_siteBasis hψ (hD 0).1
    obtain ⟨e₀, he₀⟩ : ∃ e₀ : (∀ i : Fin m, Fin (D i.succ)) → ℂ, star e₀ ⬝ᵥ e₀ = 1 :=
      ⟨Pi.single (fun i => ⟨0, (hD i.succ).1⟩) 1, by simp⟩
    obtain ⟨φ, hφdef⟩ : ∃ φ : Fin (D 0) → (∀ i : Fin m, Fin (D i.succ)) → ℂ, ∀ z,
        φ z = if measurementProbability ψ B z = 0 then e₀ else
          normalizedVector (postMeasurementVector ψ B z) := ⟨_, fun z => rfl⟩
    have hφ : ∀ z, star (φ z) ⬝ᵥ φ z = 1 := fun z => by
      rw [hφdef]
      split_ifs with h
      · exact he₀
      · exact star_normalizedVector_dotProduct h
    choose u hu₁ hu₃ hu₄ hu₂ using
      fun z => ih (fun i => D i.succ) (fun i => hD i.succ) (φ z) (hφ z)
    have hBB : Bᴴ * B = 1 := mul_eq_one_comm.mp hB
    have hcol : ∀ a b : Fin (D 0), star (fun c => B c a) ⬝ᵥ (fun c => B c b) =
        if a = b then 1 else 0 := by
      intro a b
      have h := congrFun (congrFun hBB a) b
      simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using h
    refine ⟨fun x => Fin.cons (fun a => B a (x 0)) (u (x 0) (Fin.tail x)),
      fun x y => orthonormal_cons B hB u hu₁ x y, ?_, ?_, ?_⟩
    · intro x y i h
      have h0 : x 0 = y 0 := h 0 (Fin.zero_le _)
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · simp only [Fin.cons_zero, h0]
      · simp only [Fin.cons_succ]
        rw [h0]
        exact hu₃ (y 0) (Fin.tail x) (Fin.tail y) k fun j hj =>
          h j.succ (Fin.succ_le_succ_iff.mpr hj)
    · intro x i a b
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · simp only [Fin.cons_zero, Function.update_self]
        exact hcol a b
      · have hz : ∀ c : Fin (D k.succ), Function.update x k.succ c 0 = x 0 := fun c =>
          Function.update_of_ne (Fin.succ_ne_zero k).symm c x
        simp only [Fin.cons_succ, hz, Fin.tail_update_succ]
        exact hu₄ (x 0) (Fin.tail x) k a b
    have hmp0 : ∀ z, 0 ≤ measurementProbability ψ B z := fun z =>
      re_star_dotProduct_self_nonneg _
    have hmp1 : ∑ z, measurementProbability ψ B z = 1 :=
      sum_star_postMeasurementVector_dotProduct ψ hψ B hB
    have hcoef : ∀ z y, ‖star (productVector (D := D) (Fin.cons (fun a => B a z) (u z y))) ⬝ᵥ
        ψ‖ ^ 2 = measurementProbability ψ B z * ‖star (productVector (u z y)) ⬝ᵥ φ z‖ ^ 2 := by
      intro z y
      rw [star_productVector_cons_dotProduct]
      by_cases h : measurementProbability ψ B z = 0
      · rw [eq_zero_of_re_star_dotProduct_self h, h]
        simp
      · rw [hφdef, ite_eq_right h]
        exact norm_sq_dotProduct_eq _ _ h
    have hq : ∀ z, ∑ y, ‖star (productVector (u z y)) ⬝ᵥ φ z‖ ^ 2 = 1 := fun z => by
      have h := sum_norm_sq_inner_eq (fun y => productVector (u z y)) (hu₁ z) (φ z)
      rw [hφ z] at h
      exact_mod_cast h
    have hE0 : ∀ z, 0 ≤ averageEntanglementEntropy (φ z) := fun z =>
      averageEntanglementEntropy_nonneg _ (hφ z)
    have hS : ∑ z, measurementProbability ψ B z * averageEntanglementEntropy (φ z) =
        ∑ z, measurementProbability ψ B z *
          averageEntanglementEntropy (normalizedVector (postMeasurementVector ψ B z)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : measurementProbability ψ B z = 0
      · rw [h, zero_mul, zero_mul]
      · rw [hφdef, ite_eq_right h]
    have hS0 : 0 ≤ ∑ z, measurementProbability ψ B z * averageEntanglementEntropy (φ z) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hmp0 z) (hE0 z)
    have ht0 : 0 ≤ 1 - measurementProbability ψ B z₁ := by
      have h := Finset.single_le_sum (fun z _ => hmp0 z) (Finset.mem_univ z₁)
      linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hJ := (concaveOn_truncatedQaryEntropy hd).le_map_sum (t := Finset.univ)
      (w := fun z => measurementProbability ψ B z)
      (p := fun z => 500 * averageEntanglementEntropy (φ z) / m) (fun z _ => hmp0 z) hmp1
      (fun z _ => Set.mem_Ici.mpr (div_nonneg (mul_nonneg (by norm_num) (hE0 z)) hm0))
    simp only [smul_eq_mul] at hJ
    have e1 : ∑ z, measurementProbability ψ B z * (500 * averageEntanglementEntropy (φ z) / m) =
        500 * (∑ z, measurementProbability ψ B z * averageEntanglementEntropy (φ z)) / m := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e1] at hJ
    have hEψ := averageEntanglementEntropy_nonneg ψ hψ
    have hcard : Fintype.card (Fin (D 0)) ≤ d := by
      rw [Fintype.card_fin]
      exact (hD 0).2
    calc _ = ∑ z, ∑ y, negMulLog (measurementProbability ψ B z *
          ‖star (productVector (u z y)) ⬝ᵥ φ z‖ ^ 2) := by
          rw [← (Fin.consEquiv (fun i => Fin (D i))).sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← hcoef z y]
          rfl
      _ = ∑ z, negMulLog (measurementProbability ψ B z) + ∑ z, measurementProbability ψ B z *
          ∑ y, negMulLog (‖star (productVector (u z y)) ⬝ᵥ φ z‖ ^ 2) :=
          sum_negMulLog_mul_eq _ _ hq
      _ ≤ truncatedQaryEntropy d (1 - measurementProbability ψ B z₁) +
          ∑ z, measurementProbability ψ B z *
            (m * truncatedQaryEntropy d (500 * averageEntanglementEntropy (φ z) / m)) :=
          add_le_add (sum_negMulLog_le_truncatedQaryEntropy hd hcard _ hmp0 hmp1 z₁)
            (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hu₂ z) (hmp0 z))
      _ ≤ truncatedQaryEntropy d (1 - measurementProbability ψ B z₁) +
          m * truncatedQaryEntropy d
            (500 * (∑ z, measurementProbability ψ B z * averageEntanglementEntropy (φ z)) / m) := by
          refine add_le_add le_rfl ?_
          have e2 : ∑ z, measurementProbability ψ B z *
              (m * truncatedQaryEntropy d (500 * averageEntanglementEntropy (φ z) / m)) =
              m * ∑ z, measurementProbability ψ B z *
                truncatedQaryEntropy d (500 * averageEntanglementEntropy (φ z) / m) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
          rw [e2]
          exact mul_le_mul_of_nonneg_left hJ hm0
      _ ≤ (m + 1) * truncatedQaryEntropy d ((1 - measurementProbability ψ B z₁ +
          500 * ∑ z, measurementProbability ψ B z * averageEntanglementEntropy (φ z)) / (m + 1)) :=
          add_mul_truncatedQaryEntropy_le hd m ht0 (by linarith)
      _ ≤ (m + 1) * truncatedQaryEntropy d (500 * averageEntanglementEntropy ψ / (m + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine monotoneOn_truncatedQaryEntropy hd
            (Set.mem_Ici.mpr (div_nonneg (by linarith) (by positivity)))
            (Set.mem_Ici.mpr (div_nonneg (by linarith) (by positivity))) ?_
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [hS]
          linarith
      _ = _ := by norm_cast

theorem cor_adaptive_basis (n d : ℕ) (hd : 2 ≤ d) (D : Fin n → ℕ) (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d)
    (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ,
      (∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0) ∧
      (∀ x y i, (∀ j, j ≤ i → x j = y j) → u x i = u y i) ∧
      (∀ (x : ∀ i, Fin (D i)) (i : Fin n) (a b : Fin (D i)),
        star (u (Function.update x i a) i) ⬝ᵥ u (Function.update x i b) i =
          if a = b then 1 else 0) ∧
      shannonEntropy (fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) ≤
        n * (Real.binEntropy (min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n)) /
            Real.log 2 +
          min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n) *
            Real.logb 2 ((d : ℝ) - 1)) := by
  obtain ⟨u, hu, h2, h3, hH⟩ := exists_adaptiveProductBasis hd n D hD ψ hψ
  refine ⟨u, hu, h2, h3, ?_⟩
  rw [truncatedQaryEntropy, qaryEntropy_eq] at hH
  push_cast at hH
  generalize min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n) = α at hH ⊢
  have hl := Real.log_pos one_lt_two
  rw [shannonEntropy, ← Finset.sum_div, div_le_iff₀ hl, Real.logb]
  have e : (n : ℝ) * (Real.binEntropy α / Real.log 2 +
      α * (Real.log ((d : ℝ) - 1) / Real.log 2)) * Real.log 2 =
        n * (α * Real.log ((d : ℝ) - 1) + Real.binEntropy α) := by
    rw [mul_assoc, add_mul, div_mul_cancel₀ _ hl.ne', mul_assoc α, div_mul_cancel₀ _ hl.ne',
      add_comm]
  rw [e]
  exact hH

theorem cor_bounded_schmidt_rank (n d χ : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (D : Fin n → ℕ)
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hχ : ∀ A, (reducedState ψ A).rank ≤ χ) (t : ℝ) (ht : 0 < t) :
    averageEntanglementEntropy ψ ≤ Real.logb 2 χ ∧
    ∃ (K : ℕ) (w : Fin K → ∀ i, Fin (D i) → ℂ), (K : ℝ) ≤ 2 ^ t ∧
      euclideanNorm (ψ - ∑ k, productVector (w k)) ^ 2 ≤
        n * (Real.binEntropy (min (1 - 1 / (d : ℝ)) (500 * Real.logb 2 χ / n)) /
            Real.log 2 +
          min (1 - 1 / (d : ℝ)) (500 * Real.logb 2 χ / n) *
            Real.logb 2 ((d : ℝ) - 1)) / t := by
  have hE : averageEntanglementEntropy ψ ≤ Real.logb 2 χ :=
    averageEntanglementEntropy_le_of_forall ψ fun A =>
      vonNeumannEntropy_le_logb_rank (posSemidef_reducedState ψ A)
        ((trace_reducedState ψ A).trans hψ) (hχ A)
  refine ⟨hE, ?_⟩
  obtain ⟨K, w, hK, hw⟩ := cor_product_approximation n d hn hd D hD ψ hψ t ht
  refine ⟨K, w, hK, hw.trans (div_le_div_of_nonneg_right ?_ ht.le)⟩
  have hE0 : 0 ≤ averageEntanglementEntropy ψ := averageEntanglementEntropy_nonneg ψ hψ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos one_lt_two
  have hl0 : Real.log 2 ≠ 0 := hl.ne'
  have key : ∀ x : ℝ, (n : ℝ) * (Real.binEntropy (min (1 - 1 / (d : ℝ)) x) / Real.log 2 +
      min (1 - 1 / (d : ℝ)) x * Real.logb 2 ((d : ℝ) - 1)) =
      n * B0077.truncatedQaryEntropy d x / Real.log 2 := by
    intro x
    rw [B0077.truncatedQaryEntropy, B0077.qaryEntropy_eq]
    push_cast
    simp only [Real.logb]
    field_simp
    ring
  rw [key, key]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hn0.le) hl.le
  refine B0077.monotoneOn_truncatedQaryEntropy hd ?_ ?_ ?_
  · exact div_nonneg (by linarith) hn0.le
  · exact div_nonneg (by linarith) hn0.le
  · exact div_le_div_of_nonneg_right (by linarith) hn0.le

end P0019
