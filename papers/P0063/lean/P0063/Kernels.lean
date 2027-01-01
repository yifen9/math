module

public import P0063.Valuation
public import Mathlib.LinearAlgebra.InvariantBasisNumber

@[expose] public section

noncomputable section

namespace P0063

open B0176 Matrix

universe u v w

section Principal

variable {B : Type u} [CommRing B] [IsDomain B] [IsPrincipalIdealRing B] {X : Type w}

theorem exists_kernel_basis_le {a b : ℕ} (A : Matrix (Fin a) (Fin b) (Series B X)) :
    ∃ (l : ℕ) (U : Matrix (Fin b) (Fin l) (Series B X)), A * U = 0 ∧
      (∀ y, A *ᵥ y = 0 → ∃ f, y = U *ᵥ f) ∧
      (∀ d : Fin l → B, Series.coeffMatrix U [] *ᵥ d = 0 → d = 0) ∧ l ≤ b := by
  obtain ⟨l, U, h1, h2, h3⟩ := Series.exists_kernel_basis A
  refine ⟨l, U, h1, h2, h3, le_of_fin_injective B (Matrix.mulVecLin (Series.coeffMatrix U [])) ?_⟩
  intro d d' hdd
  have h := h3 (d - d') (by
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr hdd)
  exact sub_eq_zero.mp h

end Principal

section Valuation

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

theorem injective_mulVecLin {m n : ℕ} {M : Matrix (Fin m) (Fin n) (integer v)}
    (h : ∀ d, M *ᵥ d = 0 → d = 0) : Function.Injective (Matrix.mulVecLin M) := by
  intro d d' hdd
  have h1 := h (d - d') (by
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr hdd)
  exact sub_eq_zero.mp h1

theorem finitelyGeneratedInterpolation_le_columns {r : ℕ}
    (h : FinitelyGeneratedInterpolation v r) (ℓ u : ℕ → Fin r → K)
    (hu : ∀ j k, u j k ∈ integer v)
    (hden : ∃ a : K, a ≠ 0 ∧ a ∈ integer v ∧ ∀ i k, a * ℓ i k ∈ integer v)
    (hℓu : ∀ i j, (∑ k, ℓ i k * u j k) ∈ integer v) :
    ∃ (m : ℕ) (C : Fin m → Fin r → K), m ≤ r ∧ (∀ l k, C l k ∈ integer v) ∧
      (∀ i l, (∑ k, ℓ i k * C l k) ∈ integer v) ∧
      ∀ j, ∃ d : Fin m → K, (∀ l, d l ∈ integer v) ∧ ∀ k, u j k = ∑ l, C l k * d l := by
  obtain ⟨m, C, hC, hℓC, hspan⟩ := h ℓ u hu hden hℓu
  let U : Matrix (Fin r) (Fin m) (integer v) := Matrix.of fun k l => ⟨C l k, hC l k⟩
  obtain ⟨s, t, hinj, hsp⟩ := exists_injective_basis r m U
  have hs : s ≤ r := le_of_fin_injective (integer v) (Matrix.mulVecLin (U * t))
    (injective_mulVecLin hinj)
  have e : ∀ k l, (((U * t) k l : integer v) : K) = ∑ j, C j k * (t j l : K) := by
    intro k l
    simp [U, Matrix.mul_apply]
  refine ⟨s, fun l k => ((U * t) k l : K), hs, fun l k => ((U * t) k l).2, fun i l => ?_,
    fun j => ?_⟩
  · simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_mem fun j _ => ?_
    have h2 : ∑ k, ℓ i k * (C j k * (t j l : K)) = (∑ k, ℓ i k * C j k) * (t j l : K) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
    rw [h2]
    exact mul_mem (hℓC i j) (t j l).2
  · obtain ⟨d, hd, hdu⟩ := hspan j
    let d' : Fin m → integer v := fun l => ⟨d l, hd l⟩
    obtain ⟨d'', hd''⟩ := hsp d'
    refine ⟨fun l => (d'' l : K), fun l => (d'' l).2, fun k => ?_⟩
    have h1 := congrArg (fun z : Fin r → integer v => (z k : K)) hd''
    simp only [Matrix.mulVec, dotProduct] at h1
    push_cast at h1
    rw [hdu k]
    simpa [U, d'] using h1

theorem le_columns_of_coordinates {r m : ℕ} (C : Fin m → Fin r → K)
    (hC : ∀ l k, C l k ∈ integer v) (u : ℕ → Fin r → K) (hu : ∀ k, ∃ j, u j = Pi.single k 1)
    (hspan : ∀ j, ∃ d : Fin m → K, (∀ l, d l ∈ integer v) ∧ ∀ k, u j k = ∑ l, C l k * d l) :
    r ≤ m := by
  let U : Matrix (Fin r) (Fin m) (integer v) := Matrix.of fun k l => ⟨C l k, hC l k⟩
  have hk : ∀ k, ∃ d : Fin m → integer v, ∀ k', ((U *ᵥ d) k' : K) = if k' = k then 1 else 0 := by
    intro k
    obtain ⟨j, hj⟩ := hu k
    obtain ⟨d, hd, hdu⟩ := hspan j
    refine ⟨fun l => ⟨d l, hd l⟩, fun k' => ?_⟩
    have h1 := hdu k'
    rw [hj, Pi.single_apply] at h1
    rw [h1]
    simp [Matrix.mulVec, dotProduct, U]
  choose d hd using hk
  refine le_of_fin_surjective (integer v) (Matrix.mulVecLin U) fun y => ?_
  refine ⟨∑ k, y k • d k, funext fun k' => Subtype.ext ?_⟩
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply]
  push_cast
  simp [hd]

section Coherent

open B0176.Series

variable {X : Type w}

theorem exists_free_kernel_le (h : IsRightCoherent (Series (integer v) X)) {a b : ℕ}
    (A : Mat (Series (integer v) X) a b) :
    ∃ (s : ℕ) (W : Mat (Series (integer v) X) b s),
      SpansKernel A W ∧ (∀ d : Mat (Series (integer v) X) s 1, W * d = 0 → d = 0) ∧ s ≤ b := by
  obtain ⟨l, U, hAU, hspan⟩ := h A
  obtain ⟨s, t, hinj, hspan0⟩ := exists_injective_basis b l (coeffMatrix U [])
  have hs : s ≤ b := le_of_fin_injective (integer v) (Matrix.mulVecLin (coeffMatrix U [] * t))
    (injective_mulVecLin hinj)
  let W : Mat (Series (integer v) X) b s := U * Matrix.of fun k j => C (t k j)
  have hW0 : coeffMatrix W [] = coeffMatrix U [] * t := by
    refine Matrix.ext fun i j => ?_
    simp only [W, coeffMatrix, Matrix.of_apply, Matrix.mul_apply, coeff_sum, coeff_mul_C]
  have hAW : A * W = 0 := by
    simp only [W, ← Matrix.mul_assoc, hAU, Matrix.zero_mul]
  have hker : ∀ y : Fin b → Series (integer v) X, A *ᵥ y = 0 → ∃ f, y = W *ᵥ f := by
    intro y hy
    refine exists_eq_mulVec {y | A *ᵥ y = 0} W (fun z hz => ?_) hy
    obtain ⟨f, hf⟩ := hspan (Matrix.of fun i _ => z i) (by
      refine Matrix.ext fun i k => ?_
      have := congrFun hz i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this)
    have hz0 : coeffVec z [] = coeffMatrix U [] *ᵥ fun k => (f k 0).coeff [] := by
      funext i
      have h1 := congrArg (fun M : Mat (Series (integer v) X) b 1 => (M i 0).coeff []) hf
      simp only [Matrix.of_apply, Matrix.mul_apply, coeff_sum] at h1
      simp only [coeffVec, h1, Matrix.mulVec, dotProduct, coeffMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_mul]
      simp
    obtain ⟨d, hd⟩ := hspan0 (fun k => (f k 0).coeff [])
    refine ⟨d, by rw [hz0, hd, hW0], fun x => ?_⟩
    have h1 : A *ᵥ (z - W *ᵥ fun j => C (d j)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAW, Matrix.zero_mulVec, hz, sub_zero]
    have h0 : coeffVec (z - W *ᵥ fun j => C (d j)) [] = 0 := by
      rw [coeffVec_sub, coeffVec_mulVec_C, hz0, hd, hW0, sub_self]
    exact rightQuotient_eq_zero_of_mulVec x h1 h0
  refine ⟨s, W, ⟨hAW, fun y hy => ?_⟩, fun d hd => ?_, hs⟩
  · obtain ⟨f, hf⟩ := hker (fun i => y i 0) (by
      funext k
      have := congrFun (congrFun hy k) 0
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this)
    refine ⟨Matrix.of fun j _ => f j, ?_⟩
    refine Matrix.ext fun i k => ?_
    rw [Subsingleton.elim k 0]
    have := congrFun hf i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  · have h := eq_zero_of_mulVec_eq_zero W (fun e he => hinj e (by rw [← hW0]; exact he))
      (f := fun j => d j 0) (by
        funext i
        have := congrFun (congrFun hd i) 0
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this)
    refine Matrix.ext fun j k => ?_
    rw [Subsingleton.elim k 0]
    exact congrFun h j

end Coherent

end Valuation

section Real

variable (K : Type u) [Field K] (Γ : AddSubgroup ℝ) [Nontrivial Γ]
  (v : AddValuation K (WithTop Γ))

theorem cor_real_kernel_bound (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (X : Type w) [Nonempty X]
    (hQ : RealCondition Γ v) {a b : ℕ} (A : Mat (Series (integer v) X) a b) :
    ∃ (s : ℕ) (W : Mat (Series (integer v) X) b s),
      SpansKernel A W ∧ (∀ d : Mat (Series (integer v) X) s 1, W * d = 0 → d = 0) ∧ s ≤ b :=
  exists_free_kernel_le ((thm_valuation.{u, 0, w}.2 K Γ v hsurj X).2.1.2 hQ) A

end Real

end P0063
