module

public import P0026.Defs

@[expose] public section

namespace P0026

open Finset B0056
open scoped BigOperators ComplexConjugate

noncomputable section

theorem re_gowersAvg_two {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (f : G → ℂ) :
    (gowersAvg 2 f).re = ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 4 := by
  have h1 : ∀ a : G, ‖𝔼 x, mulDeriv a f x‖ =
      ‖∑ ψ : AddChar G ℂ, ((‖fourierCoeff f ψ‖ ^ 2 : ℝ) : ℂ) * ψ a‖ := by
    intro a
    rw [← expect_mul_conj_shift f a, ← Complex.norm_conj, conj_expect]
    congr 1
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [mulDeriv, map_mul, Complex.conj_conj, mul_comm]
  have h2 : gowersAvg 2 f = ((𝔼 a : G,
      ‖∑ ψ : AddChar G ℂ, ((‖fourierCoeff f ψ‖ ^ 2 : ℝ) : ℂ) * ψ a‖ ^ 2 : ℝ) : ℂ) := by
    rw [show gowersAvg 2 f = 𝔼 a, gowersAvg 1 (mulDeriv a f) from gowersAvg_succ 1 f,
      Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun a _ => ?_
    rw [gowersAvg_one, h1]
  rw [h2, Complex.ofReal_re,
    expect_norm_sum_sq (fun ψ : AddChar G ℂ => ((‖fourierCoeff f ψ‖ ^ 2 : ℝ) : ℂ))]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

theorem cor_order_two (G : Type) [AddCommGroup G] [Fintype G] (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ) (hδf : δ ≤ gowersNorm 2 f) :
    ∃ ψ : AddChar G ℂ, δ ^ 2 ≤ ‖𝔼 x, f x * conj (ψ x)‖ := by
  classical
  obtain ⟨ψ0, -, hψ0⟩ := Finset.exists_max_image (univ : Finset (AddChar G ℂ))
    (fun ψ => ‖fourierCoeff f ψ‖) univ_nonempty
  refine ⟨ψ0, ?_⟩
  have h1 := pow_le_norm_gowersAvg 2 f δ hδ hδf
  rw [norm_gowersAvg (by norm_num), re_gowersAvg_two] at h1
  have h2 : ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 4 ≤
      ‖fourierCoeff f ψ0‖ ^ 2 * ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ψ _ => ?_
    have h := hψ0 ψ (mem_univ _)
    calc ‖fourierCoeff f ψ‖ ^ 4 = ‖fourierCoeff f ψ‖ ^ 2 * ‖fourierCoeff f ψ‖ ^ 2 := by ring
      _ ≤ ‖fourierCoeff f ψ0‖ ^ 2 * ‖fourierCoeff f ψ‖ ^ 2 := by gcongr
  have h3 : ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2 ≤ 1 := by
    rw [sum_norm_fourierCoeff_sq]
    exact expect_norm_sq_le_one f hf
  have h4 : (δ ^ 2) ^ 2 ≤ ‖fourierCoeff f ψ0‖ ^ 2 := by
    calc (δ ^ 2) ^ 2 = δ ^ 2 ^ 2 := by ring
      _ ≤ ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 4 := h1
      _ ≤ ‖fourierCoeff f ψ0‖ ^ 2 * ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2 := h2
      _ ≤ ‖fourierCoeff f ψ0‖ ^ 2 * 1 := by gcongr
      _ = ‖fourierCoeff f ψ0‖ ^ 2 := mul_one _
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 h4

theorem addChar_map_sum {G ι : Type*} [AddCommGroup G] (ψ : AddChar G ℂ) (s : Finset ι)
    (y : ι → G) : ψ (∑ i ∈ s, y i) = ∏ i ∈ s, ψ (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem cor_order_two_pair (A B : Type) [AddCommGroup A] [Fintype A] [AddCommGroup B]
    [Fintype B] (f : A × B → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hδf : δ ≤ gowersNorm 2 f) :
    ∃ (u : A → ℂ) (v : B → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
      δ ^ 2 ≤ ‖𝔼 z : A × B, f z * u z.1 * v z.2‖ := by
  obtain ⟨ψ, hψ⟩ := cor_order_two (A × B) f hf δ hδ hδf
  refine ⟨fun a => conj (ψ (a, 0)), fun b => conj (ψ (0, b)),
    fun a => by rw [Complex.norm_conj, AddChar.norm_apply],
    fun b => by rw [Complex.norm_conj, AddChar.norm_apply], ?_⟩
  refine hψ.trans (le_of_eq (congrArg _ (Finset.expect_congr rfl fun z _ => ?_)))
  rw [mul_assoc, ← map_mul, ← AddChar.map_add_eq_mul, Prod.mk_add_mk, add_zero, zero_add,
    Prod.mk.eta]

theorem cor_order_two_product (n : ℕ) (A : Fin n → Type) [∀ i, AddCommGroup (A i)]
    [∀ i, Fintype (A i)] (f : (∀ i, A i) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hδf : δ ≤ gowersNorm 2 f) :
    ∃ u : ∀ i, A i → ℂ, (∀ i a, ‖u i a‖ ≤ 1) ∧ δ ^ 2 ≤ ‖𝔼 x, f x * ∏ i, u i (x i)‖ := by
  classical
  obtain ⟨ψ, hψ⟩ := cor_order_two (∀ i, A i) f hf δ hδ hδf
  have hx : ∀ x : ∀ i, A i, conj (ψ x) = ∏ i, conj (ψ (Pi.single i (x i))) := by
    intro x
    rw [← map_prod, ← addChar_map_sum, Finset.univ_sum_single]
  refine ⟨fun i a => conj (ψ (Pi.single i a)),
    fun i a => by rw [Complex.norm_conj, AddChar.norm_apply], ?_⟩
  refine hψ.trans (le_of_eq (congrArg _ (Finset.expect_congr rfl fun x _ => ?_)))
  rw [hx x]

end

end P0026
