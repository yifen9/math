module

public import P0035.Schreier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

universe u v

namespace P0035

open Finset Matrix B0088
open scoped ComplexOrder

theorem rightRegular_apply {G : Type u} [Group G] (g x : G) : rightRegular G g x = x * g⁻¹ := by
  simp [rightRegular]

theorem quadratic_cayleyLaplacian {G : Type u} [Group G] [Fintype G] [DecidableEq G] (g : G)
    (f : G → ℂ) :
    star f ⬝ᵥ (cayleyLaplacian g *ᵥ f) = ((∑ x, ‖f (x * g) - f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [cayleyLaplacian_eq, quadratic_actionLaplacian]
  simp only [rightRegular_apply, inv_inv]

theorem quadratic_cayleySum {G : Type u} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}
    (s : Fin m → G) (z : Fin m → ℝ) (f : G → ℂ) :
    star f ⬝ᵥ (cayleySum s z *ᵥ f) = ((∑ i, z i * ∑ x, ‖f (x * s i) - f x‖ ^ 2 : ℝ) : ℂ) := by
  have e : cayleySum s z = schreierLaplacian (rightRegular G) (fun i => (s i)⁻¹) z := by
    simp only [cayleySum, schreierLaplacian, cayleyLaplacian_eq]
  rw [e, quadratic_schreierLaplacian]
  simp only [rightRegular_apply, inv_inv]

theorem exists_coordinates {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (F : ι → H) :
    ∃ (k : ℕ) (c : Fin k → ι → ℂ), ∀ a b, ‖F a - F b‖ ^ 2 = ∑ j, ‖c j a - c j b‖ ^ 2 := by
  let K := Submodule.span ℂ (Set.range F)
  have : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range F)
  let e := stdOrthonormalBasis ℂ K
  let F' : ι → K := fun x => ⟨F x, Submodule.subset_span ⟨x, rfl⟩⟩
  refine ⟨Module.finrank ℂ K, fun j x => inner ℂ (e j) (F' x), fun a b => ?_⟩
  have h : ‖F a - F b‖ = ‖F' a - F' b‖ := rfl
  rw [h, ← e.sum_sq_norm_inner_right (F' a - F' b)]
  simp only [inner_sub_right]

theorem cayley_loewner_representations {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {m : ℕ} (s : Fin m → G) (w w' : Fin m → ℝ) {ε : ℝ}
    (h1 : (cayleySum s w' - (1 - ε) • cayleySum s w).PosSemidef)
    (h2 : ((1 + ε) • cayleySum s w - cayleySum s w').PosSemidef)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : G →* H ≃ₗᵢ[ℂ] H) (v : H) :
    (1 - ε) * ∑ i, w i * ‖π (s i) v - v‖ ^ 2 ≤ ∑ i, w' i * ‖π (s i) v - v‖ ^ 2 ∧
      ∑ i, w' i * ‖π (s i) v - v‖ ^ 2 ≤ (1 + ε) * ∑ i, w i * ‖π (s i) v - v‖ ^ 2 := by
  obtain ⟨k, c, hc⟩ := exists_coordinates fun x : G => π x v
  have hc' : ∀ a b : G, ‖π a v - π b v‖ ^ 2 = ∑ j, ‖c j a - c j b‖ ^ 2 := hc
  have hx : ∀ i x, ‖π (x * s i) v - π x v‖ ^ 2 = ‖π (s i) v - v‖ ^ 2 := by
    intro i x
    rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]
  have hE : ∀ z : Fin m → ℝ, ∑ j, ∑ i, z i * ∑ x, ‖c j (x * s i) - c j x‖ ^ 2 =
      Fintype.card G * ∑ i, z i * ‖π (s i) v - v‖ ^ 2 := by
    intro z
    rw [Finset.mul_sum]
    refine Finset.sum_comm.trans (sum_congr rfl fun i _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hj : ∀ x : G, ∑ j, ‖c j (x * s i) - c j x‖ ^ 2 = ‖π (s i) v - v‖ ^ 2 := fun x => by
      rw [← hc', hx]
    rw [Finset.sum_congr rfl fun x (_ : x ∈ univ) => hj x, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have l1 : ∀ j, (1 - ε) * (∑ i, w i * ∑ x, ‖c j (x * s i) - c j x‖ ^ 2) ≤
      ∑ i, w' i * ∑ x, ‖c j (x * s i) - c j x‖ ^ 2 := by
    intro j
    have := h1.dotProduct_mulVec_nonneg (c j)
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, quadratic_cayleySum,
      quadratic_cayleySum, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.zero_le_real] at this
    linarith
  have l2 : ∀ j, ∑ i, w' i * ∑ x, ‖c j (x * s i) - c j x‖ ^ 2 ≤
      (1 + ε) * (∑ i, w i * ∑ x, ‖c j (x * s i) - c j x‖ ^ 2) := by
    intro j
    have := h2.dotProduct_mulVec_nonneg (c j)
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, quadratic_cayleySum,
      quadratic_cayleySum, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.zero_le_real] at this
    linarith
  have s1 := Finset.sum_le_sum fun j (_ : j ∈ univ) => l1 j
  have s2 := Finset.sum_le_sum fun j (_ : j ∈ univ) => l2 j
  rw [← Finset.mul_sum, hE, hE] at s1
  rw [← Finset.mul_sum, hE, hE] at s2
  constructor
  · nlinarith
  · nlinarith

noncomputable def regularIsometry {G : Type u} [Group G] [Fintype G] (g : G) :
    EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulRight g).symm

theorem regularIsometry_apply {G : Type u} [Group G] [Fintype G] (g : G)
    (f : EuclideanSpace ℂ G) (x : G) : regularIsometry g f x = f (x * g) := rfl

noncomputable def regularRepresentation (G : Type u) [Group G] [Fintype G] :
    G →* (EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G) where
  toFun := regularIsometry
  map_one' := by
    ext f x
    exact (regularIsometry_apply 1 f x).trans (congrArg f (mul_one x))
  map_mul' g h := by
    ext f x
    exact (regularIsometry_apply (g * h) f x).trans (congrArg f (mul_assoc x g h).symm)

theorem norm_sq_regularRepresentation {G : Type u} [Group G] [Fintype G] (g : G) (f : G → ℂ) :
    ‖regularRepresentation G g (WithLp.toLp 2 f) - WithLp.toLp 2 f‖ ^ 2 =
      ∑ x, ‖f (x * g) - f x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun x _ => ?_
  rw [PiLp.sub_apply]
  rfl

theorem cayley_total_importance {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (hN : 2 ≤ Fintype.card G) {m : ℕ} (s : Fin m → G) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (V : Fin m → G → ℂ) :
    ∑ i, w i * (star (V i) ⬝ᵥ (cayleyLaplacian (s i) *ᵥ V i)).re /
        (star (V i) ⬝ᵥ (cayleySum s w *ᵥ V i)).re ≤ 256 * Real.log (Fintype.card G) := by
  have h := thm_total_importance G hN m s w hw (fun _ => EuclideanSpace ℂ G)
    (fun _ => regularRepresentation G) (fun i => WithLp.toLp 2 (V i))
  simp only [norm_sq_regularRepresentation] at h
  simp only [quadratic_cayleyLaplacian, quadratic_cayleySum, Complex.ofReal_re]
  exact h

theorem sum_iSup_le {m : ℕ} {α : Type u} [Nonempty α] (r : Fin m → α → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ V : Fin m → α, ∑ i, r i (V i) ≤ C) : ∑ i, ⨆ a, r i a ≤ C := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hlt
    linarith
  · obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ((∑ i, ⨆ a, r i a) - C) / m := ⟨_, rfl⟩
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hm0 : (m : ℝ) ≠ 0 := hm'.ne'
    have hδ0 : 0 < δ := by
      rw [hδ]
      exact div_pos (by linarith) hm'
    have hex : ∀ i, ∃ a, (⨆ a, r i a) - δ < r i a := fun i =>
      exists_lt_of_lt_ciSup (by linarith)
    choose V hV using hex
    have h2 : ∑ i, ((⨆ a, r i a) - δ) < ∑ i, r i (V i) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i _ => hV i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
    have h3 : (m : ℝ) * δ = (∑ i, ⨆ a, r i a) - C := by
      rw [hδ]
      field_simp
    linarith [h V]

theorem cayley_total_leverage {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (hN : 2 ≤ Fintype.card G) {m : ℕ} (s : Fin m → G) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, ⨆ f : G → ℂ, w i * (star f ⬝ᵥ (cayleyLaplacian (s i) *ᵥ f)).re /
        (star f ⬝ᵥ (cayleySum s w *ᵥ f)).re ≤ 256 * Real.log (Fintype.card G) := by
  have h1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast (by omega : 1 ≤ Fintype.card G)
  exact sum_iSup_le (fun i f => w i * (star f ⬝ᵥ (cayleyLaplacian (s i) *ᵥ f)).re /
      (star f ⬝ᵥ (cayleySum s w *ᵥ f)).re)
    (mul_nonneg (by norm_num) (Real.log_nonneg h1)) (cayley_total_importance hN s w hw)

theorem cayley_loewner_of_representations {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {m : ℕ} (s : Fin m → G) (w w' : Fin m → ℝ) {ε : ℝ}
    (h : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : G →* H ≃ₗᵢ[ℂ] H) (v : H),
      (1 - ε) * (∑ i, w i * ‖π (s i) v - v‖ ^ 2) ≤ ∑ i, w' i * ‖π (s i) v - v‖ ^ 2 ∧
      ∑ i, w' i * ‖π (s i) v - v‖ ^ 2 ≤ (1 + ε) * (∑ i, w i * ‖π (s i) v - v‖ ^ 2)) :
    (cayleySum s w' - (1 - ε) • cayleySum s w).PosSemidef ∧
      ((1 + ε) • cayleySum s w - cayleySum s w').PosSemidef := by
  have e : ∀ z : Fin m → ℝ,
      cayleySum s z = schreierLaplacian (rightRegular G) (fun i => (s i)⁻¹) z :=
    fun z => by simp only [cayleySum, schreierLaplacian, cayleyLaplacian_eq]
  have hH : ∀ z : Fin m → ℝ, (cayleySum s z).IsHermitian := fun z => by
    rw [e]
    exact isHermitian_schreierLaplacian _ _ z
  have hv : ∀ f : G → ℂ,
      (1 - ε) * (∑ i, w i * ∑ x, ‖f (x * s i) - f x‖ ^ 2) ≤
          ∑ i, w' i * ∑ x, ‖f (x * s i) - f x‖ ^ 2 ∧
        ∑ i, w' i * ∑ x, ‖f (x * s i) - f x‖ ^ 2 ≤
          (1 + ε) * (∑ i, w i * ∑ x, ‖f (x * s i) - f x‖ ^ 2) := fun f => by
    have := h (EuclideanSpace ℂ G) (regularRepresentation G) (WithLp.toLp 2 f)
    simp only [norm_sq_regularRepresentation] at this
    exact this
  constructor
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      ((hH w').sub ((hH w).smul (star_trivial (1 - ε)))) fun f => ?_
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, quadratic_cayleySum,
      quadratic_cayleySum, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.zero_le_real]
    linarith [(hv f).1]
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      (((hH w).smul (star_trivial (1 + ε))).sub (hH w')) fun f => ?_
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, quadratic_cayleySum,
      quadratic_cayleySum, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.zero_le_real]
    linarith [(hv f).2]

end P0035
