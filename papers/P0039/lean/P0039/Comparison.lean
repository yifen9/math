module

public import P0039.Theorems
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

namespace P0039

open B0118 Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def tensorPerm (p : ℕ) (g : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → Fin p) :=
  precompose g

theorem tensorPerm_mul (p : ℕ) (g h : Equiv.Perm (Fin n)) :
    tensorPerm p (g * h) = tensorPerm p h * tensorPerm p g := by
  ext c x
  rfl

theorem tensorPerm_one (p : ℕ) : tensorPerm p (1 : Equiv.Perm (Fin n)) = 1 := by
  ext c x
  rfl

def tensorRepresentation (n p : ℕ) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n → Fin p) ℂ where
  toFun g := ⟨Equiv.Perm.permMatrix ℂ (tensorPerm p g), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]⟩
  map_one' := by
    apply Subtype.ext
    show Equiv.Perm.permMatrix ℂ (tensorPerm p (1 : Equiv.Perm (Fin n))) = 1
    rw [tensorPerm_one, Matrix.permMatrix_one]
  map_mul' g h := by
    apply Subtype.ext
    show Equiv.Perm.permMatrix ℂ (tensorPerm p (g * h)) =
      Equiv.Perm.permMatrix ℂ (tensorPerm p g) * Equiv.Perm.permMatrix ℂ (tensorPerm p h)
    rw [tensorPerm_mul, Matrix.permMatrix_mul]

theorem coe_tensorRepresentation_swap (p : ℕ) (i j : Fin n) :
    ((tensorRepresentation n p (Equiv.swap i j) : Matrix.unitaryGroup (Fin n → Fin p) ℂ) :
      Matrix (Fin n → Fin p) (Fin n → Fin p) ℂ) = swapOperator p i j := by
  ext c c'
  show (tensorPerm p (Equiv.swap i j)).toPEquiv.toMatrix c c' = swapOperator p i j c c'
  rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp only [Option.mem_def, Option.some.injEq, swapOperator]
  have e : tensorPerm p (Equiv.swap i j) c = c ∘ Equiv.swap i j := rfl
  rw [e]
  by_cases h : c' = c ∘ Equiv.swap i j
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem interchangeOperator_tensorRepresentation (p : ℕ) (u : Matrix (Fin n) (Fin n) ℝ) :
    interchangeOperator (tensorRepresentation n p) u = quantumCutHamiltonian p u := by
  simp only [interchangeOperator, quantumCutHamiltonian, coe_tensorRepresentation_swap]

theorem cor_tensor_comparison (p : ℕ) {v w : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v)
    (hw : IsWeight w) (h : (laplacian w - laplacian v).PosSemidef) :
    ((146 : ℂ) • quantumCutHamiltonian p w - quantumCutHamiltonian p v).PosSemidef := by
  have hc := thm_comparison n v w hv hw h (Fin n → Fin p) (tensorRepresentation n p)
  rwa [interchangeOperator_tensorRepresentation, interchangeOperator_tensorRepresentation] at hc

theorem cor_kron_reduction {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (l : List (Fin n))
    (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ) :
    (interchangeOperator ρ w - interchangeOperator ρ (eliminateList w l)).PosSemidef := by
  have e : interchangeOperator ρ w - interchangeOperator ρ (eliminateList w l) =
      interchangeOperator ρ ((1 : ℝ) • w - eliminateList w l) := by
    rw [← smul_interchangeOperator_sub]
    simp
  rw [e]
  refine posSemidef_interchangeOperator _ (fun ψ => ?_) ρ
  rw [interchangeEnergy_smul_sub]
  have h1 := sum_eliminateList_le (kronReductionInequality n) ψ l w hw
  have h2 := sum_sum_eq_two_mul_interchangeEnergy w hw.1 ψ
  have h3 := sum_sum_eq_two_mul_interchangeEnergy _ (isWeight_eliminateList hw l).1 ψ
  linarith

def starWeight (x : Fin n → ℝ) (k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if i = k then x j else 0) + (if j = k then x i else 0)

theorem interchangeOperator_starWeight (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ)
    (x : Fin n → ℝ) (k : Fin n) :
    interchangeOperator ρ (starWeight x k) =
      ∑ j, ((x j : ℝ) : ℂ) • (1 - (ρ (Equiv.swap j k) : Matrix ι ι ℂ)) := by
  set M : Fin n → Fin n → Matrix ι ι ℂ := fun i j => 1 - (ρ (Equiv.swap i j) : Matrix ι ι ℂ)
    with hM
  have hsym : ∀ i j, M i j = M j i := fun i j => by
    simp only [hM, Equiv.swap_comm]
  have hkk : M k k = 0 := by
    have e : Equiv.swap k k = (1 : Equiv.Perm (Fin n)) := Equiv.swap_self k
    simp only [hM, e, map_one]
    exact sub_self _
  have hterm : ∀ i j, (if i < j then ((starWeight x k i j : ℝ) : ℂ) • M i j else 0) =
      (if i = k then (if k < j then ((x j : ℝ) : ℂ) • M k j else 0) else 0) +
        (if j = k then (if i < k then ((x i : ℝ) : ℂ) • M i k else 0) else 0) := by
    intro i j
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi
      subst hj
      simp
    · subst hi
      simp [starWeight, hj]
    · subst hj
      simp [starWeight, hi]
    · simp [starWeight, hi, hj]
  have hj : ∀ j, ((x j : ℝ) : ℂ) • M j k =
      (if k < j then ((x j : ℝ) : ℂ) • M k j else 0) +
        (if j < k then ((x j : ℝ) : ℂ) • M j k else 0) := by
    intro j
    rcases lt_trichotomy j k with h | h | h
    · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h, zero_add]
    · subst h
      rw [ite_eq_right (lt_irrefl _), hkk, smul_zero, add_zero]
    · rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h), add_zero, hsym]
  change ∑ i, ∑ j, (if i < j then ((starWeight x k i j : ℝ) : ℂ) • M i j else 0) =
    ∑ j, ((x j : ℝ) : ℂ) • M j k
  rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_add_distrib]
  simp only [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i = k then
    (if k < j then ((x j : ℝ) : ℂ) • M k j else 0) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem isSymm_starWeight (x : Fin n → ℝ) (k : Fin n) : (starWeight x k).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    show (if j = k then x i else 0) + (if i = k then x j else 0) =
      (if i = k then x j else 0) + (if j = k then x i else 0)
    exact add_comm _ _

def productWeight (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j => x i * x j

theorem cor_octopus (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ) (k : Fin n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hk : x k = 0) :
    (((∑ i, x i : ℝ) : ℂ) • ∑ j, ((x j : ℝ) : ℂ) • (1 - (ρ (Equiv.swap j k) : Matrix ι ι ℂ)) -
      interchangeOperator ρ (productWeight x)).PosSemidef := by
  rw [← interchangeOperator_starWeight, smul_interchangeOperator_sub]
  refine posSemidef_interchangeOperator _ (fun ψ => ?_) ρ
  rw [interchangeEnergy_smul_sub]
  have hoct := octopus_inequality (tensorPowerRepresentation n n)
    (isOrthogonal_tensorPowerRepresentation n n) k x hx hk ψ
  simp only [swapEnergyRep_tensorPowerRepresentation] at hoct
  have hX : (productWeight x).IsSymm := Matrix.IsSymm.ext fun i j => mul_comm (x j) (x i)
  have h2 : ∑ i, ∑ j, x i * x j * swapEnergy n ψ i j =
      2 * interchangeEnergy n (productWeight x) ψ :=
    sum_sum_eq_two_mul_interchangeEnergy _ hX ψ
  have h3 := sum_sum_eq_two_mul_interchangeEnergy _ (isSymm_starWeight x k) ψ
  have e1 : ∀ i, ∑ j, (if i = k then x j else 0) * swapEnergy n ψ i j =
      if i = k then ∑ j, x j * swapEnergy n ψ k j else 0 := by
    intro i
    by_cases h : i = k
    · subst h
      simp
    · simp [h]
  have e2 : ∀ i, ∑ j, (if j = k then x i else 0) * swapEnergy n ψ i j =
      x i * swapEnergy n ψ i k := by
    intro i
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h4 : ∑ i, ∑ j, starWeight x k i j * swapEnergy n ψ i j =
      2 * ∑ j, x j * swapEnergy n ψ j k := by
    have e : ∀ i j, starWeight x k i j * swapEnergy n ψ i j =
        (if i = k then x j else 0) * swapEnergy n ψ i j +
          (if j = k then x i else 0) * swapEnergy n ψ i j := fun i j =>
      add_mul (if i = k then x j else 0) (if j = k then x i else 0) (swapEnergy n ψ i j)
    simp only [e, Finset.sum_add_distrib, e1, e2, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      swapEnergy_comm ψ k]
    ring
  have hK : interchangeEnergy n (starWeight x k) ψ = ∑ j, x j * swapEnergy n ψ j k := by
    linarith
  rw [hK]
  linarith

def completeWeight (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = j then 0 else 1

def variance (f : Fin n → ℝ) : ℝ := ∑ i, (f i - (∑ j, f j) / n) ^ 2

def spectralGap (w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨅ f : {f : Fin n → ℝ // 0 < variance f}, dirichletEnergy w f.1 / variance f.1

theorem isWeight_completeWeight : IsWeight (completeWeight n) := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, fun i => ?_, fun i j => ?_⟩
  · show (if j = i then (0 : ℝ) else 1) = if i = j then 0 else 1
    by_cases h : i = j
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  · show (if i = i then (0 : ℝ) else 1) = 0
    rw [ite_eq_left rfl]
  · show (0 : ℝ) ≤ if i = j then 0 else 1
    split_ifs <;> norm_num

theorem isWeight_smul {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) {c : ℝ} (hc : 0 ≤ c) :
    IsWeight (c • w) := by
  refine ⟨hw.1.smul c, fun i => ?_, fun i j => ?_⟩
  · rw [Matrix.smul_apply, hw.2.1 i, smul_zero]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hc (hw.2.2 i j)

theorem dirichletEnergy_nonneg {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (f : Fin n → ℝ) : 0 ≤ dirichletEnergy w f :=
  div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw.2.2 i j) (sq_nonneg _)) zero_le_two

theorem dirichletEnergy_smul (c : ℝ) (w : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) :
    dirichletEnergy (c • w) f = c * dirichletEnergy w f := by
  simp only [dirichletEnergy, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem variance_nonneg (f : Fin n → ℝ) : 0 ≤ variance f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dirichletEnergy_completeWeight (f : Fin n → ℝ) :
    dirichletEnergy (completeWeight n) f = n * variance f := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [dirichletEnergy]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set S := ∑ j, f j with hS
  have h1 : ∀ i j, completeWeight n i j * (f i - f j) ^ 2 = (f i - f j) ^ 2 := by
    intro i j
    simp only [completeWeight]
    split_ifs with h
    · subst h
      simp
    · rw [one_mul]
  have A : ∑ i, ∑ j, f i * f j = S ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have B : ∑ i : Fin n, ∑ _j : Fin n, f i ^ 2 = n * ∑ i, f i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have C : ∑ _i : Fin n, ∑ j : Fin n, f j ^ 2 = n * ∑ i, f i ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have D : ∑ i, ∑ j, (f i - f j) ^ 2 =
      ∑ i : Fin n, ∑ _j : Fin n, f i ^ 2 + ∑ _i : Fin n, ∑ j : Fin n, f j ^ 2 -
        2 * ∑ i, ∑ j, f i * f j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have E1 : variance f = ∑ i, f i ^ 2 - 2 * (S / n) * S + n * (S / n) ^ 2 := by
    have e : ∀ i, (f i - S / n) ^ 2 = f i ^ 2 - 2 * (S / n) * f i + (S / n) ^ 2 :=
      fun i => by ring
    rw [variance, ← hS, Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← hS, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [dirichletEnergy, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j,
    D, A, B, C, E1]
  field_simp
  ring

theorem isHermitian_laplacian {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm) :
    (laplacian w).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.isSymm_diagonal _).sub hw

theorem posSemidef_laplacian_sub {a b : Matrix (Fin n) (Fin n) ℝ} (ha : a.IsSymm) (hb : b.IsSymm)
    (h : ∀ f, dirichletEnergy b f ≤ dirichletEnergy a f) :
    (laplacian a - laplacian b).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_laplacian ha).sub (isHermitian_laplacian hb)) fun f => ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, dotProduct_laplacian_mulVec a ha,
    dotProduct_laplacian_mulVec b hb]
  linarith [h f]

theorem interchangeOperator_zero (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ) :
    interchangeOperator ρ 0 = 0 := by
  simp [interchangeOperator]

theorem interchangeOperator_smul (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ) (c : ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) :
    interchangeOperator ρ (c • u) = (c : ℂ) • interchangeOperator ρ u := by
  have h := smul_interchangeOperator_sub ρ c u 0
  rw [interchangeOperator_zero, sub_zero, sub_zero] at h
  exact h.symm

theorem cor_poincare_comparison {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : ∀ f, γ * variance f ≤ dirichletEnergy w f)
    (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ) :
    ((146 : ℂ) • interchangeOperator ρ w -
      ((γ / n : ℝ) : ℂ) • interchangeOperator ρ (completeWeight n)).PosSemidef := by
  have hv : IsWeight ((γ / n) • completeWeight n) :=
    isWeight_smul isWeight_completeWeight (div_nonneg hγ0 (Nat.cast_nonneg n))
  have hL : (laplacian w - laplacian ((γ / n) • completeWeight n)).PosSemidef := by
    refine posSemidef_laplacian_sub hw.1 hv.1 fun f => ?_
    rw [dirichletEnergy_smul, dirichletEnergy_completeWeight]
    by_cases hn : (n : ℝ) = 0
    · rw [hn, div_zero, zero_mul]
      exact dirichletEnergy_nonneg hw f
    · rw [← mul_assoc, div_mul_cancel₀ _ hn]
      exact hγ f
  have hc := thm_comparison n _ w hv hw hL ι ρ
  rwa [interchangeOperator_smul] at hc

theorem spectralGap_nonneg {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) :
    0 ≤ spectralGap w :=
  Real.iInf_nonneg fun f => div_nonneg (dirichletEnergy_nonneg hw f.1) f.2.le

theorem spectralGap_mul_variance_le {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (f : Fin n → ℝ) : spectralGap w * variance f ≤ dirichletEnergy w f := by
  rcases (variance_nonneg f).lt_or_eq with h | h
  · have hb : BddBelow (Set.range fun g : {g : Fin n → ℝ // 0 < variance g} =>
        dirichletEnergy w g.1 / variance g.1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨g, rfl⟩
      exact div_nonneg (dirichletEnergy_nonneg hw g.1) g.2.le
    have hle : spectralGap w ≤ dirichletEnergy w f / variance f := ciInf_le hb ⟨f, h⟩
    rwa [le_div_iff₀ h] at hle
  · rw [← h, mul_zero]
    exact dirichletEnergy_nonneg hw f

theorem cor_spectral_gap {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ) :
    ((146 : ℂ) • interchangeOperator ρ w -
      ((spectralGap w / n : ℝ) : ℂ) • interchangeOperator ρ (completeWeight n)).PosSemidef :=
  cor_poincare_comparison hw (spectralGap_nonneg hw) (spectralGap_mul_variance_le hw) ρ

theorem cor_complete_graph {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ : ∀ f, γ * variance f ≤ dirichletEnergy w f)
    (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ) :
    (((146 * n / γ : ℝ) : ℂ) • interchangeOperator ρ w -
      interchangeOperator ρ (completeWeight n)).PosSemidef := by
  have hw' : IsWeight ((n / γ) • w) :=
    isWeight_smul hw (div_nonneg (Nat.cast_nonneg n) hγ0.le)
  have hL : (laplacian ((n / γ) • w) - laplacian (completeWeight n)).PosSemidef := by
    refine posSemidef_laplacian_sub hw'.1 isWeight_completeWeight.1 fun f => ?_
    rw [dirichletEnergy_smul, dirichletEnergy_completeWeight]
    calc (n : ℝ) * variance f = n / γ * (γ * variance f) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hγ0.ne']
      _ ≤ n / γ * dirichletEnergy w f :=
          mul_le_mul_of_nonneg_left (hγ f) (div_nonneg (Nat.cast_nonneg n) hγ0.le)
  have hc := thm_comparison n _ _ isWeight_completeWeight hw' hL ι ρ
  rw [interchangeOperator_smul, smul_smul] at hc
  have e : (146 : ℂ) * ((n / γ : ℝ) : ℂ) = ((146 * n / γ : ℝ) : ℂ) := by
    rw [mul_div_assoc, Complex.ofReal_mul]
    norm_num
  rwa [e] at hc

theorem dotProduct_smul_one_sub_swapOperator (p : ℕ) (c : ℝ) (i j : Fin n)
    (ψ : (Fin n → Fin p) → ℂ) :
    star ψ ⬝ᵥ (((c : ℂ) • (1 - swapOperator p i j)) *ᵥ ψ) =
      ((c * swapEnergy p ψ i j : ℝ) : ℂ) := by
  rw [smul_mulVec, dotProduct_smul, quadraticForm_one_sub_swapOperator, smul_eq_mul,
    Complex.ofReal_mul]

theorem isHermitian_smul_one_sub_swapOperator (p : ℕ) (c : ℝ) (i j : Fin n) :
    ((c : ℂ) • (1 - swapOperator p i j)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
    swapOperator_conjTranspose, Complex.star_def, Complex.conj_ofReal]

theorem isHermitian_finsetSum {κ μ : Type} (s : Finset κ) (f : κ → Matrix μ μ ℂ)
    (h : ∀ a, (f a).IsHermitian) : (∑ a ∈ s, f a).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => h a

theorem cor_vertex_operator (p : ℕ) (hp : 2 ≤ p) (k : Fin n) (u : Fin n → ℝ)
    (hu : ∑ i, u i = 0) :
    (∑ i, (((p : ℝ) * u i ^ 2 : ℝ) : ℂ) • (1 - swapOperator p i k) -
      ∑ i, ∑ j, ((u i * u j : ℝ) : ℂ) • (1 - swapOperator p i j)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_finsetSum _ _ fun i => isHermitian_smul_one_sub_swapOperator p _ i k).sub
      (isHermitian_finsetSum _ _ fun i => isHermitian_finsetSum _ _ fun j =>
        isHermitian_smul_one_sub_swapOperator p _ i j)) fun ψ => ?_
  simp only [sub_mulVec, dotProduct_sub, sum_mulVec, dotProduct_sum,
    dotProduct_smul_one_sub_swapOperator]
  have e : ∑ i, (((p : ℝ) * u i ^ 2 * swapEnergy p ψ i k : ℝ) : ℂ) -
      ∑ i, ∑ j, ((u i * u j * swapEnergy p ψ i j : ℝ) : ℂ) =
      (((∑ i, (p : ℝ) * u i ^ 2 * swapEnergy p ψ i k) -
        ∑ i, ∑ j, u i * u j * swapEnergy p ψ i j : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_sum]
  rw [e]
  refine Complex.zero_le_real.mpr ?_
  have h := quadratic_le_vertex_weighted (Fin n) p hp ψ k u hu
  have e2 : ∑ i, (p : ℝ) * u i ^ 2 * swapEnergy p ψ i k =
      (p : ℝ) * ∑ i, swapEnergy p ψ i k * u i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem cor_comparison_small_n (hn : n ≤ 1) (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ)
    (u : Matrix (Fin n) (Fin n) ℝ) : interchangeOperator ρ u = 0 := by
  unfold interchangeOperator
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h : ¬ i < j := by
    intro h
    have h1 := j.isLt
    have h2 : i.val < j.val := h
    omega
  rw [ite_eq_right h]

theorem interchangeOperator_sub_smul (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ) (c : ℝ)
    (w w' : Matrix (Fin n) (Fin n) ℝ) :
    interchangeOperator ρ w' - (c : ℂ) • interchangeOperator ρ w =
      interchangeOperator ρ (w' - c • w) := by
  have h := smul_interchangeOperator_sub ρ 1 w' (c • w)
  simp only [Complex.ofReal_one, one_smul, interchangeOperator_smul] at h
  exact h

theorem posSemidef_interchangeOperator_of_tensor (u : Matrix (Fin n) (Fin n) ℝ)
    (h : (quantumCutHamiltonian n u).PosSemidef)
    (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ) : (interchangeOperator ρ u).PosSemidef := by
  refine posSemidef_interchangeOperator u (fun ψ => ?_) ρ
  have h1 := h.dotProduct_mulVec_nonneg ψ
  rw [quadraticForm_quantumCutHamiltonian] at h1
  exact Complex.zero_le_real.mp h1

theorem cor_sparsifier_all_representations (w w' : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    ((quantumCutHamiltonian n w' - ((1 - ε : ℝ) : ℂ) • quantumCutHamiltonian n w).PosSemidef ∧
      (((1 + ε : ℝ) : ℂ) • quantumCutHamiltonian n w - quantumCutHamiltonian n w').PosSemidef) ↔
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup κ ℂ),
      (interchangeOperator ρ w' - ((1 - ε : ℝ) : ℂ) • interchangeOperator ρ w).PosSemidef ∧
      (((1 + ε : ℝ) : ℂ) • interchangeOperator ρ w - interchangeOperator ρ w').PosSemidef := by
  constructor
  · rintro ⟨h1, h2⟩ κ _ _ ρ
    simp only [← interchangeOperator_tensorRepresentation] at h1 h2
    rw [interchangeOperator_sub_smul] at h1
    rw [smul_interchangeOperator_sub] at h2
    rw [interchangeOperator_tensorRepresentation] at h1 h2
    rw [interchangeOperator_sub_smul, smul_interchangeOperator_sub]
    exact ⟨posSemidef_interchangeOperator_of_tensor _ h1 ρ,
      posSemidef_interchangeOperator_of_tensor _ h2 ρ⟩
  · intro h
    have h' := h (Fin n → Fin n) (tensorRepresentation n n)
    simp only [interchangeOperator_tensorRepresentation] at h'
    exact h'

theorem dirichletEnergy_update {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (k : Fin n)
    (f : Fin n → ℝ) (t : ℝ) :
    dirichletEnergy w (Function.update f k t) =
      (∑ i, ∑ j, (if i = k ∨ j = k then 0 else w i j * (f i - f j) ^ 2)) / 2 +
        ((∑ a, w k a) * t ^ 2 - 2 * t * (∑ j, w k j * f j) + ∑ j, w k j * f j ^ 2) := by
  obtain ⟨hs, hd, _⟩ := hw
  have hg : ∀ i j, w i j * (Function.update f k t i - Function.update f k t j) ^ 2 =
      (if i = k ∨ j = k then 0 else w i j * (f i - f j) ^ 2) +
        (if i = k then w k j * (t - f j) ^ 2 else 0) +
        (if j = k then w i k * (f i - t) ^ 2 else 0) := by
    intro i j
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi hj
      simp [hd]
    · subst hi
      simp [hj]
    · subst hj
      simp [hi]
    · simp [hi, hj]
  have h2 : ∑ i, ∑ j, (if i = k then w k j * (t - f j) ^ 2 else 0) =
      ∑ j, w k j * (t - f j) ^ 2 := by
    rw [Finset.sum_comm]
    simp
  have h3 : ∑ i, ∑ j, (if j = k then w i k * (f i - t) ^ 2 else 0) =
      ∑ j, w k j * (t - f j) ^ 2 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ => by rw [hs.apply k i]; ring
  have hexp : ∑ j, w k j * (t - f j) ^ 2 =
      (∑ a, w k a) * t ^ 2 - 2 * t * (∑ j, w k j * f j) + ∑ j, w k j * f j ^ 2 := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold dirichletEnergy
  simp_rw [hg, Finset.sum_add_distrib]
  rw [h2, h3, hexp]
  ring

theorem cor_vertexElimination_le {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (k : Fin n)
    (f : Fin n → ℝ) (t : ℝ) :
    dirichletEnergy (vertexElimination w k) f ≤ dirichletEnergy w (Function.update f k t) := by
  rw [dirichletEnergy_vertexElimination hw, dirichletEnergy_update hw, dirichletEnergy_update hw]
  have hn := hw.2.2
  generalize hW : ∑ a, w k a = W
  generalize hS : ∑ j, w k j * f j = S
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun a _ => hn k a : 0 ≤ ∑ a, w k a) with h0 | hpos
  · have hz : ∀ a, w k a = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hn k a).1 h0.symm a (Finset.mem_univ a)
    simp only [hz, zero_mul, Finset.sum_const_zero] at hW hS
    subst hW hS
    simp
  · rw [hW] at hpos
    have hW0 : W ≠ 0 := hpos.ne'
    obtain ⟨q, rfl⟩ : ∃ q, S = W * q := ⟨S / W, (mul_div_cancel₀ S hW0).symm⟩
    rw [mul_div_cancel_left₀ q hW0]
    nlinarith [mul_nonneg hpos.le (sq_nonneg (t - q))]

theorem dirichletEnergy_eliminateList_le (l : List (Fin n)) (f : Fin n → ℝ) :
    ∀ (w : Matrix (Fin n) (Fin n) ℝ), IsWeight w → ∀ g : Fin n → ℝ, (∀ i, i ∉ l → g i = f i) →
      dirichletEnergy (eliminateList w l) f ≤ dirichletEnergy w g := by
  induction l with
  | nil =>
    intro w _ g hg
    obtain rfl : g = f := funext fun i => hg i (by simp)
    exact le_rfl
  | cons k l ih =>
    intro w hw g hg
    have hg' : ∀ i, i ∉ l → Function.update g k (f k) i = f i := by
      intro i hi
      by_cases hik : i = k
      · subst hik
        simp
      · rw [Function.update_of_ne hik]
        exact hg i fun h => (List.mem_cons.1 h).elim hik hi
    have h1 := ih (vertexElimination w k) (isWeight_vertexElimination hw k) _ hg'
    have h2 := cor_vertexElimination_le hw k (Function.update g k (f k)) (g k)
    have h3 : Function.update (Function.update g k (f k)) k (g k) = g := by simp
    rw [h3] at h2
    rw [eliminateList]
    exact h1.trans h2

theorem cor_eliminateList_min {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (l : List (Fin n)) (f : Fin n → ℝ) :
    (∃ g : Fin n → ℝ, (∀ i, i ∉ l → g i = f i) ∧
      dirichletEnergy (eliminateList w l) f = dirichletEnergy w g) ∧
    ∀ g : Fin n → ℝ, (∀ i, i ∉ l → g i = f i) →
      dirichletEnergy (eliminateList w l) f ≤ dirichletEnergy w g :=
  ⟨exists_extension_eliminateList hw l f, dirichletEnergy_eliminateList_le l f w hw⟩

theorem cor_eliminateList_mono {v w : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v)
    (hw : IsWeight w) (h : (laplacian w - laplacian v).PosSemidef) (l : List (Fin n)) :
    (laplacian (eliminateList w l) - laplacian (eliminateList v l)).PosSemidef := by
  refine posSemidef_laplacian_sub (isWeight_eliminateList hw l).1
    (isWeight_eliminateList hv l).1 fun f => ?_
  obtain ⟨g, hg, he⟩ := exists_extension_eliminateList hw l f
  have h1 := dirichletEnergy_eliminateList_le l f v hv g hg
  have h2 := dirichletEnergy_le_of_posSemidef hv.1 hw.1 h g
  rw [he]
  exact h1.trans h2

def permRepresentation (n : ℕ) : Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n) ℂ where
  toFun g := ⟨Equiv.Perm.permMatrix ℂ g⁻¹, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]⟩
  map_one' := by
    apply Subtype.ext
    show Equiv.Perm.permMatrix ℂ (1 : Equiv.Perm (Fin n))⁻¹ = 1
    rw [inv_one, Matrix.permMatrix_one]
  map_mul' g h := by
    apply Subtype.ext
    show Equiv.Perm.permMatrix ℂ (g * h)⁻¹ =
      Equiv.Perm.permMatrix ℂ g⁻¹ * Equiv.Perm.permMatrix ℂ h⁻¹
    rw [_root_.mul_inv_rev, Matrix.permMatrix_mul]

theorem coe_permRepresentation_swap_apply (i j a b : Fin n) :
    ((permRepresentation n (Equiv.swap i j) : Matrix.unitaryGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) a b = if Equiv.swap i j a = b then 1 else 0 := by
  show (Equiv.swap i j)⁻¹.toPEquiv.toMatrix a b = _
  rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.swap_inv]
  simp only [Option.mem_def, Option.some.injEq]

theorem sum_lt_swap_indicator_self {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm) (a : Fin n) :
    ∑ i, ∑ j, (if i < j then w i j * ((if a = a then (1 : ℝ) else 0) -
      (if Equiv.swap i j a = a then 1 else 0)) else 0) = laplacian w a a := by
  have hterm : ∀ i j, (if i < j then w i j * ((if a = a then (1 : ℝ) else 0) -
      (if Equiv.swap i j a = a then 1 else 0)) else 0) =
      (if i = a then (if a < j then w a j else 0) else 0) +
        (if j = a then (if i < a then w i a else 0) else 0) := by
    intro i j
    by_cases hij : i < j
    · by_cases hi : i = a
      · subst hi
        simp [Equiv.swap_apply_left, hij, (ne_of_lt hij).symm]
      · by_cases hj : j = a
        · subst hj
          simp [Equiv.swap_apply_right, hij, hi]
        · simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj), hi, hj, hij]
    · by_cases hi : i = a
      · subst hi
        simp [hij]
      · by_cases hj : j = a
        · subst hj
          simp [hij, hi]
        · simp [hi, hj, hij]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i = a then (if a < j then w a j else 0) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [laplacian, Matrix.sub_apply, Matrix.diagonal_apply_eq]
  have hsplit : ∀ j, w a j = (if a < j then w a j else 0) + (if j < a then w j a else 0) +
      (if j = a then w a a else 0) := by
    intro j
    rcases lt_trichotomy a j with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h), ite_eq_right (ne_of_lt h).symm]
      ring
    · subst h
      simp
    · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h, ite_eq_right (ne_of_lt h), hw.apply a j]
      ring
  rw [Finset.sum_congr rfl fun j _ => hsplit j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem sum_lt_swap_indicator_ne {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm) {a b : Fin n}
    (hab : a ≠ b) :
    ∑ i, ∑ j, (if i < j then w i j * ((if a = b then (1 : ℝ) else 0) -
      (if Equiv.swap i j a = b then 1 else 0)) else 0) = laplacian w a b := by
  have hterm : ∀ i j, (if i < j then w i j * ((if a = b then (1 : ℝ) else 0) -
      (if Equiv.swap i j a = b then 1 else 0)) else 0) =
      (if j = b then (if i = a then (if a < b then -w a b else 0) else 0) else 0) +
        (if j = a then (if i = b then (if b < a then -w b a else 0) else 0) else 0) := by
    intro i j
    rw [ite_eq_right hab, zero_sub]
    by_cases hi : i = a
    · subst hi
      rw [Equiv.swap_apply_left]
      by_cases hj : j = b
      · subst hj
        simp [hab]
      · simp [hj, hab]
    · by_cases hj : j = a
      · subst hj
        rw [Equiv.swap_apply_right]
        by_cases hib : i = b
        · subst hib
          simp [hi]
        · simp [hi, hib]
      · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj), ite_eq_right hab]
        simp [hi, hj]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [laplacian, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hab]
  rcases lt_or_gt_of_ne hab with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h)]
    ring
  · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h, hw.apply b a]
    ring

theorem interchangeOperator_permRepresentation {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm) :
    interchangeOperator (permRepresentation n) w = (laplacian w).map (fun x : ℝ => (x : ℂ)) := by
  ext a b
  have hreal : ∑ i, ∑ j, (if i < j then w i j * ((if a = b then (1 : ℝ) else 0) -
      (if Equiv.swap i j a = b then 1 else 0)) else 0) = laplacian w a b := by
    by_cases hab : a = b
    · subst hab
      exact sum_lt_swap_indicator_self hw a
    · exact sum_lt_swap_indicator_ne hw hab
  rw [Matrix.map_apply, ← hreal]
  unfold interchangeOperator
  rw [Matrix.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [ite_eq_left hij, ite_eq_left hij, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      coe_permRepresentation_swap_apply]
    split_ifs <;> simp
  · rw [ite_eq_right hij, ite_eq_right hij, Matrix.zero_apply, Complex.ofReal_zero]

theorem octopus_swapEnergy (p : ℕ) (k : Fin n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hk : x k = 0) (ψ : (Fin n → Fin p) → ℂ) :
    ∑ i, ∑ j, x i * x j * swapEnergy p ψ i j ≤
      2 * (∑ i, x i) * ∑ j, x j * swapEnergy p ψ j k := by
  have h := octopus_inequality (tensorPowerRepresentation n p)
    (isOrthogonal_tensorPowerRepresentation n p) k x hx hk ψ
  simpa only [swapEnergyRep_tensorPowerRepresentation] using h

def pairVector (x y : Fin n) (a b : ℝ) : Fin n → ℝ := fun i =>
  (if i = x then a else 0) + (if i = y then b else 0)

theorem sum_pairVector_mul (x y : Fin n) (a b : ℝ) (F : Fin n → ℝ) :
    ∑ j, pairVector x y a b j * F j = a * F x + b * F y := by
  simp only [pairVector, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem sum_pairVector (x y : Fin n) (a b : ℝ) : ∑ j, pairVector x y a b j = a + b := by
  have h := sum_pairVector_mul x y a b (fun _ => 1)
  simp only [mul_one] at h
  exact h

theorem le_of_forall_le_one_add_mul {E B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → E ≤ (1 + t) * B) : E ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hB1 : 0 < B + 1 := by linarith
  have ht : 0 < ε / (B + 1) := div_pos hε hB1
  have h1 := h _ ht
  have h2 : ε / (B + 1) * B ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB1]
    nlinarith
  nlinarith

theorem cor_sqrt_triangle {p : ℕ} (ψ : (Fin n → Fin p) → ℂ) {x y z : Fin n} (hxz : x ≠ z)
    (hyz : y ≠ z) :
    (∀ a b : ℝ, 0 < a → 0 < b →
      a * b / (a + b) * swapEnergy p ψ x y ≤ a * swapEnergy p ψ x z + b * swapEnergy p ψ y z) ∧
    Real.sqrt (swapEnergy p ψ x y) ≤
      Real.sqrt (swapEnergy p ψ x z) + Real.sqrt (swapEnergy p ψ y z) ∧
    Real.sqrt (swapEnergy p ψ x y) ≤ 2 * Real.sqrt (swapEnergy p ψ x z) +
      Real.sqrt ((Real.sqrt (swapEnergy p ψ x z) - Real.sqrt (swapEnergy p ψ y z)) ^ 2) := by
  have H : ∀ a b : ℝ, 0 < a → 0 < b →
      a * b / (a + b) * swapEnergy p ψ x y ≤
        a * swapEnergy p ψ x z + b * swapEnergy p ψ y z := by
    intro a b ha hb
    have hx : ∀ i, 0 ≤ pairVector x y a b i := fun i => by
      simp only [pairVector]
      split_ifs <;> linarith
    have hk : pairVector x y a b z = 0 := by
      simp [pairVector, Ne.symm hxz, Ne.symm hyz]
    have h := octopus_swapEnergy p z _ hx hk ψ
    have e1 : ∑ i, ∑ j, pairVector x y a b i * pairVector x y a b j * swapEnergy p ψ i j =
        ∑ i, pairVector x y a b i * ∑ j, pairVector x y a b j * swapEnergy p ψ i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, sum_pairVector] at h
    simp only [sum_pairVector_mul] at h
    rw [swapEnergy_self, swapEnergy_self, swapEnergy_comm ψ y x] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨H, ?_⟩
  set A := swapEnergy p ψ x z
  set B := swapEnergy p ψ y z
  set E := swapEnergy p ψ x y
  have hA0 : 0 ≤ A := swapEnergy_nonneg ψ x z
  have hB0 : 0 ≤ B := swapEnergy_nonneg ψ y z
  have hmain : Real.sqrt E ≤ Real.sqrt A + Real.sqrt B := by
    rcases eq_or_lt_of_le hA0 with hA1 | hA1
    · have hEB : E ≤ B := by
        refine le_of_forall_le_one_add_mul hB0 fun t ht => ?_
        have h := H 1 t one_pos ht
        rw [← hA1, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at h
        nlinarith
      rw [← hA1, Real.sqrt_zero, zero_add]
      exact Real.sqrt_le_sqrt hEB
    rcases eq_or_lt_of_le hB0 with hB1 | hB1
    · have hEA : E ≤ A := by
        refine le_of_forall_le_one_add_mul hA0 fun t ht => ?_
        have h := H t 1 ht one_pos
        rw [← hB1, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at h
        nlinarith
      rw [← hB1, Real.sqrt_zero, add_zero]
      exact Real.sqrt_le_sqrt hEA
    have ha := Real.sqrt_pos.mpr hB1
    have hb := Real.sqrt_pos.mpr hA1
    have h := H (Real.sqrt B) (Real.sqrt A) ha hb
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at h
    have hsA := Real.sq_sqrt hA0
    have hsB := Real.sq_sqrt hB0
    have hkey : Real.sqrt B * A + Real.sqrt A * B =
        Real.sqrt A * Real.sqrt B * (Real.sqrt A + Real.sqrt B) := by
      linear_combination (-Real.sqrt B) * hsA + (-Real.sqrt A) * hsB
    rw [hkey] at h
    have hab : 0 < Real.sqrt B * Real.sqrt A := mul_pos ha hb
    have hE2 : E ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
      nlinarith
    calc Real.sqrt E ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) := Real.sqrt_le_sqrt hE2
      _ = Real.sqrt A + Real.sqrt B := Real.sqrt_sq (by positivity)
  refine ⟨hmain, ?_⟩
  rw [Real.sqrt_sq_eq_abs]
  have h1 := le_abs_self (Real.sqrt B - Real.sqrt A)
  rw [abs_sub_comm] at h1
  linarith

theorem sum_weighted_octopus {p : ℕ} (ψ : (Fin n → Fin p) → ℂ) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, x i * y i = 0) (s : ℝ)
    (hs : ∑ i, x i = s) :
    (∑ k, y k) * ∑ i, ∑ j, x i * x j * swapEnergy p ψ i j ≤
      2 * s * ∑ i, ∑ j, x i * y j * swapEnergy p ψ i j := by
  have hk : ∀ k, y k * ∑ i, ∑ j, x i * x j * swapEnergy p ψ i j ≤
      ∑ j, 2 * s * (x j * y k * swapEnergy p ψ j k) := by
    intro k
    have e : ∑ j, 2 * s * (x j * y k * swapEnergy p ψ j k) =
        y k * (2 * s * ∑ j, x j * swapEnergy p ψ j k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    rcases eq_or_lt_of_le (hy k) with h | h
    · rw [← h]
      simp
    · have hxk : x k = 0 := by
        rcases mul_eq_zero.1 (hxy k) with h1 | h1
        · exact h1
        · exact absurd h1 h.ne'
      have ho := octopus_swapEnergy p k x hx hxk ψ
      rw [hs] at ho
      exact mul_le_mul_of_nonneg_left ho (hy k)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  rw [← Finset.sum_mul,
    Finset.sum_comm (f := fun k j => 2 * s * (x j * y k * swapEnergy p ψ j k))] at hsum
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

def positiveSide (c : Fin n → ℝ) : Fin n → ℝ := fun i => max (c i) 0

def negativeSide (c : Fin n → ℝ) : Fin n → ℝ := fun i => max (-c i) 0

theorem positiveSide_nonneg (c : Fin n → ℝ) (i : Fin n) : 0 ≤ positiveSide c i :=
  le_max_right _ _

theorem negativeSide_nonneg (c : Fin n → ℝ) (i : Fin n) : 0 ≤ negativeSide c i :=
  le_max_right _ _

theorem positiveSide_mul_negativeSide (c : Fin n → ℝ) (i : Fin n) :
    positiveSide c i * negativeSide c i = 0 := by
  simp only [positiveSide, negativeSide]
  rcases le_total (c i) 0 with h | h
  · rw [max_eq_right h, zero_mul]
  · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]

theorem positiveSide_sub_negativeSide (c : Fin n → ℝ) (i : Fin n) :
    positiveSide c i - negativeSide c i = c i := by
  simp only [positiveSide, negativeSide]
  rcases le_total (c i) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

theorem cor_rank_one_two {v w : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v) (hw : IsWeight w)
    (c : Fin n → ℝ) (hc : laplacian w - laplacian v = Matrix.vecMulVec c c)
    (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ) :
    ((2 : ℂ) • interchangeOperator ρ w - interchangeOperator ρ v).PosSemidef := by
  have e : (2 : ℂ) • interchangeOperator ρ w - interchangeOperator ρ v =
      interchangeOperator ρ ((2 : ℝ) • w - v) := by
    rw [← smul_interchangeOperator_sub]
    norm_num
  rw [e]
  refine posSemidef_interchangeOperator _ (fun ψ => ?_) ρ
  rw [interchangeEnergy_smul_sub]
  have hrow : ∀ (u : Matrix (Fin n) (Fin n) ℝ) i, ∑ j, laplacian u i j = 0 := by
    intro u i
    simp only [laplacian, Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.diagonal_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]
  have hci : ∀ i, c i * ∑ j, c j = 0 := by
    intro i
    have h2 : ∑ j, (laplacian w - laplacian v) i j = 0 := by
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hrow, sub_self]
    rw [hc] at h2
    simp only [Matrix.vecMulVec_apply] at h2
    rw [← Finset.mul_sum] at h2
    exact h2
  have hsc : ∑ i, c i = 0 := by
    have h : (∑ i, c i) ^ 2 = 0 := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => hci i
    exact (pow_eq_zero_iff two_ne_zero).mp h
  have hoff : ∀ i j, i ≠ j → v i j = w i j + c i * c j := by
    intro i j hij
    have h := congrFun (congrFun hc i) j
    simp only [laplacian, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij,
      Matrix.vecMulVec_apply] at h
    linarith
  have hneg : ∀ i j, -(c i * c j) ≤ w i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [hw.2.1 i]
      nlinarith [sq_nonneg (c i)]
    · have h := hv.2.2 i j
      rw [hoff i j hij] at h
      linarith
  have hb : ∀ i j, positiveSide c i * negativeSide c j + negativeSide c i * positiveSide c j ≤
      w i j := by
    intro i j
    have h1 := hneg i j
    have h2 := hw.2.2 i j
    simp only [positiveSide, negativeSide]
    rcases le_total (c i) 0 with hi | hi <;> rcases le_total (c j) 0 with hj | hj
    · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), max_eq_right hj,
        max_eq_left (neg_nonneg.mpr hj)]
      linarith
    · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), max_eq_left hj,
        max_eq_right (neg_nonpos.mpr hj)]
      linarith
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), max_eq_right hj,
        max_eq_left (neg_nonneg.mpr hj)]
      linarith
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), max_eq_left hj,
        max_eq_right (neg_nonpos.mpr hj)]
      linarith
  have hVW : ∑ i, ∑ j, v i j * swapEnergy n ψ i j = ∑ i, ∑ j, w i j * swapEnergy n ψ i j +
      ∑ i, ∑ j, c i * c j * swapEnergy n ψ i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      rw [swapEnergy_self]
      ring
    · rw [hoff i j hij]
      ring
  have hZ : ∑ i, ∑ j, negativeSide c i * positiveSide c j * swapEnergy n ψ i j =
      ∑ i, ∑ j, positiveSide c i * negativeSide c j * swapEnergy n ψ i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [swapEnergy_comm ψ j i]
    ring
  have hcc : ∑ i, ∑ j, c i * c j * swapEnergy n ψ i j =
      ∑ i, ∑ j, positiveSide c i * positiveSide c j * swapEnergy n ψ i j +
        ∑ i, ∑ j, negativeSide c i * negativeSide c j * swapEnergy n ψ i j -
        2 * ∑ i, ∑ j, positiveSide c i * negativeSide c j * swapEnergy n ψ i j := by
    have e : ∀ i j, c i * c j * swapEnergy n ψ i j =
        positiveSide c i * positiveSide c j * swapEnergy n ψ i j +
          negativeSide c i * negativeSide c j * swapEnergy n ψ i j -
          positiveSide c i * negativeSide c j * swapEnergy n ψ i j -
          negativeSide c i * positiveSide c j * swapEnergy n ψ i j := by
      intro i j
      rw [← positiveSide_sub_negativeSide c i, ← positiveSide_sub_negativeSide c j]
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hZ]
    ring
  have hWZ : 2 * ∑ i, ∑ j, positiveSide c i * negativeSide c j * swapEnergy n ψ i j ≤
      ∑ i, ∑ j, w i j * swapEnergy n ψ i j := by
    rw [two_mul]
    nth_rewrite 2 [← hZ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hE := swapEnergy_nonneg ψ i j
    nlinarith [hb i j]
  have hsN : ∑ i, negativeSide c i = ∑ i, positiveSide c i := by
    have h : ∑ i, (positiveSide c i - negativeSide c i) = 0 := by
      simp only [positiveSide_sub_negativeSide]
      exact hsc
    rw [Finset.sum_sub_distrib] at h
    linarith
  have hX := sum_weighted_octopus ψ (positiveSide c) (negativeSide c) (positiveSide_nonneg c)
    (negativeSide_nonneg c) (positiveSide_mul_negativeSide c) _ rfl
  have hY := sum_weighted_octopus ψ (negativeSide c) (positiveSide c) (negativeSide_nonneg c)
    (positiveSide_nonneg c) (fun i => by rw [mul_comm]; exact positiveSide_mul_negativeSide c i)
    _ hsN
  rw [hsN] at hX
  rw [hZ] at hY
  have hXY : ∑ i, ∑ j, positiveSide c i * positiveSide c j * swapEnergy n ψ i j ≤
        2 * ∑ i, ∑ j, positiveSide c i * negativeSide c j * swapEnergy n ψ i j ∧
      ∑ i, ∑ j, negativeSide c i * negativeSide c j * swapEnergy n ψ i j ≤
        2 * ∑ i, ∑ j, positiveSide c i * negativeSide c j * swapEnergy n ψ i j := by
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ => positiveSide_nonneg c i :
        0 ≤ ∑ i, positiveSide c i) with h0 | hpos
    · have hP0 : ∀ i, positiveSide c i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => positiveSide_nonneg c i).1 h0.symm i
          (Finset.mem_univ i)
      have hN0 : ∀ i, negativeSide c i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => negativeSide_nonneg c i).1
          (hsN.trans h0.symm) i (Finset.mem_univ i)
      simp [hP0, hN0]
    · exact ⟨le_of_mul_le_mul_left (by linarith) hpos, le_of_mul_le_mul_left (by linarith) hpos⟩
  have h2w := sum_sum_eq_two_mul_interchangeEnergy w hw.1 ψ
  have h2v := sum_sum_eq_two_mul_interchangeEnergy v hv.1 ψ
  linarith [hXY.1, hXY.2]

end

end P0039
