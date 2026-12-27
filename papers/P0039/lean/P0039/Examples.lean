module

public import P0039.Comparison

@[expose] public section

namespace P0039

open B0118 Finset Matrix
open scoped ComplexOrder

noncomputable section

theorem swapEnergy_ofReal {V : Type} [Fintype V] [DecidableEq V] {p : ℕ}
    (f : (V → Fin p) → ℝ) (i j : V) :
    swapEnergy p (fun c => (f c : ℂ)) i j = ∑ c, f c * (f c - f (c ∘ Equiv.swap i j)) := by
  unfold swapEnergy
  have h : ∀ c : V → Fin p, star ((f c : ℂ)) * ((f c : ℂ) - (f (c ∘ Equiv.swap i j) : ℂ)) =
      ((f c * (f c - f (c ∘ Equiv.swap i j)) : ℝ) : ℂ) := by
    intro c
    rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_sub]
  simp only [h]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

def fourEquiv : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 where
  toFun c := (c 0, c 1, c 2, c 3)
  invFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  left_inv c := by
    funext k
    fin_cases k <;> rfl
  right_inv t := rfl

def fiveEquiv : (Fin 5 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 where
  toFun c := (c 0, c 1, c 2, c 3, c 4)
  invFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]
  left_inv c := by
    funext k
    fin_cases k <;> rfl
  right_inv t := rfl

theorem sum_four (F : (Fin 4 → Fin 2) → ℝ) :
    ∑ c, F c = ∑ a, ∑ b, ∑ c, ∑ d, F ![a, b, c, d] := by
  rw [← Equiv.sum_comp fourEquiv.symm F]
  simp only [Fintype.sum_prod_type]
  rfl

theorem sum_five (F : (Fin 5 → Fin 2) → ℝ) :
    ∑ c, F c = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F ![a, b, c, d, e] := by
  rw [← Equiv.sum_comp fiveEquiv.symm F]
  simp only [Fintype.sum_prod_type]
  rfl

def cliqueWeight : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

def bipartiteWeight : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 1; 0, 0, 1, 1; 1, 1, 0, 0; 1, 1, 0, 0]

def cutVector : Fin 4 → ℝ := ![1, 1, -1, -1]

theorem isWeight_cliqueWeight : IsWeight cliqueWeight := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, fun i => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> norm_num [cliqueWeight]

theorem isWeight_bipartiteWeight : IsWeight bipartiteWeight := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, fun i => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> norm_num [bipartiteWeight]

theorem laplacian_bipartite_sub_clique :
    laplacian bipartiteWeight - laplacian cliqueWeight = vecMulVec cutVector cutVector := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [laplacian, cliqueWeight, bipartiteWeight, cutVector, vecMulVec, Fin.sum_univ_four]

theorem posSemidef_laplacian_bipartite_sub_clique :
    (laplacian bipartiteWeight - laplacian cliqueWeight).PosSemidef := by
  rw [laplacian_bipartite_sub_clique]
  have h := posSemidef_vecMulVec_self_star cutVector
  rwa [star_trivial] at h

def singletAmp : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![-1, 0]]

def pairAmp (c : Fin 4 → Fin 2) : ℝ := singletAmp (c 0) (c 1) * singletAmp (c 2) (c 3)

def pairState : (Fin 4 → Fin 2) → ℂ := fun c => (pairAmp c : ℂ)

def anchorAmp (c : Fin 5 → Fin 2) : ℝ :=
  singletAmp (c 0) (c 1) * singletAmp (c 2) (c 3) * ![1, 0] (c 4)

def anchorState : (Fin 5 → Fin 2) → ℂ := fun c => (anchorAmp c : ℂ)

theorem swapEnergy_pairState_01 : swapEnergy 2 pairState 0 1 = 8 := by
  rw [show pairState = fun c => (pairAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_four]
  norm_num [pairAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_pairState_23 : swapEnergy 2 pairState 2 3 = 8 := by
  rw [show pairState = fun c => (pairAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_four]
  norm_num [pairAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_pairState_02 : swapEnergy 2 pairState 0 2 = 2 := by
  rw [show pairState = fun c => (pairAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_four]
  norm_num [pairAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_pairState_03 : swapEnergy 2 pairState 0 3 = 2 := by
  rw [show pairState = fun c => (pairAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_four]
  norm_num [pairAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_pairState_12 : swapEnergy 2 pairState 1 2 = 2 := by
  rw [show pairState = fun c => (pairAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_four]
  norm_num [pairAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_pairState_13 : swapEnergy 2 pairState 1 3 = 2 := by
  rw [show pairState = fun c => (pairAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_four]
  norm_num [pairAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_anchorState_01 : swapEnergy 2 anchorState 0 1 = 8 := by
  rw [show anchorState = fun c => (anchorAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_five]
  norm_num [anchorAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_anchorState_23 : swapEnergy 2 anchorState 2 3 = 8 := by
  rw [show anchorState = fun c => (anchorAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_five]
  norm_num [anchorAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_anchorState_02 : swapEnergy 2 anchorState 0 2 = 2 := by
  rw [show anchorState = fun c => (anchorAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_five]
  norm_num [anchorAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_anchorState_03 : swapEnergy 2 anchorState 0 3 = 2 := by
  rw [show anchorState = fun c => (anchorAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_five]
  norm_num [anchorAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_anchorState_12 : swapEnergy 2 anchorState 1 2 = 2 := by
  rw [show anchorState = fun c => (anchorAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_five]
  norm_num [anchorAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_anchorState_13 : swapEnergy 2 anchorState 1 3 = 2 := by
  rw [show anchorState = fun c => (anchorAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_five]
  norm_num [anchorAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_anchorState_04 : swapEnergy 2 anchorState 0 4 = 2 := by
  rw [show anchorState = fun c => (anchorAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_five]
  norm_num [anchorAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_anchorState_14 : swapEnergy 2 anchorState 1 4 = 2 := by
  rw [show anchorState = fun c => (anchorAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_five]
  norm_num [anchorAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_anchorState_24 : swapEnergy 2 anchorState 2 4 = 2 := by
  rw [show anchorState = fun c => (anchorAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_five]
  norm_num [anchorAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem swapEnergy_anchorState_34 : swapEnergy 2 anchorState 3 4 = 2 := by
  rw [show anchorState = fun c => (anchorAmp c : ℂ) from rfl, swapEnergy_ofReal, sum_five]
  norm_num [anchorAmp, singletAmp, Fin.sum_univ_two, Equiv.swap_apply_def]

theorem interchangeEnergy_clique_pairState : interchangeEnergy 2 cliqueWeight pairState = 16 := by
  simp only [interchangeEnergy, Fin.sum_univ_four]
  norm_num [cliqueWeight, swapEnergy_pairState_01, swapEnergy_pairState_23]

theorem interchangeEnergy_bipartite_pairState :
    interchangeEnergy 2 bipartiteWeight pairState = 8 := by
  simp only [interchangeEnergy, Fin.sum_univ_four]
  norm_num [bipartiteWeight, swapEnergy_pairState_02, swapEnergy_pairState_03,
    swapEnergy_pairState_12, swapEnergy_pairState_13]

theorem cor_ratio_two :
    IsWeight cliqueWeight ∧ IsWeight bipartiteWeight ∧
      laplacian bipartiteWeight - laplacian cliqueWeight = vecMulVec cutVector cutVector ∧
      interchangeEnergy 2 cliqueWeight pairState =
        2 * interchangeEnergy 2 bipartiteWeight pairState ∧
      0 < interchangeEnergy 2 bipartiteWeight pairState := by
  refine ⟨isWeight_cliqueWeight, isWeight_bipartiteWeight, laplacian_bipartite_sub_clique, ?_, ?_⟩
  · rw [interchangeEnergy_clique_pairState, interchangeEnergy_bipartite_pairState]
    norm_num
  · rw [interchangeEnergy_bipartite_pairState]
    norm_num

theorem cor_constant_ge_two (C : ℝ)
    (hC : ∀ (n : ℕ) (v w : Matrix (Fin n) (Fin n) ℝ), IsWeight v → IsWeight w →
      (laplacian w - laplacian v).PosSemidef →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ),
        ((C : ℂ) • interchangeOperator ρ w - interchangeOperator ρ v).PosSemidef) :
    2 ≤ C := by
  have h := hC 4 cliqueWeight bipartiteWeight isWeight_cliqueWeight isWeight_bipartiteWeight
    posSemidef_laplacian_bipartite_sub_clique (Fin 4 → Fin 2) (tensorRepresentation 4 2)
  rw [interchangeOperator_tensorRepresentation, interchangeOperator_tensorRepresentation,
    smul_quantumCutHamiltonian_sub] at h
  have h1 := h.dotProduct_mulVec_nonneg pairState
  rw [quadraticForm_quantumCutHamiltonian, Complex.zero_le_real, interchangeEnergy_smul_sub,
    interchangeEnergy_clique_pairState, interchangeEnergy_bipartite_pairState] at h1
  linarith

def anchorWeight : Fin 5 → ℝ := ![1, 1, -1, -1, 0]

theorem cor_vertex_attained :
    ∑ i, anchorWeight i = 0 ∧
      ∑ i, ∑ j, anchorWeight i * anchorWeight j * swapEnergy 2 anchorState i j = 16 ∧
      ∑ i, swapEnergy 2 anchorState i 4 * anchorWeight i ^ 2 = 8 := by
  have hX : (productWeight anchorWeight).IsSymm :=
    Matrix.IsSymm.ext fun i j => mul_comm (anchorWeight j) (anchorWeight i)
  have h2 : ∑ i, ∑ j, anchorWeight i * anchorWeight j * swapEnergy 2 anchorState i j =
      2 * interchangeEnergy 2 (productWeight anchorWeight) anchorState :=
    sum_sum_eq_two_mul_interchangeEnergy _ hX anchorState
  refine ⟨?_, ?_, ?_⟩
  · norm_num [anchorWeight, Fin.sum_univ_five]
  · rw [h2]
    simp only [interchangeEnergy, productWeight, Fin.sum_univ_five]
    norm_num [anchorWeight, swapEnergy_anchorState_01, swapEnergy_anchorState_23,
      swapEnergy_anchorState_02, swapEnergy_anchorState_03, swapEnergy_anchorState_12,
      swapEnergy_anchorState_13]
  · simp only [Fin.sum_univ_five]
    norm_num [anchorWeight, swapEnergy_anchorState_04, swapEnergy_anchorState_14,
      swapEnergy_anchorState_24, swapEnergy_anchorState_34]

theorem cor_vertex_factor (c : ℝ)
    (h : ∀ (ψ : (Fin 5 → Fin 2) → ℂ) (u : Fin 5 → ℝ), ∑ i, u i = 0 →
      ∑ i, ∑ j, u i * u j * swapEnergy 2 ψ i j ≤ c * ∑ i, swapEnergy 2 ψ i 4 * u i ^ 2) :
    2 ≤ c := by
  obtain ⟨h0, h1, h2⟩ := cor_vertex_attained
  have h3 := h anchorState anchorWeight h0
  rw [h1, h2] at h3
  linarith

end

end P0039
