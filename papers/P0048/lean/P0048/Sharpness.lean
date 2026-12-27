module

public import P0048.Theorems

@[expose] public section

namespace P0048

open Module Matrix B0139.Statements

noncomputable section

theorem diag_comm_apply {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ)
    (T : Matrix n n ℂ) (i j : n) :
    (diagonal d * T - T * diagonal d) i j = (d i - d j) * T i j := by
  show (diagonal d * T) i j - (T * diagonal d) i j = _
  rw [diagonal_mul, mul_diagonal]
  ring

theorem offdiag_eq_zero_of_commute {d : Fin 2 → ℂ} (hd : d 0 ≠ d 1)
    {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : diagonal d * Z = Z * diagonal d) :
    Z 0 1 = 0 ∧ Z 1 0 = 0 := by
  have e01 : (diagonal d * Z - Z * diagonal d) 0 1 = (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
    rw [sub_eq_zero.2 hZ]
  have e10 : (diagonal d * Z - Z * diagonal d) 1 0 = (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
    rw [sub_eq_zero.2 hZ]
  rw [diag_comm_apply, Matrix.zero_apply] at e01 e10
  exact ⟨(mul_eq_zero.1 e01).resolve_left (sub_ne_zero.2 hd),
    (mul_eq_zero.1 e10).resolve_left (sub_ne_zero.2 hd.symm)⟩

theorem one_le_rank_of_ne {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (p : m) (q : n) (hpq : A p q ≠ 0) : 1 ≤ A.rank := by
  refine Nat.one_le_iff_ne_zero.2 fun h0 => hpq ?_
  rw [Matrix.rank, Submodule.finrank_eq_zero] at h0
  have hmem : A.mulVecLin (Pi.single q 1) ∈ LinearMap.range A.mulVecLin :=
    LinearMap.mem_range_self _ _
  rw [h0, Submodule.mem_bot] at hmem
  have := congrFun hmem p
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

def sharpU : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := ![diagonal ![1, -1]]

def sharpW : Submodule ℂ (Fin 2 → ℂ) := ℂ ∙ ![1, 1]

def sharpX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

theorem sharpU_zero : sharpU 0 = diagonal ![1, -1] := rfl

theorem sharpU_zero_eq : sharpU 0 = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sharpU_zero]

theorem finrank_sharpW : finrank ℂ sharpW = 1 :=
  finrank_span_singleton (by
    intro h
    have := congrFun h 0
    simp at this)

theorem finrank_sharpW_inf_top :
    finrank ℂ ↥(sharpW ⊓ (⊤ : Submodule ℂ (Fin 2 → ℂ))) = 1 := by
  rw [inf_top_eq, finrank_sharpW]

theorem finrank_top_two : finrank ℂ ↥(⊤ : Submodule ℂ (Fin 2 → ℂ)) = 2 := by
  rw [finrank_top, Module.finrank_fin_fun]

theorem toLin'_sharpU (v : Fin 2 → ℂ) : Matrix.toLin' (sharpU 0) v = ![v 0, -v 1] := by
  funext i
  fin_cases i <;> simp [sharpU_zero, Matrix.toLin'_apply, mulVec_diagonal]

theorem toLin'_sharpU_plus : Matrix.toLin' (sharpU 0) ![1, 1] = ![1, -1] := by
  rw [toLin'_sharpU]
  funext i
  fin_cases i <;> simp

theorem map_sharpW : sharpW.map (Matrix.toLin' (sharpU 0)) = ℂ ∙ ![1, -1] := by
  rw [sharpW, Submodule.map_span, Set.image_singleton, toLin'_sharpU_plus]

theorem sharpW_inf_minus : sharpW ⊓ (ℂ ∙ ![1, -1]) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro v ⟨h1, h2⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h2
  have e0 : b = a := by simpa using congrFun hb 0
  have e1 : -b = a := by simpa using congrFun hb 1
  have ha : a = 0 := by linear_combination -(e0 + e1) / 2
  rw [ha, zero_smul]

theorem sharp_top_of_mem {Y : Submodule ℂ (Fin 2 → ℂ)} (hp : ![1, 1] ∈ Y)
    (hm : ![1, -1] ∈ Y) : Y = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have e : v = ((v 0 + v 1) / 2) • ![1, 1] + ((v 0 - v 1) / 2) • ![1, -1] := by
    funext i
    fin_cases i <;> simp <;> ring
  rw [e]
  exact Y.add_mem (Y.smul_mem _ hp) (Y.smul_mem _ hm)

theorem sharp_cases (Y : Submodule ℂ (Fin 2 → ℂ)) (hY : IsInvariantSubspace sharpU Y) :
    Y = ⊤ ∨ sharpW ⊓ Y = ⊥ := by
  by_cases hp : ![1, 1] ∈ Y
  · left
    refine sharp_top_of_mem hp ?_
    have hm := hY 0 (Submodule.mem_map_of_mem (f := Matrix.toLin' (sharpU 0)) hp)
    rw [toLin'_sharpU_plus] at hm
    exact hm
  · right
    rw [Submodule.eq_bot_iff]
    rintro v ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
    by_cases ha : a = 0
    · rw [ha, zero_smul]
    · exact (hp (by simpa [smul_smul, inv_mul_cancel₀ ha] using Y.smul_mem a⁻¹ h2)).elim

theorem sharp_gap : ∀ T : Matrix (Fin 2) (Fin 2) ℂ, ∃ Z, (sharpU 0 * Z = Z * sharpU 0) ∧
    4 * frobeniusNormSq (T - Z) ≤ (1 / 1) * frobeniusNormSq (sharpU 0 * T - T * sharpU 0) := by
  intro T
  refine ⟨diagonal fun i => T i i, ?_, le_of_eq ?_⟩
  · rw [sharpU_zero, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  · have hz : ∀ i j, (T - diagonal fun i => T i i) i j = if i = j then 0 else T i j := by
      intro i j
      show T i j - diagonal (fun i => T i i) i j = _
      rw [diagonal_apply]
      split_ifs with hij
      · rw [hij, sub_self]
      · rw [sub_zero]
    simp only [frobeniusNormSq, Fin.sum_univ_two, hz, sharpU_zero, diag_comm_apply]
    first
    | (norm_num; done)
    | (norm_num; ring)

theorem sharpW_map_dist :
    subspaceDist sharpW (sharpW.map (Matrix.toLin' (sharpU 0))) = 2 := by
  have hv : (![1, -1] : Fin 2 → ℂ) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  rw [map_sharpW, subspaceDist, sharpW_inf_minus, finrank_bot, finrank_sharpW,
    finrank_span_singleton hv]
  norm_num

theorem sharp_subspace : subspaceDist sharpW (sharpW.map (Matrix.toLin' (sharpU 0))) = 2 ∧
    ∀ Y, IsInvariantSubspace sharpU Y → 1 ≤ subspaceDist sharpW Y := by
  refine ⟨sharpW_map_dist, fun Y hY => ?_⟩
  rcases sharp_cases Y hY with rfl | h0
  · rw [subspaceDist, inf_top_eq, finrank_top, Module.finrank_fin_fun, finrank_sharpW]
    norm_num
  · rw [subspaceDist, h0, finrank_bot, finrank_sharpW]
    have : (0 : ℝ) ≤ finrank ℂ Y := Nat.cast_nonneg _
    push_cast
    linarith

theorem sharp_commutator : sharpU 0 * sharpX - sharpX * sharpU 0 = vecMulVec ![2, 0] ![0, 1] := by
  ext i j
  rw [sharpU_zero, diag_comm_apply, vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> norm_num [sharpX]

theorem sharp_matrix : ((sharpU 0 * sharpX - sharpX * sharpU 0).rank : ℝ) = 1 ∧
    ∀ Z, sharpU 0 * Z = Z * sharpU 0 → 1 ≤ ((sharpX - Z).rank : ℝ) := by
  refine ⟨?_, fun Z hZ => ?_⟩
  · have h1 : (sharpU 0 * sharpX - sharpX * sharpU 0).rank ≤ 1 := by
      rw [sharp_commutator]
      exact rank_vecMulVec_le _ _
    have h2 : 1 ≤ (sharpU 0 * sharpX - sharpX * sharpU 0).rank :=
      one_le_rank_of_ne _ 0 1 (by rw [sharp_commutator, vecMulVec_apply]; norm_num)
    exact_mod_cast le_antisymm h1 h2
  · rw [sharpU_zero] at hZ
    have hZ01 := (offdiag_eq_zero_of_commute (d := ![1, -1]) (by norm_num) hZ).1
    have h2 : 1 ≤ (sharpX - Z).rank := one_le_rank_of_ne _ 0 1 (by
      show sharpX 0 1 - Z 0 1 ≠ 0
      rw [hZ01]
      norm_num [sharpX])
    exact_mod_cast h2

theorem sharp_semistable : (∀ Y, IsInvariantSubspace sharpU Y →
    2 * finrank ℂ ↥(sharpW ⊓ Y) ≤ finrank ℂ sharpW * finrank ℂ Y) ∧
    4 * 1 * finrank ℂ sharpW * ((2 : ℝ) - finrank ℂ sharpW) =
      2 * subspaceDist sharpW (sharpW.map (Matrix.toLin' (sharpU 0))) := by
  refine ⟨fun Y hY => ?_, ?_⟩
  · rcases sharp_cases Y hY with rfl | h0
    · norm_num [finrank_sharpW_inf_top, finrank_top_two, finrank_sharpW]
    · rw [h0, finrank_bot, mul_zero]
      exact Nat.zero_le _
  · rw [sharpW_map_dist, finrank_sharpW]
    norm_num

theorem thm_main_sharp_a (c₁ : ℝ) (hc : c₁ < 2) : ∀ Y, IsInvariantSubspace sharpU Y →
    c₁ / (4 * 1) * subspaceDist sharpW (sharpW.map (Matrix.toLin' (sharpU 0))) <
      subspaceDist sharpW Y := by
  intro Y hY
  rw [sharpW_map_dist]
  have := sharp_subspace.2 Y hY
  linarith

theorem thm_main_sharp_b (c₂ : ℝ) (hc : c₂ < 4) : ∀ Z, sharpU 0 * Z = Z * sharpU 0 →
    c₂ / (4 * 1) * ((sharpU 0 * sharpX - sharpX * sharpU 0).rank : ℝ) <
      ((sharpX - Z).rank : ℝ) := by
  intro Z hZ
  rw [sharp_matrix.1]
  have := sharp_matrix.2 Z hZ
  linarith

theorem sharp_half_density : (∀ Y, IsInvariantSubspace sharpU Y →
    2 * finrank ℂ ↥(sharpW ⊓ Y) ≤ finrank ℂ Y) ∧
    4 * 1 * (finrank ℂ sharpW : ℝ) =
      2 * subspaceDist sharpW (sharpW.map (Matrix.toLin' (sharpU 0))) := by
  refine ⟨fun Y hY => ?_, ?_⟩
  · rcases sharp_cases Y hY with rfl | h0
    · norm_num [finrank_sharpW_inf_top, finrank_top_two]
    · rw [h0, finrank_bot, mul_zero]
      exact Nat.zero_le _
  · rw [sharpW_map_dist, finrank_sharpW]
    norm_num

def phaseU (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, Complex.exp (θ * Complex.I)]

theorem phase_ne_one {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    Complex.exp (θ * Complex.I) ≠ 1 := by
  intro h
  have e := congrArg Complex.im h
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at e
  linarith [Real.sin_pos_of_pos_of_lt_pi h0 hπ]

theorem norm_one_sub_phase_sq_le (θ : ℝ) : ‖1 - Complex.exp (θ * Complex.I)‖ ^ 2 ≤ θ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.one_sub_sq_div_two_le_cos (x := θ)]

theorem phase_amplified_stable (θ : ℝ) (he : Complex.exp (θ * Complex.I) ≠ 1) (m : ℕ)
    (X : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ) : ∃ Z,
      blockDiagonal (fun _ : Fin m => phaseU θ) * Z =
        Z * blockDiagonal (fun _ : Fin m => phaseU θ) ∧
      ((X - Z).rank : ℝ) ≤ 1 * ((blockDiagonal (fun _ : Fin m => phaseU θ) * X -
        X * blockDiagonal (fun _ : Fin m => phaseU θ)).rank : ℝ) := by
  have hD : blockDiagonal (fun _ : Fin m => phaseU θ) =
      diagonal (fun p : Fin 2 × Fin m => ![1, Complex.exp (θ * Complex.I)] p.1) := by
    unfold phaseU
    exact blockDiagonal_diagonal _
  set e := Complex.exp (θ * Complex.I)
  let Z : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ := of fun p q => if p.1 = q.1 then X p q else 0
  let c : Fin 2 × Fin m → ℂ := fun p => ![1 - e, e - 1] p.1
  have hc : ∀ p, c p ≠ 0 := by
    rintro ⟨a, i⟩
    fin_cases a
    · simpa [c, sub_eq_zero] using he.symm
    · simpa [c, sub_eq_zero] using he
  have hkey : diagonal (fun p : Fin 2 × Fin m => ![1, e] p.1) * X -
      X * diagonal (fun p : Fin 2 × Fin m => ![1, e] p.1) = diagonal c * (X - Z) := by
    ext ⟨a, i⟩ ⟨b, k⟩
    rw [diag_comm_apply, diagonal_mul]
    show _ = c (a, i) * (X (a, i) (b, k) - (if a = b then X (a, i) (b, k) else 0))
    fin_cases a <;> fin_cases b <;> simp [c]
  have hunit : IsUnit (diagonal c).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun p _ => hc p
  refine ⟨Z, ?_, ?_⟩
  · rw [hD]
    ext ⟨a, i⟩ ⟨b, k⟩
    rw [diagonal_mul, mul_diagonal]
    show ![1, e] a * (if a = b then X (a, i) (b, k) else 0) =
      (if a = b then X (a, i) (b, k) else 0) * ![1, e] b
    split_ifs with hab
    · subst hab
      exact mul_comm _ _
    · rw [mul_zero, zero_mul]
  · rw [hD, hkey, rank_mul_eq_right_of_isUnit_det _ _ hunit]
    linarith

theorem converse_fails (κ : ℝ) (hκ : 0 < κ) : ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧
    (∀ m ≥ 1, ∀ X : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ, ∃ Z,
      blockDiagonal (fun _ : Fin m => phaseU θ) * Z =
        Z * blockDiagonal (fun _ : Fin m => phaseU θ) ∧
      ((X - Z).rank : ℝ) ≤ 1 * ((blockDiagonal (fun _ : Fin m => phaseU θ) * X -
        X * blockDiagonal (fun _ : Fin m => phaseU θ)).rank : ℝ)) ∧
    ¬ ∀ T, ∃ Z, phaseU θ * Z = Z * phaseU θ ∧
      κ * frobeniusNormSq (T - Z) ≤ (1 / 1) * frobeniusNormSq (phaseU θ * T - T * phaseU θ) := by
  set θ : ℝ := min 1 (Real.sqrt κ / 2)
  have hθ0 : 0 < θ := lt_min one_pos (div_pos (Real.sqrt_pos.2 hκ) two_pos)
  have hθπ : θ < Real.pi := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.two_le_pi])
  have hθsq : θ ^ 2 < κ := by
    have h1 : θ ^ 2 ≤ (Real.sqrt κ / 2) ^ 2 := pow_le_pow_left₀ hθ0.le (min_le_right _ _) 2
    have h2 : (Real.sqrt κ / 2) ^ 2 = κ / 4 := by
      rw [div_pow, Real.sq_sqrt hκ.le]
      norm_num
    linarith
  have he := phase_ne_one hθ0 hθπ
  refine ⟨θ, hθ0, hθπ, fun m _ X => phase_amplified_stable θ he m X, fun H => ?_⟩
  obtain ⟨Z, hZ, hle⟩ := H sharpX
  have hZ01 := (offdiag_eq_zero_of_commute (d := ![1, Complex.exp (θ * Complex.I)])
    (by simpa using he.symm) hZ).1
  have h01 : (sharpX - Z) 0 1 = 1 := by
    show sharpX 0 1 - Z 0 1 = 1
    rw [hZ01]
    norm_num [sharpX]
  have hlow : 1 ≤ frobeniusNormSq (sharpX - Z) := by
    simp only [frobeniusNormSq, Fin.sum_univ_two, h01, norm_one, one_pow]
    linarith [sq_nonneg ‖(sharpX - Z) 0 0‖, sq_nonneg ‖(sharpX - Z) 1 0‖,
      sq_nonneg ‖(sharpX - Z) 1 1‖]
  have hu : frobeniusNormSq (phaseU θ * sharpX - sharpX * phaseU θ) =
      ‖1 - Complex.exp (θ * Complex.I)‖ ^ 2 := by
    unfold phaseU
    simp only [frobeniusNormSq, Fin.sum_univ_two, diag_comm_apply]
    simp [sharpX]
  rw [hu] at hle
  have h3 := norm_one_sub_phase_sq_le θ
  have h4 := mul_le_mul_of_nonneg_left hlow hκ.le
  linarith

end

end P0048
