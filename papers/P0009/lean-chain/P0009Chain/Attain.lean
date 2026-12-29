module

public import B0085
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic

public section

namespace P0009Chain

open Matrix B0085 B0085.Statements Filter
open scoped ComplexOrder Kronecker Topology

theorem norm_entry_le_frobeniusNorm {m n : Type} [Fintype m] [Fintype n] (Y : Matrix m n ℂ)
    (i : m) (j : n) : ‖Y i j‖ ≤ frobeniusNorm Y := by
  have h1 : ‖Y i j‖ ^ 2 ≤ ∑ x, ∑ y, ‖Y x y‖ ^ 2 :=
    (Finset.single_le_sum (f := fun y => ‖Y i y‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun x => ∑ y, ‖Y x y‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [frobeniusNorm]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h1)

theorem dist_symm_le {m n : Type} [Fintype m] [Fintype n] (Y : Matrix m n ℂ) {R : ℝ}
    (hR : 0 ≤ R) (h : frobeniusNorm Y ≤ R) : dist (Matrix.of.symm Y) 0 ≤ R := by
  refine (dist_pi_le_iff hR).2 fun i => (dist_pi_le_iff hR).2 fun j => ?_
  rw [Pi.zero_apply, Pi.zero_apply, dist_zero_right]
  exact (norm_entry_le_frobeniusNorm Y i j).trans h

theorem continuous_of_comp {α m n : Type} [TopologicalSpace α] {f : α → m → n → ℂ}
    (hf : Continuous f) : Continuous fun a => Matrix.of (f a) :=
  continuous_matrix fun i j => (continuous_apply_apply i j).comp hf

theorem continuous_kronecker_one {E X : Type} [DecidableEq X] :
    Continuous fun Y : Matrix E E ℂ => Y ⊗ₖ (1 : Matrix X X ℂ) :=
  continuous_matrix fun a b => by
    show Continuous fun Y : Matrix E E ℂ => Y a.1 b.1 * (1 : Matrix X X ℂ) a.2 b.2
    exact (continuous_id.matrix_elem a.1 b.1).mul continuous_const

theorem continuous_mul_conjTranspose {m n : Type} [Fintype n] :
    Continuous fun Y : Matrix m n ℂ => Y * Yᴴ :=
  continuous_id.matrix_mul continuous_id.matrix_conjTranspose

theorem continuous_re_trace {m : Type} [Fintype m] :
    Continuous fun Y : Matrix m m ℂ => Y.trace.re :=
  Complex.continuous_re.comp continuous_id.matrix_trace

theorem le_one_add_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y) : x ≤ 1 + y := by
  nlinarith [sq_nonneg (x - 1)]

theorem trace_le_of_smoothingBall {ι : Type} [Fintype ι] [DecidableEq ι] {normalized : Bool}
    {ε : ℝ} {ρ M : Matrix ι ι ℂ} (h : SmoothingBall normalized ε ρ M) : M.trace.re ≤ 1 := by
  obtain ⟨-, htr, -⟩ := h
  cases normalized
  · exact htr
  · exact le_of_eq htr

theorem fromCols_sqrt_mul_conjTranspose {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    fromCols (hρ.1.cfc Real.sqrt) (0 : Matrix ι ι ℂ) *
      (fromCols (hρ.1.cfc Real.sqrt) (0 : Matrix ι ι ℂ))ᴴ = ρ := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, conjTranspose_zero,
    Matrix.mul_zero, add_zero, cfc_sqrt_mul_conjTranspose hρ]

theorem exists_factor_fidelity {ι : Type} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ∃ W : Matrix ι (ι ⊕ ι) ℂ, W * Wᴴ = σ ∧
      ((fromCols (hρ.1.cfc Real.sqrt) (0 : Matrix ι ι ℂ))ᴴ * W).trace = (fidelity ρ σ : ℂ) := by
  obtain ⟨T, hT, htr⟩ := exists_trace_eq_fidelity hσ (hρ.1.cfc Real.sqrt)
  rw [cfc_sqrt_mul_conjTranspose hρ] at htr
  refine ⟨fromCols (hσ.1.cfc Real.sqrt * T) (hT.1.cfc Real.sqrt), ?_, ?_⟩
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      cfc_sqrt_mul_conjTranspose hT]
    abel
  · rw [trace_mul_comm, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_zero, Matrix.mul_zero, add_zero, trace_mul_comm, ← htr, Matrix.mul_assoc]

theorem exists_ball_attained {E X : Type} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
    {ρ : Matrix (E × X) (E × X) ℂ} (hρ : ρ.PosSemidef) (h1 : ρ.trace.re = 1)
    (normalized : Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ r : ℝ, ∃ M : Matrix (E × X) (E × X) ℂ, ∃ μ : Matrix E E ℂ,
      smoothMinEntropy normalized ε ρ = r ∧ SmoothingBall normalized ε ρ M ∧
        μ.PosSemidef ∧ μ.trace.re ≤ 1 ∧
          (Real.exp (-r) • (μ ⊗ₖ (1 : Matrix X X ℂ)) - M).PosSemidef := by
  have hlo := (neg_log_card_le_condMinEntropy hρ h1).trans
    (condMinEntropy_le_smoothMinEntropy hρ h1 normalized hε0)
  have hhi := smoothMinEntropy_le hρ h1 normalized hε0 hε1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, smoothMinEntropy normalized ε ρ = r :=
    ⟨_, (EReal.coe_toReal (lt_of_le_of_lt hhi (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le hlo).ne').symm⟩
  have hseq : ∀ n : ℕ, ∃ M : Matrix (E × X) (E × X) ℂ, ∃ μ : Matrix E E ℂ,
      SmoothingBall normalized ε ρ M ∧ μ.PosSemidef ∧ μ.trace.re ≤ 1 ∧
        (Real.exp (-(r - 1 / ((n : ℝ) + 1))) • (μ ⊗ₖ (1 : Matrix X X ℂ)) - M).PosSemidef := by
    intro n
    have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : ((r - 1 / ((n : ℝ) + 1) / 2 : ℝ) : EReal) < smoothMinEntropy normalized ε ρ := by
      rw [hr]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    rw [smoothMinEntropy, lt_sSup_iff] at hlt
    obtain ⟨_, ⟨M, hM, rfl⟩, hlt'⟩ := hlt
    obtain ⟨μ, hμ, hμtr, hpos⟩ := mem_minEntropyFeasible_of_le
      (mem_minEntropyFeasible_of_le_condMinEntropy hlt'.le (half_pos hη))
      (by linarith : r - 1 / ((n : ℝ) + 1) ≤ r - 1 / ((n : ℝ) + 1) / 2 - 1 / ((n : ℝ) + 1) / 2)
    exact ⟨M, μ, hM, hμ, hμtr, hpos⟩
  choose M μ hM hμ hμtr hpos using hseq
  choose W hWM hWtr using fun n => exists_factor_fidelity hρ (hM n).1
  set A' := fromCols (hρ.1.cfc Real.sqrt) (0 : Matrix (E × X) (E × X) ℂ) with hA'
  set C : ℕ → Matrix E E ℂ := fun n => (hμ n).1.cfc Real.sqrt with hCdef
  have hC : ∀ n, C n * (C n)ᴴ = μ n := fun n => cfc_sqrt_mul_conjTranspose (hμ n)
  set D : ℕ → Matrix (E × X) (E × X) ℂ := fun n => (hpos n).1.cfc Real.sqrt with hDdef
  have hD : ∀ n, D n * (D n)ᴴ =
      Real.exp (-(r - 1 / ((n : ℝ) + 1))) • (μ n ⊗ₖ (1 : Matrix X X ℂ)) - M n :=
    fun n => cfc_sqrt_mul_conjTranspose (hpos n)
  set K0 := Real.exp (-(r - 1)) * Fintype.card X with hK0
  have hK00 : 0 ≤ K0 := mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
  set R := 1 + (1 + K0) with hR
  have hR0 : 0 ≤ R := by linarith
  have hMtr : ∀ n, (M n).trace.re ≤ 1 := fun n => trace_le_of_smoothingBall (hM n)
  have hbW : ∀ n, frobeniusNorm (W n) ≤ R := by
    intro n
    refine le_one_add_of_sq_le (by linarith) ?_
    rw [frobeniusNorm_sq_eq_re_trace', hWM]
    linarith [hMtr n]
  have hbC : ∀ n, frobeniusNorm (C n) ≤ R := by
    intro n
    refine le_one_add_of_sq_le (by linarith) ?_
    rw [frobeniusNorm_sq_eq_re_trace', hC]
    linarith [hμtr n]
  have hbD : ∀ n, frobeniusNorm (D n) ≤ R := by
    intro n
    refine le_one_add_of_sq_le (by linarith) ?_
    rw [frobeniusNorm_sq_eq_re_trace', hD, re_trace_smul_kronecker_sub]
    have hη1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have a1 : Real.exp (-(r - 1 / ((n : ℝ) + 1))) ≤ Real.exp (-(r - 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    have a2 : (μ n).trace.re * Fintype.card X ≤ Fintype.card X :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) (hμtr n)
    have a3 : 0 ≤ (μ n).trace.re * Fintype.card X :=
      mul_nonneg (re_trace_nonneg (hμ n)) (Nat.cast_nonneg _)
    have a4 := re_trace_nonneg (hM n).1
    have a5 := mul_le_mul a1 a2 a3 (Real.exp_pos _).le
    linarith
  set u : ℕ → ((E × X) → ((E × X) ⊕ (E × X)) → ℂ) × ((E → E → ℂ) × ((E × X) → (E × X) → ℂ)) :=
    fun n => (Matrix.of.symm (W n), (Matrix.of.symm (C n), Matrix.of.symm (D n))) with hudef
  have hu : ∀ n, u n ∈ Metric.closedBall 0 R := by
    intro n
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    exact max_le (dist_symm_le _ hR0 (hbW n))
      (max_le (dist_symm_le _ hR0 (hbC n)) (dist_symm_le _ hR0 (hbD n)))
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hu
  set Wl : Matrix (E × X) ((E × X) ⊕ (E × X)) ℂ := Matrix.of a.1 with hWl
  set Cl : Matrix E E ℂ := Matrix.of a.2.1 with hCl
  set Dl : Matrix (E × X) (E × X) ℂ := Matrix.of a.2.2 with hDl
  have tW : Tendsto (fun n => W (φ n)) atTop (𝓝 Wl) :=
    ((continuous_of_comp continuous_fst).tendsto a).comp hlim
  have tC : Tendsto (fun n => C (φ n)) atTop (𝓝 Cl) :=
    ((continuous_of_comp (continuous_fst.comp continuous_snd)).tendsto a).comp hlim
  have tD : Tendsto (fun n => D (φ n)) atTop (𝓝 Dl) :=
    ((continuous_of_comp (continuous_snd.comp continuous_snd)).tendsto a).comp hlim
  have tWW : Tendsto (fun n => W (φ n) * (W (φ n))ᴴ) atTop (𝓝 (Wl * Wlᴴ)) :=
    (continuous_mul_conjTranspose.tendsto Wl).comp tW
  have tCC : Tendsto (fun n => C (φ n) * (C (φ n))ᴴ) atTop (𝓝 (Cl * Clᴴ)) :=
    (continuous_mul_conjTranspose.tendsto Cl).comp tC
  have tDD : Tendsto (fun n => D (φ n) * (D (φ n))ᴴ) atTop (𝓝 (Dl * Dlᴴ)) :=
    (continuous_mul_conjTranspose.tendsto Dl).comp tD
  have tWtr : Tendsto (fun n => (W (φ n) * (W (φ n))ᴴ).trace.re) atTop
      (𝓝 ((Wl * Wlᴴ).trace.re)) := (continuous_re_trace.tendsto _).comp tWW
  have tCtr : Tendsto (fun n => (C (φ n) * (C (φ n))ᴴ).trace.re) atTop
      (𝓝 ((Cl * Clᴴ).trace.re)) := (continuous_re_trace.tendsto _).comp tCC
  have hball : if normalized then (Wl * Wlᴴ).trace.re = 1 else (Wl * Wlᴴ).trace.re ≤ 1 := by
    cases normalized
    · show (Wl * Wlᴴ).trace.re ≤ 1
      exact le_of_tendsto' tWtr fun n => by
        rw [hWM]
        exact hMtr (φ n)
    · show (Wl * Wlᴴ).trace.re = 1
      refine tendsto_nhds_unique tWtr (tendsto_const_nhds.congr fun n => ?_)
      rw [hWM]
      exact (show (M (φ n)).trace.re = 1 from (hM (φ n)).2.1).symm
  have hfid : 1 - ε ^ 2 ≤ ‖(A'ᴴ * Wl).trace‖ ^ 2 := by
    have hc : Continuous fun Y : Matrix (E × X) ((E × X) ⊕ (E × X)) ℂ => ‖(A'ᴴ * Y).trace‖ ^ 2 :=
      ((continuous_const.matrix_mul continuous_id).matrix_trace.norm).pow 2
    refine ge_of_tendsto' ((hc.tendsto Wl).comp tW) fun n => ?_
    show 1 - ε ^ 2 ≤ ‖(A'ᴴ * W (φ n)).trace‖ ^ 2
    rw [hWtr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact fidelity_sq_ge_of_purifiedDistance_le h1 (hM (φ n)).2.2
  have hMl : (Wl * Wlᴴ).PosSemidef := posSemidef_self_mul_conjTranspose Wl
  have hdist : purifiedDistance ρ (Wl * Wlᴴ) ≤ ε := by
    have h2 : ‖(A'ᴴ * Wl).trace‖ ≤ fidelity ρ (Wl * Wlᴴ) :=
      norm_trace_le_fidelity hρ hMl (fromCols_sqrt_mul_conjTranspose hρ) rfl
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    exact purifiedDistance_le_of_fidelity h1 hε0 (by linarith)
  have hμl : (Cl * Clᴴ).trace.re ≤ 1 :=
    le_of_tendsto' tCtr fun n => by
      rw [hC]
      exact hμtr (φ n)
  have hη : Tendsto (fun n : ℕ => -(r - 1 / ((φ n : ℝ) + 1))) atTop (𝓝 (-(r - 0))) :=
    (tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hφ.tendsto_atTop)).neg
  rw [sub_zero] at hη
  have hexp := (Real.continuous_exp.tendsto _).comp hη
  have tall : Tendsto (fun n => Real.exp (-(r - 1 / ((φ n : ℝ) + 1))) •
      ((C (φ n) * (C (φ n))ᴴ) ⊗ₖ (1 : Matrix X X ℂ)) - W (φ n) * (W (φ n))ᴴ -
        D (φ n) * (D (φ n))ᴴ) atTop
      (𝓝 (Real.exp (-r) • ((Cl * Clᴴ) ⊗ₖ (1 : Matrix X X ℂ)) - Wl * Wlᴴ - Dl * Dlᴴ)) :=
    ((hexp.smul (((continuous_kronecker_one (E := E) (X := X)).tendsto _).comp tCC)).sub
      tWW).sub tDD
  have hzero : Real.exp (-r) • ((Cl * Clᴴ) ⊗ₖ (1 : Matrix X X ℂ)) - Wl * Wlᴴ - Dl * Dlᴴ = 0 := by
    refine tendsto_nhds_unique tall (tendsto_const_nhds.congr fun n => ?_)
    rw [hC, hWM, hD, sub_self]
  refine ⟨r, Wl * Wlᴴ, Cl * Clᴴ, hr, ?_, posSemidef_self_mul_conjTranspose Cl, hμl, ?_⟩
  · unfold SmoothingBall
    exact ⟨hMl, hball, hdist⟩
  · rw [sub_eq_zero.mp hzero]
    exact posSemidef_self_mul_conjTranspose Dl

end P0009Chain
