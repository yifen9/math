module

public import P0043.Capacity

@[expose] public section

namespace P0043

open B0114 Matrix Filter Topology

theorem arcsin_one_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  have hπ := Real.pi_pos
  rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith) (by linarith)]

theorem beta_one :
    1 / 4 + Real.arcsin (1 / (((1 : ℕ) : ℝ) + 1)) / (2 * Real.pi) = 1 / 3 ∧
      ∀ (F : Type) [Field F] [CharP F 2],
        fractionalHaemers (conflictGraph (innerProductSign 1))ᶜ F ≤ 3 := by
  have hπ := Real.pi_pos
  have hb : 1 / 4 + Real.arcsin (1 / (((1 : ℕ) : ℝ) + 1)) / (2 * Real.pi) = 1 / 3 := by
    have h2 : (1 : ℝ) / (((1 : ℕ) : ℝ) + 1) = 1 / 2 := by norm_num
    have h12 : Real.pi / 6 / (2 * Real.pi) = 1 / 12 := by
      rw [div_div, div_eq_iff (by positivity)]
      ring
    rw [h2, arcsin_one_half, h12]
    norm_num
  refine ⟨hb, fun F _ _ => ?_⟩
  have h := (thm_inner_product 1 le_rfl F).2.1
  rw [hb] at h
  norm_num at h
  exact h

theorem theta_lower_one :
    (4 : ℝ) / (1 + 2 ^ (-((1 : ℕ) : ℝ) / 2)) = 4 * (2 - Real.sqrt 2) ∧
      4 * (2 - Real.sqrt 2) ≤ lovaszTheta (conflictGraph (innerProductSign 1))ᶜ := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  have hs : (2 : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) = Real.sqrt 2 / 2 := by
    have hinv : (2 : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num)]
      congr 1
      norm_num
    rw [hinv]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_div_assoc, h2]
    norm_num
  have hq : (4 : ℝ) / (1 + 2 ^ (-((1 : ℕ) : ℝ) / 2)) = 4 * (2 - Real.sqrt 2) := by
    rw [hs, div_eq_iff (by positivity)]
    linear_combination 2 * h2
  refine ⟨hq, ?_⟩
  have h := (thm_inner_product 1 le_rfl (ZMod 2)).2.2.2.2.1
  rwa [hq] at h

theorem fractionalHaemers_le_minrank {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (F : Type*) [Field F] :
    fractionalHaemers G F ≤ minrank G F := by
  obtain ⟨M, hd, hz, hr⟩ := exists_minrank (F := F) G
  let N : Matrix V V F := Matrix.diagonal (fun v => (M v v)⁻¹) * M
  have hN : ∀ u v, N u v = (M u u)⁻¹ * M u v := fun u v => by
    simp [N, Matrix.diagonal_mul]
  let N' : Matrix (V × Fin ((1 : ℕ+) : ℕ)) (V × Fin ((1 : ℕ+) : ℕ)) F :=
    N.submatrix Prod.fst Prod.fst
  have hrep : IsRepresentation G 1 N' := by
    constructor
    · intro v i j
      have hij : i = j := Subsingleton.elim i j
      simp [N', hN, hij, inv_mul_cancel₀ (hd v)]
    · intro u v huv hadj i j
      simp [N', hN, hz u v huv hadj]
  have h := fractionalHaemers_le G 1 N' hrep
  have hrk : N'.rank ≤ M.rank :=
    (rank_submatrix_le N Prod.fst Prod.fst).trans (rank_mul_le_right _ _)
  rw [← hr]
  calc fractionalHaemers G F ≤ (N'.rank : ℝ) / (((1 : ℕ+) : ℕ) : ℝ) := h
    _ = N'.rank := by simp
    _ ≤ M.rank := by exact_mod_cast hrk

theorem gap_bounds {t : ℝ} (ht : 0 < t) : 0 < 4 - 4 / (1 + t) ∧ 4 - 4 / (1 + t) ≤ 4 * t := by
  have h1 : 0 < 1 + t := by linarith
  constructor
  · have : 4 / (1 + t) < 4 := by
      rw [div_lt_iff₀ h1]
      linarith
    linarith
  · have : 4 - 4 * t ≤ 4 / (1 + t) := by
      rw [le_div_iff₀ h1]
      nlinarith
    linarith

theorem bounds_tend_to_four :
    (∀ h : ℕ, 1 ≤ h →
      6 / (Real.pi * (h + 1)) ≤ 4 - (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi))⁻¹ ∧
      0 < 4 - 4 / (1 + (2 : ℝ) ^ (-(h : ℝ) / 2)) ∧
      4 - 4 / (1 + (2 : ℝ) ^ (-(h : ℝ) / 2)) ≤ 4 * (2 : ℝ) ^ (-(h : ℝ) / 2)) ∧
    Tendsto (fun h : ℕ => 4 - (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi))⁻¹)
      atTop (𝓝 0) ∧
    Tendsto (fun h : ℕ => 4 - 4 / (1 + (2 : ℝ) ^ (-(h : ℝ) / 2))) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  refine ⟨fun h hh => ⟨?_, (gap_bounds (by positivity)).1, (gap_bounds (by positivity)).2⟩,
    ?_, ?_⟩
  · have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hy0 : (0 : ℝ) < 1 / ((h : ℝ) + 1) := by positivity
    have hy2 : 1 / ((h : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hxy : 1 / ((h : ℝ) + 1) ≤ Real.arcsin (1 / ((h : ℝ) + 1)) := by
      have h1 := Real.sin_le (Real.arcsin_nonneg.mpr hy0.le)
      rwa [Real.sin_arcsin (by linarith) (by linarith)] at h1
    have hx6 : Real.arcsin (1 / ((h : ℝ) + 1)) ≤ Real.pi / 6 := by
      rw [← arcsin_one_half]
      exact Real.arcsin_le_arcsin hy2
    set x := Real.arcsin (1 / ((h : ℝ) + 1)) with hx
    set β := 1 / 4 + x / (2 * Real.pi) with hβ
    have hx0 : 0 ≤ x := hy0.le.trans hxy
    have hβ0 : 0 < β := by
      have : 0 ≤ x / (2 * Real.pi) := div_nonneg hx0 (by positivity)
      linarith
    have hβ3 : β ≤ 1 / 3 := by
      have : x / (2 * Real.pi) ≤ 1 / 12 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hinv : 3 ≤ β⁻¹ := by
      have := one_div_le_one_div_of_le hβ0 hβ3
      rwa [one_div_one_div, one_div] at this
    have hgap : 4 - β⁻¹ = (4 * β - 1) * β⁻¹ := by
      rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hβ0.ne', mul_one]
    have h4 : 4 * β - 1 = 2 * x / Real.pi := by
      rw [hβ]
      ring
    have h6 : 6 / (Real.pi * ((h : ℝ) + 1)) = 6 * (1 / ((h : ℝ) + 1)) / Real.pi := by
      rw [mul_one_div, div_div, mul_comm ((h : ℝ) + 1)]
    have hxn : 0 ≤ 2 * x / Real.pi := div_nonneg (by linarith) hπ.le
    calc 6 / (Real.pi * ((h : ℝ) + 1)) = 6 * (1 / ((h : ℝ) + 1)) / Real.pi := h6
      _ ≤ 2 * x / Real.pi * 3 := by
        rw [show 2 * x / Real.pi * 3 = 6 * x / Real.pi by ring]
        exact div_le_div_of_nonneg_right (by linarith) hπ.le
      _ ≤ 2 * x / Real.pi * β⁻¹ := mul_le_mul_of_nonneg_left hinv hxn
      _ = 4 - β⁻¹ := by rw [← h4, hgap]
  · have hy := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have ha : Tendsto (fun h : ℕ => Real.arcsin (1 / ((h : ℝ) + 1))) atTop (𝓝 0) := by
      have := (Real.continuous_arcsin.tendsto 0).comp hy
      rw [Real.arcsin_zero] at this
      exact this
    have hb : Tendsto (fun h : ℕ => 1 / 4 + Real.arcsin (1 / ((h : ℝ) + 1)) / (2 * Real.pi))
        atTop (𝓝 (1 / 4)) := by
      have := (ha.div_const (2 * Real.pi)).const_add (1 / 4)
      rw [zero_div, add_zero] at this
      exact this
    have hc := (hb.inv₀ (by norm_num)).const_sub 4
    rw [show (4 : ℝ) - (1 / 4)⁻¹ = 0 by norm_num] at hc
    exact hc
  · have hr : Tendsto (fun h : ℕ => (2 : ℝ) ^ (-(h : ℝ) / 2)) atTop (𝓝 0) := by
      have h1 : ∀ h : ℕ, (2 : ℝ) ^ (-(h : ℝ) / 2) = ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ h := by
        intro h
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      simp_rw [h1]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    have hup := hr.const_mul 4
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun h => ?_)
      (fun h => ?_)
    · exact (gap_bounds (by positivity)).1.le
    · exact (gap_bounds (by positivity)).2

end P0043
