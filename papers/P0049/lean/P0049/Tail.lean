module

public import P0049.Theorems

@[expose] public section

namespace P0049

open B0155 Filter Topology

noncomputable section

def cycleInterchangeCoefficient (u : ℝ) : ℝ := 7 / 6 - u / 4 - u ^ 2 / 6 - u ^ 3 / 24

def cycleWalkCoefficient (u : ℝ) : ℝ :=
  (280 + 140 * u - 280 * u ^ 2 - 210 * u ^ 3 + 168 * u ^ 4 + 140 * u ^ 5 - 40 * u ^ 6
    - 35 * u ^ 7) / 256

def cycleThreeWalkCoefficient (u : ℝ) : ℝ :=
  (60 + 30 * u - 40 * u ^ 2 - 30 * u ^ 3 + 12 * u ^ 4 + 10 * u ^ 5) / 64

theorem tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)

theorem tendsto_exp_two_mul_of_eq {d g : ℝ → ℝ} {T L : ℝ} (hg : Continuous g) (hL : g 0 = L)
    (hd : ∀ t, T ≤ t → d t = Real.exp (-2 * t) * g (Real.exp (-2 * t))) :
    Tendsto (fun t => Real.exp (2 * t) * d t) atTop (𝓝 L) := by
  have hu : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) := by
    refine (tendsto_exp_neg_mul (c := 2) (by norm_num)).congr fun t => ?_
    rw [neg_mul]
  have h1 := (hg.tendsto 0).comp hu
  rw [hL] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  show g (Real.exp (-2 * t)) = Real.exp (2 * t) * d t
  rw [hd t ht, ← mul_assoc, ← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero,
    one_mul]

theorem tendsto_of_abs_sub_le {f b : ℝ → ℝ} {L T : ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ t, T ≤ t → |f t - L| ≤ b t) : Tendsto f atTop (𝓝 L) := by
  have h1 : Tendsto (fun t => L - b t) atTop (𝓝 L) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => L) atTop (𝓝 L)).sub hb
  have h2 : Tendsto (fun t => L + b t) atTop (𝓝 L) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => L) atTop (𝓝 L)).add hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop T] with t ht
    linarith [(abs_le.1 (h t ht)).1]
  · filter_upwards [eventually_ge_atTop T] with t ht
    linarith [(abs_le.1 (h t ht)).2]

theorem tendsto_ratio {dI dW : ℝ → ℝ} {a b : ℝ}
    (hI : Tendsto (fun t => Real.exp (2 * t) * dI t) atTop (𝓝 a))
    (hW : Tendsto (fun t => Real.exp (2 * t) * dW t) atTop (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun t => dI t / dW t) atTop (𝓝 (a / b)) :=
  (hI.div hW hb).congr fun t => mul_div_mul_left (dI t) (dW t) (Real.exp_pos (2 * t)).ne'

theorem exp_two_mul_mul_exp_neg_two_mul (t : ℝ) :
    Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
  rw [← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero]

theorem abs_exp_two_mul_sub_le {d : ℝ → ℝ} {t : ℝ}
    (h : |d t - 15 / 16 * Real.exp (-2 * t)| ≤ 108 * Real.exp (-3 * t)) :
    |Real.exp (2 * t) * d t - 15 / 16| ≤ 108 * Real.exp (-t) := by
  have e1 := exp_two_mul_mul_exp_neg_two_mul t
  have e2 : Real.exp (2 * t) * Real.exp (-3 * t) = Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e3 : Real.exp (2 * t) * d t - 15 / 16 =
      Real.exp (2 * t) * (d t - 15 / 16 * Real.exp (-2 * t)) := by
    linear_combination (15 / 16 : ℝ) * e1
  rw [e3, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos (2 * t)).le
  linarith

theorem tendsto_hundred_eight :
    Tendsto (fun t : ℝ => 108 * Real.exp (-t)) atTop (𝓝 0) := by
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 108

theorem cor_cycle_tail :
    Tendsto (fun t => Real.exp (2 * t) *
      worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) t) atTop
        (𝓝 (7 / 6)) ∧
    Tendsto (fun t => Real.exp (2 * t) *
      worstCaseDistance (generator (independentWalksRates 4 cycleFourRates)) t) atTop
        (𝓝 (35 / 32)) ∧
    Tendsto (fun t => Real.exp (2 * t) *
      worstCaseDistance (generator (interchangeRates 3 cycleFourRates)) t) atTop
        (𝓝 (7 / 6)) ∧
    Tendsto (fun t => Real.exp (2 * t) *
      worstCaseDistance (generator (independentWalksRates 3 cycleFourRates)) t) atTop
        (𝓝 (15 / 16)) ∧
    Tendsto (fun t => worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) t /
      worstCaseDistance (generator (independentWalksRates 4 cycleFourRates)) t) atTop
        (𝓝 (16 / 15)) ∧
    Tendsto (fun t => worstCaseDistance (generator (interchangeRates 3 cycleFourRates)) t /
      worstCaseDistance (generator (independentWalksRates 3 cycleFourRates)) t) atTop
        (𝓝 (56 / 45)) := by
  have hI4 := tendsto_exp_two_mul_of_eq (T := Real.log 3 / 2)
    (d := worstCaseDistance (generator (interchangeRates 4 cycleFourRates)))
    (g := cycleInterchangeCoefficient) (L := 7 / 6)
    (by unfold cycleInterchangeCoefficient; fun_prop)
    (by norm_num [cycleInterchangeCoefficient])
    (fun t ht => by rw [(thm_cycle_closed t ht).1, cycleInterchangeCoefficient]; ring)
  have hW4 := tendsto_exp_two_mul_of_eq (T := Real.log 3 / 2)
    (d := worstCaseDistance (generator (independentWalksRates 4 cycleFourRates)))
    (g := cycleWalkCoefficient) (L := 35 / 32)
    (by unfold cycleWalkCoefficient; fun_prop)
    (by norm_num [cycleWalkCoefficient])
    (fun t ht => by rw [(thm_cycle_closed t ht).2, cycleWalkCoefficient]; ring)
  have hI3 := tendsto_exp_two_mul_of_eq (T := Real.log 3 / 2)
    (d := worstCaseDistance (generator (interchangeRates 3 cycleFourRates)))
    (g := cycleInterchangeCoefficient) (L := 7 / 6)
    (by unfold cycleInterchangeCoefficient; fun_prop)
    (by norm_num [cycleInterchangeCoefficient])
    (fun t ht => by
      rw [(thm_cycle_three t ht).1, (thm_cycle_closed t ht).1, cycleInterchangeCoefficient]
      ring)
  have hW3 := tendsto_exp_two_mul_of_eq (T := Real.log 3 / 2)
    (d := worstCaseDistance (generator (independentWalksRates 3 cycleFourRates)))
    (g := cycleThreeWalkCoefficient) (L := 15 / 16)
    (by unfold cycleThreeWalkCoefficient; fun_prop)
    (by norm_num [cycleThreeWalkCoefficient])
    (fun t ht => by rw [(thm_cycle_three t ht).2.1, cycleThreeWalkCoefficient]; ring)
  have r4 := tendsto_ratio hI4 hW4 (by norm_num)
  have r3 := tendsto_ratio hI3 hW3 (by norm_num)
  rw [show (7 / 6 : ℝ) / (35 / 32) = 16 / 15 by norm_num] at r4
  rw [show (7 / 6 : ℝ) / (15 / 16) = 56 / 45 by norm_num] at r3
  exact ⟨hI4, hW4, hI3, hW3, r4, r3⟩

theorem abs_exp_two_mul_interchange_sub_le {t : ℝ} (ht : 0 ≤ t) :
    |Real.exp (2 * t) * worstCaseDistance (generator (interchangeRates 6 prismRates)) t - 1| ≤
      14 * Real.exp (-(1 / 2 * t)) + 1 / 2 * Real.exp (-((5 - Real.sqrt 13) * t)) := by
  obtain ⟨-, hlo, hup⟩ := thm_prism_bounds t ht
  have e1 := exp_two_mul_mul_exp_neg_two_mul t
  have e2 : Real.exp (2 * t) * Real.exp (-(7 - Real.sqrt 13) * t) =
      Real.exp (-((5 - Real.sqrt 13) * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e3 : Real.exp (2 * t) * Real.exp (-5 / 2 * t) = Real.exp (-(1 / 2 * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hlo' := mul_le_mul_of_nonneg_left hlo (Real.exp_pos (2 * t)).le
  have hup' := mul_le_mul_of_nonneg_left hup (Real.exp_pos (2 * t)).le
  have p1 := Real.exp_pos (-(1 / 2 * t))
  have p2 := Real.exp_pos (-((5 - Real.sqrt 13) * t))
  rw [abs_le]
  constructor <;> linarith

theorem cor_prism_tail :
    Tendsto (fun t => Real.exp (2 * t) *
      worstCaseDistance (generator (interchangeRates 6 prismRates)) t) atTop (𝓝 1) ∧
    Tendsto (fun t => Real.exp (2 * t) *
      worstCaseDistance (generator (independentWalksRates 6 prismRates)) t) atTop
        (𝓝 (15 / 16)) ∧
    Tendsto (fun t => Real.exp (2 * t) *
      worstCaseDistance (generator (interchangeRates 5 prismRates)) t) atTop (𝓝 1) ∧
    Tendsto (fun t => Real.exp (2 * t) *
      worstCaseDistance (generator (independentWalksRates 5 prismRates)) t) atTop
        (𝓝 (15 / 16)) ∧
    Tendsto (fun t => worstCaseDistance (generator (interchangeRates 6 prismRates)) t /
      worstCaseDistance (generator (independentWalksRates 6 prismRates)) t) atTop
        (𝓝 (16 / 15)) ∧
    Tendsto (fun t => worstCaseDistance (generator (interchangeRates 5 prismRates)) t /
      worstCaseDistance (generator (independentWalksRates 5 prismRates)) t) atTop
        (𝓝 (16 / 15)) := by
  have hc : 0 < 5 - Real.sqrt 13 := by linarith [sqrt_thirteen_lt]
  have hb : Tendsto (fun t : ℝ => 14 * Real.exp (-(1 / 2 * t)) +
      1 / 2 * Real.exp (-((5 - Real.sqrt 13) * t))) atTop (𝓝 0) := by
    have h := ((tendsto_exp_neg_mul (c := 1 / 2) (by norm_num)).const_mul 14).add
      ((tendsto_exp_neg_mul hc).const_mul (1 / 2))
    rw [mul_zero, mul_zero, add_zero] at h
    exact h
  have hI6 := tendsto_of_abs_sub_le (T := 0) hb fun t ht => abs_exp_two_mul_interchange_sub_le ht
  have hW6 := tendsto_of_abs_sub_le (T := 0) tendsto_hundred_eight fun t ht =>
    abs_exp_two_mul_sub_le (thm_prism_bounds t ht).1
  have hW5 := tendsto_of_abs_sub_le (T := 0) tendsto_hundred_eight fun t ht =>
    abs_exp_two_mul_sub_le (thm_prism_five t ht).2
  have hI5 : Tendsto (fun t => Real.exp (2 * t) *
      worstCaseDistance (generator (interchangeRates 5 prismRates)) t) atTop (𝓝 1) := by
    refine hI6.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [(thm_prism_five t ht).1]
  have r6 := tendsto_ratio hI6 hW6 (by norm_num)
  have r5 := tendsto_ratio hI5 hW5 (by norm_num)
  rw [show (1 : ℝ) / (15 / 16) = 16 / 15 by norm_num] at r6 r5
  exact ⟨hI6, hW6, hI5, hW5, r6, r5⟩

end

end P0049
