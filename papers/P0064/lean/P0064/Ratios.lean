module

public import P0064.Theorems

public section

namespace P0064

open B0184 B0184.Ratios Finset Real

theorem cor_bilinear_equality {A B : Type} [Fintype A] [Fintype B] (P : Table A B)
    (hP : IsLaw P) (h : Hypercontractive P) : E P = M P :=
  E_eq_of_hypercontractive hP h

theorem sq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (3 / 2 : ℝ) = x ^ 3 := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, ← Real.rpow_natCast x 3]
  congr 1
  norm_num

theorem norm_bound_core {A : Type} [Fintype A] [Nonempty A] (D : A → A → ℝ) (d : ℝ)
    (hh : Hypercontractive (regularLaw D d)) (g h : A → ℝ)
    (hb : ∀ i, |h i| ≤ ∑ j, D i j * |g j| / d) :
    (∑ i, 1 / (Fintype.card A : ℝ) * |h i| ^ 3) ^ (1 / 3 : ℝ) ≤
      (∑ j, 1 / (Fintype.card A : ℝ) * |g j| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  generalize hcd : ∑ i, 1 / (Fintype.card A : ℝ) * |h i| ^ 3 = c
  generalize had : ∑ j, 1 / (Fintype.card A : ℝ) * |g j| ^ (3 / 2 : ℝ) = a
  have hS : ∑ i, |h i| ^ 3 = Fintype.card A * c := by
    rw [← hcd, ← Finset.mul_sum, ← mul_assoc, mul_one_div_cancel hN.ne', one_mul]
  have hT : ∑ j, |g j| ^ (3 / 2 : ℝ) = Fintype.card A * a := by
    rw [← had, ← Finset.mul_sum, ← mul_assoc, mul_one_div_cancel hN.ne', one_mul]
  have hc0 : 0 ≤ c := by
    rw [← hcd]
    exact Finset.sum_nonneg fun i _ => by positivity
  have ha0 : 0 ≤ a := by
    rw [← had]
    exact Finset.sum_nonneg fun j _ => by positivity
  rcases hc0.eq_or_lt with hc | hc
  · rw [← hc, Real.zero_rpow (by norm_num)]
    exact Real.rpow_nonneg ha0 _
  have ha : 0 < a := by
    refine lt_of_le_of_ne ha0 fun ha => ?_
    have hg : ∀ j, |g j| = 0 := by
      intro j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Real.rpow_nonneg (abs_nonneg (g j)) (3 / 2 : ℝ))).mp
        (by rw [hT, ← ha, mul_zero]) j (Finset.mem_univ j)
      exact (Real.rpow_eq_zero (abs_nonneg _) (by norm_num)).mp h1
    have hh0 : ∀ i, |h i| = 0 := fun i =>
      le_antisymm ((hb i).trans_eq (by simp [hg])) (abs_nonneg _)
    have h2 : ∑ i, |h i| ^ 3 = 0 := by simp [hh0]
    rw [hS] at h2
    exact hc.ne' ((mul_eq_zero.mp h2).resolve_left hN.ne')
  set u := c ^ (1 / 3 : ℝ) with hu
  set v := a ^ (2 / 3 : ℝ) with hv
  have hu0 : 0 < u := Real.rpow_pos_of_pos hc _
  have hv0 : 0 < v := Real.rpow_pos_of_pos ha _
  have hu3 : u ^ 3 = c := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num
  have hv3 : v ^ (3 / 2 : ℝ) = a := by
    rw [hv, ← Real.rpow_mul ha.le]
    norm_num
  have hFs : ∑ i, ((|h i| / u) ^ 2) ^ (3 / 2 : ℝ) = (Fintype.card A : ℝ) := by
    rw [Finset.sum_congr rfl fun i _ =>
      sq_rpow_three_halves (div_nonneg (abs_nonneg (h i)) hu0.le)]
    simp only [div_pow]
    rw [← Finset.sum_div, hS, hu3, mul_div_assoc, div_self hc.ne', mul_one]
  have hGs : ∑ j, (|g j| / v) ^ (3 / 2 : ℝ) = (Fintype.card A : ℝ) := by
    rw [Finset.sum_congr rfl fun j _ => Real.div_rpow (abs_nonneg (g j)) hv0.le (3 / 2 : ℝ)]
    rw [← Finset.sum_div, hT, hv3, mul_div_assoc, div_self ha.ne', mul_one]
  have hsum := hh (fun i => (|h i| / u) ^ 2) (fun j => |g j| / v) (fun i => sq_nonneg _)
    (fun j => div_nonneg (abs_nonneg _) hv0.le) hFs hGs
  rw [Fintype.sum_prod_type] at hsum
  have hterm : ∀ i, 1 / (Fintype.card A : ℝ) * |h i| ^ 3 / (u ^ 2 * v) ≤
      ∑ j, regularLaw D d (i, j) * ((|h i| / u) ^ 2 * (|g j| / v)) := by
    intro i
    have e : ∑ j, regularLaw D d (i, j) * ((|h i| / u) ^ 2 * (|g j| / v)) =
        (|h i| / u) ^ 2 / ((Fintype.card A : ℝ) * v) * ∑ j, D i j * |g j| / d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [regularLaw]
      ring
    rw [e]
    calc 1 / (Fintype.card A : ℝ) * |h i| ^ 3 / (u ^ 2 * v)
        = (|h i| / u) ^ 2 / ((Fintype.card A : ℝ) * v) * |h i| := by ring
      _ ≤ (|h i| / u) ^ 2 / ((Fintype.card A : ℝ) * v) * ∑ j, D i j * |g j| / d :=
        mul_le_mul_of_nonneg_left (hb i) (div_nonneg (sq_nonneg _) (mul_nonneg hN.le hv0.le))
  have hle : c / (u ^ 2 * v) ≤ 1 := by
    rw [← hcd, Finset.sum_div]
    exact (Finset.sum_le_sum fun i _ => hterm i).trans hsum
  have hcu : c ≤ u ^ 2 * v := by
    rwa [div_le_one (mul_pos (pow_pos hu0 2) hv0)] at hle
  have h3 : u ^ 2 * u ≤ u ^ 2 * v := by linarith [hu3, hcu]
  exact le_of_mul_le_mul_left h3 (pow_pos hu0 2)

theorem cor_operator_norm {A : Type} [Fintype A] [Nonempty A] (D : A → A → ℝ) (d l : ℝ)
    (h01 : ∀ i j, D i j = 0 ∨ D i j = 1) (hr : ∀ i, ∑ j, D i j = d)
    (hc : ∀ j, ∑ i, D i j = d) (hd : 0 < d) (hl : 0 ≤ l)
    (hs : SpectralBound (centered D d) (l ^ 2)) (hN : 8 * Fintype.card A * l ^ 2 ≤ d ^ 3)
    (g : A → ℝ) :
    (∑ i, (∑ j, regularLaw D d (i, j)) *
        |(∑ j, regularLaw D d (i, j) * g j) / ∑ j, regularLaw D d (i, j)| ^ 3) ^ (1 / 3 : ℝ) ≤
      (∑ j, (∑ i, regularLaw D d (i, j)) * |g j| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  have hh := (thm_exact_ratios.2.2 D d l h01 hr hc hd hl hs hN).1
  have hD : ∀ i j, 0 ≤ D i j := fun i j => by rcases h01 i j with h | h <;> simp [h]
  have hN0 : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e : ∀ i, (∑ j, regularLaw D d (i, j) * g j) / ∑ j, regularLaw D d (i, j) =
      ∑ j, D i j * g j / d := by
    intro i
    rw [regular_rows hd hr i]
    simp only [regularLaw]
    rw [div_div_eq_mul_div, div_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hN0 hd.ne') hd.ne']
    ring
  simp only [e]
  simp only [regular_rows hd hr, regular_columns hd hc]
  exact norm_bound_core D d hh g (fun i => ∑ j, D i j * g j / d) fun i =>
    (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
      show |D i j * g j / d| = D i j * |g j| / d
      rw [abs_div, abs_mul, abs_of_nonneg (hD i j), abs_of_pos hd]))

theorem costE_sub_M {A B : Type} [Fintype A] [Fintype B] {P : Table A B} (hP : IsLaw P)
    (r : Extension P) :
    r.costE - M P = 3 * mutualInfo r.μ r.C (fun ω => (r.X ω, r.Y ω))
      - 2 * mutualInfo r.μ r.C r.X - 2 * mutualInfo r.μ r.C r.Y := by
  have hμ := r.isLaw.1
  have e1 : entropy r.μ (fun i => (r.C i, r.Y i)) = entropy r.μ (fun i => (r.Y i, r.C i)) :=
    entropy_congr hμ fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e2 : entropy r.μ (fun i => (r.C i, r.X i)) = entropy r.μ (fun i => (r.X i, r.C i)) :=
    entropy_congr hμ fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e3 : entropy r.μ (fun i => (r.Y i, r.X i)) = entropy r.μ (fun i => (r.X i, r.Y i)) :=
    entropy_congr hμ fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e4 : entropy r.μ (fun i => (r.C i, r.X i, r.Y i)) =
      entropy r.μ (fun i => (r.X i, r.Y i, r.C i)) :=
    entropy_congr hμ fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e5 : entropy r.μ (fun i => (r.C i, r.Y i, r.X i)) =
      entropy r.μ (fun i => (r.X i, r.Y i, r.C i)) :=
    entropy_congr hμ fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e6 : entropy r.μ (fun i => (r.C i, (r.X i, r.Y i))) =
      entropy r.μ (fun i => (r.X i, r.Y i, r.C i)) :=
    entropy_congr hμ fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  rw [← r.mutualInfo_source hP]
  simp only [Extension.costE, mutualInfo, condMutualInfo]
  linarith [e1, e2, e3, e4, e5, e6]

theorem E_eq_M_iff {A B : Type} [Fintype A] [Fintype B] {P : Table A B} (hP : IsLaw P) :
    E P = M P ↔ ∀ r : Extension P,
      2 * mutualInfo r.μ r.C r.X + 2 * mutualInfo r.μ r.C r.Y ≤
        3 * mutualInfo r.μ r.C (fun ω => (r.X ω, r.Y ω)) := by
  constructor
  · intro h r
    have h1 := E_le r
    have h2 := costE_sub_M hP r
    linarith
  · intro h
    have := nonempty_extension hP
    refine le_antisymm (E_le_M hP) (le_E fun r => ?_)
    have h2 := costE_sub_M hP r
    linarith [h r]

end P0064
