module

public import B0072
public import SelbergOrthogonality.TwistPrimitive.Completed

public section

namespace P0022

open B0072 Complex Filter Finset Topology
open scoped ComplexConjugate

theorem inv_gamma_step (w : ℂ) : (Gamma w)⁻¹ = w * (Gamma (w + 1))⁻¹ := by
  by_cases hw : w = 0
  · rw [hw, Complex.Gamma_zero, inv_zero, zero_mul]
  · rw [Complex.Gamma_add_one w hw, mul_inv, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]

theorem inv_gamma_eq_prod (k : ℕ) (w : ℂ) :
    (Gamma w)⁻¹ = (∏ i ∈ range (k + 1), (w + i)) * (Gamma (w + (k + 1)))⁻¹ := by
  induction k with
  | zero =>
    rw [inv_gamma_step w]
    simp
  | succ k ih =>
    rw [ih, inv_gamma_step (w + ((k : ℂ) + 1)), prod_range_succ _ (k + 1),
      show w + ((k : ℂ) + 1) + 1 = w + (((k + 1 : ℕ) : ℂ) + 1) by push_cast; ring]
    push_cast
    ring

theorem inv_gamma_eq_mul (k : ℕ) (w : ℂ) :
    (Gamma w)⁻¹ = (w + k) * ((∏ i ∈ range k, (w + i)) * (Gamma (w + (k + 1)))⁻¹) := by
  rw [inv_gamma_eq_prod k w, prod_range_succ]
  ring

theorem analyticOrderAt_inv_gamma_affine {c b z₀ : ℂ} (hc : c ≠ 0) (k : ℕ)
    (h : c * z₀ + b = -k) : analyticOrderAt (fun z => (Gamma (c * z + b))⁻¹) z₀ = 1 := by
  have hd : Differentiable ℂ fun z => (Gamma (c * z + b))⁻¹ :=
    Selberg.differentiable_inv_gamma c b
  have hlin : ∀ z : ℂ, c * z + b + (k : ℂ) = (z - z₀) * c := fun z => by
    linear_combination h
  refine (hd.analyticAt z₀).analyticOrderAt_eq_natCast.mpr
    ⟨fun z => c * ((∏ i ∈ range k, (c * z + b + i)) * (Gamma (c * z + b + (k + 1)))⁻¹),
      ?_, ?_, Eventually.of_forall fun z => ?_⟩
  · have h1 : Differentiable ℂ fun z => (Gamma (c * z + (b + (k + 1))))⁻¹ :=
      Selberg.differentiable_inv_gamma c (b + (k + 1))
    have h1' : Differentiable ℂ fun z => (Gamma (c * z + b + (k + 1)))⁻¹ := by
      simpa only [add_assoc] using h1
    have h2 : Differentiable ℂ fun z => ∏ i ∈ range k, (c * z + b + i) :=
      Differentiable.fun_finsetProd fun i _ => by fun_prop
    exact ((h2.mul h1').const_mul c).analyticAt z₀
  · refine mul_ne_zero hc (mul_ne_zero (prod_ne_zero_iff.mpr fun i hi => ?_) ?_)
    · show c * z₀ + b + (i : ℂ) ≠ 0
      rw [h]
      intro h0
      have : (i : ℂ) = k := by linear_combination h0
      exact (mem_range.mp hi).ne (by exact_mod_cast this)
    · show (Gamma (c * z₀ + b + (k + 1)))⁻¹ ≠ 0
      rw [h, show -(k : ℂ) + (k + 1) = 1 by ring, Complex.Gamma_one, inv_one]
      exact one_ne_zero
  · show (Gamma (c * z + b))⁻¹ = (z - z₀) ^ 1 •
      (c * ((∏ i ∈ range k, (c * z + b + i)) * (Gamma (c * z + b + (k + 1)))⁻¹))
    rw [pow_one, smul_eq_mul, inv_gamma_eq_mul k (c * z + b)]
    linear_combination ((∏ i ∈ range k, (c * z + b + i)) * (Gamma (c * z + b + (k + 1)))⁻¹) *
      hlin z

theorem analyticOrderAt_inv_gamma_affine_eq_zero {c b z₀ : ℂ}
    (h : ∀ k : ℕ, c * z₀ + b ≠ -k) :
    analyticOrderAt (fun z => (Gamma (c * z + b))⁻¹) z₀ = 0 :=
  analyticOrderAt_eq_zero.mpr (Or.inr (inv_ne_zero (Complex.Gamma_ne_zero h)))

open Classical in
theorem analyticOrderNatAt_left {a : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ}
    {g : ℂ → ℂ} (ha : SelbergClass a) (h : HasFunctionalEquation a G m g) {s : ℂ}
    (hs : s.re < 0) :
    analyticOrderNatAt g s =
      (univ.filter fun j : Fin G.r => ∃ n : ℕ, (G.lambda j : ℂ) * s + G.mu j = -n).card := by
  have hC := (hasFunctionalEquation_iff a G m g).mp h
  have hU : IsOpen {z : ℂ | z.re < 0} := isOpen_lt continuous_re continuous_const
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, ∀ z, H z = G.toArchimedean.root *
      conj (G.toArchimedean.factor (1 - conj z) * Selberg.value m g (1 - conj z)) :=
    ⟨_, fun _ => rfl⟩
  have hHd : ∀ z : ℂ, z.re < 0 → DifferentiableAt ℂ H z := by
    intro z hz
    have hw : 1 < (1 - conj z).re := by simp; linarith
    have hw1 : 1 - conj z ≠ 1 := ne_one_of_re_ne hw.ne'
    have h1 : DifferentiableAt ℂ (fun u : ℂ => 1 - u) (conj z) := by fun_prop
    have hf : DifferentiableAt ℂ G.toArchimedean.factor (1 - conj z) :=
      Selberg.Explicit.factor_differentiableAt _ (by linarith)
    have hv : DifferentiableAt ℂ (Selberg.value m g) (1 - conj z) := by
      show DifferentiableAt ℂ (fun w => g w / (w - 1) ^ m) (1 - conj z)
      exact (hC.entire _).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr hw1))
    have hK : DifferentiableAt ℂ (fun u : ℂ => G.toArchimedean.factor (1 - u) *
        Selberg.value m g (1 - u)) (conj z) := (hf.comp (conj z) h1).mul (hv.comp (conj z) h1)
    have hc := (differentiableAt_conj_conj_iff.mpr hK).const_mul G.toArchimedean.root
    rw [show H = fun z => G.toArchimedean.root *
      conj (G.toArchimedean.factor (1 - conj z) * Selberg.value m g (1 - conj z)) from funext hH]
    exact hc
  have hHd' : DifferentiableOn ℂ H {z : ℂ | z.re < 0} := fun z hz =>
    (hHd z hz).differentiableWithinAt
  have hHa : AnalyticAt ℂ H s := hHd'.analyticAt (hU.mem_nhds hs)
  have hw : 1 < (1 - conj s).re := by simp; linarith
  have hroot : G.toArchimedean.root ≠ 0 := by
    intro h0
    have := G.norm_omega
    change G.toArchimedean.root = 0 at h0
    rw [show G.omega = G.toArchimedean.root from rfl, h0, norm_zero] at this
    exact zero_ne_one this
  have hH0 : H s ≠ 0 := by
    rw [hH]
    refine mul_ne_zero hroot ((map_ne_zero _).mpr (mul_ne_zero ?_ ?_))
    · exact Selberg.Explicit.factor_ne_zero _ (by linarith)
    · exact div_sub_one_pow_ne_zero ha h hw
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_re_ne (hs.trans one_pos).ne)
  have hev : g =ᶠ[𝓝 s] fun z => (z - 1) ^ m * (H z * ((G.Q : ℂ) ^ (-z) *
      ∏ j, (Gamma ((G.lambda j : ℂ) * z + G.mu j))⁻¹)) := by
    filter_upwards [hU.mem_nhds hs] with z hz
    have he := hC.left_equation hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_re_ne ((show z.re < 0 from hz).trans
      one_pos).ne)
    rw [← hH z] at he
    change g z / (z - 1) ^ m = H z * ((G.Q : ℂ) ^ (-z) *
      ∏ j, (Gamma ((G.lambda j : ℂ) * z + G.mu j))⁻¹) at he
    rw [div_eq_iff (pow_ne_zero _ hz1)] at he
    show g z = (z - 1) ^ m * (H z * ((G.Q : ℂ) ^ (-z) *
      ∏ j, (Gamma ((G.lambda j : ℂ) * z + G.mu j))⁻¹))
    rw [he]
    ring
  have hpa : AnalyticAt ℂ (fun z : ℂ => (z - 1) ^ m) s :=
    (by fun_prop : Differentiable ℂ fun z : ℂ => (z - 1) ^ m).analyticAt s
  have hqa : AnalyticAt ℂ (fun z : ℂ => (G.Q : ℂ) ^ (-z)) s :=
    (Selberg.differentiable_cpow_neg G.Q_pos).analyticAt s
  have hRd : ∀ j ∈ (univ : Finset (Fin G.r)),
      Differentiable ℂ fun z => (Gamma ((G.lambda j : ℂ) * z + G.mu j))⁻¹ :=
    fun j _ => Selberg.differentiable_inv_gamma _ _
  have hPa : AnalyticAt ℂ (fun z => ∏ j, (Gamma ((G.lambda j : ℂ) * z + G.mu j))⁻¹) s :=
    (Differentiable.fun_finsetProd hRd).analyticAt s
  have e1 : analyticOrderAt (fun z => (z - 1) ^ m * (H z * ((G.Q : ℂ) ^ (-z) *
      ∏ j, (Gamma ((G.lambda j : ℂ) * z + G.mu j))⁻¹))) s =
      analyticOrderAt (fun z : ℂ => (z - 1) ^ m) s + analyticOrderAt (fun z => H z *
        ((G.Q : ℂ) ^ (-z) * ∏ j, (Gamma ((G.lambda j : ℂ) * z + G.mu j))⁻¹)) s :=
    analyticOrderAt_fun_mul hpa (hHa.mul (hqa.mul hPa))
  have e2 : analyticOrderAt (fun z => H z *
      ((G.Q : ℂ) ^ (-z) * ∏ j, (Gamma ((G.lambda j : ℂ) * z + G.mu j))⁻¹)) s =
      analyticOrderAt H s + analyticOrderAt (fun z => (G.Q : ℂ) ^ (-z) *
        ∏ j, (Gamma ((G.lambda j : ℂ) * z + G.mu j))⁻¹) s :=
    analyticOrderAt_fun_mul hHa (hqa.mul hPa)
  have e3 : analyticOrderAt (fun z => (G.Q : ℂ) ^ (-z) *
      ∏ j, (Gamma ((G.lambda j : ℂ) * z + G.mu j))⁻¹) s =
      analyticOrderAt (fun z : ℂ => (G.Q : ℂ) ^ (-z)) s +
        analyticOrderAt (fun z => ∏ j, (Gamma ((G.lambda j : ℂ) * z + G.mu j))⁻¹) s :=
    analyticOrderAt_fun_mul hqa hPa
  have e4 : analyticOrderAt (fun z => ∏ j, (Gamma ((G.lambda j : ℂ) * z + G.mu j))⁻¹) s =
      ∑ j, analyticOrderAt (fun z => (Gamma ((G.lambda j : ℂ) * z + G.mu j))⁻¹) s :=
    analyticOrderAt_finset_prod univ hRd s
  have hR : ∀ j : Fin G.r,
      analyticOrderAt (fun z => (Gamma ((G.lambda j : ℂ) * z + G.mu j))⁻¹) s =
        if ∃ n : ℕ, (G.lambda j : ℂ) * s + G.mu j = -n then 1 else 0 := by
    intro j
    split_ifs with hj
    · obtain ⟨n, hn⟩ := hj
      exact analyticOrderAt_inv_gamma_affine (ofReal_ne_zero.mpr (G.lambda_pos j).ne') n hn
    · exact analyticOrderAt_inv_gamma_affine_eq_zero fun k hk => hj ⟨k, hk⟩
  have z1 : analyticOrderAt (fun z : ℂ => (z - 1) ^ m) s = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (pow_ne_zero _ hs1))
  have z2 : analyticOrderAt H s = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hH0)
  have z3 : analyticOrderAt (fun z : ℂ => (G.Q : ℂ) ^ (-z)) s = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr
      (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr G.Q_pos.ne'))))
  rw [analyticOrderNatAt, analyticOrderAt_congr hev, e1, e2, e3, e4, z1, z2, z3,
    sum_congr rfl fun j _ => hR j, sum_boole]
  simp

end P0022
