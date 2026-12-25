module

public import P0018.Theorems
public import B0057.Gowers.CauchySchwarz

public section

namespace P0018

open Finset B0057 Filter Topology
open scoped BigOperators ComplexConjugate

section GowersNorm

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem conjPow_add (k : ℕ) (a b : ℂ) : conjPow k (a + b) = conjPow k a + conjPow k b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [conjPow_succ, conjPow_succ, conjPow_succ, ih, map_add]

theorem sum_cube_succ {s : ℕ} (φ : (Fin (s + 1) → Bool) → ℝ) :
    ∑ ω, φ ω = ∑ ω, φ (Fin.cons false ω) + ∑ ω, φ (Fin.cons true ω) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) (fun p => φ (Fin.cons p.1 p.2)) φ
    (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

theorem sum_gowersAvg_cube_succ (s t : ℕ) (F : (Fin (s + 1) → Bool) → G → ℂ) :
    ∑ ω, ‖gowersAvg t (F ω)‖ =
      ∑ ω, ‖gowersAvg t (F (Fin.cons false ω))‖ + ∑ ω, ‖gowersAvg t (F (Fin.cons true ω))‖ :=
  sum_cube_succ (fun ω => ‖gowersAvg t (F ω)‖)

theorem sum_prod_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℂ) :
    ∑ T : ι → Bool, ∏ i, (if T i then a i else b i) = ∏ i, (a i + b i) := by
  calc ∑ T : ι → Bool, ∏ i, (if T i then a i else b i)
      = ∏ i, ∑ j : Bool, (if j then a i else b i) := by rw [Fintype.prod_sum]
    _ = ∏ i, (a i + b i) := Finset.prod_congr rfl fun i _ => by
      rw [Fintype.sum_bool]
      simp

theorem sum_prod_ite_real {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℝ) :
    ∑ T : ι → Bool, ∏ i, (if T i then a else b) = (a + b) ^ Fintype.card ι := by
  calc ∑ T : ι → Bool, ∏ i, (if T i then a else b)
      = ∏ _i : ι, ∑ j : Bool, (if j then a else b) := by rw [Fintype.prod_sum]
    _ = ∏ _i : ι, (a + b) := Finset.prod_congr rfl fun _ _ => by
      rw [Fintype.sum_bool]
      simp
    _ = (a + b) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

theorem expect_cubeProduct_fin_zero (F : (Fin 0 → Bool) → G → ℂ) (ω : Fin 0 → Bool)
    (h : Fin 0 → G) : 𝔼 x, cubeProduct F x h = 𝔼 x, F ω x :=
  Finset.expect_congr rfl fun x _ => cubeProduct_fin_zero F ω x h

theorem gowersNorm_nonneg (s : ℕ) (f : G → ℂ) : 0 ≤ gowersNorm s f := by
  rw [gowersNorm_eq]
  exact Real.rpow_nonneg (norm_nonneg _) _

theorem gowersNorm_pow (s : ℕ) (f : G → ℂ) : gowersNorm s f ^ (2 ^ s) = ‖gowersAvg s f‖ := by
  rw [gowersNorm_eq]
  have h := Real.rpow_inv_natCast_pow (norm_nonneg (gowersAvg s f))
    (pow_ne_zero s two_ne_zero : (2 : ℕ) ^ s ≠ 0)
  push_cast at h
  exact h

theorem rpow_two_pow_inv (s : ℕ) {x : ℝ} (hx : 0 ≤ x) : (x ^ (2 ^ s)) ^ ((2 : ℝ) ^ s)⁻¹ = x := by
  have h := Real.pow_rpow_inv_natCast hx (pow_ne_zero s two_ne_zero : (2 : ℕ) ^ s ≠ 0)
  push_cast at h
  exact h

theorem norm_gowersAvg_succ (t : ℕ) (f : G → ℂ) :
    ‖gowersAvg (t + 1) f‖ = 𝔼 h : Fin t → G, ‖𝔼 x, cubeProduct (fun _ => f) x h‖ ^ 2 := by
  have h0 : (0 : ℝ) ≤ 𝔼 h : Fin t → G, ‖𝔼 x, cubeProduct (fun _ => f) x h‖ ^ 2 :=
    Finset.expect_nonneg fun _ _ => sq_nonneg _
  rw [gowersAvg_succ_eq, Complex.norm_real, Real.norm_of_nonneg h0]

theorem norm_gowersAvg_succ_succ (t : ℕ) (f : G → ℂ) :
    ‖gowersAvg (t + 1 + 1) f‖ = 𝔼 a, ‖gowersAvg (t + 1) (mulDeriv a f)‖ := by
  rw [norm_gowersAvg (Nat.le_add_left 1 (t + 1)), gowersAvg_succ, Complex.re_expect]
  exact Finset.expect_congr rfl fun a _ => (norm_gowersAvg (Nat.le_add_left 1 t) _).symm

theorem norm_gowersInner_succ_le (s : ℕ) (F : (Fin (s + 1) → Bool) → G → ℂ) :
    ‖gowersInner (s + 1) F‖ ≤
      (𝔼 h : Fin s → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons false ω)) x h‖ ^ 2 +
        𝔼 h : Fin s → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons true ω)) x h‖ ^ 2) / 2 := by
  have h1 : ‖gowersInner (s + 1) F‖ ≤ 𝔼 h : Fin s → G,
      ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons false ω)) x h‖ *
        ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons true ω)) x h‖ := by
    rw [gowersInner_succ_eq_expect]
    refine (RCLike.norm_expect_le (K := ℝ)).trans (le_of_eq ?_)
    refine Finset.expect_congr rfl fun h _ => ?_
    rw [norm_mul, Complex.norm_conj]
  have h2 : 2 * 𝔼 h : Fin s → G,
      ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons false ω)) x h‖ *
        ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons true ω)) x h‖ ≤
      𝔼 h : Fin s → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons false ω)) x h‖ ^ 2 +
        𝔼 h : Fin s → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons true ω)) x h‖ ^ 2 := by
    rw [Finset.mul_expect, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun h _ => by
      nlinarith [sq_nonneg (‖𝔼 x, cubeProduct (fun ω => F (Fin.cons false ω)) x h‖ -
        ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons true ω)) x h‖)]
  linarith

theorem norm_gowersInner_le_sum : ∀ (t : ℕ) (F : (Fin (t + 1) → Bool) → G → ℂ),
    2 ^ (t + 1) * ‖gowersInner (t + 1) F‖ ≤ ∑ ω, ‖gowersAvg (t + 1) (F ω)‖
  | 0, F => by
    have h1 := norm_gowersInner_succ_le 0 F
    have hs := sum_gowersAvg_cube_succ 0 (0 + 1) F
    have hX : ∀ j : Bool, ∑ ω : Fin 0 → Bool, ‖gowersAvg (0 + 1) (F (Fin.cons j ω))‖ =
        𝔼 h : Fin 0 → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons j ω)) x h‖ ^ 2 := by
      intro j
      have e : ∀ ω : Fin 0 → Bool, ‖gowersAvg (0 + 1) (F (Fin.cons j ω))‖ =
          𝔼 h : Fin 0 → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons j ω)) x h‖ ^ 2 := by
        intro ω
        rw [norm_gowersAvg_succ 0]
        refine Finset.expect_congr rfl fun h _ => ?_
        rw [expect_cubeProduct_fin_zero _ ω h, expect_cubeProduct_fin_zero _ ω h]
      rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, pow_zero, one_smul]
    have h2 : (2 : ℝ) ^ (0 + 1) = 2 := by norm_num
    show (2 : ℝ) ^ (0 + 1) * ‖gowersInner (0 + 1) F‖ ≤ ∑ ω, ‖gowersAvg (0 + 1) (F ω)‖
    rw [h2, hs, hX false, hX true]
    linarith
  | t + 1, F => by
    have h1 := norm_gowersInner_succ_le (t + 1) F
    have hs := sum_gowersAvg_cube_succ (t + 1) (t + 1 + 1) F
    have hX : ∀ j : Bool, 2 ^ (t + 1) *
        𝔼 h : Fin (t + 1) → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons j ω)) x h‖ ^ 2 ≤
          ∑ ω, ‖gowersAvg (t + 1 + 1) (F (Fin.cons j ω))‖ := by
      intro j
      have hn : 𝔼 h : Fin (t + 1) → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons j ω)) x h‖ ^ 2 ≤
          𝔼 a, ‖gowersInner (t + 1) (fun ω => mulDeriv a (F (Fin.cons j ω)))‖ := by
        have h0 : (0 : ℝ) ≤
            𝔼 h : Fin (t + 1) → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons j ω)) x h‖ ^ 2 :=
          Finset.expect_nonneg fun _ _ => sq_nonneg _
        have he := expect_norm_sq_eq_expect_gowersInner (t + 1) F j
        calc 𝔼 h : Fin (t + 1) → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons j ω)) x h‖ ^ 2
            = ‖((𝔼 h : Fin (t + 1) → G,
                ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons j ω)) x h‖ ^ 2 : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg h0]
          _ = ‖𝔼 a, gowersInner (t + 1) (fun ω => mulDeriv a (F (Fin.cons j ω)))‖ :=
              congrArg (fun z : ℂ => ‖z‖) he
          _ ≤ 𝔼 a, ‖gowersInner (t + 1) (fun ω => mulDeriv a (F (Fin.cons j ω)))‖ :=
              RCLike.norm_expect_le (K := ℝ)
      calc 2 ^ (t + 1) *
            𝔼 h : Fin (t + 1) → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons j ω)) x h‖ ^ 2
          ≤ 2 ^ (t + 1) * 𝔼 a, ‖gowersInner (t + 1) (fun ω => mulDeriv a (F (Fin.cons j ω)))‖ :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 𝔼 a, 2 ^ (t + 1) * ‖gowersInner (t + 1) (fun ω => mulDeriv a (F (Fin.cons j ω)))‖ := by
            rw [Finset.mul_expect]
        _ ≤ 𝔼 a, ∑ ω, ‖gowersAvg (t + 1) (mulDeriv a (F (Fin.cons j ω)))‖ :=
            Finset.expect_le_expect fun a _ =>
              norm_gowersInner_le_sum t (fun ω => mulDeriv a (F (Fin.cons j ω)))
        _ = ∑ ω, 𝔼 a, ‖gowersAvg (t + 1) (mulDeriv a (F (Fin.cons j ω)))‖ := by
            rw [Finset.expect_sum_comm]
        _ = ∑ ω, ‖gowersAvg (t + 1 + 1) (F (Fin.cons j ω))‖ :=
            Finset.sum_congr rfl fun ω _ => (norm_gowersAvg_succ_succ t _).symm
    have hP : (0 : ℝ) ≤ 2 ^ (t + 1) := by positivity
    have hA := mul_le_mul_of_nonneg_left h1 hP
    show (2 : ℝ) ^ (t + 1 + 1) * ‖gowersInner (t + 1 + 1) F‖ ≤
      ∑ ω, ‖gowersAvg (t + 1 + 1) (F ω)‖
    rw [pow_succ, hs]
    linarith [hX false, hX true]

theorem gowersInner_mul (s : ℕ) (c : (Fin s → Bool) → ℂ) (F : (Fin s → Bool) → G → ℂ) :
    gowersInner s (fun ω y => c ω * F ω y) =
      (∏ ω, conjPow #{i | ω i} (c ω)) * gowersInner s F := by
  simp only [gowersInner, cubeProduct, conjPow_mul, Finset.prod_mul_distrib, Finset.mul_expect]

theorem norm_gowersInner_smul (s : ℕ) (c : (Fin s → Bool) → ℂ) (F : (Fin s → Bool) → G → ℂ) :
    ‖gowersInner s (fun ω y => c ω * F ω y)‖ = (∏ ω, ‖c ω‖) * ‖gowersInner s F‖ := by
  rw [gowersInner_mul, norm_mul, norm_prod]
  congr 1
  exact Finset.prod_congr rfl fun ω _ => norm_conjPow _ _

theorem norm_gowersInner_ofReal_mul (s : ℕ) (c : (Fin s → Bool) → ℝ) (hc : ∀ ω, 0 ≤ c ω)
    (F : (Fin s → Bool) → G → ℂ) :
    ‖gowersInner s (fun ω y => (c ω : ℂ) * F ω y)‖ = (∏ ω, c ω) * ‖gowersInner s F‖ := by
  rw [norm_gowersInner_smul]
  congr 1
  exact Finset.prod_congr rfl fun ω _ => by rw [Complex.norm_real, Real.norm_of_nonneg (hc ω)]

theorem norm_gowersAvg_smul (s : ℕ) (c : ℂ) (f : G → ℂ) :
    ‖gowersAvg s (fun y => c * f y)‖ = ‖c‖ ^ (2 ^ s) * ‖gowersAvg s f‖ := by
  calc ‖gowersAvg s (fun y => c * f y)‖ = (∏ _ω : Fin s → Bool, ‖c‖) * ‖gowersAvg s f‖ :=
        norm_gowersInner_smul s (fun _ => c) (fun _ => f)
    _ = ‖c‖ ^ (2 ^ s) * ‖gowersAvg s f‖ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool]

theorem norm_gowersInner_le_prod (t : ℕ) (F : (Fin (t + 1) → Bool) → G → ℂ) :
    ‖gowersInner (t + 1) F‖ ≤ ∏ ω, gowersNorm (t + 1) (F ω) := by
  have key : ∀ ε : ℝ, 0 < ε →
      ‖gowersInner (t + 1) F‖ ≤ ∏ ω, (gowersNorm (t + 1) (F ω) + ε) := by
    intro ε hε
    have hd : ∀ ω, 0 < gowersNorm (t + 1) (F ω) + ε := fun ω =>
      add_pos_of_nonneg_of_pos (gowersNorm_nonneg _ _) hε
    have hP : 0 < ∏ ω, (gowersNorm (t + 1) (F ω) + ε) := Finset.prod_pos fun ω _ => hd ω
    have h2 : ∀ ω, ‖gowersAvg (t + 1)
        (fun y => (((gowersNorm (t + 1) (F ω) + ε)⁻¹ : ℝ) : ℂ) * F ω y)‖ ≤ 1 := by
      intro ω
      rw [norm_gowersAvg_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hd ω).le),
        ← gowersNorm_pow, ← mul_pow]
      refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 (hd ω).le) (gowersNorm_nonneg _ _)) ?_
      rw [inv_mul_le_iff₀ (hd ω), mul_one]
      linarith
    have h3 : 2 ^ (t + 1) * ((∏ ω, (gowersNorm (t + 1) (F ω) + ε)⁻¹) *
        ‖gowersInner (t + 1) F‖) ≤ 2 ^ (t + 1) * 1 := by
      calc 2 ^ (t + 1) * ((∏ ω, (gowersNorm (t + 1) (F ω) + ε)⁻¹) * ‖gowersInner (t + 1) F‖)
          = 2 ^ (t + 1) * ‖gowersInner (t + 1)
              (fun ω y => (((gowersNorm (t + 1) (F ω) + ε)⁻¹ : ℝ) : ℂ) * F ω y)‖ := by
            rw [norm_gowersInner_ofReal_mul _ _ (fun ω => inv_nonneg.2 (hd ω).le)]
        _ ≤ ∑ ω, ‖gowersAvg (t + 1)
              (fun y => (((gowersNorm (t + 1) (F ω) + ε)⁻¹ : ℝ) : ℂ) * F ω y)‖ :=
            norm_gowersInner_le_sum t _
        _ ≤ ∑ _ω : Fin (t + 1) → Bool, (1 : ℝ) := Finset.sum_le_sum fun ω _ => h2 ω
        _ = 2 ^ (t + 1) * 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul]
            norm_num
    have h4 := le_of_mul_le_mul_left h3 (by positivity)
    rw [Finset.prod_inv_distrib, inv_mul_le_iff₀ hP, mul_one] at h4
    exact h4
  have hc : Continuous fun ε : ℝ => ∏ ω, (gowersNorm (t + 1) (F ω) + ε) := by
    fun_prop
  have ht : Tendsto (fun ε : ℝ => ∏ ω, (gowersNorm (t + 1) (F ω) + ε)) (𝓝[>] 0)
      (𝓝 (∏ ω, (gowersNorm (t + 1) (F ω) + 0))) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simp only [add_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε hε => key ε hε)

omit [Fintype G] in
theorem cubeProduct_add {s : ℕ} (f g : G → ℂ) (x : G) (h : Fin s → G) :
    cubeProduct (fun _ => f + g) x h =
      ∑ T : (Fin s → Bool) → Bool, cubeProduct (fun ω => if T ω then f else g) x h := by
  have e : ∀ (k : ℕ) (y : G), conjPow k ((f + g) y) = conjPow k (f y) + conjPow k (g y) :=
    fun k y => conjPow_add k (f y) (g y)
  simp only [cubeProduct, e]
  rw [← sum_prod_ite]
  refine Finset.sum_congr rfl fun T _ => Finset.prod_congr rfl fun ω _ => ?_
  by_cases hT : T ω <;> simp [hT]

theorem gowersInner_add (s : ℕ) (f g : G → ℂ) :
    gowersInner s (fun _ => f + g) =
      ∑ T : (Fin s → Bool) → Bool, gowersInner s (fun ω => if T ω then f else g) := by
  simp only [gowersInner, ← Finset.expect_sum_comm]
  exact Finset.expect_congr rfl fun x _ =>
    Finset.expect_congr rfl fun h _ => cubeProduct_add f g x h

theorem gowersNorm_add_le (t : ℕ) (f g : G → ℂ) :
    gowersNorm (t + 1) (f + g) ≤ gowersNorm (t + 1) f + gowersNorm (t + 1) g := by
  have hnn : 0 ≤ gowersNorm (t + 1) f + gowersNorm (t + 1) g :=
    add_nonneg (gowersNorm_nonneg _ _) (gowersNorm_nonneg _ _)
  have h1 : ‖gowersAvg (t + 1) (f + g)‖ ≤
      (gowersNorm (t + 1) f + gowersNorm (t + 1) g) ^ (2 ^ (t + 1)) := by
    calc ‖gowersAvg (t + 1) (f + g)‖
        = ‖∑ T : (Fin (t + 1) → Bool) → Bool,
            gowersInner (t + 1) (fun ω => if T ω then f else g)‖ := by
          rw [gowersAvg, gowersInner_add]
      _ ≤ ∑ T : (Fin (t + 1) → Bool) → Bool,
            ‖gowersInner (t + 1) (fun ω => if T ω then f else g)‖ := norm_sum_le _ _
      _ ≤ ∑ T : (Fin (t + 1) → Bool) → Bool,
            ∏ ω, (if T ω then gowersNorm (t + 1) f else gowersNorm (t + 1) g) :=
          Finset.sum_le_sum fun T _ => (norm_gowersInner_le_prod t _).trans (le_of_eq
            (Finset.prod_congr rfl fun ω _ => by by_cases hT : T ω <;> simp [hT]))
      _ = (gowersNorm (t + 1) f + gowersNorm (t + 1) g) ^ (2 ^ (t + 1)) := by
          rw [sum_prod_ite_real, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [gowersNorm_eq (t + 1) (f + g)]
  calc ‖gowersAvg (t + 1) (f + g)‖ ^ ((2 : ℝ) ^ (t + 1))⁻¹
      ≤ ((gowersNorm (t + 1) f + gowersNorm (t + 1) g) ^ (2 ^ (t + 1))) ^
          ((2 : ℝ) ^ (t + 1))⁻¹ := Real.rpow_le_rpow (norm_nonneg _) h1 (by positivity)
    _ = gowersNorm (t + 1) f + gowersNorm (t + 1) g := rpow_two_pow_inv (t + 1) hnn

theorem gowersNorm_smul (t : ℕ) (c : ℂ) (f : G → ℂ) :
    gowersNorm (t + 1) (c • f) = ‖c‖ * gowersNorm (t + 1) f := by
  have h : ‖gowersAvg (t + 1) (c • f)‖ = ‖c‖ ^ (2 ^ (t + 1)) * ‖gowersAvg (t + 1) f‖ :=
    norm_gowersAvg_smul (t + 1) c f
  rw [gowersNorm_eq (t + 1) (c • f), gowersNorm_eq (t + 1) f, h,
    Real.mul_rpow (pow_nonneg (norm_nonneg c) _) (norm_nonneg _),
    rpow_two_pow_inv (t + 1) (norm_nonneg c)]

theorem gowersAvg_eq_expect (t : ℕ) (f : G → ℂ) :
    gowersAvg t f = 𝔼 h : Fin t → G, 𝔼 x, cubeProduct (fun _ => f) x h := by
  rw [gowersAvg, gowersInner, Finset.expect_comm]

theorem norm_gowersAvg_sq_le (t : ℕ) (f : G → ℂ) :
    ‖gowersAvg t f‖ ^ 2 ≤ ‖gowersAvg (t + 1) f‖ := by
  rw [norm_gowersAvg_succ t f, gowersAvg_eq_expect t f]
  have hle : ‖𝔼 h : Fin t → G, 𝔼 x, cubeProduct (fun _ => f) x h‖ ≤
      𝔼 h : Fin t → G, ‖𝔼 x, cubeProduct (fun _ => f) x h‖ := RCLike.norm_expect_le (K := ℝ)
  calc ‖𝔼 h : Fin t → G, 𝔼 x, cubeProduct (fun _ => f) x h‖ ^ 2
      ≤ (𝔼 h : Fin t → G, ‖𝔼 x, cubeProduct (fun _ => f) x h‖) ^ 2 := by gcongr
    _ ≤ 𝔼 h : Fin t → G, ‖𝔼 x, cubeProduct (fun _ => f) x h‖ ^ 2 :=
        B0057.sq_expect_le_expect_sq _

theorem norm_gowersAvg_two_eq_zero (f : G → ℂ) :
    ∀ t : ℕ, ‖gowersAvg (t + 2) f‖ = 0 → ‖gowersAvg 2 f‖ = 0
  | 0, h => h
  | t + 1, h => by
    have hsq := norm_gowersAvg_sq_le (t + 2) f
    have h' : ‖gowersAvg (t + 2 + 1) f‖ = 0 := h
    rw [h'] at hsq
    have h0 : ‖gowersAvg (t + 2) f‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact norm_gowersAvg_two_eq_zero f t ((pow_eq_zero_iff two_ne_zero).1 h0)

theorem eq_zero_of_expect_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (h : 𝔼 i, u i = 0) (i : ι) : u i = 0 := by
  have hs : ∑ j, u j = 0 := by
    rw [Finset.expect_eq_sum_div_card, div_eq_zero_iff] at h
    rcases h with h | h
    · exact h
    · exact absurd h (by rw [Finset.card_univ]; exact_mod_cast Fintype.card_ne_zero)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hu j).1 hs i (Finset.mem_univ i)

theorem norm_gowersAvg_one (g : G → ℂ) : ‖gowersAvg (0 + 1) g‖ = ‖𝔼 x, g x‖ ^ 2 := by
  rw [norm_gowersAvg_succ 0 g]
  have hc : ∀ h : Fin 0 → G, 𝔼 x, cubeProduct (fun _ => g) x h = 𝔼 x, g x := fun h =>
    expect_cubeProduct_fin_zero _ (fun i => i.elim0) h
  simp only [hc, Fintype.expect_const]

theorem eq_zero_of_norm_gowersAvg_two (f : G → ℂ) (h : ‖gowersAvg 2 f‖ = 0) : f = 0 := by
  have h0 : 𝔼 a, ‖gowersAvg (0 + 1) (mulDeriv a f)‖ = 0 :=
    (norm_gowersAvg_succ_succ 0 f).symm.trans h
  have h1 := eq_zero_of_expect_eq_zero (fun a => ‖gowersAvg (0 + 1) (mulDeriv a f)‖)
    (fun _ => norm_nonneg _) h0 0
  have e1 : 𝔼 x, mulDeriv 0 f x = ((𝔼 x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [mulDeriv, add_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ‖gowersAvg (0 + 1) (mulDeriv 0 f)‖ = 0 := h1
  rw [norm_gowersAvg_one, e1] at h2
  have h3 : (𝔼 x, ‖f x‖ ^ 2 : ℝ) = 0 :=
    Complex.ofReal_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2))
  funext x
  have hx : ‖f x‖ ^ 2 = 0 := eq_zero_of_expect_eq_zero (fun x => ‖f x‖ ^ 2)
    (fun _ => sq_nonneg _) h3 x
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hx)

end GowersNorm

theorem cor_gowersNorm_isNorm {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (hs : 2 ≤ s) :
    (∀ f g : G → ℂ, gowersNorm s (f + g) ≤ gowersNorm s f + gowersNorm s g) ∧
      (∀ (c : ℂ) (f : G → ℂ), gowersNorm s (c • f) = ‖c‖ * gowersNorm s f) ∧
      (∀ f : G → ℂ, gowersNorm s f = 0 ↔ f = 0) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  refine ⟨fun f g => gowersNorm_add_le (t + 1) f g, fun c f => gowersNorm_smul (t + 1) c f,
    fun f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 : ‖gowersAvg (t + 2) f‖ = 0 := by
      rw [← gowersNorm_pow, h]
      exact zero_pow (pow_ne_zero _ two_ne_zero)
    exact eq_zero_of_norm_gowersAvg_two f (norm_gowersAvg_two_eq_zero f t h1)
  · subst h
    have h0 := gowersNorm_smul (G := G) (t + 1) 0 0
    rw [zero_smul, norm_zero, zero_mul] at h0
    exact h0

end P0018
