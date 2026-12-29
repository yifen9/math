module

public import P0054.TailBound
public import P0054.Uniform

@[expose] public section

namespace P0054

open B0165 Finset Real Classical

noncomputable section

theorem sum_mul_le_of_tail_const {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ)
    (δ : Ω → ℝ) (G : ℝ) {C a : ℝ} (hC : 0 < C) (ha : 0 ≤ a) (hCa : log C ≤ a)
    (htail : ∀ u : ℝ, a ≤ u →
      ∑ ω ∈ univ.filter (fun ω => G + 8 * u < δ ω), μ ω ≤ C * exp (-u)) :
    ∑ ω, μ ω * δ ω ≤ G + 8 * (1 + a) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = min (ε / 16) 1 := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; exact lt_min (by linarith) one_pos
  have hhε : 16 * h ≤ ε := by
    have := min_le_left (ε / 16) 1
    rw [hh]
    linarith
  obtain ⟨Z, hZ⟩ : ∃ Z : Ω → ℝ, ∀ ω, Z ω = max (δ ω - G) 0 := ⟨_, fun _ => rfl⟩
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => by rw [hZ]; exact le_max_right _ _
  have hδZ : ∀ ω, δ ω ≤ G + Z ω := fun ω => by
    have := le_max_left (δ ω - G) 0
    rw [hZ]
    linarith
  have h8 : 0 < 8 * h := by linarith
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = ⌈a / h⌉₊ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = n₀ + ⌈(∑ ω, Z ω) / (8 * h)⌉₊ := ⟨_, rfl⟩
  have hn₀N : n₀ ≤ N := by omega
  have hZN : ∀ ω, Z ω / (8 * h) ≤ N := fun ω => by
    have h1 : Z ω ≤ ∑ ω, Z ω := single_le_sum (fun ω _ => hZ0 ω) (mem_univ ω)
    have h2 := Nat.le_ceil ((∑ ω, Z ω) / (8 * h))
    have h3 : (N : ℝ) = n₀ + ⌈(∑ ω, Z ω) / (8 * h)⌉₊ := by rw [hN]; push_cast; ring
    have h4 : Z ω / (8 * h) ≤ (∑ ω, Z ω) / (8 * h) := div_le_div_of_nonneg_right h1 h8.le
    have h5 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
    linarith
  have hpt : ∀ ω, Z ω ≤
      8 * h * ∑ n ∈ range N, (if 8 * h * (n : ℝ) < Z ω then (1 : ℝ) else 0) := by
    intro ω
    have hc : ⌈Z ω / (8 * h)⌉₊ ≤ N := Nat.ceil_le.2 (hZN ω)
    have hsub : range ⌈Z ω / (8 * h)⌉₊ ⊆
        (range N).filter (fun n => 8 * h * (n : ℝ) < Z ω) := by
      intro n hn
      rw [mem_range] at hn
      rw [mem_filter, mem_range]
      refine ⟨lt_of_lt_of_le hn hc, ?_⟩
      have := Nat.lt_ceil.1 hn
      rw [lt_div_iff₀ h8] at this
      linarith
    rw [sum_boole]
    have hcard := card_le_card hsub
    rw [card_range] at hcard
    have h1 : Z ω / (8 * h) ≤ ⌈Z ω / (8 * h)⌉₊ := Nat.le_ceil _
    have h2 : (⌈Z ω / (8 * h)⌉₊ : ℝ) ≤
        (((range N).filter (fun n : ℕ => 8 * h * (n : ℝ) < Z ω)).card : ℝ) := by
      exact_mod_cast hcard
    rw [div_le_iff₀ h8] at h1
    nlinarith
  have e : ∀ n : ℕ, ∑ ω, μ ω * (if 8 * h * (n : ℝ) < Z ω then (1 : ℝ) else 0) =
      ∑ ω ∈ univ.filter (fun ω => 8 * h * (n : ℝ) < Z ω), μ ω := fun n => by
    rw [sum_filter]
    simp only [mul_ite, mul_one, mul_zero]
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = exp (-h) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact (exp_pos _).le
  have hy1 : y < 1 := by
    rw [hy, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hn₀a : a ≤ h * n₀ := by
    have := Nat.le_ceil (a / h)
    rw [← hn₀, div_le_iff₀ hh0] at this
    linarith
  have hP : ∀ n ∈ range N, ∑ ω ∈ univ.filter (fun ω => 8 * h * (n : ℝ) < Z ω), μ ω ≤
      if n < n₀ then 1 else C * y ^ n := by
    intro n _
    split_ifs with hlt
    · calc _ ≤ ∑ ω, μ ω :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hμ.1 ω
        _ = 1 := hμ.2
    · have hn : (n₀ : ℝ) ≤ n := by exact_mod_cast not_lt.1 hlt
      have hu : a ≤ h * n := by
        have := mul_le_mul_of_nonneg_left hn hh0.le
        linarith
      have ef : univ.filter (fun ω => 8 * h * (n : ℝ) < Z ω) =
          univ.filter (fun ω => G + 8 * (h * n) < δ ω) := by
        ext ω
        simp only [mem_filter, mem_univ, true_and, hZ]
        constructor
        · intro h'
          rcases le_total (δ ω - G) 0 with h'' | h''
          · rw [max_eq_right h''] at h'
            linarith
          · rw [max_eq_left h''] at h'
            linarith
        · intro h'
          have := le_max_left (δ ω - G) 0
          linarith
      rw [ef]
      refine (htail (h * n) hu).trans (le_of_eq ?_)
      rw [hy, ← exp_nat_mul, show (n : ℝ) * -h = -(h * n) by ring]
  have hsumP : ∑ n ∈ range N, (if n < n₀ then (1 : ℝ) else C * y ^ n) ≤
      n₀ + C * (y ^ n₀ / (1 - y)) := by
    rw [← sum_range_add_sum_Ico _ hn₀N]
    have s1 : ∑ n ∈ range n₀, (if n < n₀ then (1 : ℝ) else C * y ^ n) = n₀ := by
      rw [sum_congr rfl fun n hn => ite_eq_left (mem_range.1 hn)]
      simp
    have s2 : ∑ n ∈ Ico n₀ N, (if n < n₀ then (1 : ℝ) else C * y ^ n) =
        C * ∑ n ∈ Ico n₀ N, y ^ n := by
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [ite_eq_right (show ¬ n < n₀ by have := (mem_Ico.1 hn).1; omega)]
    rw [s1, s2]
    have := mul_le_mul_of_nonneg_left
      (geom_sum_Ico_le_of_lt_one (m := n₀) (n := N) hy0 hy1) hC.le
    linarith
  have hyn : C * y ^ n₀ ≤ 1 := by
    have e1 : y ^ n₀ = exp (-(h * n₀)) := by
      rw [hy, ← exp_nat_mul]
      congr 1
      ring
    have e2 : exp (-log C) = C⁻¹ := by
      rw [Real.exp_neg, exp_log hC]
    have : exp (-(h * n₀)) ≤ exp (-log C) := Real.exp_le_exp.2 (by linarith)
    rw [e1]
    calc C * exp (-(h * n₀)) ≤ C * exp (-log C) := mul_le_mul_of_nonneg_left this hC.le
      _ = 1 := by rw [e2, mul_inv_cancel₀ hC.ne']
  have hgeo : h * (C * (y ^ n₀ / (1 - y))) ≤ 1 + h := by
    have hy1' : 0 < 1 - y := by linarith
    have hyh : y * exp h = 1 := by
      rw [hy, ← exp_add, neg_add_cancel, Real.exp_zero]
    have hexp := add_one_le_exp h
    rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ hy1']
    nlinarith [mul_le_mul_of_nonneg_left hexp hy0, mul_le_mul_of_nonneg_left hyn hh0.le]
  have hn₀b : h * n₀ ≤ a + h := by
    have := Nat.ceil_lt_add_one (show 0 ≤ a / h from div_nonneg ha hh0.le)
    rw [← hn₀] at this
    have h2 : (n₀ : ℝ) < (a + h) / h := by
      rw [add_div, div_self hh0.ne']
      exact this
    rw [lt_div_iff₀ hh0] at h2
    linarith
  calc ∑ ω, μ ω * δ ω ≤ ∑ ω, μ ω * (G + Z ω) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hδZ ω) (hμ.1 ω)
    _ = G + ∑ ω, μ ω * Z ω := by
        rw [show (∑ ω, μ ω * (G + Z ω)) = G * ∑ ω, μ ω + ∑ ω, μ ω * Z ω by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun ω _ => ?_
          ring, hμ.2, mul_one]
    _ ≤ G + ∑ ω, μ ω *
          (8 * h * ∑ n ∈ range N, (if 8 * h * (n : ℝ) < Z ω then (1 : ℝ) else 0)) :=
        add_le_add le_rfl (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hμ.1 ω))
    _ = G + 8 * h *
          ∑ n ∈ range N, ∑ ω, μ ω * (if 8 * h * (n : ℝ) < Z ω then (1 : ℝ) else 0) := by
        congr 1
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun ω _ => ?_
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun n _ => ?_
        ring
    _ = G + 8 * h * ∑ n ∈ range N, ∑ ω ∈ univ.filter (fun ω => 8 * h * (n : ℝ) < Z ω), μ ω := by
        simp only [e]
    _ ≤ G + 8 * h * ∑ n ∈ range N, (if n < n₀ then (1 : ℝ) else C * y ^ n) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum hP) h8.le)
    _ ≤ G + 8 * h * (n₀ + C * (y ^ n₀ / (1 - y))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsumP h8.le)
    _ ≤ G + 8 * (1 + a) + ε := by nlinarith

theorem decay_bound (n : ℕ) (hn : 9 ≤ n) :
    (48 * (n : ℝ) + 34) * exp ((2 - 5 * n) / 7) ≤ 466 * exp (-6) := by
  have hstep : exp (-(5 / 7 : ℝ)) ≤ 7 / 12 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have h1 := add_one_le_exp (5 / 7 : ℝ)
    have h2 : (7 / 12 : ℝ)⁻¹ = 12 / 7 := by norm_num
    rw [h2]
    linarith
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : exp ((2 - 5 * ((9 : ℕ) : ℝ)) / 7) ≤ exp (-6) := exp_le_exp.2 (by norm_num)
    have h0 : (48 * ((9 : ℕ) : ℝ) + 34) = 466 := by norm_num
    rw [h0]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  | succ n hn ih =>
    have e : exp ((2 - 5 * ((n + 1 : ℕ) : ℝ)) / 7) = exp ((2 - 5 * n) / 7) * exp (-(5 / 7)) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
    have hp := exp_pos ((2 - 5 * (n : ℝ)) / 7)
    have h1 : (48 * ((n + 1 : ℕ) : ℝ) + 34) * exp (-(5 / 7)) ≤ 48 * n + 34 := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hstep
        (show (0 : ℝ) ≤ 48 * ((n : ℝ) + 1) + 34 by positivity)]
    calc (48 * ((n + 1 : ℕ) : ℝ) + 34) * (exp ((2 - 5 * n) / 7) * exp (-(5 / 7))) =
          (48 * ((n + 1 : ℕ) : ℝ) + 34) * exp (-(5 / 7)) * exp ((2 - 5 * n) / 7) := by ring
      _ ≤ (48 * n + 34) * exp ((2 - 5 * n) / 7) := mul_le_mul_of_nonneg_right h1 hp.le
      _ ≤ 466 * exp (-6) := ih

theorem tail_const_bound {u : ℝ} (hu : 13 / 5 ≤ u) :
    9 * exp (-u) + 2 * (exp (-(⌊7 / 2 * u⌋₊ : ℝ)) * (1 - exp (-1))⁻¹ *
        (48 * ⌊7 / 2 * u⌋₊ + 5 + 48 / (exp 1 - 1))) + 4 * exp (-(3 * u)) ≤
      13 * exp (-u) := by
  have he := exp_one_gt_d9
  have hj9 : 9 ≤ ⌊7 / 2 * u⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hju : 7 / 2 * u < (⌊7 / 2 * u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  set j := ⌊7 / 2 * u⌋₊ with hj
  have hx : exp (-1) ≤ 3 / 8 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
    have h : (3 / 8 : ℝ)⁻¹ = 8 / 3 := by norm_num
    rw [h]
    linarith
  have hd0 : 0 < 1 - exp (-1) := by linarith
  have hd : (1 - exp (-1))⁻¹ ≤ 8 / 5 := by
    rw [inv_le_comm₀ hd0 (by norm_num)]
    have h : (8 / 5 : ℝ)⁻¹ = 5 / 8 := by norm_num
    rw [h]
    linarith
  have hq : 48 / (exp 1 - 1) ≤ 29 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hq0 : 0 < 48 / (exp 1 - 1) := div_pos (by norm_num) (by linarith)
  have h6 : (400 : ℝ) ≤ exp 6 := by
    have e : exp 1 ^ 6 = exp 6 := by
      rw [← exp_nat_mul]
      norm_num
    rw [← e]
    calc (400 : ℝ) ≤ 2.7182818283 ^ 6 := by norm_num
      _ ≤ exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he.le 6
  have h5 : (143 : ℝ) ≤ exp 5 := by
    have e : exp 1 ^ 5 = exp 5 := by
      rw [← exp_nat_mul]
      norm_num
    rw [← e]
    calc (143 : ℝ) ≤ 2.7182818283 ^ 5 := by norm_num
      _ ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he.le 5
  have h6' : exp (-6 : ℝ) ≤ 1 / 400 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith
  have h5' : exp (-5 : ℝ) ≤ 1 / 143 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith
  have hj' : (9 : ℝ) ≤ j := by exact_mod_cast hj9
  have hQ := decay_bound j hj9
  have hsplit : exp (-(j : ℝ)) =
      exp ((2 - 5 * (j : ℝ)) / 7) * exp (-(2 * ((j : ℝ) + 1) / 7)) := by
    rw [← exp_add]
    congr 1
    ring
  have hu2 : exp (-(2 * ((j : ℝ) + 1) / 7)) ≤ exp (-u) := exp_le_exp.2 (by linarith)
  have hEu := exp_pos (-u)
  have hej := exp_pos (-(j : ℝ))
  have hm : exp (-(j : ℝ)) * (48 * j + 34) ≤ 466 * exp (-6) * exp (-u) := by
    rw [hsplit]
    calc exp ((2 - 5 * (j : ℝ)) / 7) * exp (-(2 * ((j : ℝ) + 1) / 7)) * (48 * j + 34) =
          (48 * (j : ℝ) + 34) * exp ((2 - 5 * j) / 7) * exp (-(2 * ((j : ℝ) + 1) / 7)) := by
          ring
      _ ≤ 466 * exp (-6) * exp (-u) := mul_le_mul hQ hu2 (exp_pos _).le (by positivity)
  have hmid : exp (-(j : ℝ)) * (1 - exp (-1))⁻¹ * (48 * j + 5 + 48 / (exp 1 - 1)) ≤
      8 / 5 * (exp (-(j : ℝ)) * (48 * j + 34)) := by
    have hinner : 48 * (j : ℝ) + 5 + 48 / (exp 1 - 1) ≤ 48 * j + 34 := by linarith
    have hpos : 0 ≤ 48 * (j : ℝ) + 5 + 48 / (exp 1 - 1) := by linarith
    calc exp (-(j : ℝ)) * (1 - exp (-1))⁻¹ * (48 * j + 5 + 48 / (exp 1 - 1)) =
          exp (-(j : ℝ)) * ((1 - exp (-1))⁻¹ * (48 * j + 5 + 48 / (exp 1 - 1))) := by ring
      _ ≤ exp (-(j : ℝ)) * (8 / 5 * (48 * j + 34)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hd hinner hpos (by norm_num)) hej.le
      _ = 8 / 5 * (exp (-(j : ℝ)) * (48 * j + 34)) := by ring
  have h3u : exp (-(3 * u)) ≤ exp (-5) * exp (-u) := by
    rw [← exp_add]
    exact exp_le_exp.2 (by linarith)
  have a1 := mul_le_mul_of_nonneg_right h6' hEu.le
  have a2 := mul_le_mul_of_nonneg_right h5' hEu.le
  linarith

theorem log_thirteen_le : log (13 : ℝ) ≤ 13 / 5 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have he := exp_one_gt_d9
  have e : exp (13 / 5 : ℝ) = exp 1 ^ 2 * exp (3 / 5) := by
    rw [← exp_nat_mul, ← exp_add]
    norm_num
  have h1 := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 5 by norm_num)
  have h2 : (2.7182818283 : ℝ) ^ 2 ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he.le 2
  rw [e]
  nlinarith [exp_pos (3 / 5 : ℝ)]

theorem ingletonDeficit_le_of_bound_sharp {Ω L R S T : Type} [Fintype Ω] [Fintype L]
    [Fintype R] [Fintype S] [Fintype T] {E : L → R → Prop} {d₁ d₂ : ℕ}
    (hb : IsBiregular E d₁ d₂) {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R} (A : Ω → S) (B : Ω → T)
    (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y) {lam : ℝ} (hlam : 0 < lam)
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, centered E d₂ x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2)) :
    ingletonDeficit μ X Y A B ≤
      max 0 (2 * log lam - log √((d₁ : ℝ) * d₂)) + 8 * (1 + 13 / 5) := by
  rw [ingletonDeficit_eq_sum hμ.1]
  exact sum_mul_le_of_tail_const hμ _ _ (by norm_num) (by norm_num) log_thirteen_le
    fun u hu => (cor_sharper_tail hb hμ hE hlam hS (by linarith)).trans (tail_const_bound hu)

theorem best_constant_bounds : (8 * (1 + 13 / 5) : ℝ) = 144 / 5 ∧ (144 / 5 : ℝ) < 29 ∧
    (144 / 5 : ℝ) ≤ 64 := by
  norm_num

theorem cor_best_constant {L R : Type} [Fintype L] [Fintype R] (E : L → R → Prop) (d₁ d₂ : ℕ)
    (hb : IsBiregular E d₁ d₂) {Ω S T : Type} [Fintype Ω] (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R)
    (A : Ω → S) (B : Ω → T) (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y) :
    ingletonDeficit μ X Y A B ≤
      log (max 1 (singularValue E 1 ^ 2 / singularValue E 0)) + 8 * (1 + 13 / 5) := by
  classical
  suffices h : ingletonDeficit μ X Y A B ≤
      max 0 (log (singularValue E 1 ^ 2 / singularValue E 0)) + 8 * (1 + 13 / 5) by
    have := max_zero_log_le (x := singularValue E 1 ^ 2 / singularValue E 0)
      (div_nonneg (sq_nonneg _) ((gramMap E).singularValues_nonneg 0))
    linarith
  obtain ⟨A', hA'⟩ : ∃ A' : Ω → Finset Ω, ∀ ω, A' ω = univ.filter (fun ω' => A ω' = A ω) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Ω → Finset Ω, ∀ ω, B' ω = univ.filter (fun ω' => B ω' = B ω) :=
    ⟨_, fun _ => rfl⟩
  have hA : ∀ ω ω', A' ω = A' ω' ↔ A ω = A ω' := by
    intro ω ω'
    constructor
    · intro h
      have h1 : ω ∈ A' ω := by rw [hA']; simp
      rw [h, hA'] at h1
      simpa using h1
    · intro h
      rw [hA', hA', h]
  have hB : ∀ ω ω', B' ω = B' ω' ↔ B ω = B ω' := by
    intro ω ω'
    constructor
    · intro h
      have h1 : ω ∈ B' ω := by rw [hB']; simp
      rw [h, hB'] at h1
      simpa using h1
    · intro h
      rw [hB', hB', h]
  rw [ingletonDeficit_relabel hμ.1 X Y A A' B hA, ingletonDeficit_comm hμ.1 X Y B A',
    ingletonDeficit_relabel hμ.1 X Y B B' A' hB, ingletonDeficit_comm hμ.1 X Y A' B']
  obtain ⟨ω₀, -⟩ := exists_pos_of_isLaw hμ
  have : Nonempty L := ⟨X ω₀⟩
  obtain ⟨-, -, hd₁, hd₂, -⟩ := hE.pos_facts hb hμ
  have hs0 : 0 ≤ singularValue E 0 := by
    rw [singularValue_eq]
    exact (gramMap E).singularValues_nonneg 0
  have hs1 : 0 ≤ singularValue E 1 := by
    rw [singularValue_eq]
    exact (gramMap E).singularValues_nonneg 1
  have hσ0 : singularValue E 0 = √((d₁ : ℝ) * d₂) := by
    rw [← Real.sqrt_sq hs0, singularValue_zero_sq hb]
  have hl1 : 0 < √((d₁ : ℝ) * d₂) := Real.sqrt_pos.2 (by positivity)
  rcases hs1.eq_or_lt with h0 | hpos
  · have hl : 0 < √(√((d₁ : ℝ) * d₂)) := Real.sqrt_pos.2 hl1
    have hS : ∀ (f : L → ℝ) (g : R → ℝ), |∑ x, ∑ y, centered E d₂ x y * f x * g y| ≤
        √(√((d₁ : ℝ) * d₂)) * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2) := by
      intro f g
      refine (abs_sum_centered_le hb f g).trans ?_
      rw [← h0, zero_mul, zero_mul]
      positivity
    have h := ingletonDeficit_le_of_bound_sharp hb A' B' hμ hE hl hS
    rw [Real.log_sqrt hl1.le, show 2 * (log √((d₁ : ℝ) * d₂) / 2) - log √((d₁ : ℝ) * d₂) = 0 by
      ring] at h
    rw [← h0]
    simpa using h
  · have h := ingletonDeficit_le_of_bound_sharp hb A' B' hμ hE hpos (abs_sum_centered_le hb)
    rw [hσ0, Real.log_div (pow_ne_zero 2 hpos.ne') hl1.ne', Real.log_pow]
    push_cast
    exact h

section Unclipped

variable {L R : Type} [Fintype L] [Fintype R] {E : L → R → Prop} {d₁ d₂ : ℕ}
  {Ω S T : Type} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R}

theorem cor_unclipped_sharp (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y)
    (A : Ω → S) (B : Ω → T) (hI : 0 < mutualInfo μ X Y) :
    0 < singularValue E 1 ∧
    ingletonDeficit μ X Y A B ≤
      min (mutualInfo μ X Y) (log (singularValue E 1 ^ 2 / singularValue E 0) -
        log (1 - exp (-mutualInfo μ X Y)) + 8 * (1 + 13 / 5)) := by
  have hlow := cor_spectral_lower hb hμ hE
  obtain ⟨hl0, hlM⟩ := singularValue_zero_le_max hb hμ hE
  have hc : 0 < 1 - exp (-mutualInfo μ X Y) := by
    have : exp (-mutualInfo μ X Y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hc1 : 1 - exp (-mutualInfo μ X Y) ≤ 1 := by
    have := Real.exp_pos (-mutualInfo μ X Y)
    linarith
  set c := 1 - exp (-mutualInfo μ X Y)
  have hcl : c * singularValue E 0 ≤ singularValue E 1 ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hlM hc.le) hlow
  have hs2 : 0 < singularValue E 1 ^ 2 := lt_of_lt_of_le (mul_pos hc hl0) hcl
  have hs1 : 0 < singularValue E 1 := by
    have h0 : 0 ≤ singularValue E 1 := (gramMap E).singularValues_nonneg 1
    rcases h0.eq_or_lt with h | h
    · rw [← h] at hs2
      norm_num at hs2
    · exact h
  refine ⟨hs1, le_min (cor_deficit_le_info hμ A B) ?_⟩
  have hI1 := cor_best_constant E d₁ d₂ hb μ X Y A B hμ hE
  have hr : 0 < singularValue E 1 ^ 2 / singularValue E 0 := div_pos hs2 hl0
  have hmax : max 1 (singularValue E 1 ^ 2 / singularValue E 0) ≤
      singularValue E 1 ^ 2 / singularValue E 0 / c := by
    refine max_le ?_ ?_
    · rw [le_div_iff₀ hc, one_mul, le_div_iff₀ hl0]
      exact hcl
    · exact le_div_self hr.le hc hc1
  have hlog := log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  rw [log_div hr.ne' hc.ne'] at hlog
  linarith

theorem cor_unclipped_threshold_sharp (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) (A : Ω → S) (B : Ω → T) {ε : ℝ} (hε : 0 < ε)
    (hI : ε ≤ mutualInfo μ X Y) :
    ingletonDeficit μ X Y A B ≤
      log (singularValue E 1 ^ 2 / singularValue E 0) +
        (8 * (1 + 13 / 5) - log (1 - exp (-ε))) := by
  have h := (cor_unclipped_sharp hb hμ hE A B (hε.trans_le hI)).2
  have h1 : 0 < 1 - exp (-ε) := by
    have : exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have h2 : log (1 - exp (-ε)) ≤ log (1 - exp (-mutualInfo μ X Y)) :=
    log_le_log h1 (by linarith [Real.exp_le_exp.2 (neg_le_neg hI)])
  have h3 := min_le_right (mutualInfo μ X Y) (log (singularValue E 1 ^ 2 / singularValue E 0) -
    log (1 - exp (-mutualInfo μ X Y)) + 8 * (1 + 13 / 5))
  linarith

end Unclipped

end

end P0054
