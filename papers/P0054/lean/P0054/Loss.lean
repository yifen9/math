module

public import B0165

@[expose] public section

namespace P0054

open B0165 Finset Real

noncomputable section

theorem sum_mul_le_of_real_tail {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ)
    (δ : Ω → ℝ) (G : ℝ)
    (htail : ∀ u : ℝ, 1 ≤ u →
      ∑ ω ∈ univ.filter (fun ω => G + 8 * u < δ ω), μ ω ≤ 613 * exp (-u)) :
    ∑ ω, μ ω * δ ω ≤ G + 8 * (1 + log 613) := by
  have ha : 1 ≤ log (613 : ℝ) := by
    rw [le_log_iff_exp_le (by norm_num)]
    have := exp_one_lt_d9
    linarith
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
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = ⌈log 613 / h⌉₊ := ⟨_, rfl⟩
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
  have hn₀a : log 613 ≤ h * n₀ := by
    have := Nat.le_ceil (log 613 / h)
    rw [← hn₀, div_le_iff₀ hh0] at this
    linarith
  have hP : ∀ n ∈ range N, ∑ ω ∈ univ.filter (fun ω => 8 * h * (n : ℝ) < Z ω), μ ω ≤
      if n < n₀ then 1 else 613 * y ^ n := by
    intro n _
    split_ifs with hlt
    · calc _ ≤ ∑ ω, μ ω :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hμ.1 ω
        _ = 1 := hμ.2
    · have hn : (n₀ : ℝ) ≤ n := by exact_mod_cast not_lt.1 hlt
      have hu : 1 ≤ h * n := by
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
  have hsumP : ∑ n ∈ range N, (if n < n₀ then (1 : ℝ) else 613 * y ^ n) ≤
      n₀ + 613 * (y ^ n₀ / (1 - y)) := by
    rw [← sum_range_add_sum_Ico _ hn₀N]
    have s1 : ∑ n ∈ range n₀, (if n < n₀ then (1 : ℝ) else 613 * y ^ n) = n₀ := by
      rw [sum_congr rfl fun n hn => ite_eq_left (mem_range.1 hn)]
      simp
    have s2 : ∑ n ∈ Ico n₀ N, (if n < n₀ then (1 : ℝ) else 613 * y ^ n) =
        613 * ∑ n ∈ Ico n₀ N, y ^ n := by
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [ite_eq_right (show ¬ n < n₀ by have := (mem_Ico.1 hn).1; omega)]
    rw [s1, s2]
    have := geom_sum_Ico_le_of_lt_one (m := n₀) (n := N) hy0 hy1
    linarith
  have hyn : 613 * y ^ n₀ ≤ 1 := by
    have e1 : y ^ n₀ = exp (-(h * n₀)) := by
      rw [hy, ← exp_nat_mul]
      congr 1
      ring
    have e2 : exp (-log 613) = 1 / 613 := by
      rw [Real.exp_neg, exp_log (by norm_num)]
      norm_num
    have : exp (-(h * n₀)) ≤ exp (-log 613) := Real.exp_le_exp.2 (by linarith)
    rw [e1]
    linarith
  have hgeo : h * (613 * (y ^ n₀ / (1 - y))) ≤ 1 + h := by
    have hy1' : 0 < 1 - y := by linarith
    have hyh : y * exp h = 1 := by
      rw [hy, ← exp_add, neg_add_cancel, Real.exp_zero]
    have hexp := add_one_le_exp h
    rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ hy1']
    nlinarith [mul_le_mul_of_nonneg_left hexp hy0, mul_le_mul_of_nonneg_left hyn hh0.le]
  have hn₀b : h * n₀ ≤ log 613 + h := by
    have := Nat.ceil_lt_add_one (show 0 ≤ log 613 / h by positivity)
    rw [← hn₀] at this
    have h2 : (n₀ : ℝ) < (log 613 + h) / h := by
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
    _ ≤ G + 8 * h * ∑ n ∈ range N, (if n < n₀ then (1 : ℝ) else 613 * y ^ n) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum hP) h8.le)
    _ ≤ G + 8 * h * (n₀ + 613 * (y ^ n₀ / (1 - y))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsumP h8.le)
    _ ≤ G + 8 * (1 + log 613) + ε := by nlinarith

theorem ingletonDeficit_le_of_bound_improved {Ω L R S T : Type} [Fintype Ω] [Fintype L]
    [Fintype R] [Fintype S] [Fintype T] {E : L → R → Prop} {d₁ d₂ : ℕ}
    (hb : IsBiregular E d₁ d₂) {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R} (A : Ω → S) (B : Ω → T)
    (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y) {lam : ℝ} (hlam : 0 < lam)
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, centered E d₂ x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2)) :
    ingletonDeficit μ X Y A B ≤
      max 0 (2 * log lam - log √((d₁ : ℝ) * d₂)) + 8 * (1 + log 613) := by
  classical
  rw [ingletonDeficit_eq_sum hμ.1]
  exact sum_mul_le_of_real_tail hμ _ _ fun u hu => sum_tail_le hb hμ hE hlam hS hu

theorem improved_loss_lt : 8 * (1 + log (613 : ℝ)) < 64 := by
  have h := exp_seven_sub_exp_six
  have h6 := exp_pos (6 : ℝ)
  have : log (613 : ℝ) < 7 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    linarith
  linarith

theorem cor_improved_loss {L R : Type} [Fintype L] [Fintype R] (E : L → R → Prop) (d₁ d₂ : ℕ)
    (hb : IsBiregular E d₁ d₂) {Ω S T : Type} [Fintype Ω] (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R)
    (A : Ω → S) (B : Ω → T) (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y) :
    ingletonDeficit μ X Y A B ≤
      log (max 1 (singularValue E 1 ^ 2 / singularValue E 0)) + 8 * (1 + log 613) := by
  classical
  suffices h : ingletonDeficit μ X Y A B ≤
      max 0 (log (singularValue E 1 ^ 2 / singularValue E 0)) + 8 * (1 + log 613) by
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
    have h := ingletonDeficit_le_of_bound_improved hb A' B' hμ hE hl hS
    rw [Real.log_sqrt hl1.le, show 2 * (log √((d₁ : ℝ) * d₂) / 2) - log √((d₁ : ℝ) * d₂) = 0 by
      ring] at h
    rw [← h0]
    simpa using h
  · have h := ingletonDeficit_le_of_bound_improved hb A' B' hμ hE hpos (abs_sum_centered_le hb)
    rw [hσ0, Real.log_div (pow_ne_zero 2 hpos.ne') hl1.ne', Real.log_pow]
    push_cast
    exact h

end

end P0054
