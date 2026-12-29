module

public import P0054.Loss

@[expose] public section

namespace P0054

open B0165 Finset Real Classical

noncomputable section

theorem sum_shift_geometric_le {K : Finset ℕ} {j : ℕ} (hK : ∀ k ∈ K, j ≤ k) :
    ∑ k ∈ K, (48 * k + 5 : ℝ) * exp (-k) ≤
      exp (-(j : ℝ)) * (1 - exp (-1))⁻¹ * (48 * j + 5 + 48 / (exp 1 - 1)) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = exp (-1) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact (exp_pos _).le
  have hx1 : x < 1 := by
    rw [hx, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by norm_num)
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hx1
  have hexp : ∀ k : ℕ, exp (-(k : ℝ)) = x ^ k := by
    intro k
    rw [hx, ← exp_nat_mul]
    congr 1
    ring
  have h1 := hasSum_geometric_of_lt_one hx0 hx1
  have h2 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hF := ((h1.mul_left (48 * (j : ℝ) + 5)).add (h2.mul_left 48)).mul_left (x ^ j)
  have hinj : Set.InjOn (fun k : ℕ => k - j) (K : Set ℕ) := by
    intro a ha b hb hab
    have := hK a ha
    have := hK b hb
    have hab' : a - j = b - j := hab
    omega
  calc ∑ k ∈ K, (48 * k + 5 : ℝ) * exp (-k) =
        ∑ m ∈ K.image (fun k => k - j),
          x ^ j * ((48 * (j : ℝ) + 5) * x ^ m + 48 * (m * x ^ m)) := by
        rw [sum_image hinj]
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (hK k hk)
        rw [Nat.add_sub_cancel_left, hexp, pow_add]
        push_cast
        ring
    _ ≤ x ^ j * ((48 * (j : ℝ) + 5) * (1 - x)⁻¹ + 48 * (x / (1 - x) ^ 2)) :=
        sum_le_hasSum _ (fun m _ => mul_nonneg (pow_nonneg hx0 _)
          (add_nonneg (mul_nonneg (by positivity) (pow_nonneg hx0 _))
            (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))))) hF
    _ = exp (-(j : ℝ)) * (1 - exp (-1))⁻¹ * (48 * j + 5 + 48 / (exp 1 - 1)) := by
        have he : x * exp 1 = 1 := by
          rw [hx, ← exp_add]
          norm_num
        have he1 : exp 1 - 1 ≠ 0 := by
          have := add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
          linarith
        have hx1' : 1 - x ≠ 0 := by linarith
        have hq : x / (1 - x) = 1 / (exp 1 - 1) := by
          rw [div_eq_div_iff hx1' he1]
          linarith
        rw [hexp, ← hx]
        have hsq : x / (1 - x) ^ 2 = (1 - x)⁻¹ * (x / (1 - x)) := by
          field_simp
        rw [hsq, hq]
        ring

variable {Ω L R S T : Type} [Fintype Ω] [Fintype L] [Fintype R] [Fintype S] [Fintype T]
variable {E : L → R → Prop} {d₁ d₂ : ℕ} {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R} {A : Ω → S}
  {B : Ω → T}

omit [Fintype S] [Fintype T] in
theorem level_facts_floor (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) {lam u : ℝ} (hu : 1 ≤ u) {k : ℕ} {ω : Ω} (h0 : 0 < μ ω)
    (hδ : max 0 (2 * log lam - log √((d₁ : ℝ) * d₂)) + 8 * u < deficitDensity μ X Y A B ω)
    (hLB : geometricRatio μ X Y B lam ω ≤ geometricRatio μ X Y A lam ω)
    (hk : ⌊geometricRatio μ X Y A lam ω⌋₊ = k)
    (hcX : -u ≤ condDensity μ A B X (A ω) (B ω) (X ω))
    (hcY : -u ≤ condDensity μ A B Y (A ω) (B ω) (Y ω))
    (hiB : -u ≤ condDensity μ X Y B (X ω) (Y ω) (B ω)) :
    3 ≤ k ∧ ⌊7 / 2 * u⌋₊ ≤ k ∧ (k : ℝ) ≤ geometricRatio μ X Y A lam ω ∧
      -(4 * k : ℝ) ≤ excessDensity μ A B X (A ω) (B ω) (X ω) ∧
      excessDensity μ A B X (A ω) (B ω) (X ω) ≤ 4 * k ∧
      -(4 * k : ℝ) ≤ excessDensity μ A B Y (A ω) (B ω) (Y ω) ∧
      excessDensity μ A B Y (A ω) (B ω) (Y ω) ≤ 4 * k ∧
      log √((d₁ : ℝ) * d₂) - log lam - k + 6 * u ≤
        (pairDensity μ A X (A ω) (X ω) + pairDensity μ A Y (A ω) (Y ω)) / 2 -
          pairDensity μ A B (A ω) (B ω) := by
  obtain ⟨h3, -, h1, h2⟩ := level_facts hb hμ hE hu h0 hδ hLB hk hcX hcY hiB
  refine ⟨h3, ?_, h1, h2⟩
  have e1 := deficitDensity_eq hb hμ hE lam h0 (A := A) (B := B)
  have sx := condDensity_le_excessDensity hμ.1 A B X
    (law_pos hμ.1 (fun ω => (A ω, B ω, X ω)) h0)
  have sy := condDensity_le_excessDensity hμ.1 A B Y
    (law_pos hμ.1 (fun ω => (A ω, B ω, Y ω)) h0)
  have hG1 := le_max_left 0 (2 * log lam - log √((d₁ : ℝ) * d₂))
  have hG2 := le_max_right 0 (2 * log lam - log √((d₁ : ℝ) * d₂))
  have hL : 7 / 2 * u ≤ geometricRatio μ X Y A lam ω := by linarith
  rw [← hk]
  exact Nat.floor_mono hL

theorem sum_branch_le_floor (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) {lam : ℝ} (hlam : 0 < lam)
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, centered E d₂ x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2))
    {u : ℝ} (hu : 1 ≤ u) :
    ∑ ω ∈ univ.filter (branchEvent μ X Y A B lam d₁ d₂ u), μ ω ≤
      exp (-(⌊7 / 2 * u⌋₊ : ℝ)) * (1 - exp (-1))⁻¹ *
          (48 * ⌊7 / 2 * u⌋₊ + 5 + 48 / (exp 1 - 1)) + 2 * exp (-(3 * u)) := by
  have hK : ∀ k ∈ (univ.filter (branchEvent μ X Y A B lam d₁ d₂ u)).image
      (fun ω => ⌊geometricRatio μ X Y A lam ω⌋₊), 3 ≤ k ∧ ⌊7 / 2 * u⌋₊ ≤ k := by
    intro k hk
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hk
    rw [mem_filter] at hω
    obtain ⟨-, h0, hδ, hLB, hj, hiB, hcX, hcY, -, -⟩ := hω
    obtain ⟨h3, h72, -⟩ := level_facts_floor hb hμ hE hu h0 hδ hLB rfl hcX hcY hiB
    exact ⟨h3, h72⟩
  rw [← sum_fiberwise_of_maps_to (g := fun ω => ⌊geometricRatio μ X Y A lam ω⌋₊)
    (t := (univ.filter (branchEvent μ X Y A B lam d₁ d₂ u)).image
      (fun ω => ⌊geometricRatio μ X Y A lam ω⌋₊)) (fun ω hω => mem_image_of_mem _ hω)]
  calc _ ≤ ∑ k ∈ (univ.filter (branchEvent μ X Y A B lam d₁ d₂ u)).image
        (fun ω => ⌊geometricRatio μ X Y A lam ω⌋₊),
        ((48 * k + 5) * exp (-k) + levelMass μ X Y A lam d₁ d₂ u k) := by
        refine sum_le_sum fun k hk => ?_
        rw [filter_filter]
        exact sum_level_le hb hμ hE hlam hS hu (hK k hk).1
    _ = _ := sum_add_distrib
    _ ≤ _ := add_le_add (sum_shift_geometric_le fun k hk => (hK k hk).2)
        (sum_levelMass_le hμ lam u _)

theorem cor_sharper_tail (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) {lam : ℝ} (hlam : 0 < lam)
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, centered E d₂ x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2))
    {u : ℝ} (hu : 1 ≤ u) :
    ∑ ω ∈ univ.filter (fun ω => max 0 (2 * log lam - log √((d₁ : ℝ) * d₂)) + 8 * u <
      deficitDensity μ X Y A B ω), μ ω ≤
      9 * exp (-u) + 2 * (exp (-(⌊7 / 2 * u⌋₊ : ℝ)) * (1 - exp (-1))⁻¹ *
          (48 * ⌊7 / 2 * u⌋₊ + 5 + 48 / (exp 1 - 1))) + 4 * exp (-(3 * u)) := by
  have h := sum_filter_le_of_cover (P := fun ω => max 0 (2 * log lam - log √((d₁ : ℝ) * d₂)) +
      8 * u < deficitDensity μ X Y A B ω)
    ![fun ω => pairDensity μ A B (A ω) (B ω) < -u,
      fun ω => condDensity μ X Y A (X ω) (Y ω) (A ω) < -u,
      fun ω => condDensity μ X Y B (X ω) (Y ω) (B ω) < -u,
      fun ω => condDensity μ A B X (A ω) (B ω) (X ω) < -u,
      fun ω => condDensity μ A B Y (A ω) (B ω) (Y ω) < -u,
      fun ω => pairDensity μ A X (A ω) (X ω) < -u,
      fun ω => pairDensity μ A Y (A ω) (Y ω) < -u,
      fun ω => pairDensity μ B X (B ω) (X ω) < -u,
      fun ω => pairDensity μ B Y (B ω) (Y ω) < -u,
      branchEvent μ X Y A B lam d₁ d₂ u,
      branchEvent μ X Y B A lam d₁ d₂ u]
    ![exp (-u), exp (-u), exp (-u), exp (-u), exp (-u), exp (-u), exp (-u), exp (-u), exp (-u),
      exp (-(⌊7 / 2 * u⌋₊ : ℝ)) * (1 - exp (-1))⁻¹ *
        (48 * ⌊7 / 2 * u⌋₊ + 5 + 48 / (exp 1 - 1)) + 2 * exp (-(3 * u)),
      exp (-(⌊7 / 2 * u⌋₊ : ℝ)) * (1 - exp (-1))⁻¹ *
        (48 * ⌊7 / 2 * u⌋₊ + 5 + 48 / (exp 1 - 1)) + 2 * exp (-(3 * u))] hμ.1 ?_ ?_
  · refine h.trans ?_
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    linarith
  · intro ω h0 hδ
    by_cases d1 : pairDensity μ A B (A ω) (B ω) < -u
    · exact ⟨0, d1⟩
    by_cases d2 : condDensity μ X Y A (X ω) (Y ω) (A ω) < -u
    · exact ⟨1, d2⟩
    by_cases d3 : condDensity μ X Y B (X ω) (Y ω) (B ω) < -u
    · exact ⟨2, d3⟩
    by_cases d4 : condDensity μ A B X (A ω) (B ω) (X ω) < -u
    · exact ⟨3, d4⟩
    by_cases d5 : condDensity μ A B Y (A ω) (B ω) (Y ω) < -u
    · exact ⟨4, d5⟩
    by_cases d6 : pairDensity μ A X (A ω) (X ω) < -u
    · exact ⟨5, d6⟩
    by_cases d7 : pairDensity μ A Y (A ω) (Y ω) < -u
    · exact ⟨6, d7⟩
    by_cases d8 : pairDensity μ B X (B ω) (X ω) < -u
    · exact ⟨7, d8⟩
    by_cases d9 : pairDensity μ B Y (B ω) (Y ω) < -u
    · exact ⟨8, d9⟩
    rw [not_lt] at d1 d2 d3 d4 d5 d6 d7 d8 d9
    by_cases hL : geometricRatio μ X Y B lam ω ≤ geometricRatio μ X Y A lam ω
    · refine ⟨9, ?_⟩
      show branchEvent μ X Y A B lam d₁ d₂ u ω
      exact ⟨h0, hδ, hL, d1, d3, d4, d5, d6, d7⟩
    · refine ⟨10, ?_⟩
      show branchEvent μ X Y B A lam d₁ d₂ u ω
      refine ⟨h0, by rw [deficitDensity_comm]; exact hδ, (not_le.1 hL).le,
        by rw [pairDensity_comm]; exact d1, d2, by rw [condDensity_comm]; exact d4,
        by rw [condDensity_comm]; exact d5, d8, d9⟩
  · intro i
    fin_cases i
    · exact sum_pairDensity_lt_le hμ A B u
    · exact sum_condDensity_lt_le hμ X Y A u
    · exact sum_condDensity_lt_le hμ X Y B u
    · exact sum_condDensity_lt_le hμ A B X u
    · exact sum_condDensity_lt_le hμ A B Y u
    · exact sum_pairDensity_lt_le hμ A X u
    · exact sum_pairDensity_lt_le hμ A Y u
    · exact sum_pairDensity_lt_le hμ B X u
    · exact sum_pairDensity_lt_le hμ B Y u
    · exact sum_branch_le_floor hb hμ hE hlam hS hu
    · exact sum_branch_le_floor hb hμ hE hlam hS hu

end

end P0054
