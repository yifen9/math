module

public import P0062Forms.Theorems

public section

namespace P0062Forms

open B0177 B0179 B0179.Machine PPFormula Matrix RingExpr TermSystem RankProfile

universe u

theorem infinite_bound_sharp {b : ℝ} (hb : 32 ≤ b) (f E : ℕ → ℝ) (hf : BddAbove (Set.range f))
    (he : ∀ j, 0 ≤ E j) (hg : ∀ j, E (j + 1) ≤ 4 * E j)
    (hs : ∀ j, f j ≤ f (j + 1) / b + 6 * E j) : f 0 ≤ 48 / 7 * E 0 := by
  let g (j : ℕ) := f j - 48 / 7 * E j
  obtain ⟨M, hM⟩ := hf
  have hbg : BddAbove (Set.range g) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (sub_le_self _ (mul_nonneg (by norm_num) (he j))).trans (hM (Set.mem_range_self _))
  let s := sSup (Set.range g)
  have hpos : 0 < b := by linarith
  have htop : s ≤ s / b := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j, rfl⟩
    rw [le_div_iff₀ hpos]
    refine le_trans ?_ (le_csSup hbg (Set.mem_range_self (f := g) (j + 1)))
    have hh := hs j
    rw [← sub_le_iff_le_add, le_div_iff₀ hpos] at hh
    unfold g
    linarith [hg j, mul_le_mul_of_nonneg_right hb (he j)]
  rw [le_div_iff₀ hpos] at htop
  have h0 : s ≤ 0 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right hb h.le]
  exact sub_nonpos.mp ((le_csSup hbg (Set.mem_range_self (f := g) 0)).trans h0)

theorem ratio_le_sharp {b α P Z : ℝ} (hb : 32 ≤ b) (ha : α ∈ Set.Icc (0 : ℝ) 1)
    (p s y β x z E : ℕ → ℝ)
    (hp : BddAbove (Set.range p)) (hy : ∀ i, 0 ≤ y i) (hx : ∀ i, 0 ≤ x i)
    (he : ∀ i, 0 ≤ E i) (hg : ∀ i, E (i + 1) ≤ 4 * E i)
    (hP : P ≤ p 0 + E 0) (hZ : y 0 ≤ Z + E 0)
    (hβ : ∀ i, α ≤ 2 * β i) (hval : ∀ i, β i * x i ≤ z i + E i)
    (hs : ∀ i, p i ≤ s i + p (i + 1) / b + E i) (ht : ∀ i, s i ≤ x i + E i)
    (hz : ∀ i, y (i + 1) / b + z i ≤ y i + E i) :
    α * P ≤ 2 * Z + 69 / 7 * E 0 := by
  let f (i : ℕ) := α * p i - 2 * y i
  have hf : BddAbove (Set.range f) := by
    obtain ⟨M, hM⟩ := hp
    refine ⟨α * M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (sub_le_self _ (mul_nonneg (by norm_num) (hy i))).trans
      (mul_le_mul_of_nonneg_left (hM (Set.mem_range_self i)) ha.1)
  have step (i : ℕ) : f i ≤ f (i + 1) / b + 6 * E i := by
    unfold f
    rw [sub_div, mul_div_assoc, mul_div_assoc]
    have h₁ := mul_le_mul_of_nonneg_left (hs i) ha.1
    have h₂ := mul_le_mul_of_nonneg_left (ht i) ha.1
    have h₃ := mul_le_mul_of_nonneg_right (hβ i) (hx i)
    have h₄ := mul_le_mul_of_nonneg_right ha.2 (he i)
    linarith [hz i, hval i, he i]
  have h := infinite_bound_sharp hb f E hf he hg step
  unfold f at h
  linarith [mul_le_mul_of_nonneg_left hP ha.1, mul_le_mul_of_nonneg_right ha.2 (he 0)]

theorem prop_uniform_sharp {M : Machine} {R : Type u} [Ring R] {r : SylvesterRank R} {n : ℕ}
    {v : Letter M.states M.counters → RM R n n} {δ : ℝ}
    (hk : 0 < M.counters) (hw : M.WellFormed) {α : ℝ} (ha : α ∈ Set.Icc (0 : ℝ) 1)
    (β : ℕ → ℝ) (hb : ∀ i, α ≤ 2 * β i) (hu : ∀ i, β i ≤ 1)
    (hc : ∀ i, ∃ T, M.Computes i T (β i))
    (hres : ∀ e, M.residual r v e ≤ δ) (hδ : 0 ≤ δ) :
    α * r.rank (v .inputStart) ≤
      2 * r.rank (v .outputZero) + 69 / 7 * (11 * 64 * (106 + 2 * M.counters)) * δ := by
  let E (m : ℕ) := 11 * stepError M.counters δ m
  have hn (m : ℕ) := stepError_nonneg hδ M.counters m
  have hg (m : ℕ) := stepError_succ hδ M.counters m
  have h₁ (m : ℕ) := (stepError_bounds hδ M.counters m).1
  have h₂ (m : ℕ) := (stepError_bounds hδ M.counters m).2
  have h₃ (m : ℕ) : 0 ≤ (M.counters : ℝ) * ((m + 2) * δ) := by positivity
  have h₄ (m : ℕ) : 0 ≤ (m : ℝ) * δ := by positivity
  have h₅ : 3 * δ ≤ E 0 := by
    have H := h₁ 0
    push_cast at H
    unfold E
    linarith [hn 0, Nat.cast_nonneg (α := ℝ) M.counters,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) M.counters) hδ]
  rw [show 69 / 7 * (11 * 64 * (106 + 2 * (M.counters : ℝ))) * δ = 69 / 7 * E 0 by
    simp only [E, stepError, guardCost, Nat.cast_zero, pow_zero]; ring]
  refine ratio_le_sharp (b := 32) (by norm_num) ha
    (fun m => (level hk v (v .inputRegion) m).dim r) (fun m => (stopped hk v m).dim r)
    (fun m => (level hk v (v .outputRegion) m).dim r) β
    (fun m => (stateLayer v 0 M.start (M.initial m)).dim r)
    (fun m => (stateLayer v 1 M.final (M.initial m)).dim r / 32) E ?_
    (fun _ => dim_nonneg _ _) (fun _ => dim_nonneg _ _) (fun m => mul_nonneg
      (by norm_num) (hn m)) ?_ ?_ ?_ hb ?_ ?_ ?_ ?_
  · refine ⟨Fintype.card (Fin n), ?_⟩
    rintro _ ⟨m, rfl⟩
    exact dim_le_card _ _
  · intro m
    unfold E
    linarith [hg m]
  · linarith [input_start_le hk hres]
  · linarith [output_zero_le hk hres]
  · intro m
    obtain ⟨T, hT⟩ := hc m
    exact computation_le hres hδ hw hT (hu m)
  · intro m
    unfold E
    linarith [input_le hk hres hδ m, h₁ m, h₃ m, hn m]
  · intro m
    unfold E
    linarith [entry_le hk hres hδ m, h₁ m, h₄ m, hn m]
  · intro m
    unfold E
    linarith [output_le hk hres hδ m, h₁ m, h₂ (m + 1), h₃ m, hn m, hg m]

end P0062Forms
