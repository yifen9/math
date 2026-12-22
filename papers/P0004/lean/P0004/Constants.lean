module

public import B0014.Main
import all B0014.Boundaries

@[expose] public section

namespace P0004

open B0014 B0014.Statements

noncomputable def chiConst (b : ℕ) (α : ℝ) : ℝ := (Real.exp 1 * max 1 α * b * Real.exp b) ^ 8 * b

noncomputable def gammaConst (b : ℕ) (α : ℝ) : ℝ := 1 / (2 * chiConst b α)

noncomputable def zetaConst (b : ℕ) (α : ℝ) : ℝ := Real.exp 1 * max 1 α * b ^ 2

noncomputable def q0Const (b : ℕ) (α : ℝ) : ℝ := 1 / (4 * zetaConst b α) ^ 4

noncomputable def nuConst (b : ℕ) (α : ℝ) : ℝ := 2 * (4 * zetaConst b α) ^ 7 + 1

noncomputable def muConst (b : ℕ) (α : ℝ) : ℝ := gammaConst b α / (16 * b)

noncomputable def etaConst (b : ℕ) (α : ℝ) : ℝ :=
  muConst b α * q0Const b α / (64 * (nuConst b α + 1) * 8 ^ (b - 1))

noncomputable def cShared (b : ℕ) (α : ℝ) : ℝ := muConst b α * (etaConst b α / 4) ^ (b - 1) / 16

noncomputable def cLower (b : ℕ) (α : ℝ) : ℝ := cShared b α / 2 ^ (b + 1)

theorem constants_bounds {b : ℕ} (hb : 3 ≤ b) (α : ℝ) :
    (b : ℝ) ≤ chiConst b α ∧ 0 < gammaConst b α ∧ gammaConst b α * b ≤ 1 ∧
      0 < q0Const b α ∧ q0Const b α ≤ 1 ∧ 0 < nuConst b α ∧ 0 < muConst b α ∧
      0 < cShared b α ∧ cShared b α ≤ 1 / 16 ∧ 0 < cLower b α := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hbA : (b : ℝ) ≤ chiConst b α := by
    unfold chiConst
    exact le_mul_of_one_le_left (Nat.cast_nonneg b)
      (one_le_pow₀ (one_le_growth (le_max_left 1 α) (by omega)))
  have hγ : 0 < gammaConst b α := by
    unfold gammaConst
    exact one_div_pos.2 (by linarith)
  have hγb : gammaConst b α * b ≤ 1 := by
    unfold gammaConst
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
    linarith
  have hz1 : 1 ≤ zetaConst b α := one_le_rate (le_max_left 1 α) (by omega)
  have h4pos : 0 < (4 * zetaConst b α) ^ 4 := pow_pos (by linarith) 4
  have hq0pos : 0 < q0Const b α := by
    unfold q0Const
    exact one_div_pos.2 h4pos
  have hq01 : q0Const b α ≤ 1 := by
    unfold q0Const
    rw [div_le_one h4pos]
    exact one_le_pow₀ (by linarith)
  have hnu : 0 < nuConst b α := by
    unfold nuConst
    have := pow_pos (show (0 : ℝ) < 4 * zetaConst b α by linarith) 7
    linarith
  have hμ0 : 0 < muConst b α := by
    unfold muConst
    exact div_pos hγ (by linarith)
  have hγ1 : gammaConst b α ≤ 1 := by nlinarith
  have hμ1 : muConst b α ≤ 1 := by
    unfold muConst
    rw [div_le_one (by linarith)]
    linarith
  have hP : (1 : ℝ) ≤ 8 ^ (b - 1) := one_le_pow₀ (by norm_num)
  have h8 : 0 ≤ nuConst b α * 8 ^ (b - 1) := mul_nonneg hnu.le (by positivity)
  have hD : (1 : ℝ) ≤ 64 * (nuConst b α + 1) * 8 ^ (b - 1) := by linarith
  have hη0 : 0 < etaConst b α := by
    unfold etaConst
    exact div_pos (mul_pos hμ0 hq0pos) (by linarith)
  have hημ : etaConst b α ≤ muConst b α := by
    unfold etaConst
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hq01 hμ0.le, mul_le_mul_of_nonneg_left hD hμ0.le]
  have hX0 : 0 ≤ (etaConst b α / 4) ^ (b - 1) := pow_nonneg (by linarith) _
  have hX1 : (etaConst b α / 4) ^ (b - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hc0 : 0 < cShared b α := by
    unfold cShared
    exact div_pos (mul_pos hμ0 (pow_pos (by linarith) _)) (by norm_num)
  refine ⟨hbA, hγ, hγb, hq0pos, hq01, hnu, hμ0, hc0, ?_,
    by unfold cLower; exact div_pos hc0 (by positivity)⟩
  · unfold cShared
    have : muConst b α * (etaConst b α / 4) ^ (b - 1) ≤ 1 := by nlinarith
    linarith

theorem lem_expansion (b : ℕ) (hb : 3 ≤ b) (α : ℝ) (hα : 0 < α) :
    gammaConst b α * b ≤ 1 ∧
    WithHighProb (fun n => Scopes n b (clauseCount α n)) (fun n S =>
      Expanding S ⌊gammaConst b α * n⌋₊ ((b : ℝ) - 9 / 4)) ∧
    ∀ n : ℕ, max 1 b ≤ n →
      (Nat.card {S : Scopes n b (clauseCount α n) //
          ¬ Expanding S ⌊gammaConst b α * n⌋₊ ((b : ℝ) - 9 / 4)} : ℝ) ≤
        480 * chiConst b α / n * Nat.card (Scopes n b (clauseCount α n)) := by
  obtain ⟨hbA, hγ, hγb, -⟩ := constants_bounds hb α
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hA0' : chiConst b α ≠ 0 := (by linarith : (0 : ℝ) < chiConst b α).ne'
  have hbad : ∀ n : ℕ, max 1 b ≤ n →
      (Nat.card {S : Scopes n b (clauseCount α n) //
          ¬ Expanding S ⌊gammaConst b α * n⌋₊ ((b : ℝ) - 9 / 4)} : ℝ) ≤
        480 * chiConst b α / n * Nat.card (Scopes n b (clauseCount α n)) := by
    intro n hn
    have hm : (clauseCount α n : ℝ) ≤ max 1 α * n :=
      (Nat.floor_le (by positivity)).trans (by gcongr; exact le_max_right 1 α)
    have hs : 2 * chiConst b α * ⌊gammaConst b α * n⌋₊ ≤ n := by
      calc 2 * chiConst b α * ⌊gammaConst b α * n⌋₊ ≤
          2 * chiConst b α * (gammaConst b α * n) :=
            mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hγ.le (Nat.cast_nonneg n)))
              (by linarith)
        _ = n := by unfold gammaConst; field_simp
    exact bad_count_le (m := clauseCount α n) hb (le_max_left 1 α)
      (le_of_max_le_left hn) (le_of_max_le_right hn) hm hs
  refine ⟨hγb, withHighProb_of_bad (fun n => 480 * chiConst b α / n)
    (tendsto_const_div_atTop_nhds_zero_nat _) ?_, hbad⟩
  filter_upwards [Filter.eventually_ge_atTop (max 1 b)] with n hn
  exact hbad n hn

theorem prop_random (b : ℕ) (hb : 3 ≤ b) (α : ℝ) (hα : 0 < α) :
    0 < gammaConst b α ∧ gammaConst b α * b ≤ 1 ∧ 0 < q0Const b α ∧ q0Const b α ≤ 1 ∧
      0 < nuConst b α ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        Expanding S ⌊gammaConst b α * n⌋₊ ((b : ℝ) - 9 / 4) ∧
          ∀ q : ℝ, 1 / Real.sqrt n ≤ q → q ≤ q0Const b α →
            LayerDeletion.weight (boundaryFamily S ⌊gammaConst b α * n⌋₊) q ≤
              nuConst b α * n * q ^ b := by
  obtain ⟨-, hγ, hγb, hq0pos, hq01, hnu, -⟩ := constants_bounds hb α
  have hz1 : 1 ≤ zetaConst b α := one_le_rate (le_max_left 1 α) (by omega)
  refine ⟨hγ, hγb, hq0pos, hq01, hnu, WithHighProb.mono (WithHighProb.and
    (lem_expansion b hb α hα).2.1 (WithHighProb.and (connectedCount_whp b (by omega) α hα)
      (pairCount_whp b (by omega) α hα))) ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rintro S ⟨hS, hX, hD⟩
  refine ⟨hS, fun q hq hq0 => ?_⟩
  have hqb : q ^ b ≤ q := pow_le_of_le_one (le_trans (by positivity) hq) (hq0.trans hq01)
    (by omega)
  have hLq : (2 * (2 * zetaConst b α)) ^ 4 * q ^ b ≤ 1 := by
    calc (2 * (2 * zetaConst b α)) ^ 4 * q ^ b ≤ (2 * (2 * zetaConst b α)) ^ 4 * q0Const b α :=
          mul_le_mul_of_nonneg_left (hqb.trans hq0) (by positivity)
      _ = 1 := by
          unfold q0Const
          rw [show 2 * (2 * zetaConst b α) = 4 * zetaConst b α by ring, mul_one_div,
            div_self (pow_pos (show (0 : ℝ) < 4 * zetaConst b α by linarith) 4).ne']
  have hw := weight_le hb hn hS (by linarith : (1 : ℝ) ≤ 2 * zetaConst b α) hX hD hq
    (hq0.trans hq01) hLq
  calc _ ≤ _ := hw
    _ = nuConst b α * n * q ^ b := by unfold nuConst; ring

theorem sharedProductsBound_of_expanding {b : ℕ} (hb : 3 ≤ b) {α γ q₀ C : ℝ} (hγ : 0 < γ)
    (hγb : γ * b ≤ 1) (hq₀ : 0 < q₀) (hq₁ : q₀ ≤ 1) (hC : 0 < C)
    (hev : WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
      Expanding S ⌊γ * n⌋₊ ((b : ℝ) - 9 / 4) ∧ ∀ q : ℝ, 1 / Real.sqrt n ≤ q → q ≤ q₀ →
        LayerDeletion.weight (boundaryFamily S ⌊γ * n⌋₊) q ≤ C * n * q ^ b) :
    WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
      ∀ (σ : Signing n (clauseCount α n)) (a : ℕ), 2 ≤ a → a ^ b ≤ n →
        ∀ core : Finset (BoolFun n),
          SharedRefutation (axioms S σ) a ⌊γ / (16 * b) * n⌋₊ (b - 1)
              ⌊γ / (16 * b) * n / a⌋₊ core →
            γ / (16 * b) * ((γ / (16 * b)) * q₀ / (64 * (C + 1) * 8 ^ (b - 1)) / 4) ^ (b - 1) /
                16 * n / a ^ b ≤ Real.log (2 * productCount core) := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hb0' : (b : ℝ) ≠ 0 := hb0.ne'
  set μ := γ / (16 * b) with hμ_def
  have hμ0 : 0 < μ := by rw [hμ_def]; positivity
  have hμ : μ * (16 * b) = γ := by rw [hμ_def]; field_simp
  have hγ1 : γ ≤ 1 := by nlinarith
  have hμ1 : μ ≤ 1 := by nlinarith
  have hP : (1 : ℝ) ≤ 8 ^ (b - 1) := one_le_pow₀ (by norm_num)
  have hCP : (1 : ℝ) ≤ (C + 1) * 8 ^ (b - 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) hP
  set η := μ * q₀ / (64 * (C + 1) * 8 ^ (b - 1)) with hη_def
  have hη0 : 0 < η := by rw [hη_def]; positivity
  have hημ : η ≤ μ := by
    rw [hη_def, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  have hηq : 4 * η ≤ q₀ := by
    rw [show 4 * η = 4 * μ / (64 * (C + 1) * 8 ^ (b - 1)) * q₀ by rw [hη_def]; ring]
    refine mul_le_of_le_one_left hq₀.le ?_
    rw [div_le_one (by positivity)]
    linarith
  have hηC : 4 * C * η * (16 * 8 ^ (b - 1)) ≤ μ := by
    rw [show 4 * C * η * (16 * 8 ^ (b - 1)) = μ * (C * q₀ / (C + 1)) by
      rw [hη_def]; field_simp; ring]
    refine mul_le_of_le_one_right hμ0.le ?_
    rw [div_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hq₁ hC.le]
  refine WithHighProb.mono hev ?_
  filter_upwards [eventually_le_mul_natCast (by positivity : 0 < γ ^ 2) (1024 * b ^ 2),
    eventually_le_mul_natCast (by positivity : 0 < μ ^ 2) 4,
    eventually_le_mul_natCast (by positivity : 0 < η ^ 2) (16 * b ^ 2),
    eventually_le_mul_natCast (by positivity : 0 < 64 * η ^ 6) 1] with n h2 h3 h4 h5
  intro S hS σ a ha hab core hR
  exact shared_bound_of_large hb S σ hγ hγb hC hμ0 hμ hη0 (by nlinarith) hηq hηC h2 h3 h4 h5
    hS.1 hS.2 ha hab core hR

theorem thm_shared_explicit (b : ℕ) (hb : 3 ≤ b) (α : ℝ) (hα : 0 < α) :
    0 < muConst b α ∧ 0 < cShared b α ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        ∀ (σ : Signing n (clauseCount α n)) (a : ℕ), 2 ≤ a → a ^ b ≤ n →
          ∀ core : Finset (BoolFun n),
            SharedRefutation (axioms S σ) a ⌊muConst b α * n⌋₊ (b - 1)
                ⌊muConst b α * n / a⌋₊ core →
              cShared b α * n / a ^ b ≤ Real.log (2 * productCount core) := by
  obtain ⟨hγ, hγb, hq₀, hq₁, hC, hev⟩ := prop_random b hb α hα
  obtain ⟨-, -, -, -, -, -, hμ0, hc0, -⟩ := constants_bounds hb α
  exact ⟨hμ0, hc0, sharedProductsBound_of_expanding hb hγ hγb hq₀ hq₁ hC hev⟩

theorem thm_lower_explicit (b : ℕ) (hb : 3 ≤ b) (α : ℝ) (hα : 0 < α) :
    0 < cLower b α ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        ∀ (σ : Signing n (clauseCount α n)) (core : Finset (BoolFun n)),
          BinaryScalarRefutation (axioms S σ) (b - 1) core →
            Real.exp (cLower b α * n) ≤ productCount core := by
  obtain ⟨-, -, hev⟩ := thm_shared_explicit b hb α hα
  obtain ⟨-, -, -, -, -, -, -, -, -, hcl⟩ := constants_bounds hb α
  refine ⟨hcl, ?_⟩
  unfold cLower at hcl ⊢
  refine WithHighProb.mono hev ?_
  filter_upwards [Filter.eventually_ge_atTop (2 ^ b), eventually_le_mul_natCast hcl 1]
    with n hn hn1
  intro S hS σ core hcore
  have key := hS σ 2 le_rfl hn core (BinaryScalarRefutation.toShared 2 _ _ le_rfl hcore)
  set x : ℝ := cShared b α / 2 ^ (b + 1) * n with hx
  have e : cShared b α * n / ((2 : ℕ) : ℝ) ^ b = x + x := by
    rw [hx, pow_succ]
    push_cast
    field_simp
    ring
  rw [e] at key
  have hpos : (0 : ℝ) < 2 * productCount core := by
    by_contra h
    rw [le_antisymm (not_lt.1 h) (by positivity), Real.log_zero] at key
    linarith
  have h2 : Real.exp x * Real.exp x ≤ 2 * productCount core := by
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.2 key).trans_eq (Real.exp_log hpos)
  have h3 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  nlinarith [mul_le_mul_of_nonneg_right h3 (Real.exp_pos x).le]

theorem prop_constants (b : ℕ) (hb : 3 ≤ b) (α : ℝ) (hα : 0 < α) :
    gammaConst b α ≤ Real.exp (-(8 * b)) ∧
    (∀ n : ℕ, max 1 b ≤ n →
      (Nat.card {S : Scopes n b (clauseCount α n) //
          ¬ Expanding S ⌊gammaConst b α * n⌋₊ ((b : ℝ) - 9 / 4)} : ℝ) ≤
        480 * chiConst b α / n * Nat.card (Scopes n b (clauseCount α n))) ∧
    ∀ n : ℕ, 2 ≤ n →
      (Nat.card {S : Scopes n b (clauseCount α n) //
          ¬ (((Finset.univ : Finset (Finset (Fin (clauseCount α n)))).filter
            fun J => J.card = 2 ∧ (boundary S J).card < b).card : ℝ) ≤ Real.sqrt n} : ℝ) ≤
        2 * max 1 α ^ 2 * (b.choose 2 ^ 2 : ℝ) / Real.sqrt n *
          Nat.card (Scopes n b (clauseCount α n)) := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨?_, (lem_expansion b hb α hα).2.2, fun n hn2 => ?_⟩
  · have hMb : (1 : ℝ) ≤ Real.exp 1 * max 1 α * b :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (Real.one_le_exp zero_le_one) (le_max_left 1 α)) (by linarith)
    have hχ : Real.exp (8 * b) ≤ chiConst b α := by
      have h1 : Real.exp (8 * b) ≤ Real.exp b ^ 8 := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
      have h2 : Real.exp b ^ 8 ≤ (Real.exp 1 * max 1 α * b * Real.exp b) ^ 8 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (le_mul_of_one_le_left (Real.exp_pos _).le hMb) 8
      unfold chiConst
      exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) (by linarith))
    have hpos := Real.exp_pos (8 * b)
    unfold gammaConst
    rw [Real.exp_neg, div_le_iff₀ (by linarith)]
    have h1 : 1 ≤ (Real.exp (8 * b))⁻¹ * Real.exp (8 * b) := (inv_mul_cancel₀ hpos.ne').symm.le
    nlinarith [mul_le_mul_of_nonneg_left hχ (inv_nonneg.2 hpos.le)]
  show (Nat.card {S : Scopes n b (clauseCount α n) // ¬ (pairCount S : ℝ) ≤ Real.sqrt n} : ℝ) ≤ _
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hm : (clauseCount α n : ℝ) ≤ max 1 α * n :=
    (Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 α) (Nat.cast_nonneg n))
  rw [natCard_subtype_eq, Nat.card_eq_fintype_card]
  have hmk := markov_count (fun S : Scopes n b (clauseCount α n) => (pairCount S : ℝ))
    (fun _ => Nat.cast_nonneg _) hsqpos
  have hsum := sum_pairCount_le (n := n) (m := clauseCount α n) (show 2 ≤ b by omega)
  have hm0 : (0 : ℝ) ≤ clauseCount α n := Nat.cast_nonneg _
  have hratio : ((clauseCount α n).choose 2 : ℝ) ≤ 2 * max 1 α ^ 2 * n.choose 2 := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    have h1 : (clauseCount α n : ℝ) * (clauseCount α n - 1) ≤ (max 1 α * n) ^ 2 := by
      nlinarith
    have h2 : (n : ℝ) ^ 2 ≤ 2 * (n * (n - 1)) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (max 1 α))
    nlinarith
  have h0 : (0 : ℝ) < n.choose 2 := by
    rw [Nat.cast_choose_two]
    nlinarith
  have hS : ∑ S : Scopes n b (clauseCount α n), (pairCount S : ℝ) ≤
      2 * max 1 α ^ 2 * (b.choose 2 ^ 2 : ℝ) * Fintype.card (Scopes n b (clauseCount α n)) := by
    refine le_of_mul_le_mul_right (hsum.trans ?_) h0
    have hN : (0 : ℝ) ≤ (b.choose 2 ^ 2 : ℕ) * Fintype.card (Scopes n b (clauseCount α n)) := by
      positivity
    push_cast at hN ⊢
    nlinarith
  have hc : ((Finset.univ.filter fun S : Scopes n b (clauseCount α n) =>
      ¬ (pairCount S : ℝ) ≤ Real.sqrt n).card : ℝ) ≤
      ((Finset.univ.filter fun S : Scopes n b (clauseCount α n) =>
        Real.sqrt n ≤ (pairCount S : ℝ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun S hS =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_lt (not_le.1 (Finset.mem_filter.1 hS).2)⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hsqpos]
  have h6 := mul_le_mul_of_nonneg_left hc hsqpos.le
  nlinarith

end P0004
