module

public import P0024Mixed.Fixed

public section

namespace P0024Mixed

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0157.Statements

universe u

theorem uniformAvg_div_const {n p q : ℕ} (N : ℝ) (f : Finset (Fin n) → Finset (Fin n) → ℝ) :
    uniformAvg p q (fun I J => f I J / N) = uniformAvg p q f / N := by
  simp only [div_eq_mul_inv]
  exact uniformAvg_mul_const N⁻¹ f

theorem uniformAvg_zero_zero {n : ℕ} (f : Finset (Fin n) → Finset (Fin n) → ℝ) :
    uniformAvg 0 0 f = f ∅ ∅ := by
  simp only [uniformAvg, Finset.powersetCard_zero, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.cast_one, mul_one, div_one]

theorem uniformAvg_subRank_le {K : Type u} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K)
    {p : ℕ} (hp : p ≤ n) : uniformAvg p p (fun I J => (subRank B I J : ℝ)) ≤ n := by
  have h : uniformAvg p p (fun I J => (subRank B I J : ℝ)) ≤
      uniformAvg p p (fun _ _ : Finset (Fin n) => (n : ℝ)) :=
    B0061.uniformAvg_le_of_le fun I _ J _ => by exact_mod_cast B0061.subRank_le B I J
  rw [B0061.uniformAvg_const hp hp] at h
  exact h

theorem bernoulliAvg_ge_uniformAvg_sub {K : Type u} [Field K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) {p : ℕ} (hp : p ≤ n) :
    uniformAvg p p (fun I J => (subRank B I J : ℝ)) -
        n * B0061.bern a univ (fun I : Finset (Fin n) => if I.card < p then (1 : ℝ) else 0) -
        n * B0061.bern b univ (fun J : Finset (Fin n) => if J.card < p then (1 : ℝ) else 0) ≤
      bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = uniformAvg p p (fun I J => (subRank B I J : ℝ)) := ⟨_, rfl⟩
  have hcn : c ≤ n := by
    rw [hc]
    exact uniformAvg_subRank_le B hp
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hEG : bernoulliAvg a b (fun (I J : Finset (Fin n)) =>
      c + -(n : ℝ) * (if I.card < p then (1 : ℝ) else 0) +
        -(n : ℝ) * (if J.card < p then (1 : ℝ) else 0)) =
      c - n * B0061.bern a univ (fun I : Finset (Fin n) => if I.card < p then (1 : ℝ) else 0) -
        n * B0061.bern b univ (fun J : Finset (Fin n) => if J.card < p then (1 : ℝ) else 0) := by
    rw [B0157.bernoulliAvg_add, B0157.bernoulliAvg_add, B0157.bernoulliAvg_const_mul,
      B0157.bernoulliAvg_const_mul, B0061.bernoulliAvg_eq_bern, B0061.bernoulliAvg_eq_bern,
      B0061.bernoulliAvg_eq_bern]
    simp only [B0061.bern_const]
    ring
  have hkey : ∀ p' q' : ℕ, p' ≤ n → q' ≤ n →
      uniformAvg p' q' (fun (I J : Finset (Fin n)) =>
        c + -(n : ℝ) * (if I.card < p then (1 : ℝ) else 0) +
          -(n : ℝ) * (if J.card < p then (1 : ℝ) else 0)) ≤
      uniformAvg p' q' (fun I J => (subRank B I J : ℝ)) := by
    intro p' q' hp' hq'
    by_cases h1 : p ≤ p'
    · by_cases h2 : p ≤ q'
      · refine (B0061.uniformAvg_le_of_le fun I _ J _ => (?_ : _ ≤ c)).trans ?_
        · have e1 : (0 : ℝ) ≤ if I.card < p then 1 else 0 := by split_ifs <;> norm_num
          have e2 : (0 : ℝ) ≤ if J.card < p then 1 else 0 := by split_ifs <;> norm_num
          nlinarith
        · rw [B0061.uniformAvg_const hp' hq', hc]
          exact B0061.uniformAvg_mono (fun I I' J J' hI hJ =>
            Nat.cast_le.mpr (B0061.subRank_mono B hI hJ)) h1 hp' h2 hq'
      · refine B0061.uniformAvg_le_of_le fun I _ J hJ => ?_
        have hJc : J.card < p := by rw [(mem_powersetCard.mp hJ).2]; omega
        have e1 : (0 : ℝ) ≤ if I.card < p then 1 else 0 := by split_ifs <;> norm_num
        rw [ite_eq_left hJc]
        have := mul_nonneg hn0 e1
        have : (0 : ℝ) ≤ subRank B I J := Nat.cast_nonneg _
        linarith
    · refine B0061.uniformAvg_le_of_le fun I hI J _ => ?_
      have hIc : I.card < p := by rw [(mem_powersetCard.mp hI).2]; omega
      have e2 : (0 : ℝ) ≤ if J.card < p then 1 else 0 := by split_ifs <;> norm_num
      rw [ite_eq_left hIc]
      have := mul_nonneg hn0 e2
      have : (0 : ℝ) ≤ subRank B I J := Nat.cast_nonneg _
      linarith
  rw [← hc, ← hEG, B0061.bernoulliAvg_eq_sum_uniformAvg,
    B0061.bernoulliAvg_eq_sum_uniformAvg]
  refine Finset.sum_le_sum fun p' hp' => Finset.sum_le_sum fun q' hq' => ?_
  have hp'' : p' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp')
  have hq'' : q' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq')
  refine mul_le_mul_of_nonneg_left (hkey p' q' hp'' hq'') ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha0 _))
    (pow_nonneg (sub_nonneg.mpr ha1) _)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg hb0 _)) (pow_nonneg (sub_nonneg.mpr hb1) _))

theorem bern_card_lt_le {n p : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ)
    (hp : (p : ℝ) ≤ (1 / 2 - ρ) * n) :
    (n : ℝ) * B0061.bern (1 / 2) univ
      (fun I : Finset (Fin n) => if I.card < p then (1 : ℝ) else 0) ≤ 1 / (4 * ρ ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpt : ∀ I : Finset (Fin n), (if I.card < p then (1 : ℝ) else 0) ≤
      if ρ * n ≤ |(I.card : ℝ) - 1 / 2 * (univ : Finset (Fin n)).card| then 1 else 0 := by
    intro I
    by_cases h : I.card < p
    · have hlt : (I.card : ℝ) < p := by exact_mod_cast h
      have hge : ρ * n ≤ |(I.card : ℝ) - 1 / 2 * (univ : Finset (Fin n)).card| := by
        rw [Finset.card_univ, Fintype.card_fin, abs_sub_comm]
        exact le_abs.mpr (Or.inl (by linarith))
      simp only [ite_eq_left h, ite_eq_left hge, le_refl]
    · rw [ite_eq_right h]
      split_ifs <;> norm_num
  have hb := (B0061.bern_mono (by norm_num) (by norm_num) fun S _ => hpt S).trans
    (B0061.bern_abs_card_sub_ge_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) univ
      (mul_pos hρ (Nat.cast_pos.mpr hn)))
  rw [Finset.card_univ, Fintype.card_fin] at hb
  calc (n : ℝ) * B0061.bern (1 / 2) univ
        (fun I : Finset (Fin n) => if I.card < p then (1 : ℝ) else 0)
      ≤ n * (1 / 2 * (1 - 1 / 2) * n / (ρ * n) ^ 2) :=
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)
    _ = 1 / (4 * ρ ^ 2) := by
        rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hρ.ne' hn'))
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hρ.ne'))]
        ring

theorem cor_mixed_fixed_detects {D : ℕ} {L : ℕ → Type u} [∀ n, Field (L n)] {k : ℕ → ℕ}
    {d : ∀ n, Fin (k n) → ℕ} {A : ∀ n i, Matrix (Fin (d n i)) (Fin (d n i)) (L n)}
    (hd : ∀ n i, 1 ≤ d n i ∧ d n i ≤ D)
    (hT : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      Tendsto (fun n => uniformAvg ⌊a * ((∏ i, d n i : ℕ) : ℝ)⌋₊ ⌊b * ((∏ i, d n i : ℕ) : ℝ)⌋₊
        (fun I J => (subRank (kronProd (A n)) I J : ℝ) / ((∏ i, d n i : ℕ) : ℝ))) atTop
        (𝓝 (min a b))) :
    Tendsto (fun n => nonMonomialCount (A n)) atTop atTop := by
  classical
  by_contra hM
  rw [tendsto_atTop_atTop] at hM
  push Not at hM
  obtain ⟨m₀, hm₀⟩ := hM
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (1 / 2) ^ (1 + max D 1 ^ m₀) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * (1 / (4 * (δ / 4) ^ 2)) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌈X / (δ / 4)⌉₊ := ⟨_, rfl⟩
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have ha₀ : (0 : ℝ) < 1 / (2 * ((M : ℝ) + 1)) := by positivity
  have ha₀1 : 1 / (2 * ((M : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h1 := hT _ _ ha₀.le ha₀1 ha₀.le ha₀1
  rw [min_self] at h1
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp h1 _ ha₀
  have hbig : ∀ n, n₁ ≤ n → (M : ℝ) < ((∏ i, d n i : ℕ) : ℝ) := by
    intro n hn
    by_contra hle
    push Not at hle
    have hlt : 1 / (2 * ((M : ℝ) + 1)) * ((∏ i, d n i : ℕ) : ℝ) < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
      linarith
    have hz := hn₁ n hn
    have h0 : subRank (kronProd (A n)) ∅ ∅ = 0 :=
      Nat.le_zero.mp ((B0061.subRank_le_card_left _ ∅ ∅).trans_eq Finset.card_empty)
    rw [Nat.floor_eq_zero.mpr hlt, uniformAvg_zero_zero, h0, Nat.cast_zero, zero_div,
      Real.dist_eq, zero_sub, abs_neg, abs_of_pos ha₀] at hz
    exact lt_irrefl _ hz
  have h2 := hT (1 / 2 - δ / 4) (1 / 2 - δ / 4) (by linarith) (by linarith) (by linarith)
    (by linarith)
  rw [min_self] at h2
  obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp h2 (δ / 4) (by positivity)
  obtain ⟨n, hn, hnm⟩ := hm₀ (max n₁ n₂)
  have hN := hbig n ((le_max_left _ _).trans hn)
  have hNpos : (0 : ℝ) < ((∏ i, d n i : ℕ) : ℝ) := lt_of_le_of_lt hM0 hN
  have hNX : X / (δ / 4) < ((∏ i, d n i : ℕ) : ℝ) := by
    have h3 : ((⌈X / (δ / 4)⌉₊ : ℕ) : ℝ) < ((∏ i, d n i : ℕ) : ℝ) := by
      rw [← hMdef]
      exact hN
    exact (Nat.le_ceil _).trans_lt h3
  have hNbig : X ≤ ((∏ i, d n i : ℕ) : ℝ) * (δ / 4) :=
    (div_le_iff₀ (by positivity)).mp hNX.le
  rw [hX] at hNbig
  have hconv := B0157.half_sub_bernoulliAvg_kronProd_ge (D := max D 1) (m₀ := m₀)
    (le_max_right D 1) (A n) (fun i => ⟨(hd n i).1, (hd n i).2.trans (le_max_left D 1)⟩)
    hnm.le
  rw [← hδ] at hconv
  have hp : ⌊(1 / 2 - δ / 4) * ((∏ i, d n i : ℕ) : ℝ)⌋₊ ≤ ∏ i, d n i :=
    floor_mul_le_self (by linarith) _
  have hA := bernoulliAvg_ge_uniformAvg_sub (kronProd (A n)) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp
  have hP := bern_card_lt_le (Finset.prod_pos fun i _ => (hd n i).1)
    (ρ := δ / 4) (by positivity) (Nat.floor_le (mul_nonneg (by linarith) hNpos.le))
  have hd2 := hn₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, uniformAvg_div_const] at hd2
  have hd3 := (abs_lt.mp hd2).1
  have hx : (1 / 2 - δ / 2) * ((∏ i, d n i : ℕ) : ℝ) <
      uniformAvg ⌊(1 / 2 - δ / 4) * ((∏ i, d n i : ℕ) : ℝ)⌋₊
        ⌊(1 / 2 - δ / 4) * ((∏ i, d n i : ℕ) : ℝ)⌋₊
        (fun I J => (subRank (kronProd (A n)) I J : ℝ)) :=
    (lt_div_iff₀ hNpos).mp (by linarith)
  have hE : bernoulliAvg (1 / 2) (1 / 2) (fun I J => (subRank (kronProd (A n)) I J : ℝ)) ≤
      (1 / 2 - δ) * ((∏ i, d n i : ℕ) : ℝ) := by
    have h4 : bernoulliAvg (1 / 2) (1 / 2) (fun I J => (subRank (kronProd (A n)) I J : ℝ)) /
        ((∏ i, d n i : ℕ) : ℝ) ≤ 1 / 2 - δ := by linarith
    exact (div_le_iff₀ hNpos).mp h4
  have hδN : 0 < δ * ((∏ i, d n i : ℕ) : ℝ) := mul_pos hδ0 hNpos
  linarith

theorem cor_mixed_fixed_abs_detects {D : ℕ} {L : ℕ → Type u} [∀ n, Field (L n)] {k : ℕ → ℕ}
    {d : ∀ n, Fin (k n) → ℕ} {A : ∀ n i, Matrix (Fin (d n i)) (Fin (d n i)) (L n)}
    (hd : ∀ n i, 1 ≤ d n i ∧ d n i ≤ D)
    (hT : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      Tendsto (fun n => uniformAvg ⌊a * ((∏ i, d n i : ℕ) : ℝ)⌋₊ ⌊b * ((∏ i, d n i : ℕ) : ℝ)⌋₊
        (fun I J => |(subRank (kronProd (A n)) I J : ℝ) / ((∏ i, d n i : ℕ) : ℝ) -
          min a b|)) atTop (𝓝 0)) :
    Tendsto (fun n => nonMonomialCount (A n)) atTop atTop := by
  refine cor_mixed_fixed_detects hd fun a b ha0 ha1 hb0 hb1 => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (hT a b ha0 ha1 hb0 hb1) ε hε
  refine ⟨n₀, fun n hn => ?_⟩
  have h := hn₀ n hn
  rw [Real.dist_eq, sub_zero] at h
  rw [Real.dist_eq]
  exact lt_of_le_of_lt ((abs_uniformAvg_sub_le (floor_mul_le_self ha1 _)
    (floor_mul_le_self hb1 _) _ _).trans (le_abs_self _)) h

theorem cor_mixed_fixed_limit (D : ℕ) (L : ℕ → Type u) [∀ n, Field (L n)] (k : ℕ → ℕ)
    (d : ∀ n, Fin (k n) → ℕ) (A : ∀ n i, Matrix (Fin (d n i)) (Fin (d n i)) (L n))
    (hd : ∀ n i, 1 ≤ d n i ∧ d n i ≤ D) (hA : ∀ n i, IsUnit (A n i)) :
    (∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      Tendsto (fun n => uniformAvg ⌊a * ((∏ i, d n i : ℕ) : ℝ)⌋₊ ⌊b * ((∏ i, d n i : ℕ) : ℝ)⌋₊
        (fun I J => |(subRank (kronProd (A n)) I J : ℝ) / ((∏ i, d n i : ℕ) : ℝ) -
          min a b|)) atTop (𝓝 0)) ↔
      Tendsto (fun n => nonMonomialCount (A n)) atTop atTop := by
  refine ⟨cor_mixed_fixed_abs_detects hd, fun hM a b ha0 ha1 hb0 hb1 => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := cor_mixed_errors_vanish.{u} D (half_pos hε)
  obtain ⟨n₀, hn₀⟩ := (tendsto_atTop_atTop.mp hM) m₀
  refine ⟨n₀, fun n hn => ?_⟩
  have h := (hm₀ (L n) (k n) (d n) (A n) (hd n) (hA n) (hn₀ n hn) a b ha0 ha1 hb0 hb1).2
  have hnn := (B0061.uniformAvg_const (floor_mul_le_self ha1 ((∏ i, d n i : ℕ)))
    (floor_mul_le_self hb1 ((∏ i, d n i : ℕ))) (0 : ℝ)).symm.le.trans
    (B0061.uniformAvg_le_of_le fun I _ J _ => abs_nonneg
      ((subRank (kronProd (A n)) I J : ℝ) / ((∏ i, d n i : ℕ) : ℝ) - min a b))
  rw [Real.dist_eq, sub_zero]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end P0024Mixed
