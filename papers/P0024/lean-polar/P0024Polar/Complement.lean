module

public import P0024Polar.Channel
public import P0024Polar.Boundary

@[expose] public section

namespace P0024Polar

open Finset Real Matrix B0061 B0139 B0034.Statements

section RankGain

variable {K : Type*} [Field K] {n : ℕ}

theorem subRank_eq_cfgRank (B : Matrix (Fin n) (Fin n) K) (I J : Finset (Fin n)) :
    (B0061.Statements.subRank B I J : ℝ) = cfgRank B Iᶜ J - Iᶜ.card := by
  rw [← subRank_add_card_compl, Nat.cast_add, add_sub_cancel_right]

theorem bern_subRank_grad (B : Matrix (Fin n) (Fin n) K) (b : ℝ) (x : Fin n)
    (I : Finset (Fin n)) :
    bern b univ (fun J => (B0061.Statements.subRank B (insert x I) J : ℝ) -
        B0061.Statements.subRank B (I.erase x) J) = 1 - marginalGain B b x Iᶜ := by
  have e : ∀ J, (B0061.Statements.subRank B (insert x I) J : ℝ) -
      B0061.Statements.subRank B (I.erase x) J =
        1 - ((cfgRank B (insert x Iᶜ) J : ℝ) - cfgRank B (Iᶜ.erase x) J) := fun J => by
    rw [subRank_eq_cfgRank, subRank_eq_cfgRank, compl_insert, compl_erase]
    have h := card_insert_sub_card_erase x Iᶜ
    linarith
  rw [bern_congr fun J _ => e J, bern_sub, bern_const, marginalGain, grad, expRank, expRank,
    ← bern_sub]

theorem bernoulliAvg_subRank_grad (B : Matrix (Fin n) (Fin n) K) (s b : ℝ) (x : Fin n) :
    B0061.Statements.bernoulliAvg s b (fun I J =>
        (B0061.Statements.subRank B (insert x I) J : ℝ) -
          B0061.Statements.subRank B (I.erase x) J) =
      1 - bern (1 - s) univ (marginalGain B b x) := by
  rw [bernoulliAvg_eq_bern, bern_congr fun I _ => bern_subRank_grad B b x I, bern_sub,
    bern_const, bern_compl s (marginalGain B b x)]

theorem sum_bernoulliAvg_subRank_grad (B : Matrix (Fin n) (Fin n) K) (hn : 0 < n) (s b : ℝ) :
    (∑ x, B0061.Statements.bernoulliAvg s b (fun I J =>
        (B0061.Statements.subRank B (insert x I) J : ℝ) -
          B0061.Statements.subRank B (I.erase x) J)) / n = 1 - meanGain B (1 - s) b := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  simp only [bernoulliAvg_subRank_grad]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, meanGain,
    Fintype.card_fin, sub_div, div_self hn'.ne']

theorem bernoulliAvg_subRank_eq (B : Matrix (Fin n) (Fin n) K) (hn : 0 < n) (a b : ℝ) :
    B0061.Statements.bernoulliAvg a b (fun I J => (B0061.Statements.subRank B I J : ℝ)) / n =
      normExpRank B (1 - a) b - (1 - a) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [bernoulliAvg_subRank, normExpRank, Fintype.card_fin, sub_div, mul_div_assoc,
    div_self hn'.ne', mul_one]

theorem meanGain_kronPow {d : ℕ} (A : Matrix (Fin d) (Fin d) K) (k : ℕ) (s t : ℝ) :
    meanGain (B0061.Statements.kronPow A k) s t = meanGain (wordKron A k) s t := by
  have h1 := hasDerivAt_normExpRank (wordKron A k) s t
  have hf : (fun u => normExpRank (wordKron A k) u t) =
      fun u => normExpRank (B0061.Statements.kronPow A k) u t :=
    funext fun u => kronNormRank_eq_normExpRank A k u t
  rw [hf] at h1
  exact (hasDerivAt_normExpRank (B0061.Statements.kronPow A k) s t).unique h1

end RankGain

section Erasure

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem outputEntropy_erasure {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (C : Matrix (Fin n) (Fin n) (ZMod p)) (S : Finset (Fin n)) :
    outputEntropy (erasureLaw p b) C S =
      bern b univ (fun J => (B0061.Statements.subRank C S J : ℝ)) := by
  rw [← condEntropy_eq_outputEntropy]
  exact condEntropy_erasure hb0 hb1 C S

theorem erasure_value_mean {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (C : Matrix (Fin n) (Fin n) (ZMod p)) (s : ℝ) :
    bern s univ (outputEntropy (erasureLaw p b) C) =
      B0061.Statements.bernoulliAvg s b (fun I J => (B0061.Statements.subRank C I J : ℝ)) := by
  rw [bernoulliAvg_eq_bern]
  exact bern_congr fun S _ => outputEntropy_erasure hb0 hb1 C S

theorem erasure_gain_mean {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (C : Matrix (Fin n) (Fin n) (ZMod p)) (hn : 0 < n) (s : ℝ) :
    (∑ x, bern s univ (grad (outputEntropy (erasureLaw p b) C) x)) / n =
      1 - meanGain C (1 - s) b := by
  rw [← sum_bernoulliAvg_subRank_grad C hn s b]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [bernoulliAvg_eq_bern]
  refine bern_congr fun S _ => ?_
  rw [grad, outputEntropy_erasure hb0 hb1, outputEntropy_erasure hb0 hb1, ← bern_sub]

theorem cor_erasure_complement {d : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod p)) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (k : ℕ) (hN : 0 < d ^ k) (s : ℝ) :
    B0139.Statements.meanConditionalOutputEntropy p A (erasureLaw p b) k s =
      1 - meanGain (wordKron A k) (1 - s) b := by
  rw [meanConditionalOutputEntropy_eq_grad, ← meanGain_kronPow,
    ← erasure_gain_mean hb0 hb1 _ hN, Nat.cast_pow]

theorem meanOutputEntropy_erasure {d : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod p)) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (k : ℕ) (s : ℝ) :
    B0139.Statements.meanOutputEntropy p A (erasureLaw p b) k s =
      B0061.Statements.bernoulliAvg s b
        (fun I J => (B0061.Statements.subRank (B0061.Statements.kronPow A k) I J : ℝ)) /
        (d : ℝ) ^ k :=
  (cor_erasure_means A hb0 hb1 k s).2.1

end Erasure

section Secant

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

theorem meanGain_secant (C : Matrix ι ι K) {U c : ℝ} (hc : 0 < c)
    (hlow : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → min (s + t) 1 - U ≤ normExpRank C s t)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (s + t ≤ 1 - c → 1 - U / c ≤ meanGain C s t) ∧ (1 + c ≤ s + t → meanGain C s t ≤ U / c) := by
  refine ⟨fun hst => ?_, fun hst => ?_⟩
  · have hsc1 : s + c ≤ 1 := by linarith
    have hval := hlow (s + c) t (by linarith) hsc1 ht0 ht1
    rw [min_eq_left (by linarith)] at hval
    have hup : normExpRank C s t ≤ s + t :=
      (normExpRank_le_min C hs0 hs1 ht0 ht1).trans (min_le_left _ _)
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope
      (fun u => normExpRank C u t) (fun u => meanGain C u t) (show s < s + c by linarith)
      (fun x _ => (hasDerivAt_normExpRank C x t).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_normExpRank C x t)
    have hb : meanGain C ξ t ≤ meanGain C s t :=
      meanGain_antitoneOn C ht0 ht1 ⟨hs0, hs1⟩
        ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ hξ.1.le
    have heq : meanGain C ξ t = (normExpRank C (s + c) t - normExpRank C s t) / (s + c - s) :=
      hξeq
    rw [show s + c - s = c by ring] at heq
    have hξ1 : 1 - U / c ≤ meanGain C ξ t := by
      rw [heq, le_div_iff₀ hc, sub_mul, div_mul_cancel₀ U hc.ne']
      linarith
    linarith
  · have hsc0 : 0 ≤ s - c := by linarith
    have hval := hlow (s - c) t hsc0 (by linarith) ht0 ht1
    rw [min_eq_right (by linarith)] at hval
    have hup : normExpRank C s t ≤ 1 :=
      (normExpRank_le_min C hs0 hs1 ht0 ht1).trans (min_le_right _ _)
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope
      (fun u => normExpRank C u t) (fun u => meanGain C u t) (show s - c < s by linarith)
      (fun x _ => (hasDerivAt_normExpRank C x t).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_normExpRank C x t)
    have hb : meanGain C s t ≤ meanGain C ξ t :=
      meanGain_antitoneOn C ht0 ht1
        ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ ⟨hs0, hs1⟩ hξ.2.le
    have heq : meanGain C ξ t = (normExpRank C s t - normExpRank C (s - c) t) / (s - (s - c)) :=
      hξeq
    rw [show s - (s - c) = c by ring] at heq
    have hξ1 : meanGain C ξ t ≤ U / c := by
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) hc.le
    linarith

end Secant

section Threshold

variable {p : ℕ} [Fact p.Prime]

theorem cor_erasure_threshold {d : ℕ} {A : Matrix (Fin d) (Fin d) (ZMod p)} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {c v : ℝ} (hc : 0 < c)
    (hv : 0 < v) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      |B0139.Statements.meanOutputEntropy p A (erasureLaw p b) k s - min s b| ≤ v ∧
        (s ≤ b - c → 1 - v ≤
          B0139.Statements.meanConditionalOutputEntropy p A (erasureLaw p b) k s) ∧
        (b + c ≤ s →
          B0139.Statements.meanConditionalOutputEntropy p A (erasureLaw p b) k s ≤ v) := by
  obtain ⟨k₁, hk₁⟩ := kronNormRank_uniform hA hA' (mul_pos hc hv)
  obtain ⟨k₂, hk₂⟩ := abs_bernoulliAvg_sub_le hA hA' hv
  refine ⟨max k₁ k₂, fun k hk s hs0 hs1 => ?_⟩
  have hN : 0 < d ^ k := pow_pos (pos_of_not_isMonomial hA') k
  have hlow : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      min (s + t) 1 - c * v ≤ normExpRank (wordKron A k) s t := fun s t h1 h2 h3 h4 => by
    have h := (abs_le.mp (hk₁ k (le_of_max_le_left hk) s t h1 h2 h3 h4)).1
    have e : kronNormRank A k s t = normExpRank (wordKron A k) s t := rfl
    linarith
  have hsec := meanGain_secant (wordKron A k) hc hlow (s := 1 - s) (t := b) (by linarith)
    (by linarith) hb0 hb1
  have hcv : c * v / c = v := by rw [mul_comm, mul_div_assoc, div_self hc.ne', mul_one]
  rw [hcv] at hsec
  rw [cor_erasure_complement A hb0 hb1 k hN s, meanOutputEntropy_erasure A hb0 hb1 k s]
  refine ⟨hk₂ k (le_of_max_le_right hk) s b hs0 hs1 hb0 hb1, fun h => ?_, fun h => ?_⟩
  · have := hsec.2 (by linarith)
    linarith
  · have := hsec.1 (by linarith)
    linarith

end Threshold

section Transfer

theorem bernoulliAvg_frozen_entropy {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (c : Finset (Fin n) → Finset (Fin n) → Fin n → K)
    (a b : ℝ) :
    B0061.Statements.bernoulliAvg a b (fun I J => B0139.Statements.entropy
        (Fintype.card K : ℝ) (fun _ : J → K => 1 / (Fintype.card K : ℝ) ^ J.card)
        (fun x => fun i : I => (B *ᵥ fun l => if h : l ∈ J then x ⟨l, h⟩ else c I J l) i)) =
      B0061.Statements.bernoulliAvg a b (fun I J => (B0061.Statements.subRank B I J : ℝ)) := by
  simp only [cor_erasure_entropy]

theorem cor_frozen_gap {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (c : Finset (Fin n) → Finset (Fin n) → Fin n → K)
    {a b U : ℝ}
    (hU : 0 ≤ min a b - B0061.Statements.bernoulliAvg a b
        (fun I J => (B0061.Statements.subRank B I J : ℝ)) / n ∧
      min a b - B0061.Statements.bernoulliAvg a b
        (fun I J => (B0061.Statements.subRank B I J : ℝ)) / n ≤ U) :
    0 ≤ min a b - B0061.Statements.bernoulliAvg a b (fun I J => B0139.Statements.entropy
        (Fintype.card K : ℝ) (fun _ : J → K => 1 / (Fintype.card K : ℝ) ^ J.card)
        (fun x => fun i : I => (B *ᵥ fun l => if h : l ∈ J then x ⟨l, h⟩ else c I J l) i)) / n ∧
      min a b - B0061.Statements.bernoulliAvg a b (fun I J => B0139.Statements.entropy
        (Fintype.card K : ℝ) (fun _ : J → K => 1 / (Fintype.card K : ℝ) ^ J.card)
        (fun x => fun i : I => (B *ᵥ fun l => if h : l ∈ J then x ⟨l, h⟩ else c I J l) i)) / n ≤
        U := by
  rw [bernoulliAvg_frozen_entropy]
  exact hU

theorem cor_erasure_gap {p : ℕ} [Fact p.Prime] {n : ℕ} (C : Matrix (Fin n) (Fin n) (ZMod p))
    (hn : 0 < n) {U : ℝ}
    (hU : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → min a b - B0061.Statements.bernoulliAvg a b
      (fun I J => (B0061.Statements.subRank C I J : ℝ)) / n ≤ U)
    {b s c : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 < c) :
    (0 ≤ min s b - bern s univ (outputEntropy (erasureLaw p b) C) / n ∧
      min s b - bern s univ (outputEntropy (erasureLaw p b) C) / n ≤ U) ∧
    (s ≤ b - c → 1 - U / c ≤ (∑ x, bern s univ (grad (outputEntropy (erasureLaw p b) C) x)) / n) ∧
    (b + c ≤ s → (∑ x, bern s univ (grad (outputEntropy (erasureLaw p b) C) x)) / n ≤ U / c) := by
  have hval := bernoulliAvg_subRank_eq C hn s b
  have hlow : ∀ s' t : ℝ, 0 ≤ s' → s' ≤ 1 → 0 ≤ t → t ≤ 1 →
      min (s' + t) 1 - U ≤ normExpRank C s' t := fun s' t h1 h2 h3 h4 => by
    have h := hU (1 - s') t (by linarith) (by linarith) h3 h4
    rw [bernoulliAvg_subRank_eq C hn, min_eq_min_sub (1 - s') t] at h
    simp only [sub_sub_cancel] at h
    linarith
  have hsec := meanGain_secant C hc hlow (s := 1 - s) (t := b) (by linarith) (by linarith) hb0 hb1
  have hle := normExpRank_le_min C (s := 1 - s) (t := b) (by linarith) (by linarith) hb0 hb1
  rw [erasure_value_mean hb0 hb1, erasure_gain_mean hb0 hb1 C hn]
  refine ⟨⟨?_, hU s b hs0 hs1 hb0 hb1⟩, fun h => ?_, fun h => ?_⟩
  · rw [hval, min_eq_min_sub s b]
    linarith
  · have := hsec.2 (by linarith)
    linarith
  · have := hsec.1 (by linarith)
    linarith

theorem cor_erasure_triangular {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) {L : ℝ}
    (hL : L ≤ a * 2 ^ k - B0061.Statements.bernoulliAvg a a (fun I J =>
      (B0061.Statements.subRank (B0061.Statements.kronPow !![(1 : ZMod 2), 1; 0, 1] k) I J : ℝ))) :
    L / 2 ^ k ≤ min a a - B0139.Statements.meanOutputEntropy 2 !![(1 : ZMod 2), 1; 0, 1]
      (erasureLaw 2 a) k a := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [meanOutputEntropy_erasure _ ha0 ha1 k a, min_self, Nat.cast_ofNat, div_le_iff₀ h2, sub_mul,
    div_mul_cancel₀ _ h2.ne']
  linarith

theorem cor_erasure_triangular_rate {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) {L : ℝ}
    (hL : L ≤ a - B0061.Statements.bernoulliAvg a a (fun I J =>
      (B0061.Statements.subRank (B0061.Statements.kronPow !![(1 : ZMod 2), 1; 0, 1] k) I J : ℝ)) /
        2 ^ k) :
    L ≤ min a a - B0139.Statements.meanOutputEntropy 2 !![(1 : ZMod 2), 1; 0, 1]
      (erasureLaw 2 a) k a := by
  rw [meanOutputEntropy_erasure _ ha0 ha1 k a, min_self, Nat.cast_ofNat]
  exact hL

end Transfer

end P0024Polar
