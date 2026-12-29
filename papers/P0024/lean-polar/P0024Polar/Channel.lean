module

public import P0024Polar.Erasure
public import P0024Polar.Layers
public import P0024Polar.Marginal

@[expose] public section

namespace P0024Polar

open Finset Real Matrix B0061 B0139

section Law

variable {p : ℕ} [Fact p.Prime]

noncomputable def erasureLaw (p : ℕ) (b : ℝ) (ω : ZMod p × Option (ZMod p)) : ℝ :=
  if ω.2 = none then b / p else if ω.2 = some ω.1 then (1 - b) / p else 0

theorem natCast_prime_ne_zero : (p : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

omit [Fact p.Prime] in
theorem erasureLaw_none (b : ℝ) (u : ZMod p) : erasureLaw p b (u, none) = b / p :=
  ite_eq_left rfl

omit [Fact p.Prime] in
theorem erasureLaw_some (b : ℝ) (u v : ZMod p) :
    erasureLaw p b (u, some v) = if u = v then (1 - b) / p else 0 := by
  by_cases h : u = v
  · subst h
    simp [erasureLaw]
  · simp [erasureLaw, h, Ne.symm h]

theorem marginalLaw_none (b : ℝ) : marginalLaw (erasureLaw p b) none = b := by
  have hp := natCast_prime_ne_zero (p := p)
  unfold marginalLaw
  rw [sum_congr rfl fun u _ => erasureLaw_none b u, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hp]

theorem marginalLaw_some (b : ℝ) (v : ZMod p) :
    marginalLaw (erasureLaw p b) (some v) = (1 - b) / p := by
  unfold marginalLaw
  rw [sum_congr rfl fun u _ => erasureLaw_some b u v, sum_ite_eq', ite_eq_left (mem_univ v)]

theorem isProbability_erasureLaw {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    B0139.Statements.IsProbability (erasureLaw p b) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨fun ω => ?_, ?_⟩
  · unfold erasureLaw
    split_ifs
    · exact div_nonneg hb0 hp0.le
    · exact div_nonneg (sub_nonneg.2 hb1) hp0.le
    · exact le_rfl
  · have h := marginalLaw_none (p := p) b
    have h' := fun v => marginalLaw_some (p := p) b v
    unfold marginalLaw at h h'
    rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_option, h]
    simp only [h', sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp0.ne']
    ring

theorem conditionalLaw_none {b : ℝ} (hb : b ≠ 0) (u : ZMod p) :
    conditionalLaw (erasureLaw p b) none u = 1 / p := by
  rw [conditionalLaw, marginalLaw_none, erasureLaw_none, div_div, mul_comm, ← div_div,
    div_self hb]

theorem conditionalLaw_some {b : ℝ} (hb : 1 - b ≠ 0) (v u : ZMod p) :
    conditionalLaw (erasureLaw p b) (some v) u = if u = v then 1 else 0 := by
  have hne : (1 - b) / p ≠ 0 := div_ne_zero hb natCast_prime_ne_zero
  rw [conditionalLaw, marginalLaw_some, erasureLaw_some]
  by_cases h : u = v
  · rw [ite_eq_left h, ite_eq_left h, div_self hne]
  · rw [ite_eq_right h, ite_eq_right h, zero_div]

end Law

section Fibre

variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem prodLaw_conditional {b : ℝ} (δ : Fin N → Option (ZMod p))
    (hpos : ∀ j, marginalLaw (erasureLaw p b) (δ j) ≠ 0) (x : Fin N → ZMod p) :
    prodLaw (fun j => conditionalLaw (erasureLaw p b) (δ j)) x =
      ∏ j, (if δ j = none then 1 / (p : ℝ) else if x j = (δ j).getD 0 then 1 else 0) := by
  simp only [prodLaw]
  refine prod_congr rfl fun j _ => ?_
  have h := hpos j
  cases hδ : δ j with
  | none =>
    rw [hδ, marginalLaw_none] at h
    rw [conditionalLaw_none h]
    simp
  | some v =>
    rw [hδ, marginalLaw_some] at h
    rw [conditionalLaw_some (div_ne_zero_iff.1 h).1]
    simp

theorem law_extend {b : ℝ} (δ : Fin N → Option (ZMod p))
    (hpos : ∀ j, marginalLaw (erasureLaw p b) (δ j) ≠ 0) (x : Fin N → ZMod p) :
    law (fun _ : ↥(univ.filter fun j => δ j = none) → ZMod p =>
        1 / (Fintype.card (ZMod p) : ℝ) ^ (univ.filter fun j => δ j = none).card)
      (fun u l => if h : l ∈ univ.filter (fun j => δ j = none) then u ⟨l, h⟩ else (δ l).getD 0)
      x = prodLaw (fun j => conditionalLaw (erasureLaw p b) (δ j)) x := by
  have hmem : ∀ l, l ∈ univ.filter (fun j => δ j = none) ↔ δ l = none := fun l => by simp
  rw [prodLaw_conditional δ hpos, ZMod.card]
  unfold law
  by_cases hc : ∀ j, δ j ≠ none → x j = (δ j).getD 0
  · have hf : univ.filter (fun u : ↥(univ.filter fun j => δ j = none) → ZMod p =>
        (fun l => if h : l ∈ univ.filter (fun j => δ j = none) then u ⟨l, h⟩ else
          (δ l).getD 0) = x) = {fun j : ↥(univ.filter fun j => δ j = none) => x j} := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro rfl
        funext j
        simp only [dite_eq_left ((hmem j).1 j.2)]
      · rintro rfl
        funext l
        by_cases hl : δ l = none
        · simp only [dite_eq_left hl]
        · simp only [dite_eq_right hl, hc l hl]
    rw [hf, sum_singleton, prod_congr rfl fun j _ => (show (if δ j = none then 1 / (p : ℝ) else
      if x j = (δ j).getD 0 then 1 else 0) = if δ j = none then 1 / (p : ℝ) else 1 by
        by_cases hj : δ j = none
        · rw [ite_eq_left hj, ite_eq_left hj]
        · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_left (hc j hj)]), prod_ite, prod_const,
      prod_const_one, mul_one, _root_.one_div_pow]
  · push Not at hc
    obtain ⟨j, hj, hx⟩ := hc
    have hf : univ.filter (fun u : ↥(univ.filter fun j => δ j = none) → ZMod p =>
        (fun l => if h : l ∈ univ.filter (fun j => δ j = none) then u ⟨l, h⟩ else
          (δ l).getD 0) = x) = ∅ := by
      refine filter_eq_empty_iff.2 fun u _ hu => hx ?_
      rw [← hu]
      simp only [dite_eq_right fun h => hj ((hmem j).1 h)]
    rw [hf, sum_empty]
    refine (prod_eq_zero (mem_univ j) ?_).symm
    rw [ite_eq_right hj, ite_eq_right hx]

end Fibre

section Rank

variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem entropyNats_conditional {b : ℝ} (C : Matrix (Fin N) (Fin N) (ZMod p))
    (S : Finset (Fin N)) (δ : Fin N → Option (ZMod p))
    (hpos : ∀ j, marginalLaw (erasureLaw p b) (δ j) ≠ 0) :
    entropyNats (prodLaw fun j => conditionalLaw (erasureLaw p b) (δ j))
        (fun x => fun i : S => (C *ᵥ x) i) =
      B0061.Statements.subRank C S (univ.filter fun j => δ j = none) * Real.log p := by
  have h := entropyNats_comp_eq
    (fun _ : ↥(univ.filter fun j => δ j = none) → ZMod p =>
      1 / (Fintype.card (ZMod p) : ℝ) ^ (univ.filter fun j => δ j = none).card)
    (fun u l => if h : l ∈ univ.filter (fun j => δ j = none) then u ⟨l, h⟩ else (δ l).getD 0)
    _ (law_extend δ hpos) (fun x => fun i : S => (C *ᵥ x) i)
  have h2 := cor_erasure_entropy C S (univ.filter fun j => δ j = none) (fun l => (δ l).getD 0)
  have hl : 0 < Real.log (Fintype.card (ZMod p) : ℝ) := by
    rw [ZMod.card]
    exact log_prime_pos
  rw [entropy_eq_entropyNats, div_eq_iff hl.ne'] at h2
  rw [← h]
  calc _ = (B0061.Statements.subRank C S (univ.filter fun j => δ j = none) : ℝ) *
        Real.log (Fintype.card (ZMod p) : ℝ) := h2
    _ = _ := by rw [ZMod.card]

theorem sum_option_weight (b : ℝ) (J : Finset (Fin N)) (j : Fin N) :
    ∑ o : Option (ZMod p), (if (o = none ↔ j ∈ J) then marginalLaw (erasureLaw p b) o else 0) =
      if j ∈ J then b else 1 - b := by
  have hp := natCast_prime_ne_zero (p := p)
  rw [Fintype.sum_option]
  by_cases hj : j ∈ J
  · have e : ∀ v : ZMod p, (if ((some v : Option (ZMod p)) = none ↔ j ∈ J) then
        marginalLaw (erasureLaw p b) (some v) else 0) = 0 :=
      fun v => ite_eq_right (by simp [hj])
    have h1 : ((none : Option (ZMod p)) = none ↔ j ∈ J) := by simp [hj]
    rw [sum_congr rfl fun v _ => e v, sum_const_zero, add_zero, ite_eq_left h1, ite_eq_left hj,
      marginalLaw_none]
  · have e : ∀ v : ZMod p, (if ((some v : Option (ZMod p)) = none ↔ j ∈ J) then
        marginalLaw (erasureLaw p b) (some v) else 0) = (1 - b) / p :=
      fun v => by rw [ite_eq_left (iff_of_false (Option.some_ne_none v) hj), marginalLaw_some]
    have h1 : ¬((none : Option (ZMod p)) = none ↔ j ∈ J) := by simp [hj]
    rw [sum_congr rfl fun v _ => e v, ite_eq_right h1, zero_add, ite_eq_right hj, sum_const,
      card_univ, ZMod.card, nsmul_eq_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hp]

theorem sum_weight_erased (b : ℝ) (F : Finset (Fin N) → ℝ) :
    ∑ δ : Fin N → Option (ZMod p),
        (∏ j, marginalLaw (erasureLaw p b) (δ j)) * F (univ.filter fun j => δ j = none) =
      bern b univ F := by
  rw [← sum_fiberwise univ (fun δ : Fin N → Option (ZMod p) => univ.filter fun j => δ j = none),
    bern, powerset_univ]
  refine sum_congr rfl fun J _ => ?_
  have key : ∀ δ : Fin N → Option (ZMod p),
      (if (univ.filter fun j => δ j = none) = J then ∏ j, marginalLaw (erasureLaw p b) (δ j)
        else 0) =
      ∏ j, (if (δ j = none ↔ j ∈ J) then marginalLaw (erasureLaw p b) (δ j) else 0) := by
    intro δ
    by_cases h : (univ.filter fun j => δ j = none) = J
    · have hj : ∀ j, (δ j = none ↔ j ∈ J) := fun j => by
        rw [← h]
        simp
      rw [ite_eq_left h]
      exact (prod_congr rfl fun j _ => ite_eq_left (hj j)).symm
    · have hj : ∃ j, ¬(δ j = none ↔ j ∈ J) := by
        by_contra hc
        push Not at hc
        exact h (Finset.ext fun j => by
          rw [mem_filter]
          simp only [mem_univ, true_and]
          exact hc j)
      obtain ⟨j, hj⟩ := hj
      rw [ite_eq_right h]
      exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm
  have hsum : ∑ δ ∈ univ.filter (fun δ : Fin N → Option (ZMod p) =>
      (univ.filter fun j => δ j = none) = J),
        (∏ j, marginalLaw (erasureLaw p b) (δ j)) * F (univ.filter fun j => δ j = none) =
      F J * ∑ δ : Fin N → Option (ZMod p),
        ∏ j, (if (δ j = none ↔ j ∈ J) then marginalLaw (erasureLaw p b) (δ j) else 0) := by
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun δ _ => ?_
    rw [← key δ]
    by_cases h : (univ.filter fun j => δ j = none) = J
    · rw [ite_eq_left h, ite_eq_left h, h, mul_comm]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [hsum, sum_prod_apply (fun j o => if (o = none ↔ j ∈ J) then
      marginalLaw (erasureLaw p b) o else 0)]
  simp only [sum_option_weight]
  rw [prod_ite, prod_const, prod_const, card_univ, Fintype.card_fin, mul_comm (F J)]
  have h1 : (univ.filter fun j : Fin N => j ∈ J) = J := by
    ext j
    simp
  have h2 : (univ.filter fun j : Fin N => j ∉ J) = Jᶜ := by
    ext j
    simp
  rw [h1, h2, card_compl, Fintype.card_fin]

end Rank

section Means

variable {p : ℕ} [Fact p.Prime]

theorem condEntropy_erasure {N : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (C : Matrix (Fin N) (Fin N) (ZMod p)) (S : Finset (Fin N)) :
    B0139.Statements.condEntropy p
        (fun ω : Fin N → ZMod p × Option (ZMod p) => ∏ x, erasureLaw p b (ω x))
        (fun ω => fun x : S => (C *ᵥ fun y => (ω y).1) x) (fun ω => fun y => (ω y).2) =
      bern b univ (fun J => (B0061.Statements.subRank C S J : ℝ)) := by
  have hρ : IsLaw (erasureLaw p b) := isProbability_erasureLaw hb0 hb1
  have hl := log_prime_pos (p := p)
  rw [B0139.Statements.condEntropy, entropy_eq_entropyNats, entropy_eq_entropyNats, ← sub_div,
    show (fun ω : Fin N → ZMod p × Option (ZMod p) => ∏ x, erasureLaw p b (ω x)) =
      prodLaw fun _ => erasureLaw p b from rfl,
    entropyNats_pair_prodLaw hρ (fun x => fun i : S => (C *ᵥ x) i), div_eq_iff hl.ne',
    ← sum_weight_erased (p := p), sum_mul]
  refine sum_congr rfl fun δ _ => ?_
  by_cases hw : ∏ j, marginalLaw (erasureLaw p b) (δ j) = 0
  · simp only [hw, zero_mul]
  · have hpos : ∀ j, marginalLaw (erasureLaw p b) (δ j) ≠ 0 :=
      fun j => (prod_ne_zero_iff.1 hw) j (mem_univ j)
    rw [entropyNats_conditional C S δ hpos, mul_assoc]

theorem erasure_entropy_rate {b : ℝ} (hb0 : 0 ≤ b) :
    B0139.Statements.condEntropy p (erasureLaw p b) Prod.fst Prod.snd = b := by
  have hp := natCast_prime_ne_zero (p := p)
  have hl := log_prime_pos (p := p)
  rw [condEntropy_fst_snd, sourceEntropy, div_eq_iff hl.ne']
  have hid : entropyNats (erasureLaw p b) id =
      ∑ ω : ZMod p × Option (ZMod p), Real.negMulLog (erasureLaw p b ω) :=
    sum_congr rfl fun ω _ => congrArg Real.negMulLog (law_id (erasureLaw p b) ω)
  have hsnd : entropyNats (erasureLaw p b) Prod.snd =
      ∑ o : Option (ZMod p), Real.negMulLog (marginalLaw (erasureLaw p b) o) :=
    sum_congr rfl fun o _ => by rw [law_snd_eq_marginalLaw]
  have hrow : ∀ x : ZMod p, ∑ o : Option (ZMod p), Real.negMulLog (erasureLaw p b (x, o)) =
      Real.negMulLog (b / p) + Real.negMulLog ((1 - b) / p) := by
    intro x
    rw [Fintype.sum_option, erasureLaw_none]
    simp only [erasureLaw_some, apply_ite Real.negMulLog, Real.negMulLog_zero]
    rw [sum_ite_eq, ite_eq_left (mem_univ x)]
  rw [hid, hsnd, Fintype.sum_prod_type, Fintype.sum_option, marginalLaw_none]
  simp only [hrow, marginalLaw_some, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rcases hb0.eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · simp only [Real.negMulLog]
    rw [Real.log_div h0.ne' hp]
    field_simp
    ring

theorem meanConditionalOutputEntropy_eq_grad {d : ℕ} {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (A : Matrix (Fin d) (Fin d) (ZMod p)) (μ : ZMod p × 𝒴 → ℝ) (k : ℕ) (s : ℝ) :
    B0139.Statements.meanConditionalOutputEntropy p A μ k s =
      (∑ x, bern s univ (grad (outputEntropy μ (B0061.Statements.kronPow A k)) x)) /
        (d : ℝ) ^ k := by
  unfold B0139.Statements.meanConditionalOutputEntropy bern
  congr 1
  simp only [powerset_univ, card_univ, Fintype.card_fin]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [show (fun ω : Fin (d ^ k) → ZMod p × 𝒴 => ∏ x, μ (ω x)) = prodLaw fun _ => μ from rfl,
    condEntropy_eq_grad]
  rfl

theorem cor_erasure_means {d : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod p)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (k : ℕ) (s : ℝ) :
    B0139.Statements.condEntropy p (erasureLaw p b) Prod.fst Prod.snd = b ∧
    B0139.Statements.meanOutputEntropy p A (erasureLaw p b) k s =
      B0061.Statements.bernoulliAvg s b
        (fun I J => (B0061.Statements.subRank (B0061.Statements.kronPow A k) I J : ℝ)) /
        (d : ℝ) ^ k ∧
    B0139.Statements.meanConditionalOutputEntropy p A (erasureLaw p b) k s =
      (∑ x, B0061.Statements.bernoulliAvg s b (fun I J =>
        (B0061.Statements.subRank (B0061.Statements.kronPow A k) (insert x I) J : ℝ) -
          B0061.Statements.subRank (B0061.Statements.kronPow A k) (I.erase x) J)) /
        (d : ℝ) ^ k := by
  have hO : ∀ S, outputEntropy (erasureLaw p b) (B0061.Statements.kronPow A k) S =
      bern b univ (fun J => (B0061.Statements.subRank (B0061.Statements.kronPow A k) S J : ℝ)) :=
    fun S => by
      rw [← condEntropy_eq_outputEntropy]
      exact condEntropy_erasure hb0 hb1 _ S
  refine ⟨erasure_entropy_rate hb0, ?_, ?_⟩
  · rw [meanOutputEntropy_eq_bern, bernoulliAvg_eq_bern]
    congr 1
    congr 1
    funext S
    exact hO S
  · rw [meanConditionalOutputEntropy_eq_grad]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [bernoulliAvg_eq_bern]
    congr 1
    funext S
    rw [grad, hO, hO, ← bern_sub]

end Means

end P0024Polar
