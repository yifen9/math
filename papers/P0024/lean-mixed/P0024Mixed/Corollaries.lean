module

public import P0024Mixed.Consequences

public section

namespace P0024Mixed

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0157.Statements

universe u

theorem kronProd_eq_of_perm {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hA : ∀ i, IsMonomial (A i)) :
    ∃ (π : Equiv.Perm (Fin (∏ i, d i))) (c : Fin (∏ i, d i) → K), (∀ x, c x ≠ 0) ∧
      ∀ x y, kronProd A x y = if y = π x then c x else 0 := by
  choose σ w hw hAw using fun i => B0034.exists_perm_of_isMonomial (hA i)
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (∏ i, d i)), π =
      (finPiFinEquiv.symm.trans (Equiv.piCongrRight σ)).trans finPiFinEquiv := ⟨_, rfl⟩
  have hπe : ∀ x i, finPiFinEquiv.symm (π x) i = σ i (finPiFinEquiv.symm x i) :=
    fun x i => by
      rw [hπ]
      simp
  refine ⟨π, fun x => ∏ i, w i (finPiFinEquiv.symm x i),
    fun x => Finset.prod_ne_zero_iff.mpr fun i _ => hw i _, fun x y => ?_⟩
  show ∏ i, A i (finPiFinEquiv.symm x i) (finPiFinEquiv.symm y i) = _
  by_cases h : y = π x
  · subst h
    rw [ite_eq_left rfl]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hAw, hπe, ite_eq_left rfl]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, finPiFinEquiv.symm y i ≠ σ i (finPiFinEquiv.symm x i) := by
      by_contra hc
      refine h (finPiFinEquiv.symm.injective (funext fun i => ?_))
      rw [hπe]
      by_contra hi
      exact hc ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hAw, ite_eq_right hi])

theorem isMonomial_of_nonMonomialCount_eq_zero {R : Type u} [Zero R] {k : ℕ} {d : Fin k → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R} (h : nonMonomialCount A = 0) (i : Fin k) :
    IsMonomial (A i) := by
  classical
  unfold nonMonomialCount at h
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at h
  by_contra hi
  exact h.false ⟨i, hi⟩

theorem cor_mixed_monomial {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hm : nonMonomialCount A = 0) (a b : ℝ) :
    bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) =
      a * b * ((∏ i, d i : ℕ) : ℝ) := by
  obtain ⟨π, c, hc, hB⟩ := kronProd_eq_of_perm A (isMonomial_of_nonMonomialCount_eq_zero hm)
  rw [B0061.bernoulliAvg_subRank, B0061.bern_expRank_of_perm π c hc hB, Fintype.card_fin]
  ring

theorem not_isMonomial_zero {K : Type u} [Field K] :
    ¬ IsMonomial (0 : Matrix (Fin 2) (Fin 2) K) := by
  intro h
  obtain ⟨j, hj, -⟩ := h.1 0
  exact hj (Matrix.zero_apply 0 j)

theorem kronProd_zero {K : Type u} [Field K] {k : ℕ} (hk : 1 ≤ k) :
    kronProd (fun _ : Fin k => (0 : Matrix (Fin 2) (Fin 2) K)) = 0 := by
  ext x y
  show ∏ i : Fin k, (0 : Matrix (Fin 2) (Fin 2) K) (finPiFinEquiv.symm x i)
    (finPiFinEquiv.symm y i) = (0 : Matrix _ _ K) x y
  rw [Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) (Matrix.zero_apply _ _)

theorem bernoulliAvg_zero {n : ℕ} (a b : ℝ) :
    bernoulliAvg a b (fun _ _ : Finset (Fin n) => (0 : ℝ)) = 0 := by
  unfold bernoulliAvg
  simp

theorem subRank_zero {K : Type u} [Field K] {n : ℕ} (I J : Finset (Fin n)) :
    subRank (0 : Matrix (Fin n) (Fin n) K) I J = 0 := by
  unfold subRank
  rw [Matrix.submatrix_zero, Pi.zero_apply, Pi.zero_apply, Matrix.rank_zero]

theorem cor_zero_factors {K : Type u} [Field K] {k : ℕ} (hk : 1 ≤ k) (a b : ℝ) :
    bernoulliAvg a b (fun I J =>
        (subRank (kronProd fun _ : Fin k => (0 : Matrix (Fin 2) (Fin 2) K)) I J : ℝ)) = 0 ∧
      nonMonomialCount (fun _ : Fin k => (0 : Matrix (Fin 2) (Fin 2) K)) = k := by
  refine ⟨?_, nonMonomialCount_const not_isMonomial_zero k⟩
  rw [kronProd_zero hk]
  simp only [subRank_zero, Nat.cast_zero]
  exact bernoulliAvg_zero a b

theorem kronProd_transpose {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :
    (kronProd A)ᵀ = kronProd fun i => (A i)ᵀ := by
  ext x y
  rfl

theorem isMonomial_transpose_iff {R : Type u} [Zero R] {n : ℕ} (P : Matrix (Fin n) (Fin n) R) :
    IsMonomial Pᵀ ↔ IsMonomial P :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem nonMonomialCount_transpose {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :
    nonMonomialCount (fun i => (A i)ᵀ) = nonMonomialCount A :=
  Nat.card_congr (Equiv.subtypeEquivRight fun i => not_congr (isMonomial_transpose_iff (A i)))

theorem subRank_transpose {K : Type u} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K)
    (I J : Finset (Fin n)) : subRank Bᵀ J I = subRank B I J := by
  unfold subRank
  rw [← Matrix.transpose_submatrix, Matrix.rank_transpose]

theorem bernoulliAvg_swap {n : ℕ} (a b : ℝ) (f : Finset (Fin n) → Finset (Fin n) → ℝ) :
    bernoulliAvg b a (fun J I => f I J) = bernoulliAvg a b f := by
  unfold bernoulliAvg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  ring

theorem deficit_ge_support {K : Type u} [Field K] {D m₀ : ℕ} (hD : 1 ≤ D) {k : ℕ}
    {d : Fin k → ℕ} (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hm : nonMonomialCount A ≤ m₀) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    a * (1 - b) ^ D ^ m₀ ≤
      a - bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) /
        ((∏ i, d i : ℕ) : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < ((∏ i, d i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (hd i).1)
  have hle : bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) ≤
      (a - a * (1 - b) ^ D ^ m₀) * ((∏ i, d i : ℕ) : ℝ) := by
    refine (B0157.bernoulliAvg_subRank_le_support (kronProd A) ha0 ha1 hb0 hb1).trans ?_
    calc ∑ x, a * (1 - (1 - b) ^ (univ.filter fun y => kronProd A x y ≠ 0).card)
        ≤ ∑ _x : Fin (∏ i, d i), (a - a * (1 - b) ^ D ^ m₀) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 := pow_le_pow_of_le_one (by linarith : (0 : ℝ) ≤ 1 - b) (by linarith)
            (B0157.card_support_kronProd_le hD A (fun i => (hd i).2) hm x)
          have h2 := mul_le_mul_of_nonneg_left h1 ha0
          linarith
      _ = (a - a * (1 - b) ^ D ^ m₀) * ((∏ i, d i : ℕ) : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hE := (div_le_iff₀ hNpos).mpr hle
  linarith

theorem cor_mixed_pair_gap {K : Type u} [Field K] {D m₀ : ℕ} (hD : 1 ≤ D) {k : ℕ}
    {d : Fin k → ℕ} (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hm : nonMonomialCount A ≤ m₀) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    min a b * (1 - max a b) ^ D ^ m₀ ≤
      min a b - bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) /
        ((∏ i, d i : ℕ) : ℝ) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    exact deficit_ge_support hD A hd hm ha0 ha1 hb0 hb1
  · rw [min_eq_right hba, max_eq_left hba]
    have h := deficit_ge_support hD (fun i => (A i)ᵀ) hd
      ((nonMonomialCount_transpose A).trans_le hm) hb0 hb1 ha0 ha1
    rw [← kronProd_transpose] at h
    have e : bernoulliAvg b a (fun I J => (subRank (kronProd A)ᵀ I J : ℝ)) =
        bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) := by
      rw [← bernoulliAvg_swap a b]
      simp only [subRank_transpose]
    rw [e] at h
    exact h

theorem cor_mixed_pair_detects {D : ℕ} {L : ℕ → Type u} [∀ n, Field (L n)] {k : ℕ → ℕ}
    {d : ∀ n, Fin (k n) → ℕ} {A : ∀ n i, Matrix (Fin (d n i)) (Fin (d n i)) (L n)}
    (hd : ∀ n i, 1 ≤ d n i ∧ d n i ≤ D) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1)
    (hT : Tendsto (fun n => bernoulliAvg a b
      (fun I J => (subRank (kronProd (A n)) I J : ℝ)) / ((∏ i, d n i : ℕ) : ℝ)) atTop
      (𝓝 (min a b))) :
    Tendsto (fun n => nonMonomialCount (A n)) atTop atTop := by
  by_contra hM
  rw [tendsto_atTop_atTop] at hM
  push Not at hM
  obtain ⟨m₀, hm₀⟩ := hM
  have hδpos : 0 < min a b * (1 - max a b) ^ (max D 1) ^ m₀ :=
    mul_pos (lt_min ha0 hb0) (pow_pos (by linarith [max_lt ha1 hb1]) _)
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hT _ hδpos
  obtain ⟨n, hn, hnm⟩ := hm₀ n₀
  have hgap := cor_mixed_pair_gap (D := max D 1) (m₀ := m₀) (le_max_right D 1) (A n)
    (fun i => ⟨(hd n i).1, (hd n i).2.trans (le_max_left D 1)⟩) hnm.le ha0.le ha1.le hb0.le
    hb1.le
  have hdist := hn₀ n hn
  rw [Real.dist_eq] at hdist
  have := (abs_lt.mp hdist).1
  linarith

theorem two_pow_le_choose_mul_sqrt (k : ℕ) :
    (2 : ℝ) ^ k ≤ (k.choose (k / 2) : ℝ) * Real.sqrt (2 * k + 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, Nat.zero_div, Nat.choose_self, Nat.cast_one, one_mul]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 * ((0 : ℕ) : ℝ) + 2) := Real.sqrt_le_sqrt (by norm_num)
  · have h := B0157.two_pow_le_two_mul_sqrt_mul_choose hk
    have hm : (4 : ℝ) * ((k + 1) / 2 : ℕ) ≤ 2 * k + 2 := by
      have : 4 * ((k + 1) / 2) ≤ 2 * k + 2 := by omega
      exact_mod_cast this
    have hs : 2 * Real.sqrt ((k + 1) / 2 : ℕ) ≤ Real.sqrt (2 * k + 2) := by
      have hR : (2 * Real.sqrt ((k + 1) / 2 : ℕ)) ^ 2 ≤ (Real.sqrt (2 * k + 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (show (0 : ℝ) ≤ 2 * k + 2 by positivity)]
        have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [h4]
        exact hm
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hR
    have h2 := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (k.choose (k / 2)))
    linarith

theorem cor_choose_half_ge (k : ℕ) :
    (2 : ℝ) ^ k / Real.sqrt (2 * k + 2) ≤ (k.choose (k / 2) : ℝ) := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  exact two_pow_le_choose_mul_sqrt k

theorem cor_triangular_sqrt_two (K : Type u) [Field K] (k : ℕ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    a * (1 - a) / Real.sqrt (2 * k + 2) ≤
      a - bernoulliAvg a a
        (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k := by
  have h1 := prop_triangular_deficit_layer K k a ha0 ha1
  have hc := two_pow_le_choose_mul_sqrt k
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  have hsq : 0 < Real.sqrt (2 * k + 2) := Real.sqrt_pos.mpr (by positivity)
  have hnn : 0 ≤ a * (1 - a) := mul_nonneg ha0 (by linarith)
  have h2 : a * (1 - a) / Real.sqrt (2 * k + 2) ≤
      a * (1 - a) * (k.choose (k / 2) : ℝ) / 2 ^ k := by
    rw [div_le_div_iff₀ hsq hpow]
    have := mul_le_mul_of_nonneg_left hc hnn
    linarith
  have h3 : a * (1 - a) * (k.choose (k / 2) : ℝ) / 2 ^ k ≤
      a - bernoulliAvg a a
        (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k := by
    rw [div_le_iff₀ hpow, sub_mul, div_mul_cancel₀ _ hpow.ne']
    linarith
  exact h2.trans h3

theorem centralBinom_sq_mul_le (n : ℕ) : n.centralBinom ^ 2 * (n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have hp : 4 * (n + 1) ^ 3 = (2 * n + 1) ^ 2 * (n + 2) + (3 * n + 2) := by ring
    have key : (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (n + 1 + 1)) ≤
        (n + 1) ^ 2 * 16 ^ (n + 1) := by
      calc (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (n + 1 + 1))
          = ((n + 1) * (n + 1).centralBinom) ^ 2 * (n + 2) := by ring
        _ = 4 * n.centralBinom ^ 2 * ((2 * n + 1) ^ 2 * (n + 2)) := by rw [h]; ring
        _ ≤ 4 * n.centralBinom ^ 2 * (4 * (n + 1) ^ 3) :=
            Nat.mul_le_mul_left _ (by rw [hp]; exact Nat.le_add_right _ _)
        _ = 16 * (n + 1) ^ 2 * (n.centralBinom ^ 2 * (n + 1)) := by ring
        _ ≤ 16 * (n + 1) ^ 2 * 16 ^ n := Nat.mul_le_mul_left _ ih
        _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

theorem bernoulliAvg_subRank_zero_left {K : Type u} [Field K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (b : ℝ) :
    bernoulliAvg 0 b (fun I J => (subRank B I J : ℝ)) = 0 := by
  have h : ∀ J, subRank B ∅ J = 0 := fun J =>
    Nat.le_zero.mp ((B0061.subRank_le_card_left B ∅ J).trans_eq Finset.card_empty)
  rw [B0061.bernoulliAvg_eq_bern, B0061.bern_zero]
  simp only [h, Nat.cast_zero, B0061.bern_const]

theorem bernoulliAvg_subRank_zero_right {K : Type u} [Field K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (a : ℝ) :
    bernoulliAvg a 0 (fun I J => (subRank B I J : ℝ)) = 0 := by
  have h : ∀ I, subRank B I ∅ = 0 := fun I =>
    Nat.le_zero.mp ((B0061.subRank_le_card_right B I ∅).trans_eq Finset.card_empty)
  rw [B0061.bernoulliAvg_eq_bern]
  simp only [B0061.bern_zero, h, Nat.cast_zero, B0061.bern_const]

theorem subRank_univ_left {K : Type u} [Field K] {n : ℕ} {B : Matrix (Fin n) (Fin n) K}
    (hB : IsUnit B) (J : Finset (Fin n)) : subRank B univ J = J.card := by
  have h := B0061.subRank_add_card_compl B univ J
  rw [Finset.compl_univ, Finset.card_empty, add_zero, B0061.cfgRank_empty_left hB] at h
  exact h

theorem subRank_univ_right {K : Type u} [Field K] {n : ℕ} {B : Matrix (Fin n) (Fin n) K}
    (hB : IsUnit B) (I : Finset (Fin n)) : subRank B I univ = I.card := by
  rw [← subRank_transpose]
  exact subRank_univ_left ((Matrix.isUnit_transpose B).mpr hB) I

theorem bernoulliAvg_subRank_one_left {K : Type u} [Field K] {n : ℕ}
    {B : Matrix (Fin n) (Fin n) K} (hB : IsUnit B) (b : ℝ) :
    bernoulliAvg 1 b (fun I J => (subRank B I J : ℝ)) = b * n := by
  rw [B0061.bernoulliAvg_eq_bern, B0061.bern_one]
  simp only [subRank_univ_left hB]
  rw [B0061.bern_card, Finset.card_univ, Fintype.card_fin]

theorem bernoulliAvg_subRank_one_right {K : Type u} [Field K] {n : ℕ}
    {B : Matrix (Fin n) (Fin n) K} (hB : IsUnit B) (a : ℝ) :
    bernoulliAvg a 1 (fun I J => (subRank B I J : ℝ)) = a * n := by
  rw [B0061.bernoulliAvg_eq_bern]
  simp only [B0061.bern_one, subRank_univ_right hB]
  rw [B0061.bern_card, Finset.card_univ, Fintype.card_fin]

theorem kronProd_isUnit {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K} (hA : ∀ i, IsUnit (A i)) :
    IsUnit (kronProd A) := by
  rw [B0157.kronProd_eq_submatrix, Matrix.isUnit_submatrix_equiv]
  exact B0157.kronFamily_isUnit hA

theorem cor_mixed_endpoints {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i) (hA : ∀ i, IsUnit (A i))
    (a b : ℝ) :
    bernoulliAvg 0 b (fun I J => (subRank (kronProd A) I J : ℝ)) / ((∏ i, d i : ℕ) : ℝ) = 0 ∧
      bernoulliAvg a 0 (fun I J => (subRank (kronProd A) I J : ℝ)) /
        ((∏ i, d i : ℕ) : ℝ) = 0 ∧
      bernoulliAvg 1 b (fun I J => (subRank (kronProd A) I J : ℝ)) /
        ((∏ i, d i : ℕ) : ℝ) = b ∧
      bernoulliAvg a 1 (fun I J => (subRank (kronProd A) I J : ℝ)) /
        ((∏ i, d i : ℕ) : ℝ) = a := by
  have hN : ((∏ i, d i : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ => hd i).ne'
  refine ⟨by rw [bernoulliAvg_subRank_zero_left, zero_div],
    by rw [bernoulliAvg_subRank_zero_right, zero_div], ?_, ?_⟩
  · rw [bernoulliAvg_subRank_one_left (kronProd_isUnit hA), mul_div_assoc, div_self hN, mul_one]
  · rw [bernoulliAvg_subRank_one_right (kronProd_isUnit hA), mul_div_assoc, div_self hN,
      mul_one]

end P0024Mixed
