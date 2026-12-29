module

public import P0057Exact.Exchange
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace P0057Exact

open Finset Matrix B0173 B0118
open scoped ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

theorem cor_cuts_noFields (L : Finset (Fin n)) (α β : Fin 0 → ℝ)
    (w : Matrix (Fin n) (Fin n) ℝ) (ε t : ℝ) (ht : 0 ≤ t) :
    HasSimultaneousSparsifier L α β w ε t :=
  ⟨0, fun _ _ => le_rfl, fun _ _ _ => rfl, by rw [supportCount_zero, Nat.cast_zero]; exact ht,
    fun ν => ν.elim0⟩

theorem cor_valued {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef) (hr : P.rank = 1)
    {M : TwoQubitMatrix} (hM : M = P ⊗ₖ diagonal ![1, 2] ∨ M = diagonal ![1, 2] ⊗ₖ P)
    (hn : 2 ≤ n) :
    nonRedundancyNumber M n = n ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 3 / 5 →
      n / 2 * ⌈(3 - 5 * ε) / (3 - ε) * (n - n / 2 : ℕ)⌉₊ ≤ sparsificationNumber M n ε) ∧
    (∀ ε : ℝ, 3 / 5 ≤ ε → ε < 1 → sparsificationNumber M n ε = n) := by
  obtain ⟨h1, h2, h3⟩ := cor_valuedExample hP hr hM hn
  exact ⟨h1, fun ε hε hε' => (h2 ε hε hε').2, h3⟩

theorem mul_le_div_two_mul_sub (hn : 5 ≤ n) : 6 * n ^ 2 ≤ 25 * (n / 2) * (n - n / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have e1 : 2 * k / 2 = k := by omega
    have e2 : 2 * k - k = k := by omega
    rw [e1, e2]
    nlinarith
  · have e1 : (2 * k + 1) / 2 = k := by omega
    have e2 : 2 * k + 1 - k = k + 1 := by omega
    have hk : 2 ≤ k := by omega
    rw [e1, e2]
    nlinarith

theorem cor_productSeparation {P B : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef)
    (hr : P.rank = 1) (hB : B.PosDef) {M : TwoQubitMatrix} (hM : M = P ⊗ₖ B ∨ M = B ⊗ₖ P)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < threshold (conditionNumber B)) (hn : 2 ≤ n) :
    6 * supportFraction B ε / 25 * n * nonRedundancyNumber M n ≤ sparsificationNumber M n ε := by
  have ha : 0 < minEigenvalue B := minEigenvalue_pos hB
  have hab : minEigenvalue B ≤ maxEigenvalue B := minEigenvalue_le_maxEigenvalue hB.1
  have hb : 0 < maxEigenvalue B := ha.trans_le hab
  have hf : 0 < (1 - ε) * maxEigenvalue B ^ 2 - (1 + ε) * minEigenvalue B ^ 2 := by
    rw [conditionNumber, lt_threshold_iff ha] at hε
    exact hε
  have hε1 : ε < 1 := by
    by_contra hc
    have h1 : (1 - ε) * maxEigenvalue B ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 < (1 + ε) * minEigenvalue B ^ 2 := mul_pos (by linarith) (pow_pos ha 2)
    linarith
  obtain ⟨-, -, -, h4⟩ := exactSizes n ε hε0 hε1
  obtain ⟨-, -, h6⟩ := h4 hn
  have h := h6 M P B hP hr hB hM
  simp only at h
  obtain ⟨hN, hnS, -, hrow⟩ := h
  have hrow' := hrow hf
  rw [hN]
  have hc0 : 0 < supportFraction B ε := by
    simp only [supportFraction]
    have : 0 ≤ 2 * ε * minEigenvalue B * maxEigenvalue B :=
      mul_nonneg (mul_nonneg (by linarith) ha.le) hb.le
    exact div_pos hf (by linarith)
  have hc1 : supportFraction B ε ≤ 1 := by
    simp only [supportFraction]
    have : 0 ≤ 2 * ε * minEigenvalue B * maxEigenvalue B :=
      mul_nonneg (mul_nonneg (by linarith) ha.le) hb.le
    rw [div_le_one (by linarith)]
    linarith
  have hnS' : (n : ℝ) ≤ sparsificationNumber M n ε := by exact_mod_cast hnS
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases h5 : 5 ≤ n
  · have h1 := (Nat.cast_le (α := ℝ)).2 hrow'
    rw [Nat.cast_mul] at h1
    have hceil : supportFraction B ε * ((n - n / 2 : ℕ) : ℝ) ≤
        (⌈supportFraction B ε * ((n - n / 2 : ℕ) : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hpq := (Nat.cast_le (α := ℝ)).2 (mul_le_div_two_mul_sub h5)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hpq
    have h3 := mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg (α := ℝ) (n / 2))
    have h7 := mul_le_mul_of_nonneg_left hpq hc0.le
    nlinarith
  · have hn4 : (n : ℝ) ≤ 4 := by exact_mod_cast (by omega : n ≤ 4)
    have hcn : supportFraction B ε * n ≤ 4 := by nlinarith
    have h8 := mul_le_mul_of_nonneg_right hcn hn0
    nlinarith

def stepWeight (v : ℕ → Fin n) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if v k = v (k + 1) then 0 else edgeWeight (v k) (v (k + 1))

def pathWeight (v : ℕ → Fin n) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k ∈ range t, stepWeight v k i j

theorem isWeight_stepWeight (v : ℕ → Fin n) (k : ℕ) : IsWeight (stepWeight v k) := by
  unfold stepWeight
  split_ifs with h
  · exact ⟨transpose_zero, fun _ => rfl, fun _ _ => le_rfl⟩
  · exact isWeight_edgeWeight h

theorem isWeight_pathWeight (v : ℕ → Fin n) (t : ℕ) : IsWeight (pathWeight v t) := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext i j
    simp only [transpose_apply, pathWeight]
    exact sum_congr rfl fun k _ => (isWeight_stepWeight v k).1.apply i j
  · exact sum_eq_zero fun k _ => (isWeight_stepWeight v k).2.1 i
  · exact sum_nonneg fun k _ => (isWeight_stepWeight v k).2.2 i j

theorem weightedPairSum_stepWeight (v : ℕ → Fin n) (k : ℕ) {d : Fin n → Fin n → ℝ}
    (hd : ∀ i j, d i j = d j i) (hd0 : ∀ i, d i i = 0) :
    B0167.weightedPairSum (stepWeight v k) d = 2 * d (v k) (v (k + 1)) := by
  unfold stepWeight
  split_ifs with h
  · rw [← h, hd0]
    unfold B0167.weightedPairSum
    simp
  · exact weightedPairSum_edgeWeight h d (hd _ _).symm

theorem weightedPairSum_pathWeight (v : ℕ → Fin n) (t : ℕ) (d : Fin n → Fin n → ℝ) :
    B0167.weightedPairSum (pathWeight v t) d =
      ∑ k ∈ range t, B0167.weightedPairSum (stepWeight v k) d := by
  simp only [B0167.weightedPairSum, pathWeight, sum_mul]
  calc ∑ i, ∑ j, ∑ k ∈ range t, stepWeight v k i j * d i j
      = ∑ i, ∑ k ∈ range t, ∑ j, stepWeight v k i j * d i j :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range t, ∑ i, ∑ j, stepWeight v k i j * d i j := sum_comm

theorem pairSum_pathWeight (v : ℕ → Fin n) (t : ℕ) {d : Fin n → Fin n → ℝ}
    (hd : ∀ i j, d i j = d j i) (hd0 : ∀ i, d i i = 0) :
    ∑ i, ∑ j, (if i < j then pathWeight v t i j * d i j else 0) =
      ∑ k ∈ range t, d (v k) (v (k + 1)) := by
  rw [sum_lt_eq_half (isWeight_pathWeight v t) hd]
  change B0167.weightedPairSum (pathWeight v t) d / 2 = _
  rw [weightedPairSum_pathWeight,
    sum_congr rfl fun k _ => weightedPairSum_stepWeight v k hd hd0, ← mul_sum]
  ring

theorem cor_linearWalk {K : ℝ} (hK : 1 ≤ K) {a : ℝ} (ha : 0 < a) {s : Fin n → ℝ}
    (hs : ∀ i, a ≤ s i ∧ s i ≤ a * K) (ψ : (Fin n → Fin 2) → ℂ) (v : ℕ → Fin n) {t : ℕ}
    (ht : 1 ≤ t) :
    biasedEnergy s ψ (v 0) (v t) ≤ 146 * 2 ^ ⌈16 * K ^ 2 * Real.log K⌉₊ * K ^ 4 * t *
      ∑ i ∈ range t, biasedEnergy s ψ (v i) (v (i + 1)) := by
  have hS : 0 ≤ ∑ i ∈ range t, biasedEnergy s ψ (v i) (v (i + 1)) :=
    sum_nonneg fun i _ => biasedEnergy_nonneg s ψ _ _
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
  by_cases hxy : v 0 = v t
  · rw [hxy, biasedEnergy_self]
    exact mul_nonneg (by positivity) hS
  · have hdsym : ∀ i j, biasedEnergy s ψ i j = biasedEnergy s ψ j i :=
      fun i j => (biasedEnergy_comm s ψ i j).symm
    have h := cor_oneEdge hK ha hs ψ (isWeight_pathWeight v t) hxy (inv_nonneg.2 ht0.le)
      fun f => by
        have e : ∑ i, ∑ j, (if i < j then pathWeight v t i j * (f i - f j) ^ 2 else 0) =
            ∑ k ∈ range t, (f (v k) - f (v (k + 1))) ^ 2 :=
          pairSum_pathWeight v t (d := fun i j => (f i - f j) ^ 2)
            (fun i j => by show (f i - f j) ^ 2 = (f j - f i) ^ 2; ring)
            (fun i => by show (f i - f i) ^ 2 = 0; ring)
        rw [e, inv_mul_le_iff₀ ht0]
        have e2 : f (v 0) - f (v t) = ∑ k ∈ range t, (f (v k) - f (v (k + 1))) :=
          (sum_range_sub' (fun k => f (v k)) t).symm
        rw [e2]
        have h2 : (∑ k ∈ range t, (f (v k) - f (v (k + 1)))) ^ 2 ≤
            (range t).card * ∑ k ∈ range t, (f (v k) - f (v (k + 1))) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
        rw [card_range] at h2
        exact h2
    rw [pairSum_pathWeight v t hdsym (biasedEnergy_self s ψ), inv_mul_le_iff₀ ht0] at h
    calc _ ≤ _ := h
      _ = _ := by ring

def holeConfiguration (k : Fin n) : Fin n → Fin 2 := fun x => if x = k then 0 else 1

def holeState (k : Fin n) : (Fin n → Fin 2) → ℂ :=
  fun c => if c = holeConfiguration k then 1 else 0

theorem biasedEnergy_holeState_left (s : Fin n → ℝ) {i k : Fin n} (hik : i ≠ k) :
    biasedEnergy s (holeState k) i k = s i ^ 2 := by
  have hci : holeConfiguration k i = 1 := by simp [holeConfiguration, hik]
  have hck : holeConfiguration k k = 0 := by simp [holeConfiguration]
  have hsw : ∀ c : Fin n → Fin 2, c i = 1 → c ∘ Equiv.swap i k ≠ holeConfiguration k :=
    fun c hc h => by
      have := congrFun h k
      simp only [Function.comp_apply, Equiv.swap_apply_right] at this
      rw [hc, hck] at this
      exact absurd this (by decide)
  unfold biasedEnergy
  rw [sum_eq_single (holeConfiguration k)]
  · rw [ite_eq_left ⟨hci, hck⟩]
    have h1 : holeState k (holeConfiguration k) = 1 := by simp [holeState]
    have h2 : holeState k (holeConfiguration k ∘ Equiv.swap i k) = 0 := by
      simp only [holeState]
      rw [ite_eq_right (hsw _ hci)]
    rw [h1, h2]
    simp [sq_abs]
  · intro c _ hc
    split_ifs with h
    · have h1 : holeState k c = 0 := by
        simp only [holeState]
        rw [ite_eq_right hc]
      have h2 : holeState k (c ∘ Equiv.swap i k) = 0 := by
        simp only [holeState]
        rw [ite_eq_right (hsw c h.1)]
      rw [h1, h2]
      simp
    · rfl
  · intro h
    exact absurd (mem_univ _) h

theorem biasedEnergy_holeState_far (s : Fin n → ℝ) {i j k : Fin n} (hi : i ≠ k) (hj : j ≠ k) :
    biasedEnergy s (holeState k) i j = 0 := by
  unfold biasedEnergy
  refine sum_eq_zero fun c _ => ?_
  split_ifs with h
  · have hne1 : c ≠ holeConfiguration k := fun hc => by
      have := congrFun hc j
      rw [h.2] at this
      simp [holeConfiguration, hj] at this
    have hne2 : c ∘ Equiv.swap i j ≠ holeConfiguration k := fun hc => by
      have := congrFun hc i
      simp only [Function.comp_apply, Equiv.swap_apply_left] at this
      rw [h.2] at this
      simp [holeConfiguration, hi] at this
    have h1 : holeState k c = 0 := by
      simp only [holeState]
      rw [ite_eq_right hne1]
    have h2 : holeState k (c ∘ Equiv.swap i j) = 0 := by
      simp only [holeState]
      rw [ite_eq_right hne2]
    rw [h1, h2]
    simp
  · rfl

theorem bipartiteEnergy_holeState (s : Fin n → ℝ) {L : Finset (Fin n)} {k : Fin n} (hk : k ∈ L)
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : ∀ i j, x i j ≠ 0 → i ∈ L ∧ j ∉ L) :
    bipartiteEnergy s x (holeState k) = ∑ j, x k j * s j ^ 2 := by
  unfold bipartiteEnergy
  rw [sum_eq_single k]
  · refine sum_congr rfl fun j _ => ?_
    by_cases hj : x k j = 0
    · rw [hj, zero_mul, zero_mul]
    · have hjk : j ≠ k := fun e => (hx k j hj).2 (by rw [e]; exact hk)
      rw [biasedEnergy_comm s (holeState k) j k, biasedEnergy_holeState_left s hjk]
  · intro i _ hik
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : x i j = 0
    · rw [hj, zero_mul]
    · have hjk : j ≠ k := fun e => (hx i j hj).2 (by rw [e]; exact hk)
      rw [biasedEnergy_holeState_far s hik hjk, mul_zero]
  · intro h
    exact absurd (mem_univ _) h

theorem card_retained_ge {K : ℝ} (hK : 1 < K) {ε : ℝ} (hε1 : ε < 1)
    (L : Finset (Fin n)) {w v : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ a b, w a b = if a ∈ L ∧ b ∉ L then 1 else 0) (hvw : ∀ a b, w a b = 0 → v a b = 0)
    (hb : ∀ s : Fin n → ℝ, (∀ k, 1 ≤ s k ∧ s k ≤ K) → ∀ ψ,
      (1 - ε) * bipartiteEnergy s w ψ ≤ bipartiteEnergy s v ψ ∧
        bipartiteEnergy s v ψ ≤ (1 + ε) * bipartiteEnergy s w ψ)
    {i : Fin n} (hi : i ∈ L) :
    (1 - 2 * ε / ((1 - ε) * (K ^ 2 - 1))) * ((univ.filter fun j => j ∉ L).card : ℝ) ≤
      ((univ.filter fun j => v i j ≠ 0).card : ℝ) := by
  have hwx : ∀ a b, w a b ≠ 0 → a ∈ L ∧ b ∉ L := fun a b h => by
    by_contra hc
    rw [hw, ite_eq_right hc] at h
    exact h rfl
  have hvx : ∀ a b, v a b ≠ 0 → a ∈ L ∧ b ∉ L := fun a b h => hwx a b fun h0 => h (hvw a b h0)
  have hEw : ∀ s, bipartiteEnergy s w (holeState i) = ∑ j, w i j * s j ^ 2 :=
    fun s => bipartiteEnergy_holeState s hi hwx
  have hEv : ∀ s, bipartiteEnergy s v (holeState i) = ∑ j, v i j * s j ^ 2 :=
    fun s => bipartiteEnergy_holeState s hi hvx
  have hwi : ∀ j, w i j = if j ∉ L then 1 else 0 := fun j => by
    rw [hw]
    simp [hi]
  have hvi : ∀ j, v i j ≠ 0 → j ∉ L := fun j h => (hvx i j h).2
  have hm : ∑ j, w i j * (1 : ℝ) ^ 2 = ((univ.filter fun j => j ∉ L).card : ℝ) := by
    rw [← sum_boole]
    exact sum_congr rfl fun j _ => by rw [hwi, one_pow, mul_one]
  have hS1 : ∑ j, v i j * (1 : ℝ) ^ 2 = ∑ j, v i j := by simp only [one_pow, mul_one]
  have h1 : ∑ j, v i j ≤ (1 + ε) * ((univ.filter fun j => j ∉ L).card : ℝ) := by
    have h0 := (hb (fun _ => 1) (fun _ => ⟨le_rfl, hK.le⟩) (holeState i)).2
    rw [hEw, hEv] at h0
    have h0' : ∑ j, v i j * (1 : ℝ) ^ 2 ≤ (1 + ε) * ∑ j, w i j * (1 : ℝ) ^ 2 := h0
    rwa [hS1, hm] at h0'
  have hs2 : ∀ k, 1 ≤ (if v i k = 0 then K else 1) ∧ (if v i k = 0 then K else 1) ≤ K :=
    fun k => by
      split_ifs <;> constructor <;> linarith
  have h2 : (1 - ε) * ∑ j, w i j * (if v i j = 0 then K else 1) ^ 2 ≤
      ∑ j, v i j * (if v i j = 0 then K else 1) ^ 2 := by
    have h0 := (hb (fun k => if v i k = 0 then K else 1) hs2 (holeState i)).1
    rw [hEw, hEv] at h0
    exact h0
  have hA : ∑ j, w i j * (if v i j = 0 then K else 1) ^ 2 =
      ∑ j, (K ^ 2 * (if j ∉ L then 1 else 0) - (K ^ 2 - 1) * (if v i j ≠ 0 then 1 else 0)) :=
    sum_congr rfl fun j _ => by
      by_cases hv : v i j = 0
      · rw [hwi, ite_eq_left hv, ite_eq_right (not_not.2 hv)]
        split_ifs <;> ring
      · have hj := hvi j hv
        rw [hwi, ite_eq_left hj, ite_eq_right hv, ite_eq_left hv]
        ring
  have hA' : ∑ j, (K ^ 2 * (if j ∉ L then 1 else 0) - (K ^ 2 - 1) *
      (if v i j ≠ 0 then 1 else 0)) = K ^ 2 * ((univ.filter fun j => j ∉ L).card : ℝ) -
        (K ^ 2 - 1) * ((univ.filter fun j => v i j ≠ 0).card : ℝ) := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole]
  have hB : ∑ j, v i j * (if v i j = 0 then K else 1) ^ 2 = ∑ j, v i j :=
    sum_congr rfl fun j _ => by
      by_cases hv : v i j = 0
      · rw [hv, zero_mul]
      · rw [ite_eq_right hv, one_pow, mul_one]
  rw [hA, hA', hB] at h2
  have hK2 : 0 < K ^ 2 - 1 := by nlinarith
  have hD : 0 < (1 - ε) * (K ^ 2 - 1) := mul_pos (by linarith) hK2
  have key : (((univ.filter fun j => j ∉ L).card : ℝ) -
      ((univ.filter fun j => v i j ≠ 0).card : ℝ)) * ((1 - ε) * (K ^ 2 - 1)) ≤
      2 * ε * ((univ.filter fun j => j ∉ L).card : ℝ) := by
    linarith
  have h3 : ((univ.filter fun j => j ∉ L).card : ℝ) -
      ((univ.filter fun j => v i j ≠ 0).card : ℝ) ≤
      2 * ε / ((1 - ε) * (K ^ 2 - 1)) * ((univ.filter fun j => j ∉ L).card : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hD]
    exact key
  have e : (1 - 2 * ε / ((1 - ε) * (K ^ 2 - 1))) * ((univ.filter fun j => j ∉ L).card : ℝ) =
      ((univ.filter fun j => j ∉ L).card : ℝ) -
        2 * ε / ((1 - ε) * (K ^ 2 - 1)) * ((univ.filter fun j => j ∉ L).card : ℝ) := by
    ring
  rw [e]
  linarith

theorem cor_retainedEdges {K : ℝ} (hK : 1 < K) {ε : ℝ} (hε1 : ε < 1) {h : ℕ}
    (v W : Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ)
    (hvw : ∀ i j : Fin (2 * h), ¬ ((i : ℕ) < h ∧ h ≤ (j : ℕ)) → v i j = 0)
    (hW : W = fun i j : Fin (2 * h) => if (i : ℕ) < h ∧ h ≤ (j : ℕ) then 1 else 0)
    (hb : ∀ s : Fin (2 * h) → ℝ, (∀ k, 1 ≤ s k ∧ s k ≤ K) → ∀ ψ,
      (1 - ε) * bipartiteEnergy s W ψ ≤ bipartiteEnergy s v ψ ∧
        bipartiteEnergy s v ψ ≤ (1 + ε) * bipartiteEnergy s W ψ)
    (i : Fin (2 * h)) (hi : (i : ℕ) < h) :
    (1 - 2 * ε / ((1 - ε) * (K ^ 2 - 1))) * h ≤ ((univ.filter fun j => v i j ≠ 0).card : ℝ) := by
  subst hW
  have hw : ∀ a b : Fin (2 * h),
      (fun i j : Fin (2 * h) => if (i : ℕ) < h ∧ h ≤ (j : ℕ) then (1 : ℝ) else 0) a b =
        if a ∈ univ.filter (fun j : Fin (2 * h) => (j : ℕ) < h) ∧
          b ∉ univ.filter (fun j : Fin (2 * h) => (j : ℕ) < h) then 1 else 0 := fun a b => by
    simp only [mem_filter, mem_univ, true_and, not_lt]
  have hvw' : ∀ a b : Fin (2 * h),
      (fun i j : Fin (2 * h) => if (i : ℕ) < h ∧ h ≤ (j : ℕ) then (1 : ℝ) else 0) a b = 0 →
        v a b = 0 := fun a b h0 => hvw a b fun hP => by simp [hP] at h0
  have hc := card_retained_ge hK hε1 (univ.filter fun j : Fin (2 * h) => (j : ℕ) < h)
    (w := fun i j : Fin (2 * h) => if (i : ℕ) < h ∧ h ≤ (j : ℕ) then (1 : ℝ) else 0)
    hw hvw' hb (i := i) (by simp [hi])
  have hm : (univ.filter fun j : Fin (2 * h) =>
      j ∉ univ.filter fun j : Fin (2 * h) => (j : ℕ) < h).card = h := by
    have e : (univ.filter fun j : Fin (2 * h) =>
        j ∉ univ.filter fun j : Fin (2 * h) => (j : ℕ) < h) =
          univ.filter fun j : Fin (2 * h) => ¬ ((j : ℕ) < h) := by
      ext j
      simp
    rw [e]
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * h))))
      (fun j : Fin (2 * h) => (j : ℕ) < h)
    rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h1
    omega
  rw [hm] at hc
  exact hc

end

end P0057Exact
