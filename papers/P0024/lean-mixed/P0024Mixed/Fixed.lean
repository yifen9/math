module

public import P0024Mixed.Errors
public import Mathlib.Analysis.Real.Pi.Wallis

public section

namespace P0024Mixed

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0157.Statements

universe u

theorem uniformAvg_add {n p q : ℕ} (f g : Finset (Fin n) → Finset (Fin n) → ℝ) :
    uniformAvg p q (fun I J => f I J + g I J) = uniformAvg p q f + uniformAvg p q g := by
  simp only [uniformAvg, Finset.sum_add_distrib, add_div]

theorem uniformAvg_const_mul {n p q : ℕ} (c : ℝ) (f : Finset (Fin n) → Finset (Fin n) → ℝ) :
    uniformAvg p q (fun I J => c * f I J) = c * uniformAvg p q f := by
  simp only [uniformAvg, ← Finset.mul_sum, mul_div_assoc]

theorem uniformAvg_mul_const {n p q : ℕ} (c : ℝ) (f : Finset (Fin n) → Finset (Fin n) → ℝ) :
    uniformAvg p q (fun I J => f I J * c) = uniformAvg p q f * c := by
  simp only [mul_comm _ c]
  exact uniformAvg_const_mul c f

theorem uniformAvg_sum {n p q : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Finset (Fin n) → Finset (Fin n) → ℝ) :
    uniformAvg p q (fun I J => ∑ x ∈ s, f x I J) = ∑ x ∈ s, uniformAvg p q (f x) := by
  unfold uniformAvg
  rw [← Finset.sum_div]
  congr 1
  exact (Finset.sum_congr rfl fun I _ => Finset.sum_comm).trans Finset.sum_comm

theorem sum_powersetCard_mem_swap {n r : ℕ} (x y : Fin n) :
    (∑ I ∈ powersetCard r (univ : Finset (Fin n)), if x ∈ I then (1 : ℝ) else 0) =
      ∑ I ∈ powersetCard r (univ : Finset (Fin n)), if y ∈ I then (1 : ℝ) else 0 := by
  refine Finset.sum_nbij' (fun I => I.map (Equiv.swap x y).toEmbedding)
    (fun I => I.map (Equiv.swap x y).toEmbedding) (fun I hI => ?_) (fun I hI => ?_)
    (fun I _ => ?_) (fun I _ => ?_) (fun I _ => ?_)
  · rw [mem_powersetCard] at hI ⊢
    exact ⟨subset_univ _, by rw [card_map]; exact hI.2⟩
  · rw [mem_powersetCard] at hI ⊢
    exact ⟨subset_univ _, by rw [card_map]; exact hI.2⟩
  · ext z
    simp only [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_self]
  · ext z
    simp only [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_self]
  · simp only [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]

theorem sum_powersetCard_mem {n r : ℕ} (x : Fin n) :
    (n : ℝ) * ∑ I ∈ powersetCard r (univ : Finset (Fin n)), (if x ∈ I then (1 : ℝ) else 0) =
      r * (n.choose r) := by
  calc (n : ℝ) * ∑ I ∈ powersetCard r (univ : Finset (Fin n)), (if x ∈ I then (1 : ℝ) else 0)
      = ∑ y : Fin n, ∑ I ∈ powersetCard r (univ : Finset (Fin n)),
          (if y ∈ I then (1 : ℝ) else 0) := by
        rw [Finset.sum_congr rfl fun y _ => sum_powersetCard_mem_swap (r := r) y x, sum_const,
          card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ I ∈ powersetCard r (univ : Finset (Fin n)), ∑ y : Fin n,
          (if y ∈ I then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ _I ∈ powersetCard r (univ : Finset (Fin n)), (r : ℝ) :=
        Finset.sum_congr rfl fun I hI => by
          rw [← B0157.card_eq_sum_indicator, (mem_powersetCard.mp hI).2]
    _ = r * (n.choose r) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem uniformAvg_mem_left {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) (x : Fin n) :
    uniformAvg r r (fun I _ => if x ∈ I then (1 : ℝ) else 0) = (r : ℝ) / n := by
  have hC : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hS := sum_powersetCard_mem (r := r) x
  unfold uniformAvg
  rw [Finset.sum_comm, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  generalize (∑ I ∈ powersetCard r (univ : Finset (Fin n)), if x ∈ I then (1 : ℝ) else 0) = S
    at hS ⊢
  rw [div_eq_div_iff (mul_ne_zero hC hC) hn']
  linear_combination (n.choose r : ℝ) * hS

theorem uniformAvg_mem_right {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) (x : Fin n) :
    uniformAvg r r (fun _ J => if x ∈ J then (1 : ℝ) else 0) = (r : ℝ) / n := by
  have hC : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hS := sum_powersetCard_mem (r := r) x
  unfold uniformAvg
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  generalize (∑ I ∈ powersetCard r (univ : Finset (Fin n)), if x ∈ I then (1 : ℝ) else 0) = S
    at hS ⊢
  rw [div_eq_div_iff (mul_ne_zero hC hC) hn']
  linear_combination (n.choose r : ℝ) * hS

theorem uniformAvg_mem_mul {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) (x : Fin n) :
    uniformAvg r r (fun I J => (if x ∈ I then (1 : ℝ) else 0) * if x ∈ J then 1 else 0) =
      (r : ℝ) / n * ((r : ℝ) / n) := by
  have hC : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hS := sum_powersetCard_mem (r := r) x
  unfold uniformAvg
  rw [← Finset.sum_mul_sum]
  generalize (∑ I ∈ powersetCard r (univ : Finset (Fin n)), if x ∈ I then (1 : ℝ) else 0) = S
    at hS ⊢
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hC hC) (mul_ne_zero hn' hn')]
  linear_combination ((n : ℝ) * S + r * (n.choose r : ℝ)) * hS

theorem cor_triangular_fixed (K : Type u) [Field K] (k r : ℕ) (hr : r ≤ 2 ^ k) :
    (r : ℝ) / 2 ^ k * (1 - (r : ℝ) / 2 ^ k) * (k.choose (k / 2) : ℝ) ≤
      r - uniformAvg r r (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) := by
  have hn : 0 < 2 ^ k := pow_pos (by norm_num) k
  have hle := B0061.uniformAvg_le_of_le (p := r) (q := r)
    fun I _ J _ => B0157.subRank_upperTriangular_le (K := K) (k := k) (k / 2) I J
  rw [uniformAvg_sum] at hle
  have hx : ∀ x : Fin (2 ^ k), uniformAvg r r (fun I J =>
      (if x ∈ I then (1 : ℝ) else 0) *
          (1 - (if k / 2 < (B0157.binarySupport x).card then 1 else 0) -
            (if (B0157.binarySupport x).card = k / 2 then 1 else 0)) +
        (if (B0157.binarySupport x).card = k / 2 then 1 else 0) *
          ((if x ∈ I then 1 else 0) * (if x ∈ J then 1 else 0)) +
        (if k / 2 < (B0157.binarySupport x).card then 1 else 0) * (if x ∈ J then 1 else 0)) =
      (r : ℝ) / ((2 ^ k : ℕ) : ℝ) - (r : ℝ) / ((2 ^ k : ℕ) : ℝ) *
        (1 - (r : ℝ) / ((2 ^ k : ℕ) : ℝ)) *
          (if (B0157.binarySupport x).card = k / 2 then 1 else 0) := by
    intro x
    rw [uniformAvg_add, uniformAvg_add, uniformAvg_mul_const, uniformAvg_const_mul,
      uniformAvg_const_mul, uniformAvg_mem_left hn hr, uniformAvg_mem_mul hn hr,
      uniformAvg_mem_right hn hr]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, B0157.card_binarySupport_eq, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hle
  rw [Nat.cast_pow, Nat.cast_ofNat] at hle
  have h2 : (2 : ℝ) ^ k * ((r : ℝ) / 2 ^ k) = r := by field_simp
  rw [h2] at hle
  linarith

theorem cor_triangular_fixed_floor (K : Type u) [Field K] {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      a * (1 - a) / 2 * (k.choose (k / 2) : ℝ) ≤
        ⌊a * 2 ^ k⌋₊ - uniformAvg ⌊a * 2 ^ k⌋₊ ⌊a * 2 ^ k⌋₊
          (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) := by
  have hq : 0 < a * (1 - a) / 2 := by have := mul_pos ha0 (sub_pos.mpr ha1); linarith
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (1 / (a * (1 - a) / 2)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k₀, fun k hk => ?_⟩
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  have hmono : (2 : ℝ) ^ k₀ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hsmall : 1 / (2 : ℝ) ^ k ≤ a * (1 - a) / 2 := by
    rw [div_le_iff₀ hpow]
    have h1 := (div_lt_iff₀ hq).mp hk₀
    have h2 := mul_le_mul_of_nonneg_right hmono hq.le
    linarith
  have hr : ⌊a * 2 ^ k⌋₊ ≤ 2 ^ k := Nat.floor_le_of_le (by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_of_le_one_left hpow.le ha1.le)
  have h := cor_triangular_fixed K k ⌊a * 2 ^ k⌋₊ hr
  have hfl1 : (⌊a * 2 ^ k⌋₊ : ℝ) ≤ a * 2 ^ k := Nat.floor_le (by positivity)
  have hfl2 : a * 2 ^ k < (⌊a * 2 ^ k⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu1 : (⌊a * 2 ^ k⌋₊ : ℝ) / 2 ^ k ≤ a := by rw [div_le_iff₀ hpow]; exact hfl1
  have hu2 : a - 1 / 2 ^ k ≤ (⌊a * 2 ^ k⌋₊ : ℝ) / 2 ^ k := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpow]
    linarith
  have hu0 : 0 ≤ (⌊a * 2 ^ k⌋₊ : ℝ) / 2 ^ k := by positivity
  have hprod : a * (1 - a) / 2 ≤
      (⌊a * 2 ^ k⌋₊ : ℝ) / 2 ^ k * (1 - (⌊a * 2 ^ k⌋₊ : ℝ) / 2 ^ k) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (add_nonneg hu0 ha0.le)]
  have hC : (0 : ℝ) ≤ (k.choose (k / 2) : ℝ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right hprod hC
  linarith


theorem centralBinom_wallis (n : ℕ) :
    2 * (16 : ℝ) ^ n ≤ Real.pi * (2 * n + 1) * (n.centralBinom : ℝ) ^ 2 := by
  have hW := Real.Wallis.W_le n
  rw [Real.Wallis.W_eq_factorial_ratio] at hW
  have hc : (((2 * n).factorial : ℕ) : ℝ) =
      (n.centralBinom : ℝ) * (n.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
    rw [← h]
    push_cast
    ring
  have hF : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hC : (0 : ℝ) < (n.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  rw [hc, div_le_iff₀ (by positivity)] at hW
  have e : (2 : ℝ) ^ (4 * n) = 16 ^ n := by rw [pow_mul]; norm_num
  rw [e] at hW
  generalize (n.factorial : ℝ) = F at hW hF
  generalize (n.centralBinom : ℝ) = C at hW hC ⊢
  have h4 : 0 < F ^ 4 := by positivity
  have key : (2 * (16 : ℝ) ^ n) * F ^ 4 ≤ (Real.pi * (2 * n + 1) * C ^ 2) * F ^ 4 := by
    calc (2 * (16 : ℝ) ^ n) * F ^ 4 = 2 * ((16 : ℝ) ^ n * F ^ 4) := by ring
      _ ≤ 2 * (Real.pi / 2 * ((C * F ^ 2) ^ 2 * (2 * n + 1))) :=
          mul_le_mul_of_nonneg_left hW (by norm_num)
      _ = (Real.pi * (2 * n + 1) * C ^ 2) * F ^ 4 := by ring
  exact le_of_mul_le_mul_right key h4

theorem choose_half_wallis (k : ℕ) :
    2 * k * (4 : ℝ) ^ k ≤ Real.pi * (k + 1) ^ 2 * (k.choose (k / 2) : ℝ) ^ 2 := by
  have hpi := Real.pi_pos
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [show 2 * n / 2 = n by omega, ← Nat.centralBinom_eq_two_mul_choose]
    have hW := centralBinom_wallis n
    have e : (4 : ℝ) ^ (2 * n) = 16 ^ n := by rw [pow_mul]; norm_num
    push_cast
    rw [e]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hC : (0 : ℝ) ≤ (n.centralBinom : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ 2 * n),
      mul_nonneg (mul_nonneg hpi.le (by positivity : (0 : ℝ) ≤ 2 * n + 1)) hC]
  · rw [show (2 * n + 1) / 2 = n by omega]
    have hW := centralBinom_wallis n
    have hrel : ((n : ℝ) + 1) * ((2 * n + 1).choose n : ℝ) =
        (2 * n + 1) * (n.centralBinom : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (2 * n) n
      rw [Nat.choose_symm_half, ← Nat.centralBinom_eq_two_mul_choose] at h
      have h' : (((2 * n + 1) * n.centralBinom : ℕ) : ℝ) =
          (((2 * n + 1).choose n * (n + 1) : ℕ) : ℝ) := by rw [h]
      push_cast at h'
      linarith
    have e : (4 : ℝ) ^ (2 * n + 1) = 4 * 16 ^ n := by
      rw [pow_succ, pow_mul, mul_comm]; norm_num
    push_cast
    rw [e]
    have key : Real.pi * (2 * n + 1 + 1) ^ 2 * ((2 * n + 1).choose n : ℝ) ^ 2 =
        4 * (Real.pi * (2 * n + 1) ^ 2 * (n.centralBinom : ℝ) ^ 2) := by
      have h4 : (2 * (n : ℝ) + 1 + 1) ^ 2 * ((2 * n + 1).choose n : ℝ) ^ 2 =
          4 * (((n : ℝ) + 1) * ((2 * n + 1).choose n : ℝ)) ^ 2 := by ring
      rw [mul_assoc, h4, hrel]
      ring
    rw [key]
    nlinarith [mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ 2 * n + 1)]

theorem sqrt_mul_choose_half_ge (k : ℕ) :
    Real.sqrt (2 / Real.pi) * ((k : ℝ) / (k + 1)) ≤
      Real.sqrt k * (k.choose (k / 2) : ℝ) / 2 ^ k := by
  have hpi := Real.pi_pos
  have hL : 0 ≤ Real.sqrt (2 / Real.pi) * ((k : ℝ) / (k + 1)) := by positivity
  have hR : 0 ≤ Real.sqrt k * (k.choose (k / 2) : ℝ) / 2 ^ k := by positivity
  rw [← pow_le_pow_iff_left₀ hL hR two_ne_zero]
  simp only [mul_pow, div_pow]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _)]
  have h := choose_half_wallis k
  have e : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem cor_triangular_sqrt_explicit (K : Type u) [Field K] (k : ℕ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    Real.sqrt (2 / Real.pi) * (a * (1 - a)) * ((k : ℝ) / (k + 1)) ≤
      Real.sqrt k * (a - bernoulliAvg a a
        (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k) := by
  have h1 := prop_triangular_deficit_layer K k a ha0 ha1
  have h2 := sqrt_mul_choose_half_ge k
  have hq : 0 ≤ a * (1 - a) := mul_nonneg ha0 (by linarith)
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hs : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  set E := bernoulliAvg a a (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ))
  have h3 : a * (1 - a) * ((k.choose (k / 2) : ℝ) / 2 ^ k) ≤ a - E / 2 ^ k := by
    rw [mul_div_assoc', div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  calc Real.sqrt (2 / Real.pi) * (a * (1 - a)) * ((k : ℝ) / (k + 1))
      = a * (1 - a) * (Real.sqrt (2 / Real.pi) * ((k : ℝ) / (k + 1))) := by ring
    _ ≤ a * (1 - a) * (Real.sqrt k * (k.choose (k / 2) : ℝ) / 2 ^ k) :=
        mul_le_mul_of_nonneg_left h2 hq
    _ = Real.sqrt k * (a * (1 - a) * ((k.choose (k / 2) : ℝ) / 2 ^ k)) := by ring
    _ ≤ Real.sqrt k * (a - E / 2 ^ k) := mul_le_mul_of_nonneg_left h3 hs

theorem cor_triangular_liminf (K : Type u) [Field K] {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {c : ℝ} (hc : c < Real.sqrt (2 / Real.pi) * (a * (1 - a))) :
    ∀ᶠ k : ℕ in atTop, c ≤ Real.sqrt k * (a - bernoulliAvg a a
        (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k) := by
  have ht := (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul
    (Real.sqrt (2 / Real.pi) * (a * (1 - a)))
  rw [mul_one] at ht
  filter_upwards [ht.eventually (lt_mem_nhds hc)] with k hk
  exact hk.le.trans (cor_triangular_sqrt_explicit K k ha0 ha1)

theorem cor_triangular_fixed_sqrt (K : Type u) [Field K] (k r : ℕ) (hr : r ≤ 2 ^ k) :
    Real.sqrt (2 / Real.pi) * ((r : ℝ) / 2 ^ k * (1 - (r : ℝ) / 2 ^ k)) * ((k : ℝ) / (k + 1)) ≤
      Real.sqrt k * (((r : ℝ) - uniformAvg r r
        (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ))) / 2 ^ k) := by
  have h1 := cor_triangular_fixed K k r hr
  have h2 := sqrt_mul_choose_half_ge k
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hu1 : (r : ℝ) / 2 ^ k ≤ 1 := by
    rw [div_le_one hp]
    exact_mod_cast hr
  have hq : 0 ≤ (r : ℝ) / 2 ^ k * (1 - (r : ℝ) / 2 ^ k) :=
    mul_nonneg (by positivity) (by linarith)
  have hs : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  set U := uniformAvg r r (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ))
  have h3 : (r : ℝ) / 2 ^ k * (1 - (r : ℝ) / 2 ^ k) * ((k.choose (k / 2) : ℝ) / 2 ^ k) ≤
      ((r : ℝ) - U) / 2 ^ k := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right h1 hp.le
  calc Real.sqrt (2 / Real.pi) * ((r : ℝ) / 2 ^ k * (1 - (r : ℝ) / 2 ^ k)) * ((k : ℝ) / (k + 1))
      = (r : ℝ) / 2 ^ k * (1 - (r : ℝ) / 2 ^ k) *
          (Real.sqrt (2 / Real.pi) * ((k : ℝ) / (k + 1))) := by ring
    _ ≤ (r : ℝ) / 2 ^ k * (1 - (r : ℝ) / 2 ^ k) *
          (Real.sqrt k * (k.choose (k / 2) : ℝ) / 2 ^ k) := mul_le_mul_of_nonneg_left h2 hq
    _ = Real.sqrt k * ((r : ℝ) / 2 ^ k * (1 - (r : ℝ) / 2 ^ k) *
          ((k.choose (k / 2) : ℝ) / 2 ^ k)) := by ring
    _ ≤ Real.sqrt k * (((r : ℝ) - U) / 2 ^ k) := mul_le_mul_of_nonneg_left h3 hs

theorem tendsto_floor_mul_two_pow {a : ℝ} (ha0 : 0 ≤ a) :
    Tendsto (fun k : ℕ => (⌊a * 2 ^ k⌋₊ : ℝ) / 2 ^ k) atTop (𝓝 a) := by
  have hlow : Tendsto (fun k : ℕ => a - (1 / 2 : ℝ) ^ k) atTop (𝓝 a) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_sub a
    rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k => ?_)
    (fun k => ?_)
  · have hp : (0 : ℝ) < 2 ^ k := by positivity
    have hfl : a * 2 ^ k < (⌊a * 2 ^ k⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    show a - (1 / 2 : ℝ) ^ k ≤ (⌊a * 2 ^ k⌋₊ : ℝ) / 2 ^ k
    rw [_root_.one_div_pow, le_div_iff₀ hp, sub_mul, one_div_mul_cancel hp.ne']
    linarith
  · have hp : (0 : ℝ) < 2 ^ k := by positivity
    show (⌊a * 2 ^ k⌋₊ : ℝ) / 2 ^ k ≤ a
    rw [div_le_iff₀ hp]
    exact Nat.floor_le (by positivity)

theorem cor_triangular_fixed_liminf (K : Type u) [Field K] {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {c : ℝ} (hc : c < Real.sqrt (2 / Real.pi) * (a * (1 - a))) :
    ∀ᶠ k : ℕ in atTop, c ≤ Real.sqrt k * (((⌊a * 2 ^ k⌋₊ : ℕ) - uniformAvg ⌊a * 2 ^ k⌋₊
        ⌊a * 2 ^ k⌋₊ (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ))) / 2 ^ k) := by
  have hu := tendsto_floor_mul_two_pow ha0
  have ht : Tendsto (fun k : ℕ => Real.sqrt (2 / Real.pi) *
      ((⌊a * 2 ^ k⌋₊ : ℝ) / 2 ^ k * (1 - (⌊a * 2 ^ k⌋₊ : ℝ) / 2 ^ k)) * ((k : ℝ) / (k + 1)))
      atTop (𝓝 (Real.sqrt (2 / Real.pi) * (a * (1 - a)) * 1)) :=
    ((hu.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hu)).const_mul _).mul
      (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [mul_one] at ht
  filter_upwards [ht.eventually (lt_mem_nhds hc)] with k hk
  have hr : ⌊a * 2 ^ k⌋₊ ≤ 2 ^ k := Nat.floor_le_of_le (by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_of_le_one_left (by positivity) ha1)
  exact hk.le.trans (cor_triangular_fixed_sqrt K k _ hr)

theorem cor_triangular_fixed_const (K : Type u) [Field K] {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {c : ℝ} (hc : c < 1) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      c * (a * (1 - a)) * (k.choose (k / 2) : ℝ) ≤
        ⌊a * 2 ^ k⌋₊ - uniformAvg ⌊a * 2 ^ k⌋₊ ⌊a * 2 ^ k⌋₊
          (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) := by
  have hu := tendsto_floor_mul_two_pow ha0.le
  have ht : Tendsto (fun k : ℕ => (⌊a * 2 ^ k⌋₊ : ℝ) / 2 ^ k * (1 - (⌊a * 2 ^ k⌋₊ : ℝ) / 2 ^ k))
      atTop (𝓝 (a * (1 - a))) := hu.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hu)
  have hq : 0 < a * (1 - a) := mul_pos ha0 (by linarith)
  have hlt : c * (a * (1 - a)) < a * (1 - a) := by
    have := mul_lt_mul_of_pos_right hc hq
    linarith
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds hlt))
  refine ⟨k₀, fun k hk => ?_⟩
  have hr : ⌊a * 2 ^ k⌋₊ ≤ 2 ^ k := Nat.floor_le_of_le (by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_of_le_one_left (by positivity) ha1.le)
  have h := cor_triangular_fixed K k _ hr
  have hC : (0 : ℝ) ≤ (k.choose (k / 2) : ℝ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right (hk₀ k hk).le hC
  linarith

end P0024Mixed
