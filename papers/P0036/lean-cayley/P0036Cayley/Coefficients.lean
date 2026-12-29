module

public import P0036Cayley.Chord
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open Real
open scoped ENNReal

theorem real_log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

theorem log_le_level {Q M : ℕ} (hQ : 2 ≤ Q) (k : ℕ) (hM : M ≤ 4 * Q ^ (4 * k)) (hM1 : 1 ≤ M) :
    Real.log M ≤ Real.log 4 + 4 * k * Real.log Q := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have h : (M : ℝ) ≤ 4 * (Q : ℝ) ^ (4 * k) := by exact_mod_cast hM
  calc Real.log M ≤ Real.log (4 * (Q : ℝ) ^ (4 * k)) :=
        Real.log_le_log (by exact_mod_cast hM1) h
    _ = Real.log 4 + 4 * k * Real.log Q := by
        rw [Real.log_mul (by norm_num) (pow_pos hQr _).ne', Real.log_pow, Nat.cast_mul,
          Nat.cast_ofNat]

theorem level_facts {Q M k : ℕ} (hQ : 2 ≤ Q) (hM : 4 * Q ^ (4 * k) ≤ M) :
    k ≤ Nat.log (Q ^ 4) (M / 4) ∧ 4 * Q ^ (4 * Nat.log (Q ^ 4) (M / 4)) ≤ M ∧
      M ≤ 4 * Q ^ (4 * (Nat.log (Q ^ 4) (M / 4) + 1)) := by
  have hQ4 : 1 < Q ^ 4 := by
    have : 2 ^ 4 ≤ Q ^ 4 := Nat.pow_le_pow_left hQ 4
    omega
  have hMk : (Q ^ 4) ^ k ≤ M / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num), ← pow_mul, mul_comm]
    exact hM
  have hM40 : M / 4 ≠ 0 := by
    have : 1 ≤ (Q ^ 4) ^ k := Nat.one_le_pow _ _ (by omega)
    omega
  have hpow : (Q ^ 4) ^ Nat.log (Q ^ 4) (M / 4) ≤ M / 4 := Nat.pow_log_le_self (Q ^ 4) hM40
  have hlt : M / 4 < (Q ^ 4) ^ (Nat.log (Q ^ 4) (M / 4) + 1) :=
    Nat.lt_pow_succ_log_self hQ4 (M / 4)
  refine ⟨Nat.le_log_of_pow_le hQ4 hMk, ?_, ?_⟩
  · rw [pow_mul]
    calc 4 * (Q ^ 4) ^ Nat.log (Q ^ 4) (M / 4) ≤ 4 * (M / 4) := Nat.mul_le_mul_left 4 hpow
      _ ≤ M := Nat.mul_div_le M 4
  · rw [pow_mul]
    omega

theorem two_le_certificateFieldSize {p : ℕ} (hp : p.Prime) : 2 ≤ certificateFieldSize p := by
  have h5 : 5 ≤ p ^ Nat.clog p 5 := Nat.le_pow_clog hp.one_lt 5
  unfold certificateFieldSize
  nlinarith

theorem cor_separation_coefficient {p : ℕ} (hp : p.Prime) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K p),
      Fintype.card K = certificateFieldSize p ∧
      ∀ m : ℕ, 3 ≤ m → ∃ N : Network, N.IsSimple ∧ N.underlyingGraph.Connected ∧
        (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
        (∀ v, N.degree v ≤ certificateFieldSize p) ∧ m ≤ Fintype.card N.V ∧
        N.CertifiesRate K 1 1 ∧
        N.fractionalFlowRate ≤ min 1 (ENNReal.ofReal (((certificateFieldSize p : ℝ) ^ 2 + 1) *
          (6 * Real.log (certificateFieldSize p) + Real.log 2) / Real.log (Fintype.card N.V))) ∧
        ∀ (K' : Type u) [Field K'] [CharZero K'], N.linearCertificateRate K' ≤
          min 1 (ENNReal.ofReal (((certificateFieldSize p : ℝ) ^ 2 + 1) *
            (6 * Real.log (certificateFieldSize p) + Real.log 2) /
              Real.log (Fintype.card N.V))) := by
  obtain ⟨K, iK, iKf, iKc, hcard, hfam⟩ := cor_family_level.{u} hp
  have hq : Fintype.card K = certificateFieldSize p :=
    hcard.trans (certificateFieldSize_eq_pow p).symm
  refine ⟨K, iK, iKf, iKc, hq, fun m hm => ?_⟩
  obtain ⟨N, hsimple, hconn, hcap, hL, hdeg, hS, -, hV, hcyc, hC, hflow, hrate, -⟩ := hfam m hm
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.1 hS
  have hmV : m ≤ Fintype.card N.V := B0082.Network.girth_le_card N hconn hcyc i₀
  have hQ2 : 2 ≤ Fintype.card K := by rw [hq]; exact two_le_certificateFieldSize hp
  have hQr : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast hQ2
  have hlQ : 0 ≤ Real.log (Fintype.card K) := Real.log_nonneg (by linarith)
  have hl2 := real_log_two_pos
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hlV : 0 < Real.log (Fintype.card N.V) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card N.V by omega))
  have hVb := log_le_level hQ2 m hV (by omega)
  rw [log_four_eq] at hVb
  have hlam : (0 : ℝ) < (Fintype.card K : ℝ) ^ 2 + 1 := by positivity
  have key : ENNReal.ofReal (((Fintype.card K : ℝ) ^ 2 + 1) / ((m : ℝ) - 1)) ≤
      ENNReal.ofReal (((certificateFieldSize p : ℝ) ^ 2 + 1) *
        (6 * Real.log (certificateFieldSize p) + Real.log 2) / Real.log (Fintype.card N.V)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hq, div_le_div_iff₀ (by linarith) hlV]
    have h1 : Real.log (Fintype.card N.V) ≤
        ((m : ℝ) - 1) * (6 * Real.log (Fintype.card K) + Real.log 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hlam.le]
  exact ⟨N, hsimple, hconn, hcap, hL, hdeg, hmV, hC, hflow.trans (min_le_min_left 1 key),
    fun K' _ _ => (hrate K').trans (min_le_min_left 1 key)⟩

theorem cor_comparison_coefficient (p : ℕ) (hp : p.Prime) (M : ℕ)
    (hM : 4 * certificateFieldSize p ^ 16 ≤ M) :
    ∃ (N : Network) (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = certificateFieldSize p ∧ N.CertifiesRate F 1 1 ∧
      N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
      (∀ v, N.degree v ≤ certificateFieldSize p) ∧ Fintype.card N.V ≤ M ∧
      N.fractionalFlowRate ≤ min 1 (ENNReal.ofReal (((certificateFieldSize p : ℝ) ^ 2 + 1) *
        (20 * Real.log (certificateFieldSize p) + Real.log 4) / (3 * Real.log M))) ∧
      ∀ (K : Type u) [Field K] [CharZero K], N.linearCertificateRate K ≤
        min 1 (ENNReal.ofReal (((certificateFieldSize p : ℝ) ^ 2 + 1) *
          (20 * Real.log (certificateFieldSize p) + Real.log 4) / (3 * Real.log M))) := by
  obtain ⟨K, iK, iKf, iKc, hcard, hfam⟩ := cor_family_level.{u} hp
  have hq : Fintype.card K = certificateFieldSize p :=
    hcard.trans (certificateFieldSize_eq_pow p).symm
  have hQ2 : 2 ≤ Fintype.card K := by rw [hq]; exact two_le_certificateFieldSize hp
  rw [← hq] at hM ⊢
  obtain ⟨hm4, hVM, hMup⟩ := level_facts hQ2 (show 4 * Fintype.card K ^ (4 * 4) ≤ M from hM)
  set m := Nat.log (Fintype.card K ^ 4) (M / 4) with hmdef
  obtain ⟨N, hsimple, hconn, hcap, hL, hdeg, -, -, hV, -, hC, hflow, hrate, -⟩ :=
    hfam m (by omega)
  have hQr : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast hQ2
  have hlQ : 0 ≤ Real.log (Fintype.card K) := Real.log_nonneg (by linarith)
  have hl2 := real_log_two_pos
  have hm4r : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hM2 : 2 ≤ M := by
    have : 1 ≤ Fintype.card K ^ 16 := Nat.one_le_pow _ _ (by omega)
    omega
  have hlM : 0 < Real.log M := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hMb := log_le_level hQ2 (m + 1) hMup (by omega)
  rw [log_four_eq] at hMb ⊢
  push_cast at hMb
  have hlam : (0 : ℝ) < (Fintype.card K : ℝ) ^ 2 + 1 := by positivity
  have key : ENNReal.ofReal (((Fintype.card K : ℝ) ^ 2 + 1) / ((m : ℝ) - 1)) ≤
      ENNReal.ofReal (((Fintype.card K : ℝ) ^ 2 + 1) *
        (20 * Real.log (Fintype.card K) + 2 * Real.log 2) / (3 * Real.log M)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 : 3 * Real.log M ≤
        ((m : ℝ) - 1) * (20 * Real.log (Fintype.card K) + 2 * Real.log 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hlam.le]
  have hVM' : Fintype.card N.V ≤ M := by
    calc Fintype.card N.V ≤ 4 * Fintype.card K ^ (4 * m) := hV
      _ ≤ M := hVM
  exact ⟨N, K, iK, iKf, rfl, hC, hsimple, hconn, hcap, hL, fun v => (hdeg v).trans_eq (by
    rw [hq]; rfl), hVM', hflow.trans (min_le_min_left 1 key),
    fun K' _ _ => (hrate K').trans (min_le_min_left 1 key)⟩

theorem cor_distortion_coefficient (p : ℕ) (hp : p.Prime) (M : ℕ)
    (hM : 4 * certificateFieldSize p ^ 12 ≤ M) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : Fin M → X),
      IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
      IsFiniteUnionOfPlanarConvexSets X ∧ Function.Injective x ∧
      ∀ d ∈ strassenMetricCone.{u} (Fin M), ∀ L : ℝ,
        (∀ i j, i ≠ j → dist (x i) (x j) ≤ d i j ∧ d i j ≤ L * dist (x i) (x j)) →
          max 1 (3 * Real.log M / ((16 * Real.log (certificateFieldSize p) + Real.log 4) * π *
            ((certificateFieldSize p : ℝ) ^ 2 + 1))) ≤ L := by
  obtain ⟨K, _, _, _, hK, hfam⟩ := exists_component_family hp
  have hq : Fintype.card K = certificateFieldSize p :=
    hK.trans (certificateFieldSize_eq_pow p).symm
  have hQ2 : 2 ≤ Fintype.card K := by rw [hq]; exact two_le_certificateFieldSize hp
  rw [← hq] at hM ⊢
  obtain ⟨hm3, hVM, hMup⟩ := level_facts hQ2 (show 4 * Fintype.card K ^ (4 * 3) ≤ M from hM)
  set m := Nat.log (Fintype.card K ^ 4) (M / 4) with hmdef
  obtain ⟨N, hsimple, hconn, hcap, hleaf, -, hS, hE, hV, hcyc, hcert⟩ := hfam m hm3
  have hVM' : Fintype.card N.V ≤ M := hV.trans hVM
  let ι : N.V → Fin M := fun v => Fin.castLE hVM' (Fintype.equivFin N.V v)
  have hι : Function.Injective ι := fun a b h =>
    (Fintype.equivFin N.V).injective (Fin.castLE_injective hVM' h)
  have : Nonempty N.S := Fintype.card_pos_iff.1 hS
  have hterm : ∀ i, N.src i ≠ N.snk i := fun i => hleaf.2.2.1 i i
  have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (0 : ℝ) < m := by linarith
  have hlam : (0 : ℝ) < (Fintype.card K : ℝ) ^ 2 + 1 := by positivity
  have hEr : (Fintype.card N.E : ℝ) ≤ ((Fintype.card K : ℝ) ^ 2 + 1) * Fintype.card N.S := by
    have h : ((Fintype.card N.E : ℕ) : ℝ) ≤
        ((Fintype.card K * Fintype.card K + 1) * Fintype.card N.S : ℕ) := by exact_mod_cast hE
    push_cast at h
    rw [sq]
    exact h
  have hℓ0 : 0 < 2 * π / m := div_pos (by positivity) hm0
  have hℓπ : 2 * π / m < π := by
    rw [div_lt_iff₀ hm0]
    nlinarith [pi_pos]
  have hcyc' : ∀ v (c : N.underlyingGraph.Walk v v), c.IsCycle → m ≤ c.length :=
    fun v c hc => B0082.Network.girth_le_length_of_isCycle N hcyc c hc
  have hmm : 2 * π ≤ 2 * π / m * m := (div_mul_cancel₀ _ hm0.ne').ge
  have hpath : ∀ i (w : N.underlyingGraph.Walk (N.src i) (N.snk i)), m - 1 ≤ w.length :=
    fun i w => by
      have := B0082.Network.girth_le_walk_length_add_one N hcyc i w
      omega
  have hr : π ≤ 2 * π / m * ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, div_mul_eq_mul_div, le_div_iff₀ hm0]
    nlinarith [pi_pos]
  have hcone : ∀ d ∈ strassenMetricCone.{u} (Fin M),
      ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2) :=
    fun d hd => B0128.Network.sum_le_sum_of_mem_strassenMetricCone_of_finite hcert hcap
      hsimple.1 hterm hι hd
  obtain ⟨X, i1, i2, x, h1, h2, -, h4, h5, h6⟩ := cor_network_distortion_ratio N ι hι hℓ0 hℓπ
    hconn hcyc' hmm hpath hr hsimple.1 hterm hcone rfl hlam hEr
  have hM2 : 2 ≤ M := by
    have : 1 ≤ Fintype.card K ^ 12 := Nat.one_le_pow _ _ (by omega)
    omega
  refine ⟨X, i1, i2, x, h1, h2, h4, h5, fun d hd L hL => max_le
    (one_le_of_two_sided hM2 h5 d L hL) ?_⟩
  have hb := h6 d hd L hL
  have hQr : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast hQ2
  have hlQ : 0 ≤ Real.log (Fintype.card K) := Real.log_nonneg (by linarith)
  have hl2 := real_log_two_pos
  have hMb := log_le_level hQ2 (m + 1) hMup (by omega)
  rw [log_four_eq] at hMb ⊢
  push_cast at hMb
  have h1' : 3 * Real.log M ≤ m * (16 * Real.log (Fintype.card K) + 2 * Real.log 2) := by
    nlinarith
  have hD : 0 < (16 * Real.log (Fintype.card K) + 2 * Real.log 2) * π *
      ((Fintype.card K : ℝ) ^ 2 + 1) := mul_pos (mul_pos (by linarith) pi_pos) hlam
  rw [div_le_iff₀ hD]
  rw [div_le_iff₀ (mul_pos pi_pos hlam)] at hb
  have hD' : 0 ≤ 16 * Real.log (Fintype.card K) + 2 * Real.log 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hb hD']

theorem chord_factor_le (m : ℕ) (hm : 4 ≤ m) :
    4 * ((m : ℝ) + 1) * Real.sin (π / m) ≤ 20 * Real.sin (π / 4) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2n : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs2 : (1.4142 : ℝ) ≤ √2 := by nlinarith
  have hpl := Real.pi_lt_d2
  have hpg := Real.pi_gt_d2
  rcases (show m = 4 ∨ m = 5 ∨ m = 6 ∨ 7 ≤ m by omega) with h | h | h | h
  · subst h
    norm_num
  · subst h
    have hc := Real.cos_pi_div_five
    have hsc := Real.sin_sq_add_cos_sq (π / 5)
    have hs0 : 0 ≤ Real.sin (π / 5) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5n : (2.236 : ℝ) ≤ √5 := by nlinarith [Real.sqrt_nonneg 5]
    rw [hc] at hsc
    rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, Real.sin_pi_div_four]
    have hsq : (24 * Real.sin (π / 5)) ^ 2 ≤ (10 * √2) ^ 2 := by nlinarith
    nlinarith
  · subst h
    rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, Real.sin_pi_div_six, Real.sin_pi_div_four]
    linarith
  · have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast h
    have hm0 : (0 : ℝ) < m := by linarith
    have hx0 : 0 < π / m := div_pos Real.pi_pos hm0
    have hx1 : π / m ≤ 0.45 := by
      rw [div_le_iff₀ hm0]
      nlinarith
    have hxm : (m : ℝ) * (π / m) = π := by
      rw [mul_comm]
      exact div_mul_cancel₀ π hm0.ne'
    have hb := Real.sin_bound (x := π / m) (by rw [abs_of_pos hx0]; linarith)
    rw [abs_of_pos hx0] at hb
    have hsin : Real.sin (π / m) ≤ π / m - (π / m) ^ 3 / 6 + (π / m) ^ 5 / 100 := by
      linarith [le_abs_self (Real.sin (π / m) - (π / m - (π / m) ^ 3 / 6))]
    have hx2 : (π / m) ^ 2 ≤ 0.2025 := by nlinarith
    have hP : (π / m) ^ 4 ≤ 0.2025 * (π / m) ^ 2 := by
      rw [show (π / m) ^ 4 = (π / m) ^ 2 * (π / m) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
    have hx3 : 0 ≤ (π / m) ^ 3 := pow_nonneg hx0.le 3
    have hQ : 0 ≤ 1 - (π / m) ^ 2 / 6 + (π / m) ^ 4 / 100 := by
      nlinarith [pow_nonneg hx0.le 4]
    rw [Real.sin_pi_div_four]
    calc 4 * ((m : ℝ) + 1) * Real.sin (π / m) ≤
        4 * ((m : ℝ) + 1) * (π / m - (π / m) ^ 3 / 6 + (π / m) ^ 5 / 100) :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = 4 * (π + π / m) * (1 - (π / m) ^ 2 / 6 + (π / m) ^ 4 / 100) := by
          linear_combination (4 * (1 - (π / m) ^ 2 / 6 + (π / m) ^ 4 / 100)) * hxm
      _ ≤ 4 * (3.15 + π / m) * (1 - (π / m) ^ 2 / 6 + 0.2025 * (π / m) ^ 2 / 100) :=
          mul_le_mul (by linarith) (by linarith) hQ (by linarith)
      _ ≤ 14.14 := by
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ 0.45 - π / m by linarith)
            (show (0 : ℝ) ≤ 1.478 - π / m by linarith)]
      _ ≤ 20 * (√2 / 2) := by linarith

theorem log_certificateFieldSize_ge {p : ℕ} (hp : p.Prime) :
    (1.6 : ℝ) ≤ Real.log (certificateFieldSize p) := by
  have h5 : 5 ≤ p ^ Nat.clog p 5 := Nat.le_pow_clog hp.one_lt 5
  have hq25 : 25 ≤ certificateFieldSize p := by
    unfold certificateFieldSize
    nlinarith
  have hq : (25 : ℝ) ≤ certificateFieldSize p := by exact_mod_cast hq25
  have hl5 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5 by norm_num)
  have h25 : Real.log 25 = 2 * Real.log 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hle := Real.log_le_log (by norm_num) hq
  norm_num at hl5
  linarith

theorem chord_core {m : ℕ} (hm : 3 ≤ m) {A l2 lM : ℝ} (hA : 1.6 ≤ A) (hl2 : 0 ≤ l2)
    (hl21 : l2 ≤ 1) (hM : lM ≤ 2 * l2 + 4 * ((m : ℝ) + 1) * A) :
    lM * Real.sin (π / m) ≤ (20 * A + 2 * l2) * Real.sin (π / 4) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs0 : 0 ≤ Real.sin (π / m) := Real.sin_nonneg_of_nonneg_of_le_pi
    (div_nonneg Real.pi_pos.le hm0.le) (div_le_self Real.pi_pos.le (by exact_mod_cast
      (show 1 ≤ m by omega)))
  have h1 := mul_le_mul_of_nonneg_right hM hs0
  rcases (show m = 3 ∨ 4 ≤ m by omega) with h | h
  · subst h
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at h1 ⊢
    rw [Real.sin_pi_div_three] at h1 ⊢
    rw [Real.sin_pi_div_four]
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3n : 0 ≤ √3 := Real.sqrt_nonneg 3
    have hs3 : √3 ≤ 1.7321 := by nlinarith
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2n : 0 ≤ √2 := Real.sqrt_nonneg 2
    have hs2 : (1.4142 : ℝ) ≤ √2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs3 (show (0 : ℝ) ≤ 2 * l2 + 16 * A by linarith),
      mul_le_mul_of_nonneg_left hs2 (show (0 : ℝ) ≤ 20 * A + 2 * l2 by linarith)]
  · have hf := chord_factor_le m h
    have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast h
    have hle : Real.sin (π / m) ≤ Real.sin (π / 4) := by
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
      · linarith [div_nonneg Real.pi_pos.le hm0.le, Real.pi_pos]
      · linarith [Real.pi_pos]
      · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm4
    nlinarith [mul_le_mul_of_nonneg_left hle hl2, mul_le_mul_of_nonneg_right hf
      (show (0 : ℝ) ≤ A by linarith)]

theorem cor_distortion_coefficient_chord (p : ℕ) (hp : p.Prime) (M : ℕ)
    (hM : 4 * certificateFieldSize p ^ 12 ≤ M) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : Fin M → X),
      IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
      IsFiniteUnionOfPlanarConvexSets X ∧ Function.Injective x ∧
      ∀ d ∈ strassenMetricCone.{u} (Fin M), ∀ L : ℝ,
        (∀ i j, i ≠ j → dist (x i) (x j) ≤ d i j ∧ d i j ≤ L * dist (x i) (x j)) →
          max 1 (Real.log M / ((20 * Real.log (certificateFieldSize p) + Real.log 4) *
            Real.sin (π / 4) * ((certificateFieldSize p : ℝ) ^ 2 + 1))) ≤ L := by
  have hA := log_certificateFieldSize_ge hp
  obtain ⟨K, _, _, _, hK, hfam⟩ := exists_component_family hp
  have hq : Fintype.card K = certificateFieldSize p :=
    hK.trans (certificateFieldSize_eq_pow p).symm
  have hQ2 : 2 ≤ Fintype.card K := by rw [hq]; exact two_le_certificateFieldSize hp
  rw [← hq] at hM hA ⊢
  obtain ⟨hm3, hVM, hMup⟩ := level_facts hQ2 (show 4 * Fintype.card K ^ (4 * 3) ≤ M from hM)
  set m := Nat.log (Fintype.card K ^ 4) (M / 4) with hmdef
  obtain ⟨N, hsimple, hconn, hcap, hleaf, -, hS, hE, hV, hcyc, hcert⟩ := hfam m hm3
  have hVM' : Fintype.card N.V ≤ M := hV.trans hVM
  let ι : N.V → Fin M := fun v => Fin.castLE hVM' (Fintype.equivFin N.V v)
  have hι : Function.Injective ι := fun a b h =>
    (Fintype.equivFin N.V).injective (Fin.castLE_injective hVM' h)
  have : Nonempty N.S := Fintype.card_pos_iff.1 hS
  have hterm : ∀ i, N.src i ≠ N.snk i := fun i => hleaf.2.2.1 i i
  have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (0 : ℝ) < m := by linarith
  have hlam : (0 : ℝ) < (Fintype.card K : ℝ) ^ 2 + 1 := by positivity
  have hEr : (Fintype.card N.E : ℝ) ≤ ((Fintype.card K : ℝ) ^ 2 + 1) * Fintype.card N.S := by
    have h : ((Fintype.card N.E : ℕ) : ℝ) ≤
        ((Fintype.card K * Fintype.card K + 1) * Fintype.card N.S : ℕ) := by exact_mod_cast hE
    push_cast at h
    rw [sq]
    exact h
  have hSr : (0 : ℝ) < Fintype.card N.S := by exact_mod_cast hS
  have hℓ0 : 0 < 2 * π / m := div_pos (by positivity) hm0
  have hℓπ : 2 * π / m < π := by
    rw [div_lt_iff₀ hm0]
    nlinarith [Real.pi_pos]
  have hcyc' : ∀ v (c : N.underlyingGraph.Walk v v), c.IsCycle → m ≤ c.length :=
    fun v c hc => B0082.Network.girth_le_length_of_isCycle N hcyc c hc
  have hmm : 2 * π ≤ 2 * π / m * m := (div_mul_cancel₀ _ hm0.ne').ge
  have hpath : ∀ i (w : N.underlyingGraph.Walk (N.src i) (N.snk i)), m - 1 ≤ w.length :=
    fun i w => by
      have := B0082.Network.girth_le_walk_length_add_one N hcyc i w
      omega
  have hr : π ≤ 2 * π / m * ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, div_mul_eq_mul_div, le_div_iff₀ hm0]
    nlinarith [Real.pi_pos]
  have hcone : ∀ d ∈ strassenMetricCone.{u} (Fin M),
      ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2) :=
    fun d hd => B0128.Network.sum_le_sum_of_mem_strassenMetricCone_of_finite hcert hcap
      hsimple.1 hterm hι hd
  obtain ⟨X, i1, i2, x, h1, h2, -, h4, h5, h6⟩ := distortion_of_network_ball_chord N ι hι hℓ0
    hℓπ hconn hcyc' hmm hpath hr hsimple.1 hterm hcone
  have hM2 : 2 ≤ M := by
    have : 1 ≤ Fintype.card K ^ 12 := Nat.one_le_pow _ _ (by omega)
    omega
  refine ⟨X, i1, i2, x, h1, h2, h4, h5, fun d hd L hL => ?_⟩
  have hL1 : 1 ≤ L := one_le_of_two_sided hM2 h5 d L hL
  refine max_le hL1 ?_
  have hb := h6 d hd L hL
  rw [show 2 * π / m / 2 = π / m by ring] at hb
  have hsm : 0 ≤ Real.sin (π / m) := Real.sin_nonneg_of_nonneg_of_le_pi
    (div_nonneg Real.pi_pos.le hm0.le) (div_le_self Real.pi_pos.le (by linarith))
  have h7 : L * Real.sin (π / m) * Fintype.card N.E ≤
      L * Real.sin (π / m) * (((Fintype.card K : ℝ) ^ 2 + 1) * Fintype.card N.S) :=
    mul_le_mul_of_nonneg_left hEr (mul_nonneg (by linarith) hsm)
  have hone : 1 ≤ L * ((Fintype.card K : ℝ) ^ 2 + 1) * Real.sin (π / m) := by nlinarith
  have hl2 := real_log_two_pos
  have hl21 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hMb := log_le_level hQ2 (m + 1) hMup (by omega)
  rw [log_four_eq] at hMb ⊢
  push_cast at hMb
  have hcore := chord_core hm3 hA hl2.le hl21 (lM := Real.log M) (by linarith)
  have hs4 : 0 < Real.sin (π / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  have hD : 0 < (20 * Real.log (Fintype.card K) + 2 * Real.log 2) * Real.sin (π / 4) *
      ((Fintype.card K : ℝ) ^ 2 + 1) := mul_pos (mul_pos (by linarith) hs4) hlam
  have hlM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  rw [div_le_iff₀ hD]
  nlinarith [mul_le_mul_of_nonneg_left hone hlM, mul_le_mul_of_nonneg_left hcore
    (show (0 : ℝ) ≤ L * ((Fintype.card K : ℝ) ^ 2 + 1) by nlinarith)]

end P0036Cayley
