module

public import P0036Cayley.Growth
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open scoped ENNReal

theorem cor_growth_family {p : ℕ} (hp : p.Prime) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K p),
      Fintype.card K = certificateFieldSize p ∧ ∀ m : ℕ, 3 ≤ m → ∃ N : Network,
        N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
        0 < Fintype.card N.S ∧ m ≤ Fintype.card N.V ∧
        Fintype.card N.V ≤ 4 * certificateFieldSize p ^ (4 * m) ∧
        (∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
          IsCycle N.augmentedEnds c v → m ≤ n + 1) ∧ N.CertifiesRate K 1 1 ∧
        N.fractionalFlowRate ≤
          ENNReal.ofReal (((certificateFieldSize p : ℝ) ^ 2 + 1) / ((m : ℝ) - 1)) ∧
        (∀ (K' : Type u) [Field K'] [CharZero K'], N.linearCertificateRate K' ≤
          ENNReal.ofReal (((certificateFieldSize p : ℝ) ^ 2 + 1) / ((m : ℝ) - 1))) ∧
        (((m : ℝ) - 1) / (20 * ((certificateFieldSize p : ℝ) ^ 2 + 1)) - 1) * Real.log 2 ≤
          Real.log (Fintype.card N.V) := by
  obtain ⟨K, iF, iT, iC, hK, hfam⟩ := B0082.exists_component_family hp
  have hqK : certificateFieldSize p = Fintype.card K := by rw [certificateFieldSize_eq_pow, hK]
  refine ⟨K, iF, iT, iC, hqK.symm, fun m hm => ?_⟩
  obtain ⟨N, hs, hc, hcap, hl, -, hS, hE, hV, hcyc, hC⟩ := hfam m hm
  obtain ⟨i⟩ := Fintype.card_pos_iff.1 hS
  have hmV : m ≤ Fintype.card N.V := B0082.Network.girth_le_card N hc hcyc i
  have hr := B0082.Network.rates_le.{u} N hc (g := m) (by omega) hcyc hE hcap hS
  have hlamEq : ((Fintype.card K * Fintype.card K + 1 : ℕ) : ℝ) =
      (certificateFieldSize p : ℝ) ^ 2 + 1 := by
    rw [hqK]
    push_cast
    ring
  rw [hlamEq] at hr
  refine ⟨N, hs, hc, hcap, hl, hS, hmV, by rw [hqK]; exact hV, hcyc, hC, hr.1, hr.2, ?_⟩
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hkey := one_le_of_rate_chain hC hr.1
  rw [mul_div_assoc', le_div_iff₀ hm1, one_mul] at hkey
  have ht0 : (B0128.Network.terminals N).card ≠ 0 :=
    Finset.card_ne_zero.2 ⟨N.src i, B0128.Network.src_mem_terminals N i⟩
  have hpow : 2 ^ Nat.log 2 (B0128.Network.terminals N).card ≤ Fintype.card N.V :=
    (Nat.pow_log_le_self 2 ht0).trans (Finset.card_le_univ _)
  have hlog2 : (Nat.log 2 (B0128.Network.terminals N).card : ℝ) * Real.log 2 ≤
      Real.log (Fintype.card N.V) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  have hdiv : ((m : ℝ) - 1) / (20 * ((certificateFieldSize p : ℝ) ^ 2 + 1)) - 1 ≤
      Nat.log 2 (B0128.Network.terminals N).card := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  calc _ ≤ (Nat.log 2 (B0128.Network.terminals N).card : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hdiv (Real.log_nonneg one_le_two)
    _ ≤ _ := hlog2

theorem cor_graph_distance {p : ℕ} (hp : p.Prime) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K p),
      Fintype.card K = certificateFieldSize p ∧ ∀ m : ℕ, 3 ≤ m → ∃ N : Network,
        N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
        Fintype.card N.V ≤ 4 * certificateFieldSize p ^ (4 * m) ∧
        (∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
          IsCycle N.augmentedEnds c v → m ≤ n + 1) ∧ N.CertifiesRate K 1 1 ∧
        ∀ d ∈ strassenMetricCone.{u} N.V, ∀ L : ℝ,
          (∀ x y, x ≠ y → (N.underlyingGraph.dist x y : ℝ) ≤ d x y ∧
            d x y ≤ L * N.underlyingGraph.dist x y) →
          ((m : ℝ) - 1) / ((certificateFieldSize p : ℝ) ^ 2 + 1) ≤ L ∧
          Real.log (Fintype.card N.V) / (2 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
            (3 + 4 * Real.log (certificateFieldSize p))) ≤ L := by
  classical
  obtain ⟨K, iF, iT, iC, hK, hfam⟩ := B0082.exists_component_family hp
  have hqK : certificateFieldSize p = Fintype.card K := by rw [certificateFieldSize_eq_pow, hK]
  refine ⟨K, iF, iT, iC, hqK.symm, fun m hm => ?_⟩
  obtain ⟨N, hs, hc, hcap, hl, -, hS, hE, hV, hcyc, hC⟩ := hfam m hm
  refine ⟨N, hs, hc, hcap, hl, by rw [hqK]; exact hV, hcyc, hC, fun d hd L hL => ?_⟩
  have hcone := B0128.Network.sum_le_sum_of_mem_strassenMetricCone_of_finite (N := N) (ι := id)
    hC hcap hs.1 (fun i => hl.2.2.1 i i) Function.injective_id hd
  have hsess : ∀ i, (m : ℝ) - 1 ≤ d (N.src i) (N.snk i) := by
    intro i
    have h1 := B0082.Network.girth_le_dist_add_one N hc hcyc i
    have h2 := (hL _ _ (hl.2.2.1 i i)).1
    have h1' : (m : ℝ) ≤ (N.underlyingGraph.dist (N.src i) (N.snk i) : ℝ) + 1 := by
      exact_mod_cast h1
    linarith
  have hedge : ∀ e, d (N.ends e).1 (N.ends e).2 ≤ L := by
    intro e
    have hadj := B0082.Network.adj_of_ends N (hs.1 e)
    have h1 := (hL _ _ (hs.1 e)).2
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj, Nat.cast_one, mul_one] at h1
    exact h1
  have hS' : (0 : ℝ) < Fintype.card N.S := by exact_mod_cast hS
  have hsum : ((m : ℝ) - 1) * Fintype.card N.S ≤ L * Fintype.card N.E := by
    calc ((m : ℝ) - 1) * Fintype.card N.S = ∑ _i : N.S, ((m : ℝ) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i, d (N.src i) (N.snk i) := Finset.sum_le_sum fun i _ => hsess i
      _ ≤ ∑ e, d (N.ends e).1 (N.ends e).2 := hcone
      _ ≤ ∑ _e : N.E, L := Finset.sum_le_sum fun e _ => hedge e
      _ = L * Fintype.card N.E := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hL0 : 0 ≤ L := by
    by_contra hneg
    push Not at hneg
    have h0 : L * Fintype.card N.E ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)
    nlinarith [mul_pos hm1 hS']
  have hE' : (Fintype.card N.E : ℝ) ≤
      ((certificateFieldSize p : ℝ) ^ 2 + 1) * Fintype.card N.S := by
    have h : ((Fintype.card N.E : ℕ) : ℝ) ≤
        ((Fintype.card K * Fintype.card K + 1) * Fintype.card N.S : ℕ) := by
      exact_mod_cast hE
    rw [hqK]
    push_cast at h
    calc _ ≤ _ := h
      _ = _ := by ring
  have hlam : (0 : ℝ) < (certificateFieldSize p : ℝ) ^ 2 + 1 := by positivity
  have hmain : (m : ℝ) - 1 ≤ L * ((certificateFieldSize p : ℝ) ^ 2 + 1) := by
    have h3 := mul_le_mul_of_nonneg_left hE' hL0
    have h4 : ((m : ℝ) - 1) * Fintype.card N.S ≤
        (L * ((certificateFieldSize p : ℝ) ^ 2 + 1)) * Fintype.card N.S := by
      calc _ ≤ L * Fintype.card N.E := hsum
        _ ≤ _ := h3
        _ = _ := by ring
    exact le_of_mul_le_mul_right h4 hS'
  refine ⟨by rw [div_le_iff₀ hlam]; exact hmain, ?_⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.1 hS
  have hmV : m ≤ Fintype.card N.V := B0082.Network.girth_le_card N hc hcyc i
  have hest := B0082.log_estimate (q := Fintype.card K) (lam := 1) Fintype.card_pos hm hmV hV
    zero_le_one
  have hV1 : (1 : ℝ) < Fintype.card N.V := by
    have : (3 : ℝ) ≤ Fintype.card N.V := by exact_mod_cast hm.trans hmV
    linarith
  have hlogV : 0 < Real.log (Fintype.card N.V) := Real.log_pos hV1
  rw [div_le_div_iff₀ hm1 hlogV] at hest
  have hq0 : 0 ≤ Real.log (Fintype.card K) := Real.log_natCast_nonneg _
  rw [hqK] at hmain ⊢
  have hA : 0 < 2 * ((Fintype.card K : ℝ) ^ 2 + 1) * (3 + 4 * Real.log (Fintype.card K)) :=
    mul_pos (mul_pos two_pos (by positivity)) (by linarith)
  rw [div_le_iff₀ hA]
  have h5 := mul_le_mul_of_nonneg_left hmain
    (show (0 : ℝ) ≤ 2 * (3 + 4 * Real.log (Fintype.card K)) by linarith)
  nlinarith [h5, hest]

end P0036Cayley
