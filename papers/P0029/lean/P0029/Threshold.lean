module

public import P0029.Theorems
public import P0029.Estimates
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Ring.Parity

@[expose] public section

namespace P0029

open B0029.Statements Finset

def Feasible (n d q : ℕ) : Prop := ∃ P, Partitions n d q P

noncomputable def maxThreshold (n d : ℕ) : ℕ := sSup {q | Feasible n d q}

theorem feasible_mono {n d q r : ℕ} (h : Feasible n d q) (le : r ≤ q) : Feasible n d r := by
  obtain ⟨P, valid, cover⟩ := h
  refine ⟨P, fun I hI => ?_, cover⟩
  obtain ⟨a, b, c, e⟩ := valid I hI
  exact ⟨a, b, c, le.trans e⟩

theorem cor_empty_range {n d : ℕ} (h : n < d) (q : ℕ) :
    Feasible n d q ∧ ∀ P, Partitions n d q P → P = ∅ := by
  refine ⟨⟨∅, fun I hI => absurd hI (notMem_empty I), fun S hS hd => ?_⟩, fun P hP => ?_⟩
  · have := (card_le_card hS).trans_eq (card_range n)
    omega
  · refine eq_empty_iff_forall_notMem.mpr fun I hI => ?_
    obtain ⟨a, b, c, _⟩ := hP.1 I hI
    have := (card_le_card (b.trans c)).trans_eq (card_range n)
    omega

theorem cor_degree_zero (n q : ℕ) : Feasible n 0 q ↔ q ≤ n := by
  constructor
  · intro h
    simpa using thm_upper n 0 q (Nat.zero_le n) h
  · intro hq
    refine ⟨{(∅, range n)}, fun I hI => ?_, fun S hS _ => ⟨(∅, range n),
      ⟨mem_singleton_self _, empty_subset _, hS⟩, fun I hI => mem_singleton.mp hI.1⟩⟩
    rw [mem_singleton.mp hI]
    exact ⟨Nat.zero_le _, empty_subset _, Subset.rfl, hq.trans (card_range n).ge⟩

theorem cor_full_rank (n q : ℕ) : Feasible n n q ↔ q ≤ n := by
  constructor
  · intro h
    simpa using thm_upper n n q le_rfl h
  · intro hq
    refine ⟨{(range n, range n)}, fun I hI => ?_, fun S hS hc => ?_⟩
    · rw [mem_singleton.mp hI]
      exact ⟨(card_range n).ge, Subset.rfl, Subset.rfl, hq.trans (card_range n).ge⟩
    have eq : S = range n := eq_of_subset_of_card_le hS (by rw [card_range]; exact hc)
    subst eq
    exact ⟨(range n, range n), ⟨mem_singleton_self _, Subset.rfl, Subset.rfl⟩,
      fun I hI => mem_singleton.mp hI.1⟩

theorem feasible_zero (n d : ℕ) : Feasible n d 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · exact (cor_degree_zero n 0).mpr (Nat.zero_le n)
  · exact feasible_mono (thm_sqrt n d pos) (Nat.zero_le _)

theorem bddAbove_feasible {n d : ℕ} (nd : d ≤ n) : BddAbove {q | Feasible n d q} :=
  ⟨d + (n - d) / (d + 1), fun q hq => thm_upper n d q nd hq⟩

theorem cor_isGreatest {n d : ℕ} (nd : d ≤ n) :
    IsGreatest {q | Feasible n d q} (maxThreshold n d) :=
  ⟨Nat.sSup_mem ⟨0, feasible_zero n d⟩ (bddAbove_feasible nd),
    fun _ hq => le_csSup (bddAbove_feasible nd) hq⟩

theorem cor_feasible_iff {n d q : ℕ} (nd : d ≤ n) : Feasible n d q ↔ q ≤ maxThreshold n d :=
  ⟨fun h => (cor_isGreatest nd).2 h, fun h => feasible_mono (cor_isGreatest nd).1 h⟩

theorem cor_maxThreshold_le {n d : ℕ} (nd : d ≤ n) :
    maxThreshold n d ≤ d + (n - d) / (d + 1) :=
  thm_upper n d _ nd (cor_isGreatest nd).1

theorem cor_maxThreshold_eq {n d : ℕ} (pos : 1 ≤ d) (nd : d ≤ n)
    (h : d ≤ 3 ∨ n ≤ d ^ 2 + 5 * d + 2) : maxThreshold n d = d + (n - d) / (d + 1) := by
  refine le_antisymm (cor_maxThreshold_le nd) ((cor_feasible_iff nd).mp ?_)
  rcases h with h | h
  · exact thm_exact_small_degree n d pos h nd
  · exact thm_exact_quadratic n d pos nd h

theorem cor_feasible_iff_exact {n d q : ℕ} (pos : 1 ≤ d) (nd : d ≤ n)
    (h : d ≤ 3 ∨ n ≤ d ^ 2 + 5 * d + 2) : Feasible n d q ↔ q ≤ d + (n - d) / (d + 1) := by
  rw [cor_feasible_iff nd, cor_maxThreshold_eq pos nd h]

theorem cor_lower_bounds {n d : ℕ} (pos : 1 ≤ d) (nd : d ≤ n) :
    d ≤ maxThreshold n d ∧ Nat.sqrt (4 * (n + 1)) - 2 ≤ maxThreshold n d ∧
      n / (d + 3) + (d - 1) / 2 ≤ maxThreshold n d ∧
      d - 1 + ((d + 1) * (n / ((d + 1) * (d + 3) / 2)) + 1) / 2 ≤ maxThreshold n d ∧
      ∀ k : ℕ, 2 * k + 2 ≤ d → d + k * (n / (d * (k + 2))) ≤ maxThreshold n d := by
  refine ⟨?_, (cor_feasible_iff nd).mp (thm_sqrt n d pos),
    (cor_feasible_iff nd).mp (thm_linear n d pos nd),
    (cor_feasible_iff nd).mp (B0029.ResidueColoring.hasPartition_linearQ (by omega) nd),
    fun k hk => (cor_feasible_iff nd).mp (B0029.ResidueColoring.hasPartition_scaled hk nd)⟩
  by_cases small : d ≤ 3
  · rw [cor_maxThreshold_eq pos nd (.inl small)]
    exact Nat.le_add_right _ _
  · have h : Feasible n d (d + 0 * (n / (d * (0 + 2)))) :=
      B0029.ResidueColoring.hasPartition_scaled (by omega) nd
    exact (cor_feasible_iff nd).mp (feasible_mono h (by simp))

theorem cor_deficit {n d : ℕ} (pos : 1 ≤ d) (nd : d ≤ n) :
    d * (d + (n - d) / (d + 1) - maxThreshold n d) ≤ 5 * ((n - d) / (d + 1)) + 2 * d := by
  obtain ⟨q, bound, hq⟩ := thm_approx n d pos nd
  have le : q ≤ maxThreshold n d := (cor_feasible_iff nd).mp hq
  exact (Nat.mul_le_mul_left d (Nat.sub_le_sub_left le _)).trans bound

theorem ratio_bounds (d t D : ℕ) (pos : 1 ≤ d) (hD : D ≤ d + t)
    (h : d * (d + t - D) ≤ 5 * t + 2 * d) :
    (0 : ℝ) ≤ 1 - (D : ℝ) / ((d + t : ℕ) : ℝ) ∧
      1 - (D : ℝ) / ((d + t : ℕ) : ℝ) ≤ (5 * (t : ℝ) + 2 * d) / (d * ((d + t : ℕ) : ℝ)) ∧
      (5 * (t : ℝ) + 2 * d) / (d * ((d + t : ℕ) : ℝ)) ≤ 5 / d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast pos
  have hD' : (D : ℝ) ≤ d + t := by exact_mod_cast hD
  have h' : (d : ℝ) * ((d : ℝ) + t - D) ≤ 5 * t + 2 * d := by
    have := (Nat.cast_le (α := ℝ)).mpr h
    push_cast [Nat.cast_sub hD] at this
    linarith
  push_cast
  have hT : (0 : ℝ) < d + t := by positivity
  have e : (D : ℝ) / (d + t) * (d + t) = D := div_mul_cancel₀ _ hT.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_nonneg, div_le_one hT]
    exact hD'
  · rw [le_div_iff₀ (by positivity)]
    calc (1 - (D : ℝ) / (d + t)) * (d * (d + t))
        = d * (d + t) - d * ((D : ℝ) / (d + t) * (d + t)) := by ring
      _ = d * ((d : ℝ) + t - D) := by rw [e]; ring
      _ ≤ 5 * t + 2 * d := h'
  · rw [div_le_div_iff₀ (by positivity) hd]
    have ht : (0 : ℝ) ≤ t := by positivity
    nlinarith

theorem cor_ratio {n d : ℕ} (pos : 1 ≤ d) (nd : d ≤ n) :
    (0 : ℝ) ≤ 1 - (maxThreshold n d : ℝ) / ((d + (n - d) / (d + 1) : ℕ) : ℝ) ∧
      1 - (maxThreshold n d : ℝ) / ((d + (n - d) / (d + 1) : ℕ) : ℝ) ≤
        (5 * (((n - d) / (d + 1) : ℕ) : ℝ) + 2 * d) /
          (d * ((d + (n - d) / (d + 1) : ℕ) : ℝ)) ∧
      (5 * (((n - d) / (d + 1) : ℕ) : ℝ) + 2 * d) /
          (d * ((d + (n - d) / (d + 1) : ℕ) : ℝ)) ≤ 5 / d :=
  ratio_bounds d _ _ pos (cor_maxThreshold_le nd) (cor_deficit pos nd)

theorem cor_uniform (ε : ℝ) (hε : 0 < ε) : ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ n d : ℕ, d₀ ≤ d → d ≤ n →
    |(maxThreshold n d : ℝ) / ((d + (n - d) / (d + 1) : ℕ) : ℝ) - 1| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (5 / ε)
  refine ⟨N + 1, by omega, fun n d hd nd => ?_⟩
  have pos : 1 ≤ d := by omega
  obtain ⟨h0, h1, h2⟩ := cor_ratio pos nd
  have hdr : (0 : ℝ) < d := by exact_mod_cast pos
  have big : (5 / ε : ℝ) < d := by
    have : ((N + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd
    push_cast at this
    linarith
  have small : (5 : ℝ) / d < ε := by
    rw [div_lt_iff₀ hdr]
    rw [div_lt_iff₀ hε] at big
    linarith
  rw [abs_sub_comm, abs_of_nonneg h0]
  linarith

theorem cor_explicit {n d : ℕ} (pos : 1 ≤ d) (nd : d ≤ n) :
    Feasible n d (d + (n - d) / (d + 1) - (5 * ((n - d) / (d + 1)) + 2 * d) / d) := by
  have h := cor_deficit pos nd
  have le : d + (n - d) / (d + 1) - maxThreshold n d ≤ (5 * ((n - d) / (d + 1)) + 2 * d) / d :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h)
  exact (cor_feasible_iff nd).mpr (by omega)

theorem cor_linear_bound {n d : ℕ} (pos : 1 ≤ d) (nd : d ≤ n) :
    n < (d + 3) * (maxThreshold n d + 1 - (d - 1) / 2) := by
  have h : n / (d + 3) + (d - 1) / 2 ≤ maxThreshold n d :=
    (cor_feasible_iff nd).mp (thm_linear n d pos nd)
  have h2 : n / (d + 3) + 1 ≤ maxThreshold n d + 1 - (d - 1) / 2 := by omega
  exact (Nat.lt_mul_div_succ n (by omega)).trans_le (Nat.mul_le_mul_left _ h2)

theorem cor_lower_bounds_basic {n d : ℕ} (pos : 1 ≤ d) (nd : d ≤ n) :
    d ≤ maxThreshold n d ∧ Nat.sqrt (4 * (n + 1)) - 2 ≤ maxThreshold n d ∧
      n / (d + 3) + (d - 1) / 2 ≤ maxThreshold n d :=
  ⟨(cor_lower_bounds pos nd).1, (cor_lower_bounds pos nd).2.1, (cor_lower_bounds pos nd).2.2.1⟩

theorem cor_lower_bound_linearQ {n d : ℕ} (pos : 1 ≤ d) (nd : d ≤ n) :
    B0029.ResidueColoring.linearQ n d ≤ maxThreshold n d :=
  (cor_lower_bounds pos nd).2.2.2.1

theorem cor_lower_bound_scaled {n d : ℕ} (pos : 1 ≤ d) (nd : d ≤ n) :
    ∀ k : ℕ, 2 * k + 2 ≤ d → d + k * (n / (d * (k + 2))) ≤ maxThreshold n d :=
  (cor_lower_bounds pos nd).2.2.2.2

theorem approx_trivial {n d : ℕ} (pos : 1 ≤ d) (two : d ≤ 2) :
    d * (d + (n - d) / (d + 1) - 0) ≤ 5 * ((n - d) / (d + 1)) + 2 * d ∧ Feasible n d 0 := by
  refine ⟨?_, feasible_zero n d⟩
  obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
  · omega
  · omega

theorem cor_deficit_sharp {n d : ℕ} (pos : 1 ≤ d) (nd : d ≤ n) :
    2 * d * (B0029.optimalQ n d - maxThreshold n d) ≤ 10 * ((n - d) / (d + 1)) + 3 * d := by
  unfold B0029.optimalQ
  by_cases two : 2 ≤ d
  · obtain ⟨k, m, size, hle, bound⟩ := exists_params_sharp two ((n - d) / (d + 1))
    have base : d + (d + 1) * ((n - d) / (d + 1)) ≤ n := by
      have fit : (n - d) / (d + 1) * (d + 1) ≤ n - d := Nat.div_mul_le_self ..
      rw [Nat.mul_comm (d + 1)]
      omega
    have enough : m ≤ n / (d * (k + 2)) :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr (hle.trans base)
    have good : Feasible n d (d + k * m) :=
      feasible_mono (B0029.ResidueColoring.hasPartition_scaled size nd)
        (Nat.add_le_add_left (Nat.mul_le_mul_left k enough) d)
    have le := (cor_feasible_iff nd).mp good
    refine le_trans (Nat.mul_le_mul_left (2 * d) ?_) bound
    omega
  · have one : d = 1 := by omega
    subst one
    rw [cor_maxThreshold_eq pos nd (.inl (by norm_num))]
    omega

theorem hasPartition_sqrt_seven {n d : ℕ} (pos : 1 ≤ d) :
    B0029.HasPartition n d (Nat.sqrt (4 * n + 7) - 2) := by
  apply B0029.CardCondition.hasPartition
  have large : 2 ≤ Nat.sqrt (4 * n + 7) := Nat.le_sqrt.mpr (by omega)
  have sq := Nat.sqrt_le (4 * n + 7)
  obtain ⟨q, hq⟩ : ∃ q, Nat.sqrt (4 * n + 7) = q + 2 := ⟨_, (Nat.sub_add_cancel large).symm⟩
  rw [hq, Nat.add_sub_cancel]
  rw [hq] at sq
  have le : q ≤ n := by nlinarith
  refine ⟨by omega, le, fun a _ less => .inl ?_⟩
  have h := sq_nonneg ((q : ℤ) - 2 * a)
  zify [less.le, le] at sq ⊢
  nlinarith

theorem sqrt_seven_isLeast {n : ℕ} (pos : 1 ≤ n) :
    IsLeast {t | ∃ d, 1 ≤ d ∧ d ≤ n ∧ t = B0029.optimalQ n d} (Nat.sqrt (4 * n + 7) - 2) := by
  have lo : ∀ d, 1 ≤ d → d ≤ n → Nat.sqrt (4 * n + 7) - 2 ≤ B0029.optimalQ n d :=
    fun d hd nd => B0029.le_optimalQ nd (hasPartition_sqrt_seven hd)
  refine ⟨?_, ?_⟩
  · have sq := Nat.sqrt_le (4 * n + 7)
    have lt : 4 * n + 7 < (Nat.sqrt (4 * n + 7) + 1) * (Nat.sqrt (4 * n + 7) + 1) :=
      Nat.lt_succ_sqrt _
    have three : 3 ≤ Nat.sqrt (4 * n + 7) := Nat.le_sqrt.mpr (by omega)
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' (Nat.sqrt (4 * n + 7))
    · rw [hm] at sq lt three lo ⊢
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have kn : k + 1 ≤ n := by nlinarith
      have up : B0029.optimalQ n (k + 1) ≤ 2 * (k + 2) - 2 := by
        unfold B0029.optimalQ
        rw [show k + 1 + 1 = k + 2 by omega]
        have h : n < (k + 2) * (k + 2) + (k + 1) := by nlinarith
        have : (n - (k + 1)) / (k + 2) < k + 2 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          omega
        omega
      exact ⟨k + 1, by omega, kn, le_antisymm (lo _ (by omega) kn) up⟩
    · rw [hm] at sq lt three lo ⊢
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have kn : k + 1 ≤ n := by nlinarith
      have up : B0029.optimalQ n (k + 1) ≤ 2 * (k + 1) + 1 - 2 := by
        unfold B0029.optimalQ
        rw [show k + 1 + 1 = k + 2 by omega]
        have h : n < (k + 1) * (k + 2) + (k + 1) := by nlinarith
        have : (n - (k + 1)) / (k + 2) < k + 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          omega
        omega
      exact ⟨k + 1, by omega, kn, le_antisymm (lo _ (by omega) kn) up⟩
  · rintro t ⟨d, hd, nd, rfl⟩
    exact lo d hd nd

end P0029
