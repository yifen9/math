module

public import P0060.Basic

public section

namespace P0060

open B0174 Finset

theorem card_near_le_long (c a θ : ℝ) (ha : 0 < a) (hθ : 0 ≤ θ) (M : ℕ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j < M ∧ ∃ n : ℤ, |c + j * a - n| ≤ θ) :
    (J.card : ℝ) ≤ (M * a + 2 * θ + 1) * (2 * θ / a + 1) := by
  classical
  set N := Icc ⌈c - θ⌉ ⌊c + M * a + θ⌋ with hN
  have hsub : J ⊆ N.biUnion fun n => J.filter fun j : ℕ => |c + (j : ℝ) * a - n| ≤ θ := by
    intro j hj
    obtain ⟨hjM, n, hn⟩ := hJ j hj
    rw [mem_biUnion]
    refine ⟨n, ?_, mem_filter.mpr ⟨hj, hn⟩⟩
    rw [abs_le] at hn
    have hjM' : (j : ℝ) * a ≤ M * a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjM.le) ha.le
    have hj0 : 0 ≤ (j : ℝ) * a := mul_nonneg (Nat.cast_nonneg j) ha.le
    rw [hN, mem_Icc]
    constructor
    · exact Int.ceil_le.mpr (by linarith)
    · exact Int.le_floor.mpr (by linarith)
  have hcard : (J.card : ℝ) ≤
      ∑ n ∈ N, (((J.filter fun j : ℕ => |c + (j : ℝ) * a - n| ≤ θ).card : ℕ) : ℝ) := by
    have := (card_le_card hsub).trans card_biUnion_le
    exact_mod_cast this
  have heach : ∀ n ∈ N,
      (((J.filter fun j : ℕ => |c + (j : ℝ) * a - n| ≤ θ).card : ℕ) : ℝ) ≤ 2 * θ / a + 1 :=
    fun n _ => card_le_of_abs_sub_le c a θ ha hθ n _ fun j hj => (mem_filter.mp hj).2
  have e : ((N.card : ℕ) : ℤ) = max (⌊c + M * a + θ⌋ + 1 - ⌈c - θ⌉) 0 := by
    rw [hN, Int.card_Icc, Int.toNat_eq_max]
  have e' : (N.card : ℝ) = ((max (⌊c + M * a + θ⌋ + 1 - ⌈c - θ⌉) 0 : ℤ) : ℝ) := by
    rw [← e, Int.cast_natCast]
  have hNcard : (N.card : ℝ) ≤ M * a + 2 * θ + 1 := by
    rw [e', Int.cast_max, Int.cast_zero]
    refine max_le ?_ (by positivity)
    push_cast
    have h1 := Int.floor_le (c + M * a + θ)
    have h2 := Int.le_ceil (c - θ)
    linarith
  calc (J.card : ℝ) ≤ ∑ n ∈ N, (((J.filter fun j : ℕ => |c + (j : ℝ) * a - n| ≤ θ).card : ℕ) : ℝ) :=
        hcard
    _ ≤ ∑ _n ∈ N, (2 * θ / a + 1) := sum_le_sum heach
    _ = N.card * (2 * θ / a + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (M * a + 2 * θ + 1) * (2 * θ / a + 1) :=
        mul_le_mul_of_nonneg_right hNcard (by positivity)

theorem card_near_int_le_sharp_of_pos {α : Type*} [DecidableEq α] (S : Finset α) (g : α → α)
    (hmap : ∀ y ∈ S, g y ∈ S) (hinj : Set.InjOn g S) (v : α → ℝ) (a θ : ℝ)
    [DecidablePred fun y => ∃ n : ℤ, |v y - n| ≤ θ] (ha : 0 < a) (haθ : a ≤ θ)
    (hv : ∀ y ∈ S, ∃ n : ℤ, v (g y) = v y + a + n) :
    ((S.filter fun y => ∃ n : ℤ, |v y - n| ≤ θ).card : ℝ) ≤ (2 * θ + a) * S.card := by
  classical
  set T := S.filter fun y => ∃ n : ℤ, |v y - n| ≤ θ with hTdef
  have hTS : T ⊆ S := filter_subset _ _
  have hθ0 : 0 ≤ θ := ha.le.trans haθ
  set C := (2 * θ + 1) * (2 * θ / a + 1) with hC
  have hC0 : 0 ≤ C := by positivity
  have key : ∀ M : ℕ, (M : ℝ) * T.card ≤ S.card * ((M * a + 2 * θ + 1) * (2 * θ / a + 1)) := by
    intro M
    have hy : ∀ y ∈ S, (((range M).filter fun j => g^[j] y ∈ T).card : ℝ) ≤
        (M * a + 2 * θ + 1) * (2 * θ / a + 1) := by
      intro y hyS
      refine card_near_le_long (v y) a θ ha hθ0 M _ fun j hj =>
        ⟨mem_range.mp (mem_filter.mp hj).1, ?_⟩
      obtain ⟨_, hT⟩ := mem_filter.mp hj
      obtain ⟨_, n, hn⟩ := mem_filter.mp hT
      obtain ⟨m, hm⟩ := iterate_shift S g hmap v a hv j y hyS
      refine ⟨n - m, ?_⟩
      rw [hm] at hn
      have e : v y + j * a - ((n - m : ℤ) : ℝ) = v y + j * a + m - n := by
        push_cast
        ring
      rw [e]
      exact hn
    have hsum1 : ∑ j ∈ range M, (S.filter fun y => g^[j] y ∈ T).card = M * T.card := by
      rw [sum_congr rfl fun j _ => card_filter_iterate_mem S T hTS g hmap hinj j, sum_const,
        card_range, smul_eq_mul]
    have hsum2 : ∑ j ∈ range M, (S.filter fun y => g^[j] y ∈ T).card =
        ∑ y ∈ S, ((range M).filter fun j => g^[j] y ∈ T).card := by
      simp only [card_filter]
      exact sum_comm
    calc (M : ℝ) * T.card = ((M * T.card : ℕ) : ℝ) := by push_cast; ring
      _ = ∑ y ∈ S, (((range M).filter fun j => g^[j] y ∈ T).card : ℝ) := by
          rw [← hsum1, hsum2, Nat.cast_sum]
      _ ≤ ∑ _y ∈ S, ((M * a + 2 * θ + 1) * (2 * θ / a + 1)) := sum_le_sum hy
      _ = S.card * ((M * a + 2 * θ + 1) * (2 * θ / a + 1)) := by rw [sum_const, nsmul_eq_mul]
  by_contra hcon
  push Not at hcon
  set gap := (T.card : ℝ) - (2 * θ + a) * S.card with hgap
  have hgap0 : 0 < gap := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (S.card * C / gap)
  have h1 := key M
  have h2 : S.card * C < M * gap := by rwa [div_lt_iff₀ hgap0] at hM
  have expand : (S.card : ℝ) * ((M * a + 2 * θ + 1) * (2 * θ / a + 1)) =
      M * ((2 * θ + a) * S.card) + S.card * C := by
    rw [hC]
    field_simp
    ring
  rw [expand] at h1
  rw [hgap] at h2
  nlinarith

theorem card_near_int_le_sharp {α : Type*} [DecidableEq α] (S : Finset α) (g : α → α)
    (hmap : ∀ y ∈ S, g y ∈ S) (hinj : Set.InjOn g S) (v : α → ℝ) (a θ : ℝ)
    [DecidablePred fun y => ∃ n : ℤ, |v y - n| ≤ θ] (ha : a ≠ 0) (haθ : |a| ≤ θ)
    (hv : ∀ y ∈ S, ∃ n : ℤ, v (g y) = v y + a + n) :
    ((S.filter fun y => ∃ n : ℤ, |v y - n| ≤ θ).card : ℝ) ≤ 3 * θ * S.card := by
  classical
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hv' : ∀ y ∈ S, ∃ n : ℤ, (-v) (g y) = (-v) y + -a + n := by
      intro y hy
      obtain ⟨n, hn⟩ := hv y hy
      exact ⟨-n, by simp only [Pi.neg_apply, hn]; push_cast; ring⟩
    have haθ' : -a ≤ θ := by rwa [abs_of_neg hneg] at haθ
    have h := card_near_int_le_sharp_of_pos S g hmap hinj (-v) (-a) θ (by linarith) haθ' hv'
    have heq : (S.filter fun y => ∃ n : ℤ, |(-v) y - n| ≤ θ) =
        S.filter fun y => ∃ n : ℤ, |v y - n| ≤ θ := by
      refine filter_congr fun y _ => ⟨fun ⟨n, hn⟩ => ⟨-n, ?_⟩, fun ⟨n, hn⟩ => ⟨-n, ?_⟩⟩
      · rw [← abs_neg]; convert hn using 2; simp only [Pi.neg_apply]; push_cast; ring
      · rw [← abs_neg]; convert hn using 2; simp only [Pi.neg_apply]; push_cast; ring
    rw [heq] at h
    nlinarith [mul_le_mul_of_nonneg_right haθ' hS0]
  · have haθ' : a ≤ θ := by rwa [abs_of_pos hpos] at haθ
    have h := card_near_int_le_sharp_of_pos S g hmap hinj v a θ hpos haθ' hv
    nlinarith [mul_le_mul_of_nonneg_right haθ' hS0]

end P0060
