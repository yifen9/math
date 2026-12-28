module

public import P0051.Corollaries
public import P0051.Faces
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace P0051

open B0162 B0162.Statements Finset

variable {N : ℕ}

theorem exists_translates_uncovered_le_card (B : Finset (Fin N → ZMod 2)) :
    ∀ K : ℕ, ∃ c : Fin K → (Fin N → ZMod 2),
      (univ.filter fun w => ∀ m, w + c m ∉ B).card * (2 ^ N) ^ K ≤ (2 ^ N - B.card) ^ K * 2 ^ N
  | 0 => ⟨Fin.elim0, by simp⟩
  | K + 1 => by
    classical
    obtain ⟨c, hc⟩ := exists_translates_uncovered_le_card B K
    set U := univ.filter fun w : Fin N → ZMod 2 => ∀ m, w + c m ∉ B
    obtain ⟨c₀, hc₀⟩ := exists_translate_card_ge U B
    refine ⟨Fin.cons c₀ c, ?_⟩
    have hU' : (univ.filter fun w => ∀ m, w + (Fin.cons c₀ c : Fin (K + 1) → _) m ∉ B) =
        U.filter fun w => w + c₀ ∉ B := by
      ext w
      simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ, U]
      tauto
    rw [hU']
    have hsplit := card_filter_add_card_filter_not (s := U) (fun w => w + c₀ ∈ B)
    set a := (U.filter fun w => w + c₀ ∈ B).card
    set u' := (U.filter fun w => ¬ w + c₀ ∈ B).card
    have hA : (u' + a) * B.card ≤ a * 2 ^ N := by rw [add_comm, hsplit]; exact hc₀
    have h1 : u' * 2 ^ N + B.card * (u' + a) ≤ 2 ^ N * (u' + a) := by nlinarith
    have h2 : u' * 2 ^ N ≤ (2 ^ N - B.card) * U.card := by
      rw [← hsplit, add_comm a u', Nat.sub_mul]
      exact Nat.le_sub_of_add_le h1
    calc u' * (2 ^ N) ^ (K + 1) = (u' * 2 ^ N) * (2 ^ N) ^ K := by ring
      _ ≤ ((2 ^ N - B.card) * U.card) * (2 ^ N) ^ K := Nat.mul_le_mul_right _ h2
      _ = (2 ^ N - B.card) * (U.card * (2 ^ N) ^ K) := by ring
      _ ≤ (2 ^ N - B.card) * ((2 ^ N - B.card) ^ K * 2 ^ N) := Nat.mul_le_mul_left _ hc
      _ = (2 ^ N - B.card) ^ (K + 1) * 2 ^ N := by ring

theorem exists_cover_translates_of_lt (B : Finset (Fin N → ZMod 2)) (K : ℕ)
    (h : (2 ^ N - B.card) ^ K * 2 ^ N < (2 ^ N) ^ K) :
    ∃ c : Fin K → (Fin N → ZMod 2), ∀ w, ∃ m, w + c m ∈ B := by
  classical
  obtain ⟨c, hc⟩ := exists_translates_uncovered_le_card B K
  refine ⟨c, fun w => ?_⟩
  by_contra hw
  push Not at hw
  have hmem : w ∈ univ.filter fun w => ∀ m, w + c m ∉ B := by simpa using hw
  have h1 : 1 ≤ (univ.filter fun w => ∀ m, w + c m ∉ B).card := card_pos.2 ⟨w, hmem⟩
  have h2 : (2 ^ N) ^ K ≤ (univ.filter fun w => ∀ m, w + c m ∉ B).card * (2 ^ N) ^ K := by
    simpa using Nat.mul_le_mul_right ((2 ^ N) ^ K) h1
  omega

theorem sqrt_two_div_pi_le : Real.sqrt (2 / Real.pi) ≤ 4 / 5 := by
  have hpi := Real.pi_gt_d2
  have h : 2 / Real.pi ≤ (4 / 5) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc Real.sqrt (2 / Real.pi) ≤ Real.sqrt ((4 / 5) ^ 2) := Real.sqrt_le_sqrt h
    _ = 4 / 5 := Real.sqrt_sq (by norm_num)

theorem cover_condition (t : ℕ) (hN : 1 ≤ N) (htN : t + 1 ≤ N)
    (hsq : 2 * (t + 1 : ℝ) ≤ Real.sqrt N) :
    (2 ^ N - ∑ k ∈ range ((N - t - 1) / 2 + 1), N.choose k) ^ (2 * N) * 2 ^ N <
      (2 ^ N) ^ (2 * N) := by
  set ρ := (N - t - 1) / 2 with hρ
  set S := ∑ k ∈ range (ρ + 1), N.choose k with hS
  have hSle : S ≤ 2 ^ N := by
    calc S ≤ ∑ k ∈ range (N + 1), N.choose k :=
          Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
      _ = 2 ^ N := Nat.sum_range_choose N
  have hT := cor_binomial_tail N ρ (by omega)
  have hD : ((N - 2 * ρ - 1 : ℕ) : ℝ) ≤ t + 1 := by
    exact_mod_cast (by omega : N - 2 * ρ - 1 ≤ t + 1)
  have hs : 0 < Real.sqrt N := lt_of_lt_of_le (by positivity) hsq
  have hq := sqrt_two_div_pi_le
  have hq0 : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  have hfrac :
      Real.sqrt (2 / Real.pi) * ((N - 2 * ρ - 1 : ℕ) : ℝ) / (4 * Real.sqrt N) ≤ 1 / 10 := by
    rw [div_le_iff₀ (by positivity)]
    have hD0 : (0 : ℝ) ≤ ((N - 2 * ρ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul hq hD hD0 (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hSR : (3 / 10 : ℝ) * 2 ^ N ≤ S := by
    have h3 : (3 / 20 : ℝ) ≤ (S : ℝ) / 2 ^ (N + 1) := by
      have : (∑ j ∈ range (ρ + 1), (N.choose j : ℝ)) = S := by rw [hS]; push_cast; rfl
      rw [this] at hT
      linarith
    rw [le_div_iff₀ (by positivity), pow_succ] at h3
    linarith
  have hu : ((2 ^ N - S : ℕ) : ℝ) ≤ 7 / 10 * 2 ^ N := by
    rw [Nat.cast_sub hSle]
    push_cast
    linarith
  have hpow : ((2 ^ N - S : ℕ) : ℝ) ^ (2 * N) * 2 ^ N ≤
      (49 / 50 : ℝ) ^ N * ((2 : ℝ) ^ N) ^ (2 * N) := by
    calc ((2 ^ N - S : ℕ) : ℝ) ^ (2 * N) * 2 ^ N ≤ (7 / 10 * 2 ^ N) ^ (2 * N) * 2 ^ N :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hu _) h2N.le
      _ = (49 / 50 : ℝ) ^ N * ((2 : ℝ) ^ N) ^ (2 * N) := by
          rw [mul_pow, pow_mul (7 / 10 : ℝ), show (49 / 50 : ℝ) = (7 / 10) ^ 2 * 2 by norm_num,
            mul_pow]
          ring
  have hlt : (49 / 50 : ℝ) ^ N < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hX : (0 : ℝ) < ((2 : ℝ) ^ N) ^ (2 * N) := by positivity
  have hfin : ((2 ^ N - S : ℕ) : ℝ) ^ (2 * N) * 2 ^ N < ((2 : ℝ) ^ N) ^ (2 * N) := by
    calc _ ≤ _ := hpow
      _ < 1 * ((2 : ℝ) ^ N) ^ (2 * N) := mul_lt_mul_of_pos_right hlt hX
      _ = _ := one_mul _
  exact_mod_cast hfin

theorem cor_face_colouring (N t : ℕ) (ht : 2 ≤ t) (htN : t + 1 ≤ N)
    (hsq : 2 * (t + 1 : ℝ) ≤ Real.sqrt N) :
    (SimpleGraph.addCayley (generatingSet (faceMatrix N t))).Colorable (4 * N) := by
  obtain ⟨M, rfl⟩ := exists_succ_eq N (by omega)
  have hι : ∀ x : FaceRow (M + 1) t, x.1 ≠ 0 := fun x => ne_zero_of_le_alternation htN x.2
  have hsize : ∀ x : FaceRow (M + 1) t, M + 1 - t ≤ hammingNorm x.1 :=
    fun x => (faceRow_alternation x).trans (alternation_le_hammingNorm _)
  rw [faceMatrix_eq]
  have hB := cover_condition t (by omega) htN hsq
  rw [← card_hammingNorm_le (M + 1) ((M + 1 - t - 1) / 2) (by omega)] at hB
  obtain ⟨c, hc⟩ := exists_cover_translates_of_lt _ _ hB
  have := colorable_facePattern (κ := fun v : FaceCol (M + 1) t => v.1) hι hsize
    (ρ := (M + 1 - t - 1) / 2) (by omega) c fun w => by
      obtain ⟨m, hm⟩ := hc w
      exact ⟨m, by simpa using hm⟩
  rwa [show 2 * (2 * (M + 1)) = 4 * (M + 1) by ring] at this

end P0051
