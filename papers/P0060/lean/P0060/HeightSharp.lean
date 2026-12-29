module

public import P0060.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public section

namespace P0060

open B0174 Matrix Module B0038 Polynomial B0174.Statements B0034 B0034.Statements NumberField

universe u

theorem log_three_halves_le : Real.log (3 / 2) ≤ 7 / 15 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 15 by norm_num)
  norm_num at h ⊢
  linarith

theorem log_three_halves_ge : (4037 / 10000 : ℝ) ≤ Real.log (3 / 2) := by
  have hx : |(1 / 3 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  have h := Real.abs_log_sub_add_sum_range_le hx 6
  rw [abs_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)] at h
  have e : Real.log (1 - 1 / 3) = -Real.log (3 / 2) := by
    rw [show (1 : ℝ) - 1 / 3 = (3 / 2)⁻¹ by norm_num, Real.log_inv]
  rw [e] at h
  have h2 := (abs_le.mp h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2
  linarith

theorem cTau_mul_le (τ : ℝ) (hτ : 0 < τ) :
    min 1 (2 * τ / Real.log (3 / 2)) * (1 + ⌈1 / τ⌉₊) ≤ 14 / (5 * Real.log (3 / 2)) := by
  have hL0 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hL1 := log_three_halves_le
  have hq : (⌈1 / τ⌉₊ : ℝ) < 1 / τ + 1 := Nat.ceil_lt_add_one (by positivity)
  rcases le_or_gt ⌈1 / τ⌉₊ 5 with h5 | h6
  · have h5' : (⌈1 / τ⌉₊ : ℝ) ≤ 5 := by exact_mod_cast h5
    have h6' : (6 : ℝ) ≤ 14 / (5 * Real.log (3 / 2)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc min 1 (2 * τ / Real.log (3 / 2)) * (1 + ⌈1 / τ⌉₊) ≤ 1 * 6 :=
          mul_le_mul (min_le_left _ _) (by linarith) (by positivity) zero_le_one
      _ ≤ 14 / (5 * Real.log (3 / 2)) := by linarith
  · have h6' : (6 : ℝ) ≤ ⌈1 / τ⌉₊ := by exact_mod_cast h6
    have h1 : ((⌈1 / τ⌉₊ : ℝ) - 1) * τ < 1 := by
      have h' : (⌈1 / τ⌉₊ : ℝ) - 1 < 1 / τ := by linarith
      exact (lt_div_iff₀ hτ).mp h'
    have h2 : 10 * τ * (1 + ⌈1 / τ⌉₊) ≤ 14 := by
      nlinarith [mul_le_mul_of_nonneg_left h6' hτ.le]
    calc min 1 (2 * τ / Real.log (3 / 2)) * (1 + ⌈1 / τ⌉₊) ≤
          2 * τ / Real.log (3 / 2) * (1 + ⌈1 / τ⌉₊) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ 14 / (5 * Real.log (3 / 2)) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hL0 (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right h2 hL0.le]

theorem heightThresholdSharp_134 :
    ∀ τ : ℝ, 0 < τ → ∀ δ : ℝ, 0 < δ → ∀ L : ℕ,
      ∃ (K : ℕ) (C : Fin 3 → Matrix (Fin K) (Fin K) ℤ),
        L < K ∧ (∀ i, IsUnit (C i) ∧ (C i).IsTotallyUnimodular) ∧
        (∀ i j, ((C i * C j - C j * C i).rank : ℝ) ≤ δ * K) ∧
        (∀ i, B0034.Statements.graphHeight ((C i).map (algebraMap ℤ ℚ)) ≤
          (Real.log 2 / 2 + τ) * K) ∧
        ∀ (N' : ℕ) (C' : Fin 3 → Matrix (Fin N') (Fin N') ℂ),
          (∀ i j, C' i * C' j = C' j * C' i) →
          ∃ i, min 1 (2 * τ / Real.log (3 / 2)) / (134 * 10 ^ 15) * K ≤
            padDist ((C i).map (Int.castRingHom ℂ)) (C' i) := by
  intro τ hτ δ hδ L
  set c := ⌈1 / δ⌉₊ with hc
  set h := c + 4 with hhdef
  set s := 2 * h with hsdef
  have hs8 : 8 ≤ s := by omega
  have : NeZero s := ⟨by omega⟩
  have hsδ : (2 : ℝ) ≤ s * δ := by
    have hc1 : 1 / δ ≤ (c : ℝ) := Nat.le_ceil _
    have hsR : (s : ℝ) = 2 * ((c : ℝ) + 4) := by rw [hsdef, hhdef]; push_cast; ring
    rw [hsR]
    have : (1 : ℝ) ≤ c * δ := by
      rw [div_le_iff₀ hδ] at hc1
      linarith
    nlinarith
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (32400 * s + L)
  have := Fact.mk hp
  have hmdef : planeCard p = p ^ 2 + p + 1 := card_projPlane p
  have hm32 : 32400 * s ≤ planeCard p := by rw [hmdef]; nlinarith
  set q := ⌈1 / τ⌉₊ with hq
  set K₀ := 11 * s * planeCard p with hK₀
  set e := K₀ * q with he
  have hcard : Fintype.card (gradedIndexType p s e) = K₀ + e := card_gradedIndexType
  set ω : Fin (K₀ + e) ≃ gradedIndexType p s e := (Fintype.equivFinOfCardEq hcard).symm with hω
  have hR : ∀ A : Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ,
      A.submatrix ω ω = Matrix.reindexAlgEquiv ℤ ℤ ω.symm A := fun A => rfl
  have hTU := intTriple_unimodular_counts (p := p) (s := s) (h := h) (e := e)
  have hTunit : IsUnit ((intT p s e).submatrix ω ω) := by
    have hmul : intT p s e * pmat ℤ (fun j => some ((cyclicShift p s e).symm j)) = 1 := by
      rw [intT, pmat_mul]
      simp only [Option.bind_some, Equiv.apply_symm_apply]
      exact pmat_some
    have h1 : (intT p s e).submatrix ω ω *
        (pmat ℤ fun j => some ((cyclicShift p s e).symm j)).submatrix ω ω = 1 := by
      rw [submatrix_mul_equiv, hmul, submatrix_one_equiv]
    exact ⟨⟨_, _, h1, mul_eq_one_comm.mp h1⟩, rfl⟩
  have hXnil : ((intX p s h e).submatrix ω ω - 1) ^ 5 = 0 := by
    rw [hR, ← map_one (Matrix.reindexAlgEquiv ℤ ℤ ω.symm), ← map_sub, ← map_pow,
      intX_sub_one_pow, map_zero]
  have hYnil : ((intY p s h e).submatrix ω ω - 1) ^ 5 = 0 := by
    rw [hR, ← map_one (Matrix.reindexAlgEquiv ℤ ℤ ω.symm), ← map_sub, ← map_pow,
      intY_sub_one_pow, map_zero]
  have hXunit : IsUnit ((intX p s h e).submatrix ω ω) := by
    have hu := (show IsNilpotent ((intX p s h e).submatrix ω ω - 1) from
      ⟨5, hXnil⟩).isUnit_one_add
    simpa using hu
  have hYunit : IsUnit ((intY p s h e).submatrix ω ω) := by
    have hu := (show IsNilpotent ((intY p s h e).submatrix ω ω - 1) from
      ⟨5, hYnil⟩).isUnit_one_add
    simpa using hu
  have hXY : (intX p s h e).submatrix ω ω * (intY p s h e).submatrix ω ω =
      (intY p s h e).submatrix ω ω * (intX p s h e).submatrix ω ω := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv, intX_mul_intY]
  have hTY : (intT p s e).submatrix ω ω * (intY p s h e).submatrix ω ω =
      (intY p s h e).submatrix ω ω * (intT p s e).submatrix ω ω := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv, intT_mul_intY]
  have hKR : ((K₀ + e : ℕ) : ℝ) = 11 * s * planeCard p * (1 + q) := by
    rw [he, hK₀]
    push_cast
    ring
  have hTX : (((intT p s e).submatrix ω ω * (intX p s h e).submatrix ω ω -
      (intX p s h e).submatrix ω ω * (intT p s e).submatrix ω ω).rank : ℝ) ≤
      δ * ((K₀ + e : ℕ) : ℝ) := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
    have hsub : ((intT p s e * intX p s h e).submatrix ω ω -
        (intX p s h e * intT p s e).submatrix ω ω) =
        (intT p s e * intX p s h e - intX p s h e * intT p s e).submatrix ω ω := rfl
    rw [hsub, rank_submatrix]
    have hrk := rank_intT_commutator_le (p := p) (s := s) (e := e) (h := h) rfl (by omega)
    have hrkR : ((intT p s e * intX p s h e - intX p s h e * intT p s e).rank : ℝ) ≤
        2 * planeCard p := by exact_mod_cast hrk
    rw [hKR]
    have hm0 : (0 : ℝ) ≤ planeCard p := Nat.cast_nonneg _
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have e1 : (2 : ℝ) * planeCard p ≤ 11 * planeCard p * (s * δ) := by nlinarith
    have e2 : 11 * (planeCard p : ℝ) * (s * δ) ≤ 11 * planeCard p * (s * δ) * (1 + q) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have e3 : δ * (11 * s * planeCard p * (1 + q)) = 11 * planeCard p * (s * δ) * (1 + q) := by
      ring
    linarith
  have hzero : ∀ A B : Matrix (Fin (K₀ + e)) (Fin (K₀ + e)) ℤ, A * B = B * A →
      ((A * B - B * A).rank : ℝ) ≤ δ * ((K₀ + e : ℕ) : ℝ) := by
    intro A B hAB
    rw [hAB, sub_self, Matrix.rank_zero, Nat.cast_zero]
    positivity
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hτq : 1 ≤ τ * q := by
    have := Nat.le_ceil (1 / τ)
    rw [← hq, div_le_iff₀ hτ] at this
    linarith
  have harith : (2 * (((K₀ + e : ℕ) : ℝ) - e) + e) * Real.log 2 / 2 ≤
      (Real.log 2 / 2 + τ) * ((K₀ + e : ℕ) : ℝ) := by
    have hK0R : ((K₀ + e : ℕ) : ℝ) - e = K₀ := by push_cast; ring
    rw [hK0R]
    have heR : (e : ℝ) = K₀ * q := by rw [he]; push_cast; ring
    have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
    push_cast
    rw [heR]
    have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hτq hK0]
  have hm2 : 2 * s ≤ planeCard p := by nlinarith
  have hlarge : L < K₀ + e := by
    have hmL : L < planeCard p := by rw [hmdef]; omega
    have hmul := Nat.mul_le_mul_right (planeCard p) (show 1 ≤ 11 * s by omega)
    rw [one_mul, ← hK₀] at hmul
    omega
  refine ⟨K₀ + e, ![(intT p s e).submatrix ω ω, (intX p s h e).submatrix ω ω,
    (intY p s h e).submatrix ω ω], hlarge, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hTunit, (hTU _ (by simp)).1.submatrix ω ω⟩
    · exact ⟨hXunit, (hTU _ (by simp)).1.submatrix ω ω⟩
    · exact ⟨hYunit, (hTU _ (by simp)).1.submatrix ω ω⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact hzero _ _ rfl
    · exact hTX
    · exact hzero _ _ hTY
    · show (((intX p s h e).submatrix ω ω * (intT p s e).submatrix ω ω -
        (intT p s e).submatrix ω ω * (intX p s h e).submatrix ω ω).rank : ℝ) ≤ _
      rw [← neg_sub, ← neg_one_mul]
      exact le_trans (by exact_mod_cast Matrix.rank_mul_le_right _ _) hTX
    · exact hzero _ _ rfl
    · exact hzero _ _ hXY
    · exact hzero _ _ hTY.symm
    · exact hzero _ _ hXY.symm
    · exact hzero _ _ rfl
  · intro i
    fin_cases i
    · exact (graphHeight_padded_le ω (intT p s e) (hTU _ (by simp)).1 intT_pad_row
        intT_pad_col).trans
        harith
    · exact (graphHeight_padded_le ω (intX p s h e) (hTU _ (by simp)).1
        (one_add_pmat_pad_row _ (gradedMap_ne_inr xStep (baseMap p s h)))
        (one_add_pmat_pad_col _ fun k => rfl)).trans harith
    · exact (graphHeight_padded_le ω (intY p s h e) (hTU _ (by simp)).1
        (one_add_pmat_pad_row _ (gradedMap_ne_inr yStep (baseMap p s h)))
        (one_add_pmat_pad_col _ fun k => rfl)).trans harith
  · intro N' C' hC'
    by_contra hall
    push Not at hall
    have hNM : K₀ + e ≤ max (K₀ + e) N' := le_max_left _ _
    have hN'M : N' ≤ max (K₀ + e) N' := le_max_right _ _
    set M := max (K₀ + e) N' with hM
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    unfold padDist at h0 h1 h2
    rw [← hM] at h0 h1 h2
    set rT := (pad M (((intT p s e).submatrix ω ω).map (Int.castRingHom ℂ)) -
      pad M (C' 0)).rank with hrT
    set rX := (pad M (((intX p s h e).submatrix ω ω).map (Int.castRingHom ℂ)) -
      pad M (C' 1)).rank with hrX
    set rY := (pad M (((intY p s h e).submatrix ω ω).map (Int.castRingHom ℂ)) -
      pad M (C' 2)).rank with hrY
    change (rT : ℝ) < _ at h0
    change (rX : ℝ) < _ at h1
    change (rY : ℝ) < _ at h2
    set r := max rT (max rX rY) with hr
    have hTr : rT ≤ r := le_max_left _ _
    have hXr : rX ≤ r := (le_max_left _ _).trans (le_max_right _ _)
    have hYr : rY ≤ r := (le_max_right _ _).trans (le_max_right _ _)
    have hrlt : (r : ℝ) < min 1 (2 * τ / Real.log (3 / 2)) / (134 * 10 ^ 15) *
        ((K₀ + e : ℕ) : ℝ) := by
      rw [hr, Nat.cast_max, Nat.cast_max]
      exact max_lt h0 (max_lt h1 h2)
    have key := integer_graded_bound (p := p) (s := s) (h := h) (e := e) rfl hm2 ω hNM
      (pad M (C' 0)) (pad M (C' 1)) (pad M (C' 2))
      (by rw [← pad_mul hN'M, ← pad_mul hN'M, hC' 0 1])
      (by rw [← pad_mul hN'M, ← pad_mul hN'M, hC' 0 2]) r (le_trans le_rfl hTr)
      (le_trans le_rfl hXr) (le_trans le_rfl hYr)
    push_cast at key
    have hsR : (8 : ℝ) ≤ s := by exact_mod_cast hs8
    have hmR : (32400 : ℝ) * s ≤ planeCard p := by exact_mod_cast hm32
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hsm : (s : ℝ) * planeCard p / 8 ≤
        6 * r * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) := by
      have e1 : (planeCard p : ℝ) / 2 ≤ (s : ℝ) * planeCard p / 16 := by
        have := mul_le_mul_of_nonneg_right hsR (Nat.cast_nonneg (planeCard p))
        linarith
      have e2 : 2025 * (s : ℝ) ^ 2 ≤ (s : ℝ) * planeCard p / 16 := by
        have := mul_le_mul_of_nonneg_left hmR (Nat.cast_nonneg s)
        nlinarith
      linarith
    set cτ := min 1 (2 * τ / Real.log (3 / 2)) with hcτ
    have hcq : cτ * (1 + q) ≤ 14 / (5 * Real.log (3 / 2)) := cTau_mul_le τ hτ
    rw [hKR] at hrlt
    have hsm0 : (0 : ℝ) ≤ s * planeCard p := by positivity
    have hΓpos : (0 : ℝ) < 6 * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) := by norm_num
    have hfinal : (s : ℝ) * planeCard p / 8 <
        6 * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) *
          (cτ / (134 * 10 ^ 15) * (11 * s * planeCard p * (1 + q))) := by
      have := mul_lt_mul_of_pos_left hrlt hΓpos
      linarith
    have heq : 6 * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) *
          (cτ / (134 * 10 ^ 15) * (11 * s * planeCard p * (1 + q))) =
        (6 * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) * 11 / (134 * 10 ^ 15)) * (cτ * (1 + q)) *
          (s * planeCard p) := by ring
    have hA0 : (0 : ℝ) ≤ 6 * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) * 11 / (134 * 10 ^ 15) := by
      norm_num
    have hA : (6 * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) * 11 / (134 * 10 ^ 15)) *
        (14 / (5 * Real.log (3 / 2))) ≤ (1 : ℝ) / 8 := by
      have hL := log_three_halves_ge
      have h1 : 14 / (5 * Real.log (3 / 2)) ≤ 14 / (5 * (4037 / 10000 : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      refine (mul_le_mul_of_nonneg_left h1 hA0).trans ?_
      norm_num
    have hle1 := mul_le_mul_of_nonneg_left hcq hA0
    have hle2 := mul_le_mul_of_nonneg_right hle1 hsm0
    have hle3 := mul_le_mul_of_nonneg_right hA hsm0
    rw [heq] at hfinal
    linarith

theorem cor_heightSharp :
    ∀ r : ℕ, 3 ≤ r → ∀ τ : ℝ, 0 < τ → ∀ δ : ℝ, 0 < δ → ∀ L : ℕ,
      ∃ (K : ℕ) (C : Fin r → Matrix (Fin K) (Fin K) ℤ),
        L < K ∧ (∀ i, IsUnit (C i) ∧ (C i).IsTotallyUnimodular) ∧
        (∀ i j, ((C i * C j - C j * C i).rank : ℝ) ≤ δ * K) ∧
        (∀ i, B0034.Statements.graphHeight ((C i).map (algebraMap ℤ ℚ)) ≤
          (Real.log 2 / 2 + τ) * K) ∧
        ∀ (F : Type u) [Field F] [CharZero F] (N' : ℕ)
          (C' : Fin r → Matrix (Fin N') (Fin N') F), (∀ i j, C' i * C' j = C' j * C' i) →
          ∃ i, min 1 (2 * τ / Real.log (3 / 2)) / (134 * 10 ^ 15) * K ≤
            padDist ((C i).map (Int.castRingHom F)) (C' i) := by
  intro r hr τ hτ δ hδ L
  obtain ⟨n, C, hn, hu, hc, hh, hf⟩ := heightThresholdSharp_134 τ hτ δ hδ L
  let j : Fin 3 → Fin r := Fin.castLE hr
  let q : Fin r → Fin 3 := fun i => ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  have hq (i : Fin 3) : q (j i) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  refine ⟨n, fun i => C (q i), hn, fun i => hu (q i),
    fun i k => hc (q i) (q k), fun i => hh (q i), ?_⟩
  intro F _ _ m A hA
  let B : Fin 3 → Matrix (Fin m) (Fin m) F := fun i => A (j i)
  have hB (i k : Fin 3) : B i * B k = B k * B i := hA _ _
  let M := max n m
  have hnM : n ≤ M := le_max_left _ _
  have hmM : m ≤ M := le_max_right _ _
  have hcomm : ∀ i j, pad M (B i) * pad M (B j) = pad M (B j) * pad M (B i) := by
    intro i j
    rw [← pad_mul hmM, ← pad_mul hmM, hB]
  obtain ⟨D, hD, hdist⟩ := exists_complex_commuting
    (fun i => pad M ((C i).map (Int.castRingHom ℚ))) (fun i => pad M (B i)) Set.univ
    (fun x _ => hcomm x.1 x.2)
  obtain ⟨i, hi⟩ := hf M D fun i j => hD (i, j) (Set.mem_univ _)
  rw [padDist_eq_of_le hnM] at hi
  have h : ((pad M ((C i).map (Int.castRingHom ℚ))).map (algebraMap ℚ ℂ) - D i).rank ≤
      ((pad M ((C i).map (Int.castRingHom ℚ))).map (algebraMap ℚ F) - pad M (B i)).rank :=
    hdist i
  rw [← pad_map, ← pad_map, map_intCast_rat_map, map_intCast_rat_map] at h
  refine ⟨j i, ?_⟩
  show _ ≤ ((pad M ((C (q (j i))).map (Int.castRingHom F)) - pad M (B i)).rank : ℝ)
  rw [hq]
  exact hi.trans (Nat.cast_le.mpr h)

end P0060
