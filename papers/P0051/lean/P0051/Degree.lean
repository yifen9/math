module

public import P0051.Optima
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace P0051

open B0162 B0162.Statements Finset Filter Topology Matrix

noncomputable section

variable {m n : ℕ}

theorem exists_affine_of_hasDegreeAtMost_one {g : (Fin n → ZMod 2) → ZMod 2}
    (h : HasDegreeAtMost 1 g) :
    ∃ (b : ZMod 2) (v : Fin n → ZMod 2), ∀ x, g x = b + v ⬝ᵥ x := by
  classical
  obtain ⟨c, hc, hg⟩ := h
  refine ⟨∑ T, if T = ∅ then c T else 0, fun j => ∑ T, if T = {j} then c T else 0,
    fun x => ?_⟩
  rw [hg x, dotProduct]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hT : T.card ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hT with h0 | h1
    · rw [Finset.card_eq_zero.1 h0]
      have hz : ∀ j : Fin n, (∅ : Finset (Fin n)) ≠ {j} := fun j =>
        (Finset.singleton_ne_empty j).symm
      simp [hz]
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
      simp [Finset.singleton_ne_empty, ite_mul]
  · rw [hc T (by omega)]
    simp

theorem card_ker_mul_pow_rank (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (univ.filter fun (x : Fin n → ZMod 2) => M *ᵥ x = 0).card * 2 ^ M.rank = 2 ^ n := by
  classical
  have h1 : Nat.card (LinearMap.ker M.mulVecLin) =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have h2 : (univ.filter fun (x : Fin n → ZMod 2) => M *ᵥ x = 0).card =
      Nat.card (LinearMap.ker M.mulVecLin) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply])
  rw [h2, h1, ← pow_add, add_comm, rank_add_finrank_ker]

theorem card_filter_mulVec_eq_le (M : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2) :
    (univ.filter fun x => M *ᵥ x = b).card * 2 ^ M.rank ≤ 2 ^ n := by
  have hle : (univ.filter fun x => M *ᵥ x = b).card ≤
      (univ.filter fun (x : Fin n → ZMod 2) => M *ᵥ x = 0).card := by
    rcases (univ.filter fun x => M *ᵥ x = b).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · rw [h]
      exact Nat.zero_le _
    · refine card_le_card_of_injOn (fun x => x - x₀) (fun x hx => ?_)
        (fun x _ y _ h => sub_left_injective h)
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hx hx₀ ⊢
      rw [Matrix.mulVec_sub, hx, hx₀, sub_self]
  calc (univ.filter fun x => M *ᵥ x = b).card * 2 ^ M.rank ≤
        (univ.filter fun (x : Fin n → ZMod 2) => M *ᵥ x = 0).card * 2 ^ M.rank :=
        Nat.mul_le_mul_right _ hle
    _ = 2 ^ n := card_ker_mul_pow_rank M

theorem cor_affine (A : PartialMatrix (ZMod 2) (Fin m) (Fin n))
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (f : Fin m → (Fin n → ZMod 2) → ZMod 2)
    (hM : IsCompletion A M) (hf : Consistent A f) (hdeg : ∀ i, HasDegreeAtMost 1 (f i)) :
    (solutions M f).card * 2 ^ minRank A ≤ 2 ^ n := by
  classical
  choose b v hbv using fun i => exists_affine_of_hasDegreeAtMost_one (hdeg i)
  have hv : ∀ i j, A i j ≠ none → v i j = 0 := by
    intro i j hj
    have h := hf i 0 (Pi.single j 1) fun j' hj' => by
      have : j' ≠ j := by
        rintro rfl
        exact hj hj'
      simp [this]
    rw [hbv, hbv] at h
    have e1 : v i ⬝ᵥ (0 : Fin n → ZMod 2) = 0 := dotProduct_zero _
    have e2 : v i ⬝ᵥ Pi.single j 1 = v i j := by simp
    linear_combination -h + e1 - e2
  let M' : Matrix (Fin m) (Fin n) (ZMod 2) := M + Matrix.of v
  have hM' : IsCompletion A M' := by
    intro i j a h
    simp [M', hM i j a h, hv i j (by simp [h])]
  have hsub : solutions M f ⊆ univ.filter fun x => M' *ᵥ x = b := by
    intro x hx
    simp only [solutions, mem_filter, mem_univ, true_and] at hx ⊢
    funext i
    have h := congrFun hx i
    rw [hbv] at h
    have e : (Matrix.of v *ᵥ x) i = v i ⬝ᵥ x := rfl
    simp only [M', Matrix.add_mulVec, Pi.add_apply]
    rw [h, e, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  calc (solutions M f).card * 2 ^ minRank A ≤
        (univ.filter fun x => M' *ᵥ x = b).card * 2 ^ M'.rank :=
        Nat.mul_le_mul (card_le_card hsub) (Nat.pow_le_pow_right (by norm_num) (minRank_le hM'))
    _ ≤ 2 ^ n := card_filter_mulVec_eq_le M' b

theorem cor_affine_eq (A : PartialMatrix (ZMod 2) (Fin m) (Fin n)) :
    ∃ (M : Matrix (Fin m) (Fin n) (ZMod 2)) (f : Fin m → (Fin n → ZMod 2) → ZMod 2),
      IsCompletion A M ∧ Consistent A f ∧ (∀ i, HasDegreeAtMost 1 (f i)) ∧
        (solutions M f).card * 2 ^ minRank A = 2 ^ n := by
  obtain ⟨M, hM, hr⟩ := exists_rank_eq_minRank A
  refine ⟨M, fun _ _ => 0, hM, fun _ _ _ _ => rfl,
    fun _ => ⟨0, fun _ _ => rfl, fun x => by simp⟩, ?_⟩
  rw [← hr]
  exact card_ker_mul_pow_rank M

theorem le_sub_logb_card {L k : ℕ} (hL : 0 < L) (h : 2 ^ k * L ≤ 2 ^ n) :
    (k : ℝ) ≤ n - Real.logb 2 L := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have h' : (L : ℝ) ≤ 2 ^ ((n : ℝ) - k) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast,
      le_div_iff₀ (by positivity)]
    have h2 : ((2 ^ k * L : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    rw [mul_comm]
    exact h2
  have := (Real.logb_le_iff_le_rpow (by norm_num) hLR).2 h'
  linarith

theorem cor_uniform_degree {d : ℕ} (hd : 1 ≤ d) (A : PartialMatrix (ZMod 2) (Fin m) (Fin n))
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (f : Fin m → (Fin n → ZMod 2) → ZMod 2)
    (hM : IsCompletion A M) (hf : Consistent A f) (hdeg : ∀ i, HasDegreeAtMost d (f i)) :
    ((solutions M f).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) - (minRank A : ℝ) ^ ((1 : ℝ) / d) / (68 * Real.exp 1)) := by
  rcases Nat.eq_zero_or_pos (solutions M f).card with h0 | hpos
  · rw [h0, Nat.cast_zero]
    positivity
  have hLpos : (0 : ℝ) < (solutions M f).card := by exact_mod_cast hpos
  suffices hs : (minRank A : ℝ) ^ ((1 : ℝ) / d) / (68 * Real.exp 1) ≤
      n - Real.logb 2 (solutions M f).card by
    rw [← Real.logb_le_iff_le_rpow (by norm_num) hLpos]
    linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  obtain ⟨-, -, h1, h2⟩ := thm_density.1 m n A
  rcases Nat.lt_or_ge (minRank A) 2 with hr | hr
  · rcases Nat.lt_or_ge (minRank A) 1 with hr1 | hr1
    · have h0 : minRank A = 0 := by omega
      rw [h0, Nat.cast_zero, Real.zero_rpow (one_div_pos.2 (by linarith)).ne', zero_div]
      have := le_sub_logb_card (k := 0) hpos (by simpa using card_solutions_le M f)
      simpa using this
    · have h1' : minRank A = 1 := by omega
      rw [h1', Nat.cast_one, Real.one_rpow]
      have h3 := le_sub_logb_card (k := 1) hpos (by simpa using (h1 hr1).2 M f hM hf)
      have h4 : 1 / (68 * Real.exp 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      push_cast at h3
      linarith
  · have hs2 := le_sub_logb_card (k := 2) hpos (by simpa using (h2 hr).2 M f hM hf)
    push_cast at hs2
    have hb := (thm_degree.1 d m n A M f hd hM hf hdeg).1 hpos
    dsimp only at hb
    set S := (n : ℝ) - Real.logb 2 (solutions M f).card with hS
    have hSd0 : 0 ≤ S / d := div_nonneg (by linarith) (by linarith)
    have hX : 0 ≤ 34 * Real.exp 1 * (2 + S / d) := mul_nonneg (by positivity) (by linarith)
    have hroot : (minRank A : ℝ) ^ ((1 : ℝ) / d) ≤ 34 * Real.exp 1 * (2 + S / d) := by
      calc (minRank A : ℝ) ^ ((1 : ℝ) / d) ≤
            ((34 * Real.exp 1 * (2 + S / d)) ^ d) ^ ((1 : ℝ) / d) :=
            Real.rpow_le_rpow (by positivity) hb.2 (by positivity)
        _ = 34 * Real.exp 1 * (2 + S / d) := by
            rw [one_div, Real.pow_rpow_inv_natCast hX (by omega)]
    have hSd : S / d ≤ S := div_le_self (by linarith) hdR
    have hS2 : 2 + S / d ≤ 2 * S := by linarith
    have hfin := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ 34 * Real.exp 1)
    rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem cor_sharp_exponent (a : ℕ) (β c R : ℝ) (hβ : 1 / ((2 ^ a : ℕ) : ℝ) < β) (hc : 0 < c) :
    ∃ (l : ℕ) (f : KSubset l (2 * 2 ^ a - 1) → (KSubset l (2 * 2 ^ a - 1) → ZMod 2) → ZMod 2),
      IsCompletion (intersectionMatrix l (2 ^ a)) 1 ∧
      Consistent (intersectionMatrix l (2 ^ a)) f ∧ (∀ S, HasDegreeAtMost (2 ^ a) (f S)) ∧
      R ≤ minRank (intersectionMatrix l (2 ^ a)) ∧
      (2 : ℝ) ^ ((l.choose (2 * 2 ^ a - 1) : ℝ) -
          c * (minRank (intersectionMatrix l (2 ^ a)) : ℝ) ^ β) <
        ((solutions (1 : Matrix (KSubset l (2 * 2 ^ a - 1)) _ (ZMod 2)) f).card : ℝ) := by
  have hd1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hdR : (1 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast hd1
  have hγ : 0 < β - 1 / ((2 ^ a : ℕ) : ℝ) := by linarith
  obtain ⟨K, hK1, hK2, hK3⟩ := ((((tendsto_rpow_atTop hγ).comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop
      (8 * ((2 ^ a : ℕ) : ℝ) * (1 + a) / c)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop R).and (eventually_ge_atTop 1))).exists
  simp only [Function.comp_apply] at hK1
  have hpart := thm_degree.2 a (4 * 2 ^ a * K)
  dsimp only at hpart
  obtain ⟨-, hI, -, -, f, hf, hdeg, -, hbig⟩ := hpart
  obtain ⟨hrank, hcount⟩ := hbig (Nat.le_mul_of_pos_right _ (by omega))
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK3
  have hq : ((4 * 2 ^ a * K : ℕ) : ℝ) / (4 * ((2 ^ a : ℕ) : ℝ)) = K := by
    push_cast
    exact mul_div_cancel_left₀ _ (by positivity)
  rw [hq] at hrank
  set r := (minRank (intersectionMatrix (4 * 2 ^ a * K) (2 ^ a)) : ℝ) with hr
  have hKr : (K : ℝ) ≤ r := (le_self_pow₀ hKR (by positivity)).trans hrank
  have hrpos : 0 < r := by linarith
  have hpow : (K : ℝ) ^ (β - 1 / ((2 ^ a : ℕ) : ℝ)) ≤ r ^ (β - 1 / ((2 ^ a : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hKr hγ.le
  have hcr : 8 * ((2 ^ a : ℕ) : ℝ) * (1 + a) < c * r ^ (β - 1 / ((2 ^ a : ℕ) : ℝ)) := by
    rw [div_lt_iff₀ hc] at hK1
    nlinarith
  have hsplit : r ^ β = r ^ (β - 1 / ((2 ^ a : ℕ) : ℝ)) * r ^ ((1 : ℝ) / ((2 ^ a : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hrpos, sub_add_cancel]
  have hroot : 0 < r ^ ((1 : ℝ) / ((2 ^ a : ℕ) : ℝ)) := Real.rpow_pos_of_pos hrpos _
  have hlt : 8 * ((2 ^ a : ℕ) : ℝ) * (1 + a) * r ^ ((1 : ℝ) / ((2 ^ a : ℕ) : ℝ)) < c * r ^ β := by
    rw [hsplit, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hcr hroot
  refine ⟨4 * 2 ^ a * K, f, hI, hf, hdeg, ?_, ?_⟩
  · exact (by exact_mod_cast hK2 : R ≤ (K : ℝ)).trans hKr
  · refine lt_of_lt_of_le ?_ hcount
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

end

end P0051
