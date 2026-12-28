module

public import P0051.Theorems

@[expose] public section

namespace P0051

open B0162 B0162.Statements Finset Module

open Classical in
theorem cor_hashing_implicit (n d t : ℕ) (ε δ : ℝ) (C : Finset (Fin n → ZMod 2))
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hC : IsCommonZeroSet d C)
    (hne : C.Nonempty)
    (hcond : 128 * Real.log 2 * d * ((t + 1 + ⌈(n : ℝ) - Real.logb 2 C.card +
        Real.logb 2 (8 / ε)⌉₊ : ℕ) : ℝ) * reedMullerDim t d <
      2 ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) * δ * ε ^ 2)
    (htn : t ≤ n) :
    (Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U = t ∧
        ∃ x, ¬ ((1 - ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) ≤
            ((C.filter fun c => c - x ∈ U).card : ℝ) ∧
          ((C.filter fun c => c - x ∈ U).card : ℝ) ≤
            (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)))} : ℝ) ≤
      δ * Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U = t} := by
  classical
  set s : ℝ := (n : ℝ) - Real.logb 2 C.card with hsdef
  obtain ⟨m, P, hPdeg, hPC⟩ := hC
  have hP : ∀ i, P i ∈ reedMuller (Fin n) d := fun i => hasDegreeAtMost_iff.1 (hPdeg i)
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hnpos : (0 : ℝ) < 2 ^ n := by positivity
  have h2ts : (2 : ℝ) ^ ((t : ℝ) - s) = 2 ^ t * ((C.card : ℝ) / 2 ^ n) :=
    two_rpow_sub_logb hCpos t
  have hstar := hcond
  rw [h2ts] at hstar
  obtain ⟨b₀, hb₀def⟩ : ∃ b : ℕ, b = ⌈s + Real.logb 2 (8 / ε)⌉₊ := ⟨_, rfl⟩
  rw [← hb₀def] at hstar
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (C.card : ℝ) / 2 ^ n := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact div_pos hCpos hnpos
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = δ / 8 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hγ1 : γ ≤ 1 / 16 := by rw [hγ]; linarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = reedMullerDim t d := ⟨_, rfl⟩
  rw [← hR] at hstar
  have hX : (0 : ℝ) < γ * ε ^ 2 * (2 ^ t * p) :=
    mul_pos (mul_pos hγ0 (pow_pos hε 2)) (mul_pos (by positivity) hp0)
  have hstar' : Real.log 2 * d * ((t + 1 + b₀ : ℕ) : ℝ) * R < γ * ε ^ 2 * (2 ^ t * p) / 16 := by
    rw [← hp] at hstar
    rw [hγ]
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcond₁ : ((d * ((t + 1) * reedMullerDim t d) : ℕ) : ℝ) * Real.log 2 <
      γ * ε ^ 2 * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) / 4 := by
    rw [← hR, ← hp]
    have hle : ((d * ((t + 1) * R) : ℕ) : ℝ) ≤ d * ((t + 1 + b₀ : ℕ) : ℝ) * R := by
      have : d * ((t + 1) * R) ≤ d * (t + 1 + b₀) * R := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      exact_mod_cast this
    nlinarith [mul_le_mul_of_nonneg_right hle hlog2.le]
  have hcond₂ : ((d * (b₀ * reedMullerDim t d) : ℕ) : ℝ) * Real.log 2 <
      γ * ε ^ 2 * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) / 16 := by
    rw [← hR, ← hp]
    have hle : ((d * (b₀ * R) : ℕ) : ℝ) ≤ d * ((t + 1 + b₀ : ℕ) : ℝ) * R := by
      have : d * (b₀ * R) ≤ d * (t + 1 + b₀) * R := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      exact_mod_cast this
    nlinarith [mul_le_mul_of_nonneg_right hle hlog2.le]
  obtain ⟨Q, hQ, hCC', hC'b⟩ := exists_relaxation (b := b₀) hP hPC
  have hb₀ : (2 : ℝ) ^ s * (8 / ε) ≤ 2 ^ b₀ := by
    have h1 : s + Real.logb 2 (8 / ε) ≤ b₀ := hb₀def ▸ Nat.le_ceil _
    have h2 : (2 : ℝ) ^ (s + Real.logb 2 (8 / ε)) ≤ 2 ^ (b₀ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rwa [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      Real.rpow_natCast] at h2
  have h2n : (2 : ℝ) ^ n = 2 ^ s * C.card := by
    have : s = n - Real.logb 2 C.card := rfl
    rw [this, Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hCpos,
      Real.rpow_natCast]
    field_simp
  have hC' : (((univ.filter fun x => ∀ k, Q k x = 0).card : ℕ) : ℝ) ≤ (1 + ε / 8) * C.card := by
    have h2s : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos (by norm_num) s
    have hb0 : (0 : ℝ) < 2 ^ b₀ := by positivity
    have h3 : (2 : ℝ) ^ n ≤ ε / 8 * C.card * 2 ^ b₀ := by
      rw [h2n]
      have := mul_le_mul_of_nonneg_left hb₀ (show (0 : ℝ) ≤ ε / 8 * C.card by positivity)
      have hε0 : ε ≠ 0 := hε.ne'
      have e : ε / 8 * C.card * (2 ^ s * (8 / ε)) = 2 ^ s * C.card := by field_simp
      linarith
    have h4 : ((univ.filter fun x => ∀ k, Q k x = 0).card : ℝ) * 2 ^ b₀ ≤
        (1 + ε / 8) * C.card * 2 ^ b₀ := by linarith
    exact le_of_mul_le_mul_right h4 hb0
  have hγε : γ * ε ≤ 1 / 32 := by
    have := mul_le_mul hγ1 hε2 hε.le (by norm_num : (0 : ℝ) ≤ 1 / 16)
    linarith
  have hl₁ : |(-(γ * ε / 2))| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by positivity)]
    linarith
  have hl₂ : |γ * ε / 4| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    linarith
  have hB₁ := card_logMoment_gt_le_mul (D := C) (l := -(γ * ε / 2))
    (a := γ * ε ^ 2 * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) / 4) t
    (div_pos (mul_pos (mul_pos hγ0 (pow_pos hε 2)) (mul_pos (by positivity) (div_pos hCpos hnpos)))
      (by norm_num)) hl₁
    (by rw [div_eq_iff hγ0.ne']; ring)
  have hC'pos : (0 : ℝ) < ((univ.filter fun x => ∀ k, Q k x = 0).card : ℝ) := by
    have : C.card ≤ (univ.filter fun x => ∀ k, Q k x = 0).card := card_le_card hCC'
    have : (C.card : ℝ) ≤ (univ.filter fun x => ∀ k, Q k x = 0).card := by exact_mod_cast this
    linarith
  have hB₂ := card_logMoment_gt_le_mul (D := univ.filter fun x => ∀ k, Q k x = 0)
    (l := γ * ε / 4) (a := γ * ε ^ 2 *
      (2 ^ t * (((univ.filter fun x => ∀ k, Q k x = 0).card : ℝ) / 2 ^ n)) / 16) t
    (div_pos (mul_pos (mul_pos hγ0 (pow_pos hε 2)) (mul_pos (by positivity) (div_pos hC'pos hnpos)))
      (by norm_num)) hl₂ (by rw [div_eq_iff hγ0.ne']; ring)
  set Bad₁ := univ.filter fun B : Fin t → Fin n → ZMod 2 =>
    γ * ε ^ 2 * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) / 4 < logMoment C (-(γ * ε / 2)) B with hBad₁
  set Bad₂ := univ.filter fun B : Fin t → Fin n → ZMod 2 =>
    γ * ε ^ 2 * (2 ^ t * (((univ.filter fun x => ∀ k, Q k x = 0).card : ℝ) / 2 ^ n)) / 16 <
      logMoment (univ.filter fun x => ∀ k, Q k x = 0) (γ * ε / 4) B with hBad₂
  have hgood : ∀ B : Fin t → Fin n → ZMod 2, B ∉ Bad₁ → B ∉ Bad₂ → ∀ x,
      (1 - ε) * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) ≤ hitCount C B x ∧
        (hitCount C B x : ℝ) ≤ (1 + ε) * (2 ^ t * ((C.card : ℝ) / 2 ^ n)) := by
    intro B hB1 hB2 x
    simp only [hBad₁, hBad₂, mem_filter, mem_univ, true_and, not_lt] at hB1 hB2
    exact ⟨le_hitCount_of_logMoment_le hP hPC hε hγ0 B hB1 hcond₁ x,
      hitCount_le_of_logMoment_le Q hQ hCC' hε hε2 hγ0 hne hC' B hB2 hcond₂ x⟩
  have hbad : ∀ B : Fin t → Fin n → ZMod 2, LinearIndependent (ZMod 2) B →
      (∃ x, ¬ ((1 - ε) * (2 : ℝ) ^ ((t : ℝ) - s) ≤ ((C.filter fun c =>
          c - x ∈ Submodule.span (ZMod 2) (Set.range B)).card : ℝ) ∧
        ((C.filter fun c => c - x ∈ Submodule.span (ZMod 2) (Set.range B)).card : ℝ) ≤
          (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - s))) → B ∈ Bad₁ ∪ Bad₂ := by
    rintro B hB ⟨x, hx⟩
    by_contra hmem
    rw [mem_union, not_or] at hmem
    apply hx
    rw [← hitCount_eq_card_filter hB, h2ts]
    exact hgood B hmem.1 hmem.2 x
  have hk1 := card_linearIndependent_filter t (fun U => ∃ x, ¬ ((1 - ε) *
      (2 : ℝ) ^ ((t : ℝ) - s) ≤ ((C.filter fun c => c - x ∈ U).card : ℝ) ∧
        ((C.filter fun c => c - x ∈ U).card : ℝ) ≤ (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - s)))
  have hk2 := card_linearIndependent_filter (n := n) t fun _ => True
  have hκ : 0 < ∏ i : Fin t, (2 ^ t - 2 ^ (i : ℕ)) :=
    prod_pos fun i _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) i.2)
  have hLIbad : Nat.card {B : Fin t → Fin n → ZMod 2 // LinearIndependent (ZMod 2) B ∧
      ∃ x, ¬ ((1 - ε) * (2 : ℝ) ^ ((t : ℝ) - s) ≤ ((C.filter fun c =>
          c - x ∈ Submodule.span (ZMod 2) (Set.range B)).card : ℝ) ∧
        ((C.filter fun c => c - x ∈ Submodule.span (ZMod 2) (Set.range B)).card : ℝ) ≤
          (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - s))} ≤ (Bad₁ ∪ Bad₂).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_le_card fun B hB => ?_
    simp only [mem_filter, mem_univ, true_and] at hB
    exact hbad B hB.1 hB.2
  have hLIall : 2 ^ (n * t) ≤ 4 * Nat.card {B : Fin t → Fin n → ZMod 2 //
      LinearIndependent (ZMod 2) B ∧ True} := by
    have h := two_pow_le_four_mul_card_linearIndependent (n := n) htn
    rwa [← Nat.card_congr (Equiv.subtypeEquivRight
      (p := fun B : Fin t → Fin n → ZMod 2 => LinearIndependent (ZMod 2) B ∧ True)
      (q := fun B => LinearIndependent (ZMod 2) B) fun B => ⟨And.left, fun h => ⟨h, trivial⟩⟩)] at h
  have hU : Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U = t ∧ True} =
      Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U = t} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun U => ⟨And.left, fun h => ⟨h, trivial⟩⟩)
  have hunion : ((Bad₁ ∪ Bad₂).card : ℝ) ≤ 2 * γ * 2 ^ (n * t) := by
    have := card_union_le Bad₁ Bad₂
    have h' : ((Bad₁ ∪ Bad₂).card : ℝ) ≤ Bad₁.card + Bad₂.card := by exact_mod_cast this
    linarith
  beta_reduce at hk1 hk2
  rw [hk1] at hLIbad
  rw [hk2, hU] at hLIall
  have h1 := (Nat.cast_le (α := ℝ)).2 hLIbad
  have h2 := (Nat.cast_le (α := ℝ)).2 hLIall
  push_cast at h1 h2
  have hκR : (0 : ℝ) < ((∏ i : Fin t, (2 ^ t - 2 ^ (i : ℕ)) : ℕ) : ℝ) := by exact_mod_cast hκ
  push_cast at hκR
  refine le_of_mul_le_mul_right ?_ hκR
  rw [hγ] at hunion
  have hδ0 : (0 : ℝ) ≤ δ / 4 := by positivity
  calc _ ≤ ((Bad₁ ∪ Bad₂).card : ℝ) := h1
    _ ≤ 2 * (δ / 8) * 2 ^ (n * t) := hunion
    _ = δ / 4 * 2 ^ (n * t) := by ring
    _ ≤ δ / 4 * (4 * ((Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) //
        finrank (ZMod 2) U = t} : ℝ) * ∏ i : Fin t, (((2 ^ t - 2 ^ (i : ℕ) : ℕ)) : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 hδ0
    _ = _ := by ring

end P0051
