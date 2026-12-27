module

public import P0026Inverse.Theorems

@[expose] public section

namespace P0026Inverse

open Finset B0056 B0069
open scoped BigOperators

noncomputable section

theorem exists_phase_internal {n s : ℕ} (hs : 2 ≤ s) (m : Fin n → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (A : Fin n → Type)
    [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)] (hA : ∀ i, ∀ a : A i, m i • a = 0)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (D : Fin n → ℝ) (hD : ∀ i, 1 ≤ D i)
    (hinv : ∀ i, ∀ g : A i → ℂ, (∀ a, ‖g a‖ ≤ 1) → ∀ η : ℝ, 0 < η → η ≤ gowersNorm s g →
      ∃ P : A i → UnitAddCircle, IsPolynomialOfDegreeAtMost (s - 1) P ∧
        c * η ^ D i ≤ ‖𝔼 a, g a * (AddCircle.toCircle (-P a) : ℂ)‖)
    (f : (∀ i, A i) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hε₀f : ε₀ ≤ ‖gowersInner s (fun _ => f)‖) (S : Finset (Fin s → Bool))
    (hS : (fun _ => false) ∉ S) :
    ∃ P : (Fin s → Bool) → ∀ i, A i → UnitAddCircle,
      (∀ ω i, IsPolynomialOfDegreeAtMost (s - 1) (P ω i)) ∧
      (c * ε₀) ^ ((((∏ i, 2 ^ (s + 1) *
          (40 * largeFiberExponent (m i) + 5) ^ (s - 2) : ℕ) : ℝ) *
            ∏ i, 2 * D i + 1) ^ #S) ≤
        c * ‖gowersInner s (fun ω => if ω ∈ S
          then (fun x => ∏ i, (AddCircle.toCircle (-P ω i (x i)) : ℂ)) else f)‖ := by
  classical
  set L : ℕ := ∏ i, 2 ^ (s + 1) * (40 * largeFiberExponent (m i) + 5) ^ (s - 2)
  set B : ℝ := ∏ i, 2 * D i
  have hB0 : 0 ≤ B := Finset.prod_nonneg fun i _ => by linarith [hD i]
  have hM0 : 0 ≤ (L : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
  have hnL : n ≤ L := le_prod_two_pow_mul_pow n s
    (fun i => 40 * largeFiberExponent (m i) + 5) fun _ => by omega
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ _ => 0, fun _ _ => IsPolynomialOfDegreeAtMost.zero _, ?_⟩
    simpa using mul_le_mul_of_nonneg_left hε₀f hc0.le
  | @insert ω' S hω' ih =>
    have hS' : (fun _ => false) ∉ S := fun h => hS (mem_insert_of_mem h)
    obtain ⟨P, hP, hprev⟩ := ih hS'
    set F : (Fin s → Bool) → (∀ i, A i) → ℂ := fun ω => if ω ∈ S
      then (fun x => ∏ i, (AddCircle.toCircle (-P ω i (x i)) : ℂ)) else f with hF
    have hFb : ∀ ω x, ‖F ω x‖ ≤ 1 := by
      intro ω x
      simp only [hF]
      split_ifs
      · exact norm_prod_le_one _ _ fun i _ => (Circle.norm_coe _).le
      · exact hf x
    set ε := ‖gowersInner s F‖ with hεdef
    have hε1 : ε ≤ 1 := norm_gowersInner_le_one _ hFb
    have hβ0 : 0 < c * ε := lt_of_lt_of_le (by positivity) hprev
    have hε0 : 0 < ε := pos_of_mul_pos_right hβ0 hc0.le
    obtain ⟨u', hu', hu'b⟩ := exists_product_correlation s hs n A m hcop hA
      (dualFunction s F ω') (norm_dualFunction_le s _ ω' fun ω _ x => hFb ω x)
      (norm_expect_mul_dualFunction_le s (by omega) _ ω' fun ω _ x => hFb ω x)
      (fun y => conjPow #{i | ω' i} (F ω' y)) (fun y => by rw [norm_conjPow]; exact hFb _ _)
      ε (norm_nonneg _) (le_of_eq (by rw [hεdef, gowersInner_eq_dualFunction s _ ω']))
    have hεL : ε ^ L ≤ ‖𝔼 x, dualFunction s F ω' x * ∏ i, u' i (x i)‖ := hu'b
    obtain ⟨P', hP', hP'b⟩ := exists_polynomial_phase_correlation s c hc0 hc1 n A D hD hinv
      (dualFunction s F ω') (norm_dualFunction_le s _ ω' fun ω _ x => hFb ω x)
      (norm_expect_mul_dualFunction_le s (by omega) _ ω' fun ω _ x => hFb ω x)
      u' hu' (ε ^ L) (pow_pos hε0 _) hεL
    refine ⟨Function.update P ω' (fun i a => (-1 : ℤ) ^ #{j | ω' j} • P' i a), ?_, ?_⟩
    · intro ω i
      by_cases h : ω = ω'
      · subst h
        rw [Function.update_self]
        exact (hP' i).zsmul _
      · rw [Function.update_of_ne h]
        exact hP ω i
    · have hupdate : (fun ω => if ω ∈ insert ω' S then (fun x => ∏ i,
          (AddCircle.toCircle (-Function.update P ω'
            (fun i a => (-1 : ℤ) ^ #{j | ω' j} • P' i a) ω i (x i)) : ℂ)) else f) =
          Function.update F ω'
            (fun x => conjPow #{j | ω' j} (∏ i, (AddCircle.toCircle (-P' i (x i)) : ℂ))) := by
        funext ω x
        by_cases h : ω = ω'
        · subst h
          simp only [mem_insert_self, ite_true, Function.update_self, conjPow_prod,
            conjPow_toCircle_neg]
        · simp only [Function.update_of_ne h, mem_insert, h, false_or, hF]
      rw [hupdate, gowersInner_eq_dualFunction s _ ω', dualFunction_update]
      simp only [Function.update_self, conjPow_conjPow]
      have hR : (c * ε) ^ ((L : ℝ) * B) ≤
          ‖𝔼 x, dualFunction s F ω' x * ∏ i, (AddCircle.toCircle (-P' i (x i)) : ℂ)‖ := by
        rw [Real.rpow_mul hβ0.le, Real.rpow_natCast, mul_pow]
        refine (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hc0.le hc1 hnL) (by positivity)) hB0).trans hP'b
      have hβc : c * ε ≤ c := mul_le_of_le_one_right hc0.le hε1
      rw [card_insert_of_notMem hω', pow_succ, Real.rpow_mul (by positivity)]
      calc ((c * ε₀) ^ (((L : ℝ) * B + 1) ^ #S)) ^ ((L : ℝ) * B + 1)
          ≤ (c * ε) ^ ((L : ℝ) * B + 1) := Real.rpow_le_rpow (by positivity) hprev (by linarith)
        _ = (c * ε) ^ ((L : ℝ) * B) * (c * ε) := Real.rpow_add_one hβ0.ne' _
        _ ≤ ‖𝔼 x, dualFunction s F ω' x * ∏ i, (AddCircle.toCircle (-P' i (x i)) : ℂ)‖ * c :=
            mul_le_mul hR hβc hβ0.le (norm_nonneg _)
        _ = _ := by
          rw [mul_comm]
          congr 2
          exact Finset.expect_congr rfl fun x _ => mul_comm _ _


theorem cor_inverse_internal (n s : ℕ) (hs : 2 ≤ s) (m : Fin n → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (A : Fin n → Type)
    [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)] (hA : ∀ i, ∀ a : A i, m i • a = 0)
    (c : ℝ) (D : Fin n → ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (hD : ∀ i, 1 ≤ D i)
    (hinv : ∀ i, ∀ g : A i → ℂ, (∀ a, ‖g a‖ ≤ 1) → ∀ η : ℝ, 0 < η → η ≤ gowersNorm s g →
      ∃ P : A i → UnitAddCircle, IsPolynomialOfDegreeAtMost (s - 1) P ∧
        c * η ^ D i ≤ ‖𝔼 a, g a * (AddCircle.toCircle (-P a) : ℂ)‖)
    (f : (∀ i, A i) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hδf : δ ≤ gowersNorm s f) :
    ∃ Q : ∀ i, A i → UnitAddCircle, (∀ i, IsPolynomialOfDegreeAtMost (s - 1) (Q i)) ∧
      IsPolynomialOfDegreeAtMost (s - 1) (fun x : ∀ i, A i => ∑ i, Q i (x i)) ∧
      (c * δ ^ 2 ^ s) ^ ((((∏ i, 2 ^ (s + 1) *
          (40 * largeFiberExponent (m i) + 5) ^ (s - 2) : ℕ) : ℝ) *
            ∏ i, 2 * D i + 1) ^ (2 ^ s - 1 : ℕ)) ≤
        c * ‖𝔼 x, f x * (AddCircle.toCircle (-∑ i, Q i (x i)) : ℂ)‖ := by
  have hε₀ : δ ^ 2 ^ s ≤ ‖gowersInner s (fun _ => f)‖ := pow_le_norm_gowersAvg s f δ hδ hδf
  obtain ⟨P, hP, hPb⟩ := exists_phase_internal hs m hcop A hA c hc0 hc1 D hD
    hinv f hf (δ ^ 2 ^ s) (by positivity) hε₀ (univ.erase (fun _ => false)) (notMem_erase _ _)
  have hcard : #(univ.erase (fun _ : Fin s => false)) = 2 ^ s - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    simp
  rw [hcard] at hPb
  obtain ⟨h, hh⟩ := exists_norm_expect_le (fun h : Fin s → (∀ i, A i) =>
    𝔼 x, cubeProduct (fun ω => if ω ∈ univ.erase (fun _ => false)
      then (fun x => ∏ i, (AddCircle.toCircle (-P ω i (x i)) : ℂ)) else f) x h)
  set Q : ∀ i, A i → UnitAddCircle := fun i a => ∑ ω ∈ univ.erase (fun _ => false),
    (-1 : ℤ) ^ #{j | ω j} • P ω i (a + cubeSum ω h i) with hQdef
  have hQ : ∀ i, IsPolynomialOfDegreeAtMost (s - 1) (Q i) :=
    fun i => IsPolynomialOfDegreeAtMost.sum _ fun ω _ => ((hP ω i).comp_add_right _).zsmul _
  refine ⟨Q, hQ, isPolynomialOfDegreeAtMost_sum_apply hQ, ?_⟩
  refine hPb.trans (mul_le_mul_of_nonneg_left ?_ hc0.le)
  rw [gowersInner, Finset.expect_comm]
  refine hh.trans (le_of_eq ?_)
  simp only [cubeProduct_phase, hQdef]

theorem gowersNorm_le_one {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) : gowersNorm s f ≤ 1 := by
  rw [gowersNorm_eq]
  exact Real.rpow_le_one (norm_nonneg _) (norm_gowersAvg_le_one f hf) (by positivity)

theorem cor_inverse_mul (n s : ℕ) (hs : 2 ≤ s) (m : Fin n → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (A : Fin n → Type)
    [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)] (hA : ∀ i, ∀ a : A i, m i • a = 0)
    (c : ℝ) (D : Fin n → ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (hD : ∀ i, 1 ≤ D i)
    (hinv : ∀ i, ∀ g : A i → ℂ, (∀ a, ‖g a‖ ≤ 1) → ∀ η : ℝ, 0 < η → η ≤ gowersNorm s g →
      ∃ P : A i → UnitAddCircle, IsPolynomialOfDegreeAtMost (s - 1) P ∧
        c * η ^ D i ≤ ‖𝔼 a, g a * (AddCircle.toCircle (-P a) : ℂ)‖)
    (f : (∀ i, A i) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hδf : δ ≤ gowersNorm s f) :
    ∃ Q : ∀ i, A i → UnitAddCircle, (∀ i, IsPolynomialOfDegreeAtMost (s - 1) (Q i)) ∧
      IsPolynomialOfDegreeAtMost (s - 1) (fun x : ∀ i, A i => ∑ i, Q i (x i)) ∧
      (c * δ ^ 2 ^ s) ^ ((((∏ i, 2 ^ (s + 1) *
          min (40 * m i + 45) (240 * (1 + Nat.log 2 (m i))) ^ (s - 2) : ℕ) : ℝ) *
            ∏ i, 2 * D i + 1) ^ (2 ^ s - 1 : ℕ)) ≤
        c * ‖𝔼 x, f x * (AddCircle.toCircle (-∑ i, Q i (x i)) : ℂ)‖ := by
  obtain ⟨Q, hQ, hQs, hb⟩ := cor_inverse_internal n s hs m hcop A hA c D hc0 hc1 hD hinv f hf δ
    hδ hδf
  refine ⟨Q, hQ, hQs, le_trans ?_ hb⟩
  have hδ1 : δ ≤ 1 := hδf.trans (gowersNorm_le_one s f hf)
  have hx0 : 0 < c * δ ^ 2 ^ s := by positivity
  have hx1 : c * δ ^ 2 ^ s ≤ 1 :=
    (mul_le_of_le_one_right hc0.le (pow_le_one₀ hδ.le hδ1)).trans hc1
  have hB0 : 0 ≤ ∏ i, 2 * D i := Finset.prod_nonneg fun i _ => by linarith [hD i]
  have hLL : ((∏ i, 2 ^ (s + 1) * (40 * largeFiberExponent (m i) + 5) ^ (s - 2) : ℕ) : ℝ) ≤
      ((∏ i, 2 ^ (s + 1) * min (40 * m i + 45) (240 * (1 + Nat.log 2 (m i))) ^ (s - 2) : ℕ) :
        ℝ) :=
    Nat.cast_le.2 (Finset.prod_le_prod fun i _ =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (forty_mul_largeFiberExponent_add_five_le _) _))
  refine Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (pow_le_pow_left₀
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) zero_le_one) ?_ _)
  linarith [mul_le_mul_of_nonneg_right hLL hB0]

theorem cor_inverse_varying (n s : ℕ) (hs : 2 ≤ s) (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (A : Fin n → Type)
    [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)] (hA : ∀ i, ∀ a : A i, m i • a = 0)
    (c' D : Fin n → ℝ) (hc' : ∀ i, 0 < c' i) (hD : ∀ i, 1 ≤ D i)
    (hinv : ∀ i, ∀ g : A i → ℂ, (∀ a, ‖g a‖ ≤ 1) → ∀ η : ℝ, 0 < η → η ≤ gowersNorm s g →
      ∃ P : A i → UnitAddCircle, IsPolynomialOfDegreeAtMost (s - 1) P ∧
        c' i * η ^ D i ≤ ‖𝔼 a, g a * (AddCircle.toCircle (-P a) : ℂ)‖)
    (f : (∀ i, A i) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hδf : δ ≤ gowersNorm s f) :
    ∃ Q : ∀ i, A i → UnitAddCircle, (∀ i, IsPolynomialOfDegreeAtMost (s - 1) (Q i)) ∧
      IsPolynomialOfDegreeAtMost (s - 1) (fun x : ∀ i, A i => ∑ i, Q i (x i)) ∧
      (univ.fold min 1 c' * δ ^ 2 ^ s) ^ ((((∏ i, 2 ^ (s + 1) *
          min (40 * m i + 45) (240 * (1 + Nat.log 2 (m i))) ^ (s - 2) : ℕ) : ℝ) *
            ∏ i, 2 * D i + 1) ^ (2 ^ s - 1 : ℕ)) ≤
        ‖𝔼 x, f x * (AddCircle.toCircle (-∑ i, Q i (x i)) : ℂ)‖ := by
  have hle := (Finset.le_fold_min _).1 (le_refl (univ.fold min (1 : ℝ) c'))
  have hpos : 0 < univ.fold min (1 : ℝ) c' := (Finset.lt_fold_min _).2 ⟨one_pos, fun i _ => hc' i⟩
  refine thm_inverse n s hs m hm hcop A hA _ D hpos hle.1 hD (fun i g hg η hη hηg => ?_) f hf δ hδ
    hδf
  obtain ⟨P, hP, h⟩ := hinv i g hg η hη hηg
  exact ⟨P, hP, (mul_le_mul_of_nonneg_right (hle.2 i (mem_univ i))
    (Real.rpow_nonneg hη.le _)).trans h⟩

end

end P0026Inverse
