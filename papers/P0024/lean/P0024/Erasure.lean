module

public import P0024.Avg

@[expose] public section

namespace P0024

open Finset Matrix B0034.Statements B0061.Statements B0061

section Erasure

variable {F : Type*} [Field F] [Fintype F]

noncomputable def outputMass {n : ℕ} (B : Matrix (Fin n) (Fin n) F) (I J : Finset (Fin n))
    (z : Fin n → F) (w : I → F) : ℝ :=
  (Nat.card {u : J → F //
      (fun i : I => ∑ j : J, B i j * u j + ∑ j ∈ Jᶜ, B i j * z j) = w} : ℝ) /
    Nat.card (J → F)

noncomputable def outputEntropy {n : ℕ} (B : Matrix (Fin n) (Fin n) F) (I J : Finset (Fin n))
    (z : Fin n → F) : ℝ :=
  (∑ w : I → F, Real.negMulLog (outputMass B I J z w)) / Real.log (Nat.card F)

omit [Fintype F] in
theorem natCard_fibre_of_mem {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] (L : V →ₗ[F] W) {w : W} (h : w ∈ LinearMap.range L) :
    Nat.card {u : V // L u = w} = Nat.card (LinearMap.ker L) := by
  obtain ⟨u₀, hu₀⟩ := LinearMap.mem_range.mp h
  exact Nat.card_congr
    { toFun := fun u => ⟨u.1 - u₀, by rw [LinearMap.mem_ker, map_sub, u.2, hu₀, sub_self]⟩
      invFun := fun v => ⟨v.1 + u₀, by rw [map_add, LinearMap.mem_ker.mp v.2, zero_add, hu₀]⟩
      left_inv := fun u => Subtype.ext (sub_add_cancel u.1 u₀)
      right_inv := fun v => Subtype.ext (add_sub_cancel_right v.1 u₀) }

omit [Fintype F] in
theorem natCard_fibre_of_not_mem {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] (L : V →ₗ[F] W) {w : W} (h : w ∉ LinearMap.range L) :
    Nat.card {u : V // L u = w} = 0 := by
  have : IsEmpty {u : V // L u = w} := ⟨fun u => h (LinearMap.mem_range.mpr ⟨u.1, u.2⟩)⟩
  exact Nat.card_of_isEmpty

theorem cor_output_entropy {n : ℕ} (B : Matrix (Fin n) (Fin n) F) (I J : Finset (Fin n))
    (z : Fin n → F) : outputEntropy B I J z = subRank B I J := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : (J → F) →ₗ[F] (I → F),
      L = (B.submatrix ((↑) : I → Fin n) ((↑) : J → Fin n)).mulVecLin := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : I → F, c = fun i : I => ∑ j ∈ Jᶜ, B i j * z j := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = Module.finrank F (LinearMap.range L) := ⟨_, rfl⟩
  have hsub : subRank B I J = r := by
    rw [hr, hL]
    rfl
  have hf : ∀ u : J → F,
      (fun i : I => ∑ j : J, B i j * u j + ∑ j ∈ Jᶜ, B i j * z j) = L u + c := fun u => by
    funext i
    rw [hL, hc]
    rfl
  have hq : (1 : ℝ) < Nat.card F := by exact_mod_cast Finite.one_lt_card
  have hq0 : (Nat.card F : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Nat.card F).ne'
  have hlog : Real.log (Nat.card F) ≠ 0 := (Real.log_pos hq).ne'
  have hJ : Nat.card (J → F) = Nat.card F ^ (r + Module.finrank F (LinearMap.ker L)) := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := J → F), hr,
      LinearMap.finrank_range_add_finrank_ker L]
  have hker : Nat.card (LinearMap.ker L) =
      Nat.card F ^ Module.finrank F (LinearMap.ker L) := Module.natCard_eq_pow_finrank
  have hran : Nat.card (LinearMap.range L) = Nat.card F ^ r := by
    rw [hr]
    exact Module.natCard_eq_pow_finrank
  have hmass : ∀ w : I → F, outputMass B I J z w =
      if w - c ∈ LinearMap.range L then ((Nat.card F : ℝ) ^ r)⁻¹ else 0 := by
    intro w
    have hcard : Nat.card {u : J → F //
        (fun i : I => ∑ j : J, B i j * u j + ∑ j ∈ Jᶜ, B i j * z j) = w} =
        Nat.card {u : J → F // L u = w - c} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun u => by
        rw [hf u]
        exact eq_sub_iff_add_eq.symm)
    unfold outputMass
    rw [hcard, hJ]
    by_cases h : w - c ∈ LinearMap.range L
    · rw [ite_eq_left h, natCard_fibre_of_mem L h, hker]
      push_cast
      rw [pow_add, mul_comm ((Nat.card F : ℝ) ^ r), div_mul_eq_div_div,
        div_self (pow_ne_zero _ hq0), one_div]
    · rw [ite_eq_right h, natCard_fibre_of_not_mem L h, Nat.cast_zero, zero_div]
  have hterm : ∀ w : I → F, Real.negMulLog (outputMass B I J z w) =
      if w - c ∈ LinearMap.range L then Real.negMulLog (((Nat.card F : ℝ) ^ r)⁻¹) else 0 := by
    intro w
    rw [hmass w]
    by_cases h : w - c ∈ LinearMap.range L
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, Real.negMulLog_zero]
  have hcnt : (univ.filter fun w : I → F => w - c ∈ LinearMap.range L).card =
      Nat.card (LinearMap.range L) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun w => ⟨w.1 - c, w.2⟩
        invFun := fun v => ⟨v.1 + c, by rw [add_sub_cancel_right]; exact v.2⟩
        left_inv := fun w => Subtype.ext (sub_add_cancel w.1 c)
        right_inv := fun v => Subtype.ext (add_sub_cancel_right v.1 c) }
  unfold outputEntropy
  rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, hcnt, hran, hsub, Real.negMulLog, Real.log_inv,
    Real.log_pow]
  push_cast
  have hqr : (Nat.card F : ℝ) ^ r ≠ 0 := pow_ne_zero _ hq0
  calc (Nat.card F : ℝ) ^ r * (-((Nat.card F : ℝ) ^ r)⁻¹ * -((r : ℝ) * Real.log (Nat.card F))) /
        Real.log (Nat.card F) =
      ((Nat.card F : ℝ) ^ r * ((Nat.card F : ℝ) ^ r)⁻¹) * (r : ℝ) *
        (Real.log (Nat.card F) / Real.log (Nat.card F)) := by ring
    _ = r := by rw [mul_inv_cancel₀ hqr, div_self hlog, one_mul, mul_one]

theorem cor_output_entropy_mean {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) (hA' : ¬ IsMonomial A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      ∀ z : Finset (Fin (d ^ k)) → Finset (Fin (d ^ k)) → Fin (d ^ k) → K,
        |bernoulliAvg a b (fun I J => outputEntropy (kronPow A k) I J (z I J)) / (d : ℝ) ^ k -
          min a b| ≤ ε := by
  obtain ⟨k₀, hk₀⟩ := thm_rank_limit K d A hA hA' ε hε
  refine ⟨k₀, fun k hk a b ha0 ha1 hb0 hb1 z => ?_⟩
  have e : (fun I J => outputEntropy (kronPow A k) I J (z I J)) =
      fun I J => (subRank (kronPow A k) I J : ℝ) := by
    funext I J
    exact cor_output_entropy _ _ _ _
  rw [e]
  exact (hk₀ k hk a b ha0 ha1 hb0 hb1).1

end Erasure

end P0024
