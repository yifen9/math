module

public import P0024Polar.Theorems
public import B0061.RandomSubmatrix

@[expose] public section

namespace P0024Polar

open Finset Real Matrix

section Affine

variable {K : Type*} [Field K] [Fintype K] {V W : Type*} [AddCommGroup V] [Module K V]
  [Fintype V] [AddCommGroup W] [Module K W] [Fintype W] [DecidableEq W]

omit [Fintype K] [Fintype W] in
theorem card_filter_affine_eq (L : V →ₗ[K] W) (w y : W) (x₀ : V) (hx₀ : L x₀ + w = y) :
    (univ.filter fun x => L x + w = y).card = (univ.filter fun x => L x = 0).card := by
  rw [card_filter, card_filter, ← Equiv.sum_comp (Equiv.addRight x₀)]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight, map_add]
  refine if_congr ?_ rfl rfl
  rw [← hx₀, add_left_inj, add_eq_right]

omit [Fintype K] [Fintype W] in
theorem card_filter_affine_eq_zero (L : V →ₗ[K] W) {w y : W} (h : y - w ∉ LinearMap.range L) :
    (univ.filter fun x => L x + w = y).card = 0 :=
  card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ hx =>
    h (LinearMap.mem_range.2 ⟨x, eq_sub_of_add_eq hx⟩))

theorem entropy_affine [Module.Finite K V] (L : V →ₗ[K] W) (w : W) :
    B0139.Statements.entropy (Fintype.card K : ℝ) (fun _ : V => 1 / (Fintype.card V : ℝ))
      (fun x => L x + w) = Module.finrank K (LinearMap.range L) := by
  classical
  have hq : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hlq : 0 < Real.log (Fintype.card K : ℝ) := Real.log_pos hq
  have hR : (univ.filter fun y : W => y ∈ LinearMap.range L).card =
      Fintype.card K ^ Module.finrank K (LinearMap.range L) := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := K) (V := LinearMap.range L)]
  have hKer : (univ.filter fun x : V => L x = 0).card =
      Fintype.card K ^ Module.finrank K (LinearMap.ker L) := by
    rw [← Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker L), ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => LinearMap.mem_ker.symm)
  have hV : Fintype.card V = Fintype.card K ^ Module.finrank K (LinearMap.range L) *
      Fintype.card K ^ Module.finrank K (LinearMap.ker L) := by
    rw [← pow_add, LinearMap.finrank_range_add_finrank_ker,
      Module.card_eq_pow_finrank (K := K) (V := V)]
  set r := Module.finrank K (LinearMap.range L)
  set e := Module.finrank K (LinearMap.ker L)
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith
  have hRpos : (0 : ℝ) < (Fintype.card K : ℝ) ^ r := pow_pos hq0 r
  have hEpos : (0 : ℝ) < (Fintype.card K : ℝ) ^ e := pow_pos hq0 e
  have hterm : ∀ y : W, ∑ x ∈ univ.filter (fun x => L x + w = y), 1 / (Fintype.card V : ℝ) =
      (if y - w ∈ LinearMap.range L then 1 else 0) * (1 / (Fintype.card K : ℝ) ^ r) := by
    intro y
    rw [sum_const, nsmul_eq_mul]
    split_ifs with h
    · obtain ⟨x₀, hx₀⟩ := LinearMap.mem_range.1 h
      rw [card_filter_affine_eq L w y x₀ (by rw [hx₀, sub_add_cancel]), hKer, hV]
      push_cast
      rw [one_mul, mul_one_div, mul_comm ((Fintype.card K : ℝ) ^ r), ← div_div,
        div_self hEpos.ne']
    · rw [card_filter_affine_eq_zero L h]
      simp
  have hneg : ∀ y : W, Real.negMulLog ((if y - w ∈ LinearMap.range L then 1 else 0) *
      (1 / (Fintype.card K : ℝ) ^ r)) = (if y - w ∈ LinearMap.range L then 1 else 0) *
      Real.negMulLog (1 / (Fintype.card K : ℝ) ^ r) := by
    intro y
    split_ifs <;> simp
  have hcount : ∑ y : W, (if y - w ∈ LinearMap.range L then (1 : ℝ) else 0) =
      (Fintype.card K : ℝ) ^ r := by
    rw [← Equiv.sum_comp (Equiv.addRight w)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [sum_boole, hR, Nat.cast_pow]
  unfold B0139.Statements.entropy
  simp only [hterm, hneg]
  rw [← sum_mul, hcount, Real.negMulLog, one_div, Real.log_inv, Real.log_pow, neg_mul_neg,
    ← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul, mul_div_assoc, div_self hlq.ne', mul_one]

end Affine

section Frozen

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}

omit [Fintype K] [DecidableEq K] in
theorem output_eq_affine (B : Matrix (Fin n) (Fin n) K) (I J : Finset (Fin n)) (c : Fin n → K)
    (x : J → K) :
    (fun i : I => (B *ᵥ fun l => if h : l ∈ J then x ⟨l, h⟩ else c l) i) =
      (B.submatrix ((↑) : I → Fin n) ((↑) : J → Fin n)).mulVecLin x +
        fun i : I => ∑ l ∈ Jᶜ, B i l * c l := by
  funext i
  rw [Pi.add_apply, Matrix.mulVecLin_apply]
  simp only [mulVec, dotProduct, submatrix_apply]
  rw [← sum_add_sum_compl J, ← sum_coe_sort J]
  congr 1
  · exact sum_congr rfl fun j _ => by rw [dite_eq_left j.2]
  · exact sum_congr rfl fun l hl => by rw [dite_eq_right (mem_compl.1 hl)]

theorem cor_erasure_entropy (B : Matrix (Fin n) (Fin n) K) (I J : Finset (Fin n))
    (c : Fin n → K) :
    B0139.Statements.entropy (Fintype.card K : ℝ)
        (fun _ : J → K => 1 / (Fintype.card K : ℝ) ^ J.card)
        (fun x => fun i : I => (B *ᵥ fun l => if h : l ∈ J then x ⟨l, h⟩ else c l) i) =
      B0061.Statements.subRank B I J := by
  have hV : (Fintype.card (J → K) : ℝ) = (Fintype.card K : ℝ) ^ J.card := by
    rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow]
  have hf : (fun x : J → K => fun i : I =>
      (B *ᵥ fun l => if h : l ∈ J then x ⟨l, h⟩ else c l) i) = fun x =>
      (B.submatrix ((↑) : I → Fin n) ((↑) : J → Fin n)).mulVecLin x +
        fun i : I => ∑ l ∈ Jᶜ, B i l * c l :=
    funext fun x => output_eq_affine B I J c x
  rw [hf, ← hV, entropy_affine]
  rfl

theorem cor_erasure_mean {d : ℕ} (A : Matrix (Fin d) (Fin d) K) (hA : IsUnit A)
    (hmono : ¬ B0034.Statements.IsMonomial A)
    (c : (k : ℕ) → Finset (Fin (d ^ k)) → Finset (Fin (d ^ k)) → Fin (d ^ k) → K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      |B0061.Statements.bernoulliAvg a b (fun I J => B0139.Statements.entropy
          (Fintype.card K : ℝ) (fun _ : J → K => 1 / (Fintype.card K : ℝ) ^ J.card)
          (fun x => fun i : I => (B0061.Statements.kronPow A k *ᵥ fun l =>
            if h : l ∈ J then x ⟨l, h⟩ else c k I J l) i)) / (d : ℝ) ^ k - min a b| ≤ ε := by
  obtain ⟨k₀, hk₀⟩ := (B0061.random_submatrix_rank K).1 d A hA hmono ε hε
  refine ⟨k₀, fun k hk a b ha0 ha1 hb0 hb1 => ?_⟩
  simp only [cor_erasure_entropy]
  exact (hk₀ k hk a b ha0 ha1 hb0 hb1).1

end Frozen

end P0024Polar
