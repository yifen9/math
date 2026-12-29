module

public import P0030Integral.Coefficient
public import P0030Integral.Corollaries

@[expose] public section

namespace P0030Integral

open Matrix B0091 Module

universe u v w

theorem local_loss_le_ratio {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) {c₀ c : ℝ}
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (p e : ℕ) :
    max 0 ((∑ x, Real.log (imageCard (p ^ e) (F x))) / (c * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ e) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) ≤
    c₀ / c * max 0 ((∑ x, Real.log (imageCard (p ^ e) (F x))) / (c₀ * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ e) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) := by
  have hg0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hΔ0 : 0 ≤ (∑ x, ∑ y, Real.log (imageCard (p ^ e) (F (x * y) - F x - F y))) /
      (Fintype.card G : ℝ) ^ 2 :=
    div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      Real.log_natCast_nonneg _) (sq_nonneg _)
  set A := ∑ x, Real.log (imageCard (p ^ e) (F x))
  set Δ := (∑ x, ∑ y, Real.log (imageCard (p ^ e) (F (x * y) - F x - F y))) /
    (Fintype.card G : ℝ) ^ 2
  set g : ℝ := (Fintype.card G : ℝ)
  have hcpos : 0 < c := hc₀.trans_le hc
  have hr0 : 0 ≤ c₀ / c := div_nonneg hc₀.le hcpos.le
  have hr1 : c₀ / c ≤ 1 := (div_le_one hcpos).2 hc
  have h1 : c₀ / c * (A / (c₀ * g)) = A / (c * g) := by
    rw [div_mul_div_comm, show c * (c₀ * g) = c₀ * (c * g) by ring,
      mul_div_mul_left _ _ hc₀.ne']
  have h2 : c₀ / c * Δ ≤ Δ := mul_le_of_le_one_left hΔ0 hr1
  rw [mul_max_of_nonneg _ _ hr0, mul_zero, mul_sub, h1]
  exact max_le_max le_rfl (by linarith)

theorem smith_defect_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) {p : ℕ} (hp : p.Prime)
    (e : ℕ) :
    (e : ℝ) * rationalRank T * Real.log p - Real.log (imageCard (p ^ e) T) =
        ∑ i, min (e : ℝ) ((S.a i).natAbs.factorization p : ℝ) * Real.log p ∧
      (determinantalDivisor (rationalRank T) T).natAbs.factorization p =
        ∑ i, (S.a i).natAbs.factorization p := by
  refine ⟨?_, ?_⟩
  · rw [smith_log_imageCard T S hp e, ← smith_rank T S]
    have hr : (e : ℝ) * (r : ℝ) * Real.log p = ∑ _i : Fin r, (e : ℝ) * Real.log p := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_mul]
    congr 1
    rcases le_total (e : ℝ) ((S.a i).natAbs.factorization p : ℝ) with h | h
    · rw [max_eq_left (by linarith), min_eq_left h, sub_zero]
    · rw [max_eq_right (by linarith), min_eq_right h]
      ring
  · rw [smith_determinantalDivisor T S, Int.natAbs_prod]
    simp only [Int.natAbs_abs]
    rw [Nat.factorization_prod fun i _ => Int.natAbs_ne_zero.2 (smith_a_ne_zero T S i)]
    simp

theorem rank_le_of_local {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) {c : ℝ}
    (hc : 0 < c)
    (hloc : ∀ p : ℕ, p.Prime → ∀ e : ℕ,
      max 0 ((∑ x, Real.log (imageCard (p ^ e) (F x))) / (c * (Fintype.card G : ℝ)) -
        (∑ x, ∑ y, Real.log (imageCard (p ^ e) (F (x * y) - F x - F y))) /
          (Fintype.card G : ℝ) ^ 2) ≤
      (∑ x, ∑ y, ((determinantalDivisor (rationalRank (F (x * y) - F x - F y))
          (F (x * y) - F x - F y)).natAbs.factorization p : ℝ)) * Real.log p /
        (Fintype.card G : ℝ) ^ 2) :
    (Fintype.card G : ℝ) * ∑ x, (rationalRank (F x) : ℝ) ≤
      c * ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ) := by
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hL : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have hA : ∀ e : ℕ, (e : ℝ) * Real.log ((2 : ℕ) : ℝ) * ∑ x, (rationalRank (F x) : ℝ) -
      (∑ x, ((determinantalDivisor (rationalRank (F x)) (F x)).natAbs.factorization 2 : ℝ)) *
        Real.log ((2 : ℕ) : ℝ) ≤ ∑ x, Real.log (imageCard (2 ^ e) (F x)) := fun e => by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun x _ => by
      have := sub_log_imageCard_le Nat.prime_two e (F x)
      linarith
  have hD : ∀ e : ℕ, ∑ x, ∑ y, Real.log (imageCard (2 ^ e) (F (x * y) - F x - F y)) ≤
      (e : ℝ) * Real.log ((2 : ℕ) : ℝ) *
        ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ) := fun e => by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => by
        have := log_imageCard_le Nat.prime_two e (F (x * y) - F x - F y)
        linarith
  have h1 : ∀ e : ℕ, (∑ x, Real.log (imageCard (2 ^ e) (F x))) /
      (c * (Fintype.card G : ℝ)) -
        (∑ x, ∑ y, Real.log (imageCard (2 ^ e) (F (x * y) - F x - F y))) /
          (Fintype.card G : ℝ) ^ 2 ≤
      (∑ x, ∑ y, ((determinantalDivisor (rationalRank (F (x * y) - F x - F y))
          (F (x * y) - F x - F y)).natAbs.factorization 2 : ℝ)) * Real.log ((2 : ℕ) : ℝ) /
        (Fintype.card G : ℝ) ^ 2 :=
    fun e => (le_max_right _ _).trans (hloc 2 Nat.prime_two e)
  set g : ℝ := (Fintype.card G : ℝ)
  set L := Real.log ((2 : ℕ) : ℝ)
  set RF := ∑ x, (rationalRank (F x) : ℝ)
  set RD := ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ)
  set V := ∑ x, ∑ y, ((determinantalDivisor (rationalRank (F (x * y) - F x - F y))
    (F (x * y) - F x - F y)).natAbs.factorization 2 : ℝ)
  set W := ∑ x, ((determinantalDivisor (rationalRank (F x)) (F x)).natAbs.factorization 2 : ℝ)
  refine not_lt.1 fun hlt => ?_
  have hδ : 0 < g * RF - c * RD := by linarith
  obtain ⟨e, he⟩ := exists_nat_gt ((c * V + g * W) / (g * RF - c * RD))
  have hAe := hA e
  have hDe := hD e
  have h1e := h1 e
  set A := ∑ x, Real.log (imageCard (2 ^ e) (F x))
  set Δ := ∑ x, ∑ y, Real.log (imageCard (2 ^ e) (F (x * y) - F x - F y))
  have h2 : A / (c * g) ≤ (Δ + V * L) / g ^ 2 := by
    rw [add_div]
    linarith
  rw [div_le_div_iff₀ (mul_pos hc hg) (pow_pos hg 2)] at h2
  have h3 : A * g ≤ (Δ + V * L) * c := by
    have h4 : (A * g) * g ≤ ((Δ + V * L) * c) * g :=
      calc (A * g) * g = A * g ^ 2 := by ring
        _ ≤ (Δ + V * L) * (c * g) := h2
        _ = ((Δ + V * L) * c) * g := by ring
    exact le_of_mul_le_mul_right h4 hg
  have h5 : g * ((e : ℝ) * L * RF - W * L) ≤ A * g := by
    rw [mul_comm A g]
    exact mul_le_mul_of_nonneg_left hAe hg.le
  have h6 : (Δ + V * L) * c ≤ ((e : ℝ) * L * RD + V * L) * c :=
    mul_le_mul_of_nonneg_right (by linarith) hc.le
  have h7 : L * ((e : ℝ) * (g * RF - c * RD) - (c * V + g * W)) ≤ 0 := by nlinarith
  have h8 : (e : ℝ) * (g * RF - c * RD) - (c * V + g * W) ≤ 0 := by
    refine not_lt.1 fun h => ?_
    have := mul_pos hL h
    linarith
  have h9 := (div_lt_iff₀ hδ).1 he
  linarith

end P0030Integral
