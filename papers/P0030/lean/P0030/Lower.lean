module

public import P0030.Theorems
public import B0074
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace P0030

open Finset

noncomputable section

def lowerSlope (x : ℤ) (i : Fin 3) : ℤ :=
  if i = 0 then (2 * x + 2) / 5 else if i = 1 then (x + 2) / 5 else if x % 5 = 0 then 1 else 0

def lowerMap (r : ℕ) (x : ℤ) : Matrix (Fin (3 * r)) (Fin (3 * r)) ℚ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.diagonal fun p : Fin 3 × Fin r => (lowerSlope x p.1 : ℚ))

theorem lowerSlope_defect (x y : ℤ) :
    ∃ c : Fin 3, ∀ i, i ≠ c → lowerSlope (x + y) i - lowerSlope x i - lowerSlope y i = 0 := by
  have rx : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  have ry : y % 5 = 0 ∨ y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4 := by omega
  by_cases h5 : x % 5 = 0 ∨ y % 5 = 0 ∨ (x + y) % 5 = 0
  · refine ⟨2, fun i hi => ?_⟩
    fin_cases i <;> simp [lowerSlope] at hi ⊢ <;>
      rcases rx with rx | rx | rx | rx | rx <;> rcases ry with ry | ry | ry | ry | ry <;> omega
  · simp only [not_or] at h5
    obtain ⟨hx, hy, hxy⟩ := h5
    by_cases h0 : (2 * (x + y) + 2) / 5 - (2 * x + 2) / 5 - (2 * y + 2) / 5 = 0
    · refine ⟨1, fun i hi => ?_⟩
      fin_cases i
      · simpa [lowerSlope] using h0
      · exact absurd rfl hi
      · simp [lowerSlope, hx, hy, hxy]
    · have hD1 : ((x + y) + 2) / 5 - (x + 2) / 5 - (y + 2) / 5 = 0 := by
        rcases rx with rx | rx | rx | rx | rx <;> rcases ry with ry | ry | ry | ry | ry <;> omega
      refine ⟨0, fun i hi => ?_⟩
      fin_cases i
      · exact absurd rfl hi
      · simpa [lowerSlope] using hD1
      · simp [lowerSlope, hx, hy, hxy]

theorem lowerMap_defect (r : ℕ) (a c : ℤ) :
    (lowerMap r (a + c) - lowerMap r a - lowerMap r c).rank ≤ r := by
  obtain ⟨i0, hi0⟩ := lowerSlope_defect a c
  have e : lowerMap r (a + c) - lowerMap r a - lowerMap r c =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.diagonal fun p : Fin 3 × Fin r =>
        ((lowerSlope (a + c) p.1 - lowerSlope a p.1 - lowerSlope c p.1 : ℤ) : ℚ)) := by
    ext i j
    simp only [lowerMap, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.diagonal_apply]
    split_ifs <;> simp
  have hinj : Function.Injective fun p : {p : Fin 3 × Fin r //
      ((lowerSlope (a + c) p.1 - lowerSlope a p.1 - lowerSlope c p.1 : ℤ) : ℚ) ≠ 0} =>
      p.1.2 := by
    intro p q hpq
    have hp : p.1.1 = i0 := by
      by_contra hne
      exact p.2 (by rw [hi0 _ hne, Int.cast_zero])
    have hq : q.1.1 = i0 := by
      by_contra hne
      exact q.2 (by rw [hi0 _ hne, Int.cast_zero])
    exact Subtype.ext (Prod.ext (hp.trans hq.symm) hpq)
  rw [e, Matrix.rank_reindex, Matrix.rank_diagonal]
  exact (Fintype.card_le_of_injective _ hinj).trans (Fintype.card_fin r).le

theorem lowerMap_one (r : ℕ) : lowerMap r 1 = 0 := by
  ext i j
  simp [lowerMap, lowerSlope]

theorem rank_lowerMap_five (r : ℕ) : (lowerMap r 5).rank = 3 * r := by
  have hall : ∀ p : Fin 3 × Fin r, ((lowerSlope 5 p.1 : ℤ) : ℚ) ≠ 0 := by
    rintro ⟨i, _⟩
    fin_cases i <;> simp [lowerSlope]
  have hcard : Fintype.card {p : Fin 3 × Fin r // ((lowerSlope 5 p.1 : ℤ) : ℚ) ≠ 0} =
      3 * r := by
    calc Fintype.card {p : Fin 3 × Fin r // ((lowerSlope 5 p.1 : ℤ) : ℚ) ≠ 0}
        = (Finset.univ : Finset (Fin 3 × Fin r)).card :=
          Fintype.card_of_subtype _ fun p => by simp [hall p]
      _ = 3 * r := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [lowerMap, Matrix.rank_reindex, Matrix.rank_diagonal]
  exact hcard

theorem cor_free_slope (r : ℕ) : ∃ f : ℤ → Matrix (Fin (3 * r)) (Fin (3 * r)) ℚ,
    (∀ a c, (f (a + c) - f a - f c).rank ≤ r) ∧
      ∀ A : Matrix (Fin (3 * r)) (Fin (3 * r)) ℚ, ∃ j : ℤ, 3 * r ≤ 2 * (f j - j • A).rank := by
  refine ⟨lowerMap r, lowerMap_defect r, fun A => ?_⟩
  have h5 : 3 * r ≤ (lowerMap r 5 - (5 : ℤ) • A).rank + A.rank := by
    have e : lowerMap r 5 = (lowerMap r 5 - (5 : ℤ) • A) + (5 : ℤ) • A := by abel
    have hs : ((5 : ℤ) • A).rank ≤ A.rank := by
      rw [← Int.cast_smul_eq_zsmul ℚ]
      exact B0074.rank_smul_le _ A
    calc 3 * r = (lowerMap r 5).rank := (rank_lowerMap_five r).symm
      _ = ((lowerMap r 5 - (5 : ℤ) • A) + (5 : ℤ) • A).rank := by rw [← e]
      _ ≤ (lowerMap r 5 - (5 : ℤ) • A).rank + ((5 : ℤ) • A).rank := B0074.rank_add_le _ _
      _ ≤ (lowerMap r 5 - (5 : ℤ) • A).rank + A.rank := add_le_add le_rfl hs
  have h1 : (lowerMap r 1 - (1 : ℤ) • A).rank = A.rank := by
    rw [lowerMap_one, one_smul, zero_sub, B0074.rank_neg]
  by_cases hc : 3 * r ≤ 2 * (lowerMap r 5 - (5 : ℤ) • A).rank
  · exact ⟨5, hc⟩
  · exact ⟨1, by rw [h1]; omega⟩

def cen (s a : ℕ) : ℤ := if a ≤ s then (a : ℤ) else (a : ℤ) - (2 * s + 1)

def ind (z : ℤ) : ℕ := if z = 0 then 0 else 1

def dft (s a b : ℕ) : ℤ := cen s ((a + b) % (2 * s + 1)) - cen s a - cen s b

def centeredMap (s : ℕ) (x : Multiplicative (Fin (2 * s + 1))) : ℚ →ₗ[ℚ] ℚ :=
  ((cen s (Multiplicative.toAdd x).val : ℤ) : ℚ) • LinearMap.id

theorem finrank_smul_id (z : ℤ) :
    Module.finrank ℚ (LinearMap.range ((z : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))) = ind z := by
  unfold ind
  split_ifs with h
  · simp [h]
  · rw [LinearMap.range_smul _ _ (Int.cast_ne_zero.mpr h), LinearMap.range_id, finrank_top,
      Module.finrank_self]

theorem centeredMap_defect (s : ℕ) (x y : Multiplicative (Fin (2 * s + 1))) :
    centeredMap s (x * y) - centeredMap s x - centeredMap s y =
      ((dft s (Multiplicative.toAdd x).val (Multiplicative.toAdd y).val : ℤ) : ℚ) •
        LinearMap.id := by
  simp only [centeredMap, dft, toAdd_mul, Fin.val_add, Int.cast_sub, sub_smul]

theorem sum_ind_cen (s : ℕ) : ∑ a ∈ range (2 * s + 1), ind (cen s a) = 2 * s := by
  rw [sum_range_succ']
  have h0 : ind (cen s 0) = 0 := by simp [ind, cen]
  have h1 : ∀ i ∈ range (2 * s), ind (cen s (i + 1)) = 1 := by
    intro i hi
    rw [mem_range] at hi
    unfold ind cen
    split_ifs <;> omega
  rw [sum_congr rfl h1, h0, sum_const, card_range, smul_eq_mul, mul_one, add_zero]

theorem dft_ne (s a b : ℕ) (ha : a < 2 * s + 1) (hb : b < 2 * s + 1) (h : dft s a b ≠ 0) :
    (a ≤ s ∧ b ≤ s ∧ s < a + b) ∨ (s < a ∧ s < b ∧ a + b < 3 * s + 2) := by
  have hm : (a + b) % (2 * s + 1) = a + b ∨ (a + b) % (2 * s + 1) + (2 * s + 1) = a + b := by
    rcases lt_or_ge (a + b) (2 * s + 1) with h1 | h1
    · exact Or.inl (Nat.mod_eq_of_lt h1)
    · right
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      omega
  have hmlt : (a + b) % (2 * s + 1) < 2 * s + 1 := Nat.mod_lt _ (by omega)
  unfold dft cen at h
  generalize (a + b) % (2 * s + 1) = m at h hm hmlt
  split_ifs at h <;> omega

theorem row_count (s a : ℕ) :
    ∑ b ∈ range (2 * s + 1),
        (if (a ≤ s ∧ b ≤ s ∧ s < a + b) ∨ (s < a ∧ s < b ∧ a + b < 3 * s + 2) then 1 else 0) =
      (if a ≤ s then s + 1 else 3 * s + 2 - a) - (if a ≤ s then s + 1 - a else s + 1) := by
  rw [← card_filter]
  have e : (range (2 * s + 1)).filter
      (fun b => (a ≤ s ∧ b ≤ s ∧ s < a + b) ∨ (s < a ∧ s < b ∧ a + b < 3 * s + 2)) =
        Ico (if a ≤ s then s + 1 - a else s + 1) (if a ≤ s then s + 1 else 3 * s + 2 - a) := by
    ext b
    simp only [mem_filter, mem_range, mem_Ico]
    split_ifs <;> constructor <;> intro h <;> omega
  rw [e, Nat.card_Ico]

theorem sum_row_count (s : ℕ) :
    ∑ a ∈ range (2 * s + 1),
      ((if a ≤ s then s + 1 else 3 * s + 2 - a) - (if a ≤ s then s + 1 - a else s + 1)) =
        s * (s + 1) := by
  rw [show 2 * s + 1 = (s + 1) + s by ring, sum_range_add]
  have h1 : ∀ a ∈ range (s + 1),
      ((if a ≤ s then s + 1 else 3 * s + 2 - a) - (if a ≤ s then s + 1 - a else s + 1)) = a := by
    intro a ha
    rw [mem_range] at ha
    split_ifs <;> omega
  have h2 : ∀ x ∈ range s, ((if s + 1 + x ≤ s then s + 1 else 3 * s + 2 - (s + 1 + x)) -
      (if s + 1 + x ≤ s then s + 1 - (s + 1 + x) else s + 1)) = s - 1 - x + 1 := by
    intro x hx
    rw [mem_range] at hx
    split_ifs <;> omega
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_range_reflect (fun j => j + 1) s]
  have h3 := sum_range_id_mul_two (s + 1)
  have h4 : ∑ i ∈ range (s + 1), i = ∑ i ∈ range s, (i + 1) := by
    rw [sum_range_succ']
    rfl
  rw [Nat.add_sub_cancel] at h3
  rw [← h4]
  linarith

theorem sum_mult_fin (N : ℕ) [NeZero N] (g : ℕ → ℕ) :
    ∑ x : Multiplicative (Fin N), g (Multiplicative.toAdd x).val = ∑ a ∈ range N, g a := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ => rfl

theorem finrank_centeredMap (s : ℕ) (x : Multiplicative (Fin (2 * s + 1))) :
    Module.finrank ℚ (LinearMap.range (centeredMap s x)) =
      ind (cen s (Multiplicative.toAdd x).val) :=
  finrank_smul_id _

theorem finrank_centeredMap_defect (s : ℕ) (x y : Multiplicative (Fin (2 * s + 1))) :
    Module.finrank ℚ (LinearMap.range
      (centeredMap s (x * y) - centeredMap s x - centeredMap s y)) =
        ind (dft s (Multiplicative.toAdd x).val (Multiplicative.toAdd y).val) := by
  rw [centeredMap_defect, finrank_smul_id]

theorem sum_centeredMap (s : ℕ) :
    ∑ x, Module.finrank ℚ (LinearMap.range (centeredMap s x)) = 2 * s := by
  simp only [finrank_centeredMap]
  rw [sum_mult_fin (2 * s + 1) fun a => ind (cen s a), sum_ind_cen]

theorem sum_centeredMap_defect (s : ℕ) :
    ∑ x, ∑ y, Module.finrank ℚ (LinearMap.range
      (centeredMap s (x * y) - centeredMap s x - centeredMap s y)) ≤ s * (s + 1) := by
  simp only [finrank_centeredMap_defect]
  have e : ∑ x : Multiplicative (Fin (2 * s + 1)), ∑ y : Multiplicative (Fin (2 * s + 1)),
      ind (dft s (Multiplicative.toAdd x).val (Multiplicative.toAdd y).val) =
        ∑ a ∈ range (2 * s + 1), ∑ b ∈ range (2 * s + 1), ind (dft s a b) := by
    rw [← sum_mult_fin (2 * s + 1) fun a => ∑ b ∈ range (2 * s + 1), ind (dft s a b)]
    exact sum_congr rfl fun x _ =>
      sum_mult_fin (2 * s + 1) fun b => ind (dft s (Multiplicative.toAdd x).val b)
  rw [e, ← sum_row_count s]
  refine sum_le_sum fun a ha => ?_
  rw [← row_count s a]
  refine sum_le_sum fun b hb => ?_
  rw [mem_range] at ha hb
  unfold ind
  by_cases h1 : dft s a b = 0
  · simp only [h1, ↓reduceIte, zero_le]
  · simp only [h1, ↓reduceIte, dft_ne s a b ha hb h1, le_refl]

theorem cor_coefficient_ge_four (K : ℝ)
    (hK : ∀ (s : ℕ) (F : Multiplicative (Fin (2 * s + 1)) → ℚ →ₗ[ℚ] ℚ),
      (((2 * s + 1) * ∑ x, Module.finrank ℚ (LinearMap.range (F x)) : ℕ) : ℝ) ≤
        K * ((∑ x, ∑ y, Module.finrank ℚ (LinearMap.range (F (x * y) - F x - F y)) : ℕ) : ℝ)) :
    4 ≤ K := by
  by_contra hlt'
  have hlt : K < 4 := not_le.mp hlt'
  obtain ⟨s, hs⟩ := exists_nat_gt (max 1 ((K - 2) / (4 - K)))
  have hs1 : (1 : ℝ) < s := (le_max_left _ _).trans_lt hs
  have hs2 : K - 2 < s * (4 - K) := by
    have := (le_max_right _ _).trans_lt hs
    rwa [div_lt_iff₀ (by linarith)] at this
  have h := hK s (centeredMap s)
  rw [sum_centeredMap] at h
  have hX := sum_centeredMap_defect s
  set X := ∑ x, ∑ y, Module.finrank ℚ (LinearMap.range
    (centeredMap s (x * y) - centeredMap s x - centeredMap s y))
  have hX' : (X : ℝ) ≤ s * (s + 1) := by exact_mod_cast hX
  push_cast at h
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  rcases le_or_gt 0 K with hK0 | hK0
  · have h1 : K * X ≤ K * (s * (s + 1)) := mul_le_mul_of_nonneg_left hX' hK0
    have h2 : s * (K - 2) < s * (s * (4 - K)) := mul_lt_mul_of_pos_left hs2 (by linarith)
    nlinarith
  · have h1 : K * X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK0.le hX0
    nlinarith

theorem dft_ne_zero_of (s a b : ℕ) (ha : a < 2 * s + 1) (hb : b < 2 * s + 1)
    (h : (a ≤ s ∧ b ≤ s ∧ s < a + b) ∨ (s < a ∧ s < b ∧ a + b < 3 * s + 2)) : dft s a b ≠ 0 := by
  have hm : (a + b) % (2 * s + 1) = a + b ∨ (a + b) % (2 * s + 1) + (2 * s + 1) = a + b := by
    rcases lt_or_ge (a + b) (2 * s + 1) with h1 | h1
    · exact Or.inl (Nat.mod_eq_of_lt h1)
    · right
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      omega
  have hmlt : (a + b) % (2 * s + 1) < 2 * s + 1 := Nat.mod_lt _ (by omega)
  unfold dft cen
  generalize (a + b) % (2 * s + 1) = m at hm hmlt ⊢
  split_ifs <;> omega

theorem sum_dft_eq (s : ℕ) :
    ∑ a ∈ range (2 * s + 1), ∑ b ∈ range (2 * s + 1), ind (dft s a b) = s * (s + 1) := by
  rw [← sum_row_count s]
  refine sum_congr rfl fun a ha => ?_
  rw [← row_count s a]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at ha hb
  unfold ind
  by_cases h1 : dft s a b = 0
  · have h2 : ¬((a ≤ s ∧ b ≤ s ∧ s < a + b) ∨ (s < a ∧ s < b ∧ a + b < 3 * s + 2)) :=
      fun hc => dft_ne_zero_of s a b ha hb hc h1
    rw [ite_eq_left h1, ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_left (dft_ne s a b ha hb h1)]

theorem sum_centeredMap_defect_eq (s : ℕ) :
    ∑ x, ∑ y, Module.finrank ℚ (LinearMap.range
      (centeredMap s (x * y) - centeredMap s x - centeredMap s y)) = s * (s + 1) := by
  simp only [finrank_centeredMap_defect]
  rw [← sum_dft_eq s,
    ← sum_mult_fin (2 * s + 1) fun a => ∑ b ∈ range (2 * s + 1), ind (dft s a b)]
  exact sum_congr rfl fun x _ =>
    sum_mult_fin (2 * s + 1) fun b => ind (dft s (Multiplicative.toAdd x).val b)

open Classical in
theorem card_centeredMap_defect (s : ℕ) :
    (univ.filter fun p : Multiplicative (Fin (2 * s + 1)) × Multiplicative (Fin (2 * s + 1)) =>
      centeredMap s (p.1 * p.2) - centeredMap s p.1 - centeredMap s p.2 ≠ 0).card =
        s * (s + 1) := by
  rw [← sum_centeredMap_defect_eq s, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  show (if centeredMap s (x * y) - centeredMap s x - centeredMap s y ≠ 0 then 1 else 0) = _
  rw [finrank_centeredMap_defect, centeredMap_defect]
  unfold ind
  by_cases h : dft s (Multiplicative.toAdd x).val (Multiplicative.toAdd y).val = 0
  · simp [h]
  · rw [ite_eq_right h, ite_eq_left]
    intro hz
    apply h
    have h1 := LinearMap.congr_fun hz 1
    simpa using h1

def lowerSlopeLimit (r : ℕ) : Matrix (Fin (3 * r)) (Fin (3 * r)) ℚ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.diagonal fun p : Fin 3 × Fin r =>
      if p.1 = 0 then 2 / 5 else if p.1 = 1 then 1 / 5 else 0)

theorem rank_diagonal_le_two (r : ℕ) (d : Fin 3 × Fin r → ℚ) (c : Fin 3)
    (h : ∀ i : Fin r, d (c, i) = 0) : (Matrix.diagonal d).rank ≤ 2 * r := by
  rw [Matrix.rank_diagonal]
  have hc : Fintype.card {i : Fin 3 // i ≠ c} = 2 := by fin_cases c <;> decide
  calc Fintype.card {p // d p ≠ 0} ≤ Fintype.card {p : Fin 3 × Fin r // p.1 ≠ c} :=
        Fintype.card_le_of_injective (fun p => ⟨p.1, fun hc => p.2 (by
          rw [show p.1 = (c, p.1.2) from Prod.ext hc rfl]; exact h _)⟩)
          (fun a b hab => Subtype.ext (by have h1 := congrArg Subtype.val hab; exact h1))
    _ = Fintype.card ({i : Fin 3 // i ≠ c} × Fin r) :=
        Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun i : Fin 3 => i ≠ c))
    _ = Fintype.card {i : Fin 3 // i ≠ c} * r := by
        rw [Fintype.card_prod, Fintype.card_fin]
    _ = 2 * r := by rw [hc]

theorem lowerMap_sub_limit (r : ℕ) (j : ℤ) :
    (lowerMap r j - j • lowerSlopeLimit r).rank ≤ 2 * r := by
  have e : lowerMap r j - j • lowerSlopeLimit r = Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.diagonal fun p : Fin 3 × Fin r => (lowerSlope j p.1 : ℚ) -
        j * (if p.1 = 0 then 2 / 5 else if p.1 = 1 then 1 / 5 else 0)) := by
    ext i k
    simp only [lowerMap, lowerSlopeLimit, Matrix.sub_apply, Matrix.smul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [e, Matrix.rank_reindex]
  by_cases h5 : j % 5 = 0
  · obtain ⟨a, rfl⟩ : ∃ a, j = 5 * a := ⟨j / 5, by omega⟩
    refine rank_diagonal_le_two r _ 0 fun i => ?_
    show (lowerSlope (5 * a) 0 : ℚ) - ((5 * a : ℤ) : ℚ) *
      (if (0 : Fin 3) = 0 then 2 / 5 else if (0 : Fin 3) = 1 then 1 / 5 else 0) = 0
    have hs : lowerSlope (5 * a) 0 = 2 * a := by
      rw [lowerSlope, ite_eq_left rfl]
      omega
    rw [hs, ite_eq_left rfl]
    push_cast
    ring
  · refine rank_diagonal_le_two r _ 2 fun i => ?_
    show (lowerSlope j 2 : ℚ) - (j : ℚ) *
      (if (2 : Fin 3) = 0 then 2 / 5 else if (2 : Fin 3) = 1 then 1 / 5 else 0) = 0
    have hs : lowerSlope j 2 = 0 := by
      rw [lowerSlope, ite_eq_right (show (2 : Fin 3) ≠ 0 by decide),
        ite_eq_right (show (2 : Fin 3) ≠ 1 by decide), ite_eq_right h5]
    rw [hs, ite_eq_right (show (2 : Fin 3) ≠ 0 by decide),
      ite_eq_right (show (2 : Fin 3) ≠ 1 by decide)]
    simp

def lowerEmb (r : ℕ) (p : Fin 2 × Fin r) : Fin (3 * r) :=
  finProdFinEquiv (Fin.castSucc p.1, p.2)

def lowerPoly (r : ℕ) (A : Matrix (Fin (3 * r)) (Fin (3 * r)) ℚ) :
    Matrix (Fin 2 × Fin r) (Fin 2 × Fin r) (Polynomial ℚ) :=
  Matrix.of fun p q : Fin 2 × Fin r =>
    (if p = q then (if p.1 = 0 then 2 * Polynomial.X else Polynomial.X) else 0) -
    (5 * Polynomial.X + 1) * Polynomial.C (A (lowerEmb r p) (lowerEmb r q))

def lowerEval (r : ℕ) (A : Matrix (Fin (3 * r)) (Fin (3 * r)) ℚ) (t : ℚ) :
    Matrix (Fin 2 × Fin r) (Fin 2 × Fin r) ℚ :=
  Matrix.of fun p q : Fin 2 × Fin r => (if p = q then (if p.1 = 0 then 2 * t else t) else 0) -
    (5 * t + 1) * A (lowerEmb r p) (lowerEmb r q)

theorem lowerPoly_eval (r : ℕ) (A : Matrix (Fin (3 * r)) (Fin (3 * r)) ℚ) (t : ℚ) :
    (Polynomial.evalRingHom t).mapMatrix (lowerPoly r A) = lowerEval r A t := by
  ext p q
  simp only [lowerPoly, lowerEval, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    Polynomial.coe_evalRingHom]
  split_ifs <;> simp

theorem det_lowerPoly_ne_zero (r : ℕ) (A : Matrix (Fin (3 * r)) (Fin (3 * r)) ℚ) :
    (lowerPoly r A).det ≠ 0 := by
  intro h0
  have h1 := congrArg (Polynomial.evalRingHom (-1 / 5 : ℚ)) h0
  rw [RingHom.map_det, lowerPoly_eval, map_zero] at h1
  have e : lowerEval r A (-1 / 5) =
      Matrix.diagonal fun p : Fin 2 × Fin r => if p.1 = 0 then (-2 / 5 : ℚ) else -1 / 5 := by
    ext p q
    simp only [lowerEval, Matrix.of_apply, Matrix.diagonal_apply]
    split_ifs <;> norm_num
  rw [e, Matrix.det_diagonal] at h1
  exact (Finset.prod_ne_zero_iff.mpr fun p _ => by simp only [ne_eq]; split_ifs <;> norm_num) h1

theorem lowerMap_two_le (r : ℕ) (A : Matrix (Fin (3 * r)) (Fin (3 * r)) ℚ) :
    ∃ j : ℤ, 2 * r ≤ (lowerMap r j - j • A).rank := by
  have hinf : ∃ t : ℕ, (lowerPoly r A).det.eval (t : ℚ) ≠ 0 := by
    by_contra hall
    apply det_lowerPoly_ne_zero r A
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
      (by rintro _ ⟨t, rfl⟩; by_contra hne; exact hall ⟨t, hne⟩)
  obtain ⟨t, ht⟩ := hinf
  have hs0 : lowerSlope (5 * (t : ℤ) + 1) 0 = 2 * t := by
    rw [lowerSlope, ite_eq_left rfl]
    omega
  have hs1 : lowerSlope (5 * (t : ℤ) + 1) 1 = t := by
    rw [lowerSlope, ite_eq_right (show (1 : Fin 3) ≠ 0 by decide), ite_eq_left rfl]
    omega
  have hcs : ∀ i : Fin 2, ((lowerSlope (5 * (t : ℤ) + 1) (Fin.castSucc i) : ℤ) : ℚ) =
      if i = 0 then 2 * (t : ℚ) else t := by
    intro i
    fin_cases i
    · show ((lowerSlope (5 * (t : ℤ) + 1) 0 : ℤ) : ℚ) = if (0 : Fin 2) = 0 then 2 * (t : ℚ) else t
      rw [hs0, ite_eq_left rfl]
      push_cast
      ring
    · show ((lowerSlope (5 * (t : ℤ) + 1) 1 : ℤ) : ℚ) = if (1 : Fin 2) = 0 then 2 * (t : ℚ) else t
      rw [hs1, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
      push_cast
      ring
  refine ⟨5 * (t : ℤ) + 1, ?_⟩
  have hsub : (lowerMap r (5 * (t : ℤ) + 1) - (5 * (t : ℤ) + 1) • A).submatrix (lowerEmb r)
      (lowerEmb r) = (Polynomial.evalRingHom (t : ℚ)).mapMatrix (lowerPoly r A) := by
    rw [lowerPoly_eval]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      rw [lowerEval, Matrix.of_apply, ite_eq_left rfl]
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply]
      simp only [lowerMap, lowerEmb, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.diagonal_apply_eq, zsmul_eq_mul]
      rw [hcs]
      push_cast
      ring
    · have hne : (Fin.castSucc p.1, p.2) ≠ (Fin.castSucc q.1, q.2) := fun h =>
        hpq (Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      rw [lowerEval, Matrix.of_apply, ite_eq_right hpq]
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply]
      simp only [lowerMap, lowerEmb, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.diagonal_apply_ne _ hne, zsmul_eq_mul]
      push_cast
      ring
  have hrk : 2 * r ≤ ((lowerMap r (5 * (t : ℤ) + 1) - (5 * (t : ℤ) + 1) • A).submatrix
      (lowerEmb r) (lowerEmb r)).rank := by
    have hdet : ((Polynomial.evalRingHom (t : ℚ)).mapMatrix (lowerPoly r A)).det ≠ 0 := by
      rw [← RingHom.map_det, Polynomial.coe_evalRingHom]
      exact ht
    rw [hsub, Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hdet)), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact hrk.trans (Matrix.rank_submatrix_le _ _ _)

theorem cor_free_slope_two (r : ℕ) : ∃ f : ℤ → Matrix (Fin (3 * r)) (Fin (3 * r)) ℚ,
    (∀ a c, (f (a + c) - f a - f c).rank ≤ r) ∧
      (∀ A : Matrix (Fin (3 * r)) (Fin (3 * r)) ℚ, ∃ j : ℤ, 2 * r ≤ (f j - j • A).rank) ∧
        ∃ A : Matrix (Fin (3 * r)) (Fin (3 * r)) ℚ, ∀ j : ℤ, (f j - j • A).rank ≤ 2 * r :=
  ⟨lowerMap r, lowerMap_defect r, lowerMap_two_le r, lowerSlopeLimit r, lowerMap_sub_limit r⟩

end

end P0030
