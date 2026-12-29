module

public import P0024.Theorems

@[expose] public section

namespace P0024

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0061

section Avg

variable {n : ℕ}

theorem bernoulliAvg_affine (a b c₁ c₂ : ℝ) (φ : Finset (Fin n) → Finset (Fin n) → ℝ) :
    bernoulliAvg a b (fun I J => c₁ + c₂ * φ I J) = c₁ + c₂ * bernoulliAvg a b φ := by
  rw [bernoulliAvg_eq_bern, bernoulliAvg_eq_bern]
  simp only [bern_add, bern_const, bern_const_mul]

theorem bernoulliAvg_sub (a b : ℝ) (φ ψ : Finset (Fin n) → Finset (Fin n) → ℝ) :
    bernoulliAvg a b (fun I J => φ I J - ψ I J) = bernoulliAvg a b φ - bernoulliAvg a b ψ := by
  rw [bernoulliAvg_eq_bern, bernoulliAvg_eq_bern, bernoulliAvg_eq_bern]
  simp only [bern_sub]

theorem bernoulliAvg_div_const (a b c : ℝ) (φ : Finset (Fin n) → Finset (Fin n) → ℝ) :
    bernoulliAvg a b (fun I J => φ I J / c) = bernoulliAvg a b φ / c := by
  rw [bernoulliAvg_eq_bern, bernoulliAvg_eq_bern]
  simp only [bern_div_const]

theorem bernoulliAvg_sum {ι : Type*} (a b : ℝ) (s : Finset ι)
    (φ : ι → Finset (Fin n) → Finset (Fin n) → ℝ) :
    bernoulliAvg a b (fun I J => ∑ x ∈ s, φ x I J) = ∑ x ∈ s, bernoulliAvg a b (φ x) := by
  rw [bernoulliAvg_eq_bern]
  simp only [bern_sum, bernoulliAvg_eq_bern]

theorem bernoulliAvg_card_left (a b : ℝ) :
    bernoulliAvg (n := n) a b (fun I _ => (I.card : ℝ)) = a * n := by
  rw [bernoulliAvg_eq_bern]
  simp only [bern_const]
  rw [bern_card, Finset.card_univ, Fintype.card_fin]

theorem bernoulliAvg_card_right (a b : ℝ) :
    bernoulliAvg (n := n) a b (fun _ J => (J.card : ℝ)) = b * n := by
  rw [bernoulliAvg_eq_bern]
  simp only [bern_card, bern_const, Finset.card_univ, Fintype.card_fin]

theorem bernoulliAvg_mem_left (a b : ℝ) (x : Fin n) :
    bernoulliAvg a b (fun I _ => if x ∈ I then (1 : ℝ) else 0) = a := by
  rw [bernoulliAvg_eq_bern]
  simp only [bern_const]
  exact bern_mem (Finset.mem_univ x) a

theorem bernoulliAvg_mem_right (a b : ℝ) (x : Fin n) :
    bernoulliAvg a b (fun _ J => if x ∈ J then (1 : ℝ) else 0) = b := by
  rw [bernoulliAvg_eq_bern]
  simp only [bern_mem (Finset.mem_univ x), bern_const]

theorem bernoulliAvg_mem_mul (a b : ℝ) (x : Fin n) :
    bernoulliAvg a b (fun I J =>
      (if x ∈ I then (1 : ℝ) else 0) * (if x ∈ J then (1 : ℝ) else 0)) = a * b := by
  rw [bernoulliAvg_eq_bern]
  simp only [bern_const_mul, bern_mem (Finset.mem_univ x), bern_mul_const]

theorem floor_mul_pow_le {d k : ℕ} {a : ℝ} (ha1 : a ≤ 1) : ⌊a * (d : ℝ) ^ k⌋₊ ≤ d ^ k :=
  Nat.floor_le_of_le (by
    rw [Nat.cast_pow]
    nlinarith [pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) k])

theorem abs_uniformAvg_sub_le {p q : ℕ} (hp : p ≤ n) (hq : q ≤ n)
    (φ : Finset (Fin n) → Finset (Fin n) → ℝ) (c : ℝ) :
    |uniformAvg p q φ - c| ≤ uniformAvg p q (fun I J => |φ I J - c|) := by
  have e1 := uniformAvg_affine hp hq (-c) 1 φ
  have e2 := uniformAvg_affine hp hq c (-1) φ
  have h1 : uniformAvg p q (fun I J => -c + 1 * φ I J) ≤
      uniformAvg p q (fun I J => |φ I J - c|) :=
    uniformAvg_le_of_le fun I _ J _ => by
      have := le_abs_self (φ I J - c)
      linarith
  have h2 : uniformAvg p q (fun I J => c + (-1) * φ I J) ≤
      uniformAvg p q (fun I J => |φ I J - c|) :=
    uniformAvg_le_of_le fun I _ J _ => by
      have := le_abs_self (c - φ I J)
      rw [abs_sub_comm] at this
      linarith
  rw [e1] at h1
  rw [e2] at h2
  rw [abs_le]
  constructor <;> linarith

end Avg

end P0024
