module

public import P0030.Theorems

@[expose] public section

namespace P0030

open Finset B0033

noncomputable section

universe u v w w'

section

variable {G : Type u} [Group G] [Fintype G] {k : Type v} [Field k] {V : Type w}
  [AddCommGroup V] [Module k V] {W : Type w'} [AddCommGroup W] [Module k W]
  [FiniteDimensional k W]

theorem cor_selection (F : G → V →ₗ[k] W) :
    ∃ B : G → V →ₗ[k] W, B 1 = 0 ∧
      (∀ g h, Module.finrank k (LinearMap.range (B (g * h) - B g - B h)) ≤
        6 * (∑ x, ∑ y, Module.finrank k (LinearMap.range (F (x * y) - F x - F y))) /
          (Fintype.card G * Fintype.card G)) ∧
      Fintype.card G * ∑ h, Module.finrank k (LinearMap.range (B h - F h)) ≤
        3 * ∑ x, ∑ y, Module.finrank k (LinearMap.range (F (x * y) - F x - F y)) := by
  classical
  show ∃ B : G → V →ₗ[k] W, B 1 = 0 ∧
      (∀ g h, rk (B (g * h) - B g - B h) ≤
        6 * (∑ x, ∑ y, rk (F (x * y) - F x - F y)) / (Fintype.card G * Fintype.card G)) ∧
      Fintype.card G * ∑ h, rk (B h - F h) ≤ 3 * ∑ x, ∑ y, rk (F (x * y) - F x - F y)
  set q := Fintype.card G
  have hq0 : 0 < q := Fintype.card_pos
  set T := ∑ x, ∑ y, rk (F (x * y) - F x - F y) with hT
  let Lh : G → G → V →ₗ[k] W := fun h x => F (h * x) - F x
  have hLh_sum : ∀ h, ∑ x, ∑ u, rk (Lh h u - Lh h x) ≤ 2 * T := by
    intro h
    have e : ∀ x y, Lh h (x * y) - Lh h x =
        (F (h * x * y) - F (h * x) - F y) - (F (x * y) - F x - F y) := by
      intro x y
      simp only [Lh, mul_assoc]
      abel
    calc ∑ x, ∑ u, rk (Lh h u - Lh h x) = ∑ x, ∑ y, rk (Lh h (x * y) - Lh h x) :=
          sum_congr rfl fun x _ => (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ => rfl).symm
      _ ≤ ∑ x, ∑ y, (rk (F (h * x * y) - F (h * x) - F y) + rk (F (x * y) - F x - F y)) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => by
            rw [e]
            exact rk_sub_le _ _
      _ = ∑ x, ∑ y, rk (F (h * x * y) - F (h * x) - F y) + T := by
          simp only [sum_add_distrib, hT]
      _ = T + T := by
          rw [Fintype.sum_equiv (Equiv.mulLeft h)
            (fun x => ∑ y, rk (F (h * x * y) - F (h * x) - F y))
            (fun x => ∑ y, rk (F (x * y) - F x - F y)) fun _ => rfl]
      _ = 2 * T := by ring
  have hmin : ∀ h, ∃ x₀, ∀ x, ∑ u, rk (Lh h u - Lh h x₀) ≤ ∑ u, rk (Lh h u - Lh h x) := by
    intro h
    obtain ⟨x₀, _, hx₀⟩ := exists_min_image univ (fun x => ∑ u, rk (Lh h u - Lh h x))
      univ_nonempty
    exact ⟨x₀, fun x => hx₀ x (mem_univ x)⟩
  choose x₀ hx₀ using hmin
  let B : G → V →ₗ[k] W := fun h => Lh h (x₀ h)
  have hB : ∀ h, q * ∑ u, rk (Lh h u - B h) ≤ 2 * T := by
    intro h
    calc q * ∑ u, rk (Lh h u - B h) = ∑ _x : G, ∑ u, rk (Lh h u - B h) := by
          rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ ∑ x, ∑ u, rk (Lh h u - Lh h x) := sum_le_sum fun x _ => hx₀ h x
      _ ≤ 2 * T := hLh_sum h
  have hB' : ∑ h, ∑ u, rk (Lh h u - B h) ≤ 2 * T := by
    have h1 : q * ∑ h, ∑ u, rk (Lh h u - B h) ≤ q * (2 * T) := by
      calc q * ∑ h, ∑ u, rk (Lh h u - B h) = ∑ h, q * ∑ u, rk (Lh h u - B h) := by
            rw [mul_sum]
        _ ≤ ∑ _h : G, 2 * T := sum_le_sum fun h _ => hB h
        _ = q * (2 * T) := by rw [sum_const, card_univ, smul_eq_mul]
    exact Nat.le_of_mul_le_mul_left h1 hq0
  have hB_defect : ∀ g h, rk (B (g * h) - B g - B h) ≤ 6 * T / (q * q) := by
    intro g h
    have e : ∀ x, B (g * h) - B g - B h =
        -(Lh (g * h) x - B (g * h)) + (Lh g (h * x) - B g) + (Lh h x - B h) := by
      intro x
      simp only [Lh, mul_assoc]
      abel
    have hx : ∀ x, rk (B (g * h) - B g - B h) ≤
        rk (Lh (g * h) x - B (g * h)) + rk (Lh g (h * x) - B g) + rk (Lh h x - B h) := by
      intro x
      rw [e x]
      refine (rk_add_le _ _).trans (add_le_add ((rk_add_le _ _).trans ?_) le_rfl)
      rw [rk_neg]
    have hsum : q * rk (B (g * h) - B g - B h) ≤ ∑ x, rk (Lh (g * h) x - B (g * h)) +
        ∑ u, rk (Lh g u - B g) + ∑ x, rk (Lh h x - B h) := by
      calc q * rk (B (g * h) - B g - B h) = ∑ _x : G, rk (B (g * h) - B g - B h) := by
            rw [sum_const, card_univ, smul_eq_mul]
        _ ≤ ∑ x, (rk (Lh (g * h) x - B (g * h)) + rk (Lh g (h * x) - B g) +
            rk (Lh h x - B h)) := sum_le_sum fun x _ => hx x
        _ = ∑ x, rk (Lh (g * h) x - B (g * h)) + ∑ u, rk (Lh g u - B g) +
            ∑ x, rk (Lh h x - B h) := by
          rw [sum_add_distrib, sum_add_distrib, Fintype.sum_equiv (Equiv.mulLeft h)
            (fun x => rk (Lh g (h * x) - B g)) (fun u => rk (Lh g u - B g)) fun _ => rfl]
    have h6 : rk (B (g * h) - B g - B h) * (q * q) ≤ 6 * T := by
      calc rk (B (g * h) - B g - B h) * (q * q) = q * (q * rk (B (g * h) - B g - B h)) := by
            ring
        _ ≤ q * (∑ x, rk (Lh (g * h) x - B (g * h)) + ∑ u, rk (Lh g u - B g) +
            ∑ x, rk (Lh h x - B h)) := Nat.mul_le_mul_left _ hsum
        _ = q * ∑ x, rk (Lh (g * h) x - B (g * h)) + q * ∑ u, rk (Lh g u - B g) +
            q * ∑ x, rk (Lh h x - B h) := by ring
        _ ≤ 2 * T + 2 * T + 2 * T := add_le_add (add_le_add (hB _) (hB _)) (hB _)
        _ = 6 * T := by ring
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hq0 hq0)]
    exact h6
  have hBF_sum : q * ∑ h, rk (B h - F h) ≤ 3 * T := by
    have hx : ∀ h x, rk (B h - F h) ≤ rk (Lh h x - B h) + rk (F (h * x) - F h - F x) := by
      intro h x
      have e : B h - F h = -(Lh h x - B h) + (F (h * x) - F h - F x) := by
        simp only [Lh]
        abel
      rw [e]
      exact (rk_add_le _ _).trans (by rw [rk_neg])
    calc q * ∑ h, rk (B h - F h) = ∑ h, ∑ _x : G, rk (B h - F h) := by
          rw [mul_sum]
          exact sum_congr rfl fun h _ => by rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ ∑ h, ∑ x, (rk (Lh h x - B h) + rk (F (h * x) - F h - F x)) :=
          sum_le_sum fun h _ => sum_le_sum fun x _ => hx h x
      _ = ∑ h, ∑ x, rk (Lh h x - B h) + T := by simp only [sum_add_distrib, hT]
      _ ≤ 2 * T + T := add_le_add hB' le_rfl
      _ = 3 * T := by ring
  have hB1 : B 1 = 0 := by
    simp only [B, Lh, one_mul, sub_self]
  exact ⟨B, hB1, hB_defect, hBF_sum⟩

end

end

end P0030
