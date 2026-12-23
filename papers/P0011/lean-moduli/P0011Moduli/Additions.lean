module

public import P0011Moduli.Theorems

public section

namespace P0011Moduli

open B0040 B0064

theorem cor_problem_2_10 :
    (∀ m : ℕ, 2 ≤ m → ∃ (k n : ℕ) (A : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ),
      orderOf (IntSys.J m A b) = m ∧
      ∀ (d : ℕ) (φ : IntSys.Γ m A b →* Matrix.unitaryGroup (Fin d) ℂ),
        orderOf (φ (IntSys.J m A b)) ≠ m) ∧
    (∀ m : ℕ, 2 ≤ m →
      orderOf (IntSys.J m (reduceLin m bs bsWord).denseA (reduceLin m bs bsWord).denseB) = m ∧
      ∀ (d : ℕ) (φ : IntSys.Γ m (reduceLin m bs bsWord).denseA (reduceLin m bs bsWord).denseB →*
          Matrix.unitaryGroup (Fin d) ℂ),
        orderOf (φ (IntSys.J m (reduceLin m bs bsWord).denseA
          (reduceLin m bs bsWord).denseB)) ≠ m) := by
  obtain ⟨h1, h2⟩ := thm_separating_every_modulus
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨k, n, A, b, hJ, hφ⟩ := h1 m hm
    exact ⟨k, n, A, b, hJ, fun d φ => by rw [hφ d φ, orderOf_one]; omega⟩
  · obtain ⟨hJ, hφ⟩ := h2 m hm
    exact ⟨hJ, fun d φ => by rw [hφ d φ, orderOf_one]; omega⟩

end P0011Moduli
