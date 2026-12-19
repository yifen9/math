import P0007.Theorems

namespace P0007

open B0016 B0016.Statements

theorem cor_sound :
    ∀ (c : ℝ) (N₀ : ℕ), Real.sqrt (Real.log 2) < c → ∀ p : Polynomial ℕ,
      ∃ R : CNF → Sampler × Sampler,
        (∃ F : Word → Word, PolyTimeFun F ∧ ∀ G, F (encCNF G) = encPair (R G).1 (R G).2) ∧
        (∃ q : Polynomial ℕ, ∀ G, (encPair (R G).1 (R G).2).length ≤ q.eval (encCNF G).length) ∧
        (∀ A : Approximator, A.coins = p →
          Approximates A (fun N => if N < N₀ then 0 else 1 / 2 + c / Real.sqrt N) → ∀ G : CNF,
            (Sat G → 97 / 100 ≤ tv A (R G).1 (R G).2) ∧
            (¬ Sat G → tv A (R G).1 (R G).2 ≤ 3 / 100)) ∧
        ∀ A : Approximator, A.coins = p → ∀ G : CNF, ¬ Sat G → tv A (R G).1 (R G).2 ≤ 3 / 100 := by
  intro c N₀ hc p
  obtain ⟨s₀, hy⟩ := red_yes c hc N₀
  exact ⟨red p s₀ N₀ 0, Poly.red_poly_of_tab 0 (stagesPoly.1 p s₀ N₀) stagesPoly.2,
    Poly.red_size_of_tab 0 (stagesPoly.1 p s₀ N₀) stagesPoly.2,
    fun A hq hA G => ⟨fun hS => hy p 0 A G hq hA hS (leavesSound p A s₀ N₀ G),
      fun hS => red_no p s₀ N₀ 0 A G hq hS (leavesSound p A s₀ N₀ G)⟩,
    fun A hq G hS => red_no p s₀ N₀ 0 A G hq hS (leavesSound p A s₀ N₀ G)⟩

end P0007
