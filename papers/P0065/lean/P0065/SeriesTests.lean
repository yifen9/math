module

public import P0065.Theorems

public section

noncomputable section

namespace P0065

open B0176 B0183

universe u w

theorem cor_series_supremum (k : Type u) [Field k] (X : Type w) {a c : ℕ}
    (A : Mat (B0176.Series k X) a c) :
    ∃ J : Finset X,
      IsLUB {x : ℝ | ∃ (m n : ℕ) (ψ : B0176.Series k X →+* Mat k m m), 0 < m ∧
        (∀ s, ψ (B0176.Series.C s) = s • 1) ∧
        (∀ f, (∀ w : List X, w.length < n → (∀ x ∈ w, x ∈ J) → f.coeff w = 0) → ψ f = 0) ∧
        x = ((Matrix.of fun (i : Fin a × Fin m) (j : Fin c × Fin m) =>
          ψ (A i.1 j.1) i.2 j.2).rank : ℝ) / m} (innerRank A) ∧
      IsLUB {x : ℝ | ∃ (m : ℕ) (ψ : B0176.Series k X →+* Mat k m m), 0 < m ∧
        x = ((Matrix.of fun (i : Fin a × Fin m) (j : Fin c × Fin m) =>
          ψ (A i.1 j.1) i.2 j.2).rank : ℝ) / m} (innerRank A) := by
  obtain ⟨hup, J, hJ⟩ := (thm_R0474.{u, w}) k X A
  have hub : ∀ (m : ℕ) (ψ : B0176.Series k X →+* Mat k m m), 0 < m →
      ((Matrix.of fun (i : Fin a × Fin m) (j : Fin c × Fin m) =>
        ψ (A i.1 j.1) i.2 j.2).rank : ℝ) / m ≤ innerRank A := by
    intro m ψ hm
    rw [div_le_iff₀ (by exact_mod_cast hm)]
    exact_mod_cast hup m ψ
  refine ⟨J, ⟨?_, fun y hy => ?_⟩, ⟨?_, fun y hy => ?_⟩⟩
  · rintro x ⟨m, n, ψ, hm, -, -, rfl⟩
    exact hub m ψ hm
  · by_contra hlt
    push Not at hlt
    obtain ⟨m, n, ψ, hm, hc, hz, hr⟩ := hJ ((innerRank A : ℝ) - y) (by linarith)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h := hy ⟨m, n, ψ, hm, hc, hz, rfl⟩
    rw [div_le_iff₀ hm'] at h
    linarith
  · rintro x ⟨m, ψ, hm, rfl⟩
    exact hub m ψ hm
  · by_contra hlt
    push Not at hlt
    obtain ⟨m, n, ψ, hm, -, -, hr⟩ := hJ ((innerRank A : ℝ) - y) (by linarith)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h := hy ⟨m, ψ, hm, rfl⟩
    rw [div_le_iff₀ hm'] at h
    linarith

end P0065
