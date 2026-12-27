module

public import B0122

public section

namespace P0040

open B0122 B0122.Statements Matrix

theorem cor_integer_replica_phases (g : ℕ × ℕ → ℂ) (hg : ∀ x, ‖g x‖ = 1) :
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration 28 Λ → ℂ,
      SamePhase 28 (Set.range fun L : ℕ => box (L + 1)) Ref Ψ ∧
      (∀ α β : ℕ, 1 ≤ α → 1 ≤ β →
        Filter.Tendsto (fun L : ℕ =>
          phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) α β)) Filter.atTop (nhds (g (α, β)))) ∧
      (∀ L : ℕ, 1 ≤ L → ∀ α β : ℕ, 1 ≤ α → 1 ≤ β →
        (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) α β).im = 0 ∧
        0 < (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) α β).re ∧
        (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
            (lowerRightQuarter L) (upperRightQuarter L) α β).im = 0 ∧
        0 < (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
            (lowerRightQuarter L) (upperRightQuarter L) α β).re) :=
  integerReplicaPhases g hg

theorem thm_main : UniformA1PhaseApproximation := R0296

theorem thm_qubitsPerSite_one : qubitsPerSite 1 = 28 := thm_main.1

theorem thm_phase_approximation : ∀ η : ℝ, 0 < η → ∀ f : ℝ × ℝ → ℂ,
    ContinuousOn f (Set.Ici η ×ˢ Set.Ici η) → (∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) →
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration (qubitsPerSite η) Λ → ℂ,
      SamePhase (qubitsPerSite η) (Set.range fun L : ℕ => box (L + 1)) Ref Ψ ∧
      (∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, 0 < a → 0 < b →
        (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) a b).im = 0 ∧
        0 < (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) a b).re) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ici η ×ˢ Set.Ici η → ∀ ε : ℝ, 0 < ε →
        ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ x ∈ K,
          renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
              (upperRightQuarter L) x.1 x.2 ≠ 0 ∧
          ‖phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
              (upperRightQuarter L) x.1 x.2) - f x‖ ≤ ε) ∧
      (∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, 0 < a → 0 < b →
        (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
            (lowerRightQuarter L) (upperRightQuarter L) a b).im = 0 ∧
        0 < (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
            (lowerRightQuarter L) (upperRightQuarter L) a b).re) :=
  thm_main.2

theorem thm_general (η : ℝ) (hη : 0 < η) (N : ℕ) (hN1 : 1 ≤ N)
    (hN : ∀ a b : ℝ, η ≤ a → η ≤ b → Real.pi < N * Complex.arg (cubeRootOverlap a b))
    (f : ℝ × ℝ → ℂ) (hf : ContinuousOn f (Set.Ici η ×ˢ Set.Ici η))
    (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) :
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration (2 * N) Λ → ℂ,
      SamePhase (2 * N) (Set.range fun L : ℕ => box (L + 1)) Ref Ψ ∧
      (∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, 0 < a → 0 < b →
        (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) a b).im = 0 ∧
        0 < (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) a b).re) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ici η ×ˢ Set.Ici η → ∀ ε : ℝ, 0 < ε →
        ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ x ∈ K,
          renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
              (upperRightQuarter L) x.1 x.2 ≠ 0 ∧
          ‖phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
              (upperRightQuarter L) x.1 x.2) - f x‖ ≤ ε) ∧
      (∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, 0 < a → 0 < b →
        (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
            (lowerRightQuarter L) (upperRightQuarter L) a b).im = 0 ∧
        0 < (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
            (lowerRightQuarter L) (upperRightQuarter L) a b).re) :=
  exists_phase_families η hη N hN1 hN f hf hf1

theorem arg_one_add_mul_lt_pi_div_three {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Complex.arg (1 + primitiveCubeRoot * (r : ℂ)) < Real.pi / 3 := by
  set z := 1 + primitiveCubeRoot * (r : ℂ) with hz
  have hre : 0 < z.re := by rw [hz, re_one_add_mul]; linarith
  have him : z.im = Real.sqrt 3 / 2 * r := by rw [hz, im_one_add_mul]
  have hz0 : z ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have habs : |Complex.arg z| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre.le
  by_contra hge
  have hge' := not_lt.mp hge
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
    (abs_le.mp habs).2 hge'
  rw [Real.sin_pi_div_three, Complex.sin_arg, le_div_iff₀ hn, him] at hsin
  have hle : ‖z‖ ≤ r := le_of_mul_le_mul_left hsin (by positivity)
  have hsq := pow_le_pow_left₀ (norm_nonneg z) hle 2
  have hn2 : ‖z‖ ^ 2 = 1 - r + r ^ 2 := by rw [hz]; exact norm_sq_one_add_mul r
  rw [hn2] at hsq
  nlinarith

theorem arg_cubeRootOverlap_lt_pi_div_three {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Complex.arg (cubeRootOverlap a b) < Real.pi / 3 := by
  have hc : 0 < identityCoeff a * identityCoeff b :=
    mul_pos (identityCoeff_pos a) (identityCoeff_pos b)
  rw [cubeRootOverlap_eq, Complex.arg_real_mul _ hc]
  have h1 := swapRatio_pos ha
  have h2 := swapRatio_pos hb
  have h3 := swapRatio_lt_one a
  have h4 := swapRatio_lt_one b
  exact arg_one_add_mul_lt_pi_div_three (mul_pos h1 h2) (by nlinarith)

theorem general_hypothesis_fails {η : ℝ} (hη : 0 < η) {N : ℕ} (hN : N ≤ 3) :
    ¬ ∀ a b : ℝ, η ≤ a → η ≤ b → Real.pi < N * Complex.arg (cubeRootOverlap a b) := by
  intro h
  have h1 := h η η le_rfl le_rfl
  have h2 := arg_cubeRootOverlap_lt_pi_div_three hη hη
  have h3 : (N : ℝ) ≤ 3 := by exact_mod_cast hN
  have h4 : 0 ≤ Complex.arg (cubeRootOverlap η η) :=
    Complex.arg_nonneg_iff.mpr (cubeRootOverlap_im_pos hη hη).le
  have h5 : (N : ℝ) * Complex.arg (cubeRootOverlap η η) ≤ 3 * (Real.pi / 3) :=
    mul_le_mul h3 h2.le h4 (by norm_num)
  linarith

end P0040
