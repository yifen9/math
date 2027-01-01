module

public import P0066.Theorems

@[expose] public section

namespace P0066

open B0182 B0182.Statements
open scoped BigOperators ComplexConjugate

theorem cor_correlation (m k : ℕ) [NeZero m] {ι : Type} (G : ι → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (hm : ∀ i (g : G i), m • g = 0)
    (hcond : k ≤ 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m →
      BddAbove (Set.range fun i => Nat.card ((p • ·) '' primary (G i) p)) ∧
        (p + 2 < k → BddAbove (Set.range fun i => Nat.card (primary (G i) p))))
    (η : ℝ) (hη : 0 < η) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (i : ι) (f : G i → ℂ), (∀ x, ‖f x‖ ≤ 1) → η ≤ gowersNorm (k + 1) f →
      ∃ P : G i → UnitAddCircle, IsNonclassicalPoly k P ∧
        1 / (M : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ := by
  obtain ⟨M, hM1, hM⟩ := (thm_family m k G hm).2 hcond η hη (fun _ => 1) (fun _ => one_pos)
  refine ⟨M, hM1, fun i f hf hfη => ?_⟩
  obtain ⟨H, hH, hgood⟩ := hM i f hf hfη
  have hpos : 0 < H.card := by
    have hc : (0 : ℝ) < Fintype.card (G i) := by exact_mod_cast Fintype.card_pos
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) * (Fintype.card (G i) : ℝ) ^ M :=
      mul_pos (by norm_num) (pow_pos hc M)
    exact_mod_cast h1.trans_le hH
  obtain ⟨h, hh⟩ := Finset.card_pos.1 hpos
  obtain ⟨j, hj1, hjM, P, hP, _F, -, -, hcorr, -⟩ := hgood h hh
  refine ⟨P, hP, le_trans ?_ hcorr⟩
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have h2 : (j : ℝ) ≤ M := by exact_mod_cast hjM
  exact one_div_le_one_div_of_le (by linarith) h2

theorem cor_gowersNorm_le_one {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) : gowersNorm s f ≤ 1 := by
  have e : gowersNorm s f = ‖B0057.gowersAvg s f‖ ^ ((2 : ℝ) ^ s)⁻¹ := rfl
  rw [e]
  exact Real.rpow_le_one (norm_nonneg _) (norm_gowersAvg_le_one f hf) (by positivity)

theorem cor_no_input_above_one {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) {η : ℝ}
    (hη : 1 < η) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) : ¬ η ≤ gowersNorm s f :=
  fun h => absurd (h.trans (cor_gowersNorm_le_one s f hf)) (not_le.2 hη)

open MeasureTheory Metric in
attribute [local instance] B0182.shiftAction B0182.measurableConstVAdd_closedBall in
theorem cor_limit_correlation {m k : ℕ} [NeZero m] {ι : Type} (G : ι → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    (hbound : ∀ p : ℕ, p.Prime → p ∣ m →
      BddAbove (Set.range fun i => Nat.card ((p • ·) '' Statements.primary (G i) p)) ∧
      (p + 2 < k → BddAbove (Set.range fun i => Nat.card (Statements.primary (G i) p))))
    (hk : 2 ≤ k) (i : ℕ → ι) (L : ∀ j, (ℕ →₀ ZMod m) →+ G (i j)) (F : Ultrafilter ℕ)
    (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))
    (hK : ∀ γ ∈ limitKernel L F, ∀ᵐ x ∂ν, γ +ᵥ x = x)
    (hsys : Statements.IsSystem (ℕ →₀ ZMod m) ν)
    (herg : Statements.IsErgodicAction (ℕ →₀ ZMod m) ν)
    (hpos : 0 < Statements.ghkPow (Γ := ℕ →₀ ZMod m) ν (k + 1) evalZero) :
    ∃ P : ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1) → UnitAddCircle,
      Statements.IsPolynomial (ℕ →₀ ZMod m) ν k P ∧
        ∫ ζ, evalZero ζ * conj (AddCircle.toCircle (P ζ) : ℂ) ∂ν ≠ 0 :=
  exists_isPolynomial_of_limitKernel G hbound abramovBoundedExponent hk i L F ν hK hsys herg hpos

open MeasureTheory Filter Topology Metric in
attribute [local instance] B0182.shiftAction B0182.measurableConstVAdd_closedBall in
theorem ae_fixed_limitKernel_of_le {m : ℕ} [NeZero m] {G : ℕ → Type} [∀ j, AddCommGroup (G j)]
    [∀ j, Fintype (G j)] (f : ∀ j, G j → closedBall (0 : ℂ) 1)
    (L : ∀ j, (ℕ →₀ ZMod m) →+ G j)
    (ν : ProbabilityMeasure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))
    (hlim : Tendsto (fun j => empiricalProbability (f j) (L j)) atTop (𝓝 ν))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (γ : ℕ →₀ ZMod m) (hγ : γ ∈ limitKernel L U) :
    ∀ᵐ x ∂(ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)), γ +ᵥ x = x := by
  let S := {x : (ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1 | γ +ᵥ x = x}
  have hc : IsClosed S := isClosed_eq (continuous_shift_closedBall γ) continuous_id
  have : CompactSpace (closedBall (0 : ℂ) 1) := compactSpace_closedBall_complex
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hlim.mono_left hU) hc
  have he : Tendsto (fun j => (empiricalProbability (f j) (L j) :
      Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) S) (U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    change ∀ᶠ j in (U : Filter ℕ), L j γ = 0 at hγ
    exact hγ.mono fun j hj => (empiricalMeasure_fixed (f j) (L j) hj).symm
  exact (mem_ae_iff_prob_eq_one hc.measurableSet).2
    (le_antisymm prob_le_one (he.limsup_eq.symm.le.trans h))

end P0066
