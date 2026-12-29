module

public import P0055.Split

public section

namespace P0055

open Module Finset Function B0055.Statements B0169

open scoped TensorProduct

theorem quadricsRegular_slope_of_slope (p : ℕ) [Fact p.Prime] (W : Type) [AddCommGroup W]
    [Module (ZMod p) W] [FiniteDimensional (ZMod p) W]
    (B : Submodule (ZMod p) (W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)) (b : ℕ)
    (β : Fin b → W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p) (hB : HasSlopeGT B 1280)
    (hβB : ∀ i, β i ∈ B) (hβ : LinearIndependent (ZMod p) β) :
    RingTheory.Sequence.IsWeaklyRegular
      (MvPolynomial (Fin 5 × Fin (finrank (ZMod p) W)) (ZMod p))
      (List.ofFn (quadricSequence (finBasis (ZMod p) W) β)) := by
  have hBK := slopeOverAlgebraicClosure p W B hB
  have h := quadricsRegular_closed (AlgebraicClosure (ZMod p))
    (AlgebraicClosure (ZMod p) ⊗[ZMod p] W) (Fin (finrank (ZMod p) W))
    ((finBasis (ZMod p) W).baseChange (AlgebraicClosure (ZMod p)))
    _ b (fun i => LinearMap.BilinForm.baseChange (AlgebraicClosure (ZMod p)) (β i)) hBK
    (fun i => Submodule.subset_span ⟨β i, hβB i, rfl⟩) (linearIndependent_baseChange hβ)
  rw [ofFn_quadricSequence_baseChange] at h
  exact isWeaklyRegular_of_map _ h

theorem cor_split_cost_four (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V]
    [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] (T : (Fin 4 → V) →ₘₗ[ZMod p] ZMod p)
    (r : ℕ) (A : Fin r → Finset (Fin 4)) (a : (j : Fin r) → (A j → V) →ₘₗ[ZMod p] ZMod p)
    (b : (j : Fin r) → (((A j)ᶜ : Finset (Fin 4)) → V) →ₘₗ[ZMod p] ZMod p)
    (hA : ∀ j, (A j).Nonempty ∧ (A j)ᶜ.Nonempty)
    (hT : ∀ h, T h = ∑ j, a j (fun i => h i) * b j (fun i => h i))
    (hTs : ∀ (σ : Equiv.Perm (Fin 4)) (h : Fin 4 → V), T (h ∘ σ) = T h) :
    HasSymmetrisedProducts T ((univ.filter fun j => (A j).card ≠ 2).card +
      4 * (univ.filter fun j => (A j).card = 2).card) := by
  obtain ⟨k, t, ℓ, B, c, hk, ht, hBs, hcs, -, hTeq⟩ :=
    B0066.quarticSymmetricDecomposition (ZMod p) V T r A a b hTs hA hT
  let δ : Fin t → Module.Dual (ZMod p) V := fun i => diagonalForm (B i) (hBs i)
  let ℓ' : Fin (k + t) → Module.Dual (ZMod p) V := Fin.append ℓ δ
  obtain ⟨π, hπU, hπ⟩ := B0066.exists_projection_onto (B0066.commonKernel ℓ')
  let B' : Fin t → LinearMap.BilinForm (ZMod p) V := fun i => (B i).compl₁₂ π π
  have hB' : ∀ i x y, B' i x y = B' i y x := fun i x y => hBs i (π x) (π y)
  obtain ⟨c', hc'⟩ := exists_coeff_pairing B' hB' c hcs
  refine ⟨k + t, t, ℓ', fun _ => 2, fun i => B0066.bilinFormMultilinear (B' i), c', ?_,
    fun i => ⟨le_refl 2, by norm_num, fun σ h => bilinFormMultilinear_comp_perm _ (hB' i) σ h⟩,
    fun _ i => ?_, fun h hh => ?_⟩
  · omega
  · show IsClassical p (B0066.bilinFormMultilinear (B' i))
    intro A' y hA' hy
    have hp2 : p = 2 := by
      have h1 : A'.card ≤ 2 := by simpa using card_le_univ A'
      have h2 := (Fact.out : p.Prime).two_le
      omega
    have hAu : A' = univ := eq_univ_of_card A' (by rw [hA', hp2, Fintype.card_fin])
    have hy01 : y 1 = y 0 := hy 1 (by simp [hAu]) 0 (by simp [hAu])
    have hmem := (B0066.mem_commonKernel.1 (hπU (y 0))) (Fin.natAdd k i)
    simp only [ℓ', Fin.append_right, δ, diagonalForm_apply _ _ hp2] at hmem
    show B' i (y 0) (y 1) = 0
    simp only [B', LinearMap.compl₁₂_apply]
    rw [hy01]
    exact hmem
  · have hU : ∀ j, π (h j) = h j := fun j =>
      hπ _ (B0066.mem_commonKernel.2 fun s => hh j s)
    have hk' : ∀ j s, ℓ s (h j) = 0 := fun j s => by
      have := hh j (Fin.castAdd t s)
      simpa [ℓ', Fin.append_left] using this
    refine (hTeq h hk').trans (Eq.trans ?_ (hc' h))
    simp only [B', LinearMap.compl₁₂_apply, hU]

end P0055
