module

public import P0055.Theorems

public section

namespace P0055

open Finset Function B0055.Statements B0169

theorem quadricsRegular_polar : QuadricsRegularOfPolarSlope :=
  quadricsRegularOfPolarSlope_of_quadricsDimensionOfPolarSlope quadricsDimensionOfPolarSlope

theorem quadricsRegular_closed : QuadricsRegularOverAlgebraicallyClosedField :=
  quadricsRegularOverAlgebraicallyClosedField_of_polarSlope quadricsRegular_polar

theorem quadricsRegular_slope : QuadricsRegularOfSlope :=
  quadricsRegularOfSlope_of_slopeOverAlgebraicClosure slopeOverAlgebraicClosure
    quadricsRegular_closed

theorem firstSyzygies : FirstSyzygiesOfSlope :=
  firstSyzygiesOfSlope_of_quadricsRegularOfSlope quadricsRegular_slope

theorem freeCoordinates : FreeCoordinatesOfSlope :=
  freeCoordinatesOfSlope_of_firstSyzygiesOfSlope (firstSyzygiesOfSlope_of_quadricsRegularOfSlope
    (quadricsRegularOfSlope_of_slopeOverAlgebraicClosure slopeOverAlgebraicClosure
      (quadricsRegularOverAlgebraicallyClosedField_of_polarSlope
        (quadricsRegularOfPolarSlope_of_quadricsDimensionOfPolarSlope
          quadricsDimensionOfPolarSlope))))

theorem cor_split_cost (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p) (r : ℕ)
    (A : Fin r → Finset (Fin 5)) (a : (j : Fin r) → (A j → V) →ₘₗ[ZMod p] ZMod p)
    (b : (j : Fin r) → (((A j)ᶜ : Finset (Fin 5)) → V) →ₘₗ[ZMod p] ZMod p)
    (hA : ∀ j, (A j).Nonempty ∧ (A j)ᶜ.Nonempty)
    (hT : ∀ h, T h = ∑ j, a j (fun i => h i) * b j (fun i => h i))
    (hTs : ∀ (σ : Equiv.Perm (Fin 5)) (h : Fin 5 → V), T (h ∘ σ) = T h) :
    ∃ (m M : ℕ) (ℓ : Fin m → Module.Dual (ZMod p) V) (k : Fin M → ℕ)
      (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[ZMod p] ZMod p) (c : (Fin M → ℕ) → ZMod p),
      m + M ≤ (univ.filter fun j => (A j).card = 1 ∨ (A j).card = 4).card +
        20490 * (univ.filter fun j => (A j).card = 2 ∨ (A j).card = 3).card ∧
      (∀ i, 2 ≤ k i ∧ k i < 5 ∧
        ∀ (σ : Equiv.Perm (Fin (k i))) (h : Fin (k i) → V), S i (h ∘ σ) = S i h) ∧
      (IsClassical p T → ∀ i, IsClassical p (S i)) ∧
      ∀ h : Fin 5 → V, (∀ j t, ℓ t (h j) = 0) →
        T h = ∑ μ ∈ Fintype.piFinset fun _ : Fin M => range (5 + 1), c μ * symProd S μ h := by
  let U := univ.filter fun j : Fin r => (A j).card = 1 ∨ (A j).card = 4
  let W := univ.filter fun j : Fin r => (A j).card = 2 ∨ (A j).card = 3
  have hcard : ∀ j, 1 ≤ (A j).card ∧ (A j).card ≤ 4 := fun j => by
    have h1 := (hA j).1.card_pos
    have h2 := (hA j).2.card_pos
    rw [card_compl, Fintype.card_fin] at h2
    omega
  have hUW : univ.filter (fun j : Fin r => ¬((A j).card = 1 ∨ (A j).card = 4)) = W :=
    filter_congr fun j _ => by
      have := hcard j
      constructor <;> intro hh <;> omega
  have hsplit : ∀ h : Fin 5 → V, T h = ∑ j ∈ U, a j (fun i => h i) * b j (fun i => h i) +
      ∑ j ∈ W, a j (fun i => h i) * b j (fun i => h i) := fun h => by
    rw [hT h, ← hUW]
    exact (sum_filter_add_sum_filter_not univ _ _).symm
  have key₁ : ∀ j, j ∈ U → ∃ (i : Fin 5) (ψ : Module.Dual (ZMod p) V), ∀ h : Fin 5 → V,
      ψ (h i) = 0 → a j (fun x => h x) * b j (fun x => h x) = 0 := by
    intro j hj
    rcases (mem_filter.1 hj).2 with h1 | h4
    · obtain ⟨i, ψ, hψ⟩ := exists_dual_of_card_eq_one h1 (a j)
      exact ⟨i, ψ, fun h hh => by rw [hψ, hh, zero_mul]⟩
    · have hc : (A j)ᶜ.card = 1 := by rw [card_compl, Fintype.card_fin, h4]
      obtain ⟨i, ψ, hψ⟩ := exists_dual_of_card_eq_one hc (b j)
      exact ⟨i, ψ, fun h hh => by rw [hψ, hh, mul_zero]⟩
  have key₂ : ∀ j, j ∈ W → ∃ (J : Fin 10) (F : LinearMap.BilinForm (ZMod p) V)
      (G : (Fin 3 → V) →ₘₗ[ZMod p] ZMod p), ∀ h : Fin 5 → V,
        a j (fun x => h x) * b j (fun x => h x) =
          F (h (pairFirst J)) (h (pairSecond J)) * G (h ∘ pairComplement J) := by
    intro j hj
    rcases (mem_filter.1 hj).2 with h2 | h3
    · obtain ⟨J, hJ⟩ := exists_pairSet_of_card_eq_two (A j) h2
      obtain ⟨F, hF⟩ :=
        exists_bilinForm_of_eq_pair (a j) (ne_of_lt (pairFirst_lt_pairSecond J)) hJ
      obtain ⟨G, hG⟩ := exists_trilinear_of_eq_compl_pairSet (b j) J (by rw [hJ])
      exact ⟨J, F, G, fun h => by rw [hF, hG]⟩
    · have hc : (A j)ᶜ.card = 2 := by rw [card_compl, Fintype.card_fin, h3]
      obtain ⟨J, hJ⟩ := exists_pairSet_of_card_eq_two (A j)ᶜ hc
      obtain ⟨F, hF⟩ :=
        exists_bilinForm_of_eq_pair (b j) (ne_of_lt (pairFirst_lt_pairSecond J)) hJ
      obtain ⟨G, hG⟩ :=
        exists_trilinear_of_eq_compl_pairSet (a j) J (by rw [← hJ, compl_compl])
      exact ⟨J, F, G, fun h => by rw [hF, hG, mul_comm]⟩
  choose! i ψ hψ using key₁
  choose! J F G hFG using key₂
  let eU := U.equivFin
  let eW := W.equivFin
  let ψ' : Fin U.card → Module.Dual (ZMod p) V := fun t => ψ (eU.symm t)
  let W₀ := B0066.commonKernel ψ'
  have hker : ∀ h : Fin 5 → V, (∀ x, h x ∈ W₀) →
      T h = ∑ t : Fin W.card, F (eW.symm t) (h (pairFirst (J (eW.symm t))))
        (h (pairSecond (J (eW.symm t)))) * G (eW.symm t) (h ∘ pairComplement (J (eW.symm t))) := by
    intro h hh
    rw [hsplit h]
    have h0 : ∑ j ∈ U, a j (fun x => h x) * b j (fun x => h x) = 0 := by
      refine sum_eq_zero fun j hj => hψ j hj h ?_
      have := B0066.mem_commonKernel.1 (hh (i j)) (eU ⟨j, hj⟩)
      simpa [ψ'] using this
    rw [h0, zero_add, ← sum_coe_sort W]
    rw [← Equiv.sum_comp eW.symm]
    exact sum_congr rfl fun t _ => hFG _ (eW.symm t).2 h
  have h1 := hasSymmetrisedProducts_of_pairTerms freeCoordinates
    (fun t => bilinComp W₀.subtype (F (eW.symm t))) (fun t => J (eW.symm t))
    (fun t => (G (eW.symm t)).compLinearMap fun _ => W₀.subtype)
    (T.compLinearMap fun _ => W₀.subtype) (fun h => hker (fun j => (h j : V)) fun x => (h x).2)
    (fun σ h => hTs σ fun j => (h j : V))
  exact HasSymmetrisedProducts.of_commonKernel T ψ' h1

theorem symmetrisedProductsBound_five_split :
    B0169.Statements.SymmetrisedProductsBound 5 (fun r => 20490 * r) := by
  refine symmetrisedProductsBound_of_fixedLength (fun p _ V _ _ _ T r hTs hT => ?_)
    (by intro x y hxy; exact Nat.mul_le_mul_left 20490 hxy)
  obtain ⟨A, a, b, hA, hTe⟩ := hT
  obtain ⟨m, M, ℓ, k, S, c, hb, hrest⟩ := cor_split_cost p V T r A a b hA hTe hTs
  refine ⟨m, M, ℓ, k, S, c, hb.trans ?_, hrest⟩
  have hsub : (univ.filter fun j : Fin r => (A j).card = 1 ∨ (A j).card = 4).card ≤
      (univ.filter fun j : Fin r => ¬((A j).card = 2 ∨ (A j).card = 3)).card :=
    card_le_card fun j hj => by
      simp only [mem_filter] at hj ⊢
      exact ⟨hj.1, by omega⟩
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
    fun j : Fin r => (A j).card = 2 ∨ (A j).card = 3
  rw [card_univ, Fintype.card_fin] at hsum
  show _ ≤ 20490 * r
  omega

end P0055
