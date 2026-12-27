module

public import P0027Minors.Theorems

@[expose] public section

namespace P0027Minors

open B0139.Statements Pointwise

universe u

def KernelModelsExact (G : Type u) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
      (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
      (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
      (∀ g ∈ F, g ≠ 1 → 1 / 4 ≤ kernelDistance (K g) (identityKernel n)) ∧
      ∀ g, meanMinVariationOfInformation (kernelLaw (K g)) = 0

def KernelModelsSeparated (G : Type u) [Group G] : Prop :=
  ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
      (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
      (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
      (∀ g ∈ F, g ≠ 1 → c g ≤ kernelDistance (K g) (identityKernel n)) ∧
      ∀ g ∈ F, meanMinVariationOfInformation (kernelLaw (K g)) ≤ ε * n

def KernelModelsAtGenerators (G : Type u) [Group G] (S : Finset G) : Prop :=
  ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
      (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
      (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
      (∀ g ∈ F, g ≠ 1 → c g ≤ kernelDistance (K g) (identityKernel n)) ∧
      ∀ s ∈ S, meanMinVariationOfInformation (kernelLaw (K s)) ≤ ε * n

theorem kernelModels_fail (G : Type u) [Group G] (h : ¬ B0062.Statements.IsSofic G) :
    ¬ KernelModelsExact G ∧ ¬ KernelModelsSeparated G ∧
      ∀ S : Finset G, Submonoid.closure (S : Set G) = ⊤ → ¬ KernelModelsAtGenerators G S :=
  ⟨fun h1 => h ((B0139.R0341.1 G).1.mpr h1), fun h2 => h ((B0139.R0341.1 G).2.mpr h2),
    fun S hS h3 => h ((B0139.R0341.2 G S hS).mpr h3)⟩

theorem submonoid_closure_union_inv (G : Type u) [Group G] (S : Set G)
    (hcl : Subgroup.closure S = ⊤) : Submonoid.closure (S ∪ S⁻¹) = ⊤ := by
  rw [← Subgroup.closure_toSubmonoid, hcl]
  rfl

theorem kernelModels_fail_symm (G : Type u) [Group G] (h : ¬ B0062.Statements.IsSofic G)
    (S : Set G) (hS : S.Finite) (hcl : Subgroup.closure S = ⊤) :
    ¬ KernelModelsAtGenerators G (hS.union hS.inv).toFinset := by
  refine (kernelModels_fail G h).2.2 _ ?_
  rw [Set.Finite.coe_toFinset]
  exact submonoid_closure_union_inv G S hcl

open B0062.Statements in
theorem cor_kernelModels_int :
    ¬ KernelModelsExact (EL 4 (MonoidAlgebra ℤ V)) ∧
      ¬ KernelModelsSeparated (EL 4 (MonoidAlgebra ℤ V)) ∧
      (∀ S : Finset (EL 4 (MonoidAlgebra ℤ V)),
        Submonoid.closure (S : Set (EL 4 (MonoidAlgebra ℤ V))) = ⊤ →
        ¬ KernelModelsAtGenerators _ S) ∧
      ¬ KernelModelsAtGenerators _ (((B0139.elementaryGenerators_finite ℤ).union
        (B0139.elementaryGenerators_finite ℤ).inv).toFinset) := by
  have hns := (B0062.linearSoficNotSofic.{0}).2.2.2.2.2
  have hR : ∀ c : ℤ, ∃ z : ℤ, (z : ℤ) = c := fun c => ⟨c, Int.cast_id⟩
  exact ⟨(kernelModels_fail _ hns).1, (kernelModels_fail _ hns).2.1, (kernelModels_fail _ hns).2.2,
    kernelModels_fail_symm _ hns _ (B0139.elementaryGenerators_finite ℤ)
      (B0139.closure_elementaryGenerators ℤ hR)⟩

open B0062.Statements in
theorem cor_kernelModels_zmod (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ¬ KernelModelsExact (EL 4 (MonoidAlgebra (ZMod ℓ) V)) ∧
      ¬ KernelModelsSeparated (EL 4 (MonoidAlgebra (ZMod ℓ) V)) ∧
      (∀ S : Finset (EL 4 (MonoidAlgebra (ZMod ℓ) V)),
        Submonoid.closure (S : Set (EL 4 (MonoidAlgebra (ZMod ℓ) V))) = ⊤ →
        ¬ KernelModelsAtGenerators _ S) ∧
      ¬ KernelModelsAtGenerators _ (((B0139.elementaryGenerators_finite (ZMod ℓ)).union
        (B0139.elementaryGenerators_finite (ZMod ℓ)).inv).toFinset) := by
  have hns := (B0062.linearSoficNotSoficFiniteField.{0} ℓ hℓ).2.2.2
  have hR : ∀ c : ZMod ℓ, ∃ z : ℤ, (z : ZMod ℓ) = c := fun c => ZMod.intCast_surjective c
  exact ⟨(kernelModels_fail _ hns).1, (kernelModels_fail _ hns).2.1, (kernelModels_fail _ hns).2.2,
    kernelModels_fail_symm _ hns _ (B0139.elementaryGenerators_finite (ZMod ℓ))
      (B0139.closure_elementaryGenerators _ hR)⟩

end P0027Minors
