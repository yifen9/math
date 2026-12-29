module

public import P0031Entropy.Theorems
public import B0062.Main

@[expose] public section

namespace P0031

open Finset Filter Topology Pointwise B0139 B0139.Statements B0062.Statements

universe u

theorem cor_countable (G : Type u) [Group G] [Countable G] :
    IsSofic G ↔
      ∃ (n : ℕ → ℕ) (K : (k : ℕ) → G → (Fin (n k) → Fin 2) → (Fin (n k) → Fin 2) → ℝ),
        (∀ k, 0 < n k) ∧ (∀ k g, IsDoublyStochasticKernel (K k g)) ∧
        (∀ k, K k 1 = identityKernel (n k)) ∧
        (∀ g h, Tendsto (fun k => kernelDistance (kernelComp (K k g) (K k h)) (K k (g * h)))
          atTop (𝓝 0)) ∧
        (∀ g, g ≠ 1 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c ≤ kernelDistance (K k g)
          (identityKernel (n k))) ∧
        ∀ g, Tendsto (fun k => meanMinVariationOfInformation (kernelLaw (K k g)) / n k) atTop
          (𝓝 0) :=
  soficIffDoublyStochasticKernelSequences.{u} G

theorem cor_group_generators (G : Type u) [Group G] [DecidableEq G] (A : Finset G)
    (hA : Subgroup.closure (A : Set G) = ⊤) :
    IsSofic G ↔
      ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
          (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
          (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
          (∀ g ∈ F, g ≠ 1 → c g ≤ kernelDistance (K g) (identityKernel n)) ∧
          ∀ s ∈ A ∪ A⁻¹, meanMinVariationOfInformation (kernelLaw (K s)) ≤ ε * n := by
  have hS : Submonoid.closure ((A ∪ A⁻¹ : Finset G) : Set G) = ⊤ := by
    rw [Finset.coe_union, Finset.coe_inv, ← Subgroup.closure_toSubmonoid, hA]
    exact Subgroup.top_toSubmonoid
  exact thm_kernels.2 G (A ∪ A⁻¹) hS

def HasExactKernelModels (G : Type u) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
      (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
      (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
      (∀ g ∈ F, g ≠ 1 → 1 / 4 ≤ kernelDistance (K g) (identityKernel n)) ∧
      ∀ g, meanMinVariationOfInformation (kernelLaw (K g)) = 0

def HasKernelModels (G : Type u) [Group G] : Prop :=
  ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
      (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
      (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
      (∀ g ∈ F, g ≠ 1 → c g ≤ kernelDistance (K g) (identityKernel n)) ∧
      ∀ g ∈ F, meanMinVariationOfInformation (kernelLaw (K g)) ≤ ε * n

def HasKernelModelsAt (G : Type u) [Group G] (S : Finset G) : Prop :=
  ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
      (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
      (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
      (∀ g ∈ F, g ≠ 1 → c g ≤ kernelDistance (K g) (identityKernel n)) ∧
      ∀ s ∈ S, meanMinVariationOfInformation (kernelLaw (K s)) ≤ ε * n

theorem no_kernel_models_of_not_isSofic (G : Type u) [Group G] (hG : ¬ IsSofic G) :
    ¬ HasExactKernelModels G ∧ ¬ HasKernelModels G ∧
      ∀ S : Finset G, Submonoid.closure (S : Set G) = ⊤ → ¬ HasKernelModelsAt G S :=
  ⟨fun h => hG ((thm_kernels.1 G).1.mpr h), fun h => hG ((thm_kernels.1 G).2.mpr h),
    fun S hS h => hG ((thm_kernels.2 G S hS).mpr h)⟩

theorem cor_no_kernel_models_int :
    ¬ HasExactKernelModels (EL 4 (MonoidAlgebra ℤ V)) ∧
      ¬ HasKernelModels (EL 4 (MonoidAlgebra ℤ V)) ∧
      ∀ S : Finset (EL 4 (MonoidAlgebra ℤ V)),
        Submonoid.closure (S : Set (EL 4 (MonoidAlgebra ℤ V))) = ⊤ →
        ¬ HasKernelModelsAt (EL 4 (MonoidAlgebra ℤ V)) S := by
  have h := B0062.linearSoficNotSofic.{0}
  unfold LinearSoficNotSofic at h
  exact no_kernel_models_of_not_isSofic _ h.2.2.2.2.2

theorem cor_no_kernel_models_zmod (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ¬ HasExactKernelModels (EL 4 (MonoidAlgebra (ZMod ℓ) V)) ∧
      ¬ HasKernelModels (EL 4 (MonoidAlgebra (ZMod ℓ) V)) ∧
      ∀ S : Finset (EL 4 (MonoidAlgebra (ZMod ℓ) V)),
        Submonoid.closure (S : Set (EL 4 (MonoidAlgebra (ZMod ℓ) V))) = ⊤ →
        ¬ HasKernelModelsAt (EL 4 (MonoidAlgebra (ZMod ℓ) V)) S := by
  have h := B0062.linearSoficNotSoficFiniteField.{0}
  unfold LinearSoficNotSoficFiniteField at h
  exact no_kernel_models_of_not_isSofic _ (h ℓ hℓ).2.2.2

end P0031
