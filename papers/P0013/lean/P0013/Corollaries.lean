module

public import P0013.Theorems
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

namespace P0013

open B0055.Statements Finset

theorem partitionRankLE_succ {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {d : ℕ}
    (hd : 2 ≤ d) {T : (Fin d → V) → K} {r : ℕ} (hT : PartitionRankLE T r) :
    PartitionRankLE T (r + 1) := by
  obtain ⟨A, a, b, hA, hsum⟩ := hT
  let X : Fin (r + 1) → Σ B : Finset (Fin d),
      ((B → V) →ₘₗ[K] K) × (((Bᶜ : Finset (Fin d)) → V) →ₘₗ[K] K) :=
    Fin.cons ⟨{⟨0, by omega⟩}, 0, 0⟩ fun j => ⟨A j, a j, b j⟩
  let val : (Σ B : Finset (Fin d),
      ((B → V) →ₘₗ[K] K) × (((Bᶜ : Finset (Fin d)) → V) →ₘₗ[K] K)) → (Fin d → V) → K :=
    fun x h => x.2.1 (fun i => h i) * x.2.2 (fun i => h i)
  refine ⟨fun j => (X j).1, fun j => (X j).2.1, fun j => (X j).2.2, fun j => ?_, fun h => ?_⟩
  · induction j using Fin.cases with
    | zero => exact ⟨⟨⟨0, by omega⟩, by simp [X]⟩, ⟨⟨1, by omega⟩, by simp [X]⟩⟩
    | succ j => simpa [X] using hA j
  · change T h = ∑ j, val (X j) h
    rw [Fin.sum_univ_succ, hsum h]
    simp only [X, Fin.cons_zero, Fin.cons_succ]
    simp [val]

theorem partitionRankLE_mono {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {d : ℕ}
    (hd : 2 ≤ d) {T : (Fin d → V) → K} {r s : ℕ} (hT : PartitionRankLE T r) (hrs : r ≤ s) :
    PartitionRankLE T s := by
  induction s, hrs using Nat.le_induction with
  | base => exact hT
  | succ s _ ih => exact partitionRankLE_succ hd ih

theorem polyBound_le {C r s : ℕ} (h : s ≤ r) : C * (1 + s) ^ C ≤ C * (1 + r) ^ C :=
  Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) C)

theorem cor_codim : ∀ d : ℕ, ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (T : (Fin d → V) →ₘₗ[K] K) (r : ℕ),
    (∀ (σ : Equiv.Perm (Fin d)) (h : Fin d → V), T (h ∘ σ) = T h) → PartitionRankLE (⇑T) r →
    ∃ (U : Submodule K V) (M : ℕ) (k : Fin M → ℕ)
      (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[K] K) (c : (Fin M → ℕ) → K),
      Module.rank K (V ⧸ U) ≤ ((C * (1 + r) ^ C : ℕ) : Cardinal) ∧ M ≤ C * (1 + r) ^ C ∧
      (∀ i, 2 ≤ k i ∧ k i < d ∧
        ∀ (σ : Equiv.Perm (Fin (k i))) (h : Fin (k i) → V), S i (h ∘ σ) = S i h) ∧
      (ringChar K ≠ 0 → IsClassical (ringChar K) T → ∀ i, IsClassical (ringChar K) (S i)) ∧
      ∀ h : Fin d → V, (∀ j, h j ∈ U) →
        T h = ∑ μ ∈ Fintype.piFinset fun _ : Fin M => range (d + 1), c μ * symProd S μ h := by
  intro d
  obtain ⟨C, hC⟩ := thm_symmetric d
  refine ⟨C, ?_⟩
  intro K V _ _ _ T r hsym hT
  obtain ⟨m, M, ℓ, k, S, c, hm, hM, hk, hcl, hsum⟩ := hC K V T r hsym hT
  refine ⟨LinearMap.ker (LinearMap.pi ℓ), M, k, S, c, ?_, hM, hk, hcl,
    fun h hh => hsum h fun j t => ?_⟩
  · rw [(LinearMap.pi ℓ).quotKerEquivRange.rank_eq]
    calc Module.rank K (LinearMap.range (LinearMap.pi ℓ)) ≤ Module.rank K (Fin m → K) :=
          Submodule.rank_le _
      _ = m := rank_fin_fun m
      _ ≤ _ := by exact_mod_cast hm
  · have h1 := LinearMap.mem_ker.1 (hh j)
    simpa using congrFun h1 t

theorem cor_symmetric_atMost : ∀ d : ℕ, ∃ C : ℕ,
    ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (T : (Fin d → V) →ₘₗ[K] K) (r : ℕ),
    (∀ (σ : Equiv.Perm (Fin d)) (h : Fin d → V), T (h ∘ σ) = T h) →
    (∃ s ≤ r, PartitionRankLE (⇑T) s) →
    ∃ (m M : ℕ) (ℓ : Fin m → Module.Dual K V) (k : Fin M → ℕ)
      (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[K] K) (c : (Fin M → ℕ) → K),
      m ≤ C * (1 + r) ^ C ∧ M ≤ C * (1 + r) ^ C ∧
      (∀ i, 2 ≤ k i ∧ k i < d ∧
        ∀ (σ : Equiv.Perm (Fin (k i))) (h : Fin (k i) → V), S i (h ∘ σ) = S i h) ∧
      (ringChar K ≠ 0 → IsClassical (ringChar K) T → ∀ i, IsClassical (ringChar K) (S i)) ∧
      ∀ h : Fin d → V, (∀ j t, ℓ t (h j) = 0) →
        T h = ∑ μ ∈ Fintype.piFinset fun _ : Fin M => range (d + 1), c μ * symProd S μ h := by
  intro d
  obtain ⟨C, hC⟩ := thm_symmetric d
  refine ⟨C, ?_⟩
  intro K V _ _ _ T r hsym hT
  obtain ⟨s, hs, hT⟩ := hT
  obtain ⟨m, M, ℓ, k, S, c, hm, hM, rest⟩ := hC K V T s hsym hT
  exact ⟨m, M, ℓ, k, S, c, hm.trans (polyBound_le hs), hM.trans (polyBound_le hs), rest⟩

theorem cor_polynomial_atMost : ∀ d : ℕ, ∃ C : ℕ,
    ∀ (p n R : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle)
      (T : (Fin (d + 1) → Fin n → ZMod p) → ZMod p),
    p.Prime → IsNonclassicalPoly (d + 1) P → (∃ s ≤ R, PartitionRankLE T s) →
    (∀ h x, cubeDiff P h x = toCircle p (T h)) →
    ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod p) → UnitAddCircle)
      (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      m ≤ C * (1 + R) ^ C ∧ (∀ i, IsNonclassicalPoly d (Q i)) ∧ ∀ x, P x = F fun i => Q i x := by
  intro d
  obtain ⟨C, hC⟩ := thm_polynomial d
  refine ⟨C, fun p n R P T hp hP hT hdiff => ?_⟩
  obtain ⟨s, hs, hT⟩ := hT
  obtain ⟨m, Q, F, hm, rest⟩ := hC p n s P T hp hP hT hdiff
  exact ⟨m, Q, F, hm.trans (polyBound_le hs), rest⟩

end P0013
