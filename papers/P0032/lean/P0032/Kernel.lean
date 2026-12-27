module

public import P0032.Theorems

@[expose] public section

namespace P0032

open Module B0037 B0037.Statements

noncomputable section

universe u v w

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

def deficiency {t : ℕ} (A : Fin t → FinMod.{u, v, w} K R) (m : Fin t → ℕ)
    (Y : FinMod.{u, v, w} K R) (U : ∀ c, Submodule K (A c).carrier) : ℤ :=
  ((∑ c, m c * finrank K (U c) : ℕ) : ℤ) - (finrank K (jointImage A U Y) : ℤ)

theorem deficiency_bot {t : ℕ} (A : Fin t → FinMod.{u, v, w} K R) (m : Fin t → ℕ)
    (Y : FinMod.{u, v, w} K R) : deficiency A m Y (fun _ => ⊥) = 0 := by
  have h : jointImage A (fun _ => ⊥) Y = ⊥ :=
    le_bot_iff.mp (iSup_le fun _ => iSup_le fun _ => (Submodule.map_bot _).le)
  unfold deficiency
  rw [h]
  simp

theorem cor_deficiency [Fintype K] [FiniteDimensional K R] {t : ℕ}
    (A : Fin t → FinMod.{u, v, w} K R) (m : Fin t → ℕ) (Y : FinMod.{u, v, w} K R) :
    ∃ (D : ℕ) (F₀ : (∀ c, Fin (m c) → (A c).carrier) →ₗ[R] Y.carrier),
      (∀ U : ∀ c, Submodule K (A c).carrier, deficiency A m Y U ≤ D) ∧
      (∃ U : ∀ c, Submodule K (A c).carrier, deficiency A m Y U = D) ∧
      (∀ F : (∀ c, Fin (m c) → (A c).carrier) →ₗ[R] Y.carrier,
        finrank K (LinearMap.ker F₀) ≤ finrank K (LinearMap.ker F)) ∧
      D ≤ finrank K (LinearMap.ker F₀) ∧
      finrank K (LinearMap.ker F₀) ≤
        D + Nat.log (Fintype.card K) (Nat.card (∀ c, Submodule K (A c).carrier)) := by
  classical
  have hk := thm_kernel.{u, v, w} K R t A m Y
  obtain ⟨U₀, hU₀⟩ := Finite.exists_max (deficiency A m Y)
  have hnn : 0 ≤ deficiency A m Y U₀ := by
    have h := hU₀ (fun _ => ⊥)
    rw [deficiency_bot] at h
    exact h
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : ℤ) = deficiency A m Y U₀ := ⟨_, Int.toNat_of_nonneg hnn⟩
  have hlow : ∀ F : (∀ c, Fin (m c) → (A c).carrier) →ₗ[R] Y.carrier,
      D ≤ finrank K (LinearMap.ker F) := by
    intro F
    have h := hk.1 F U₀
    have h' : (D : ℤ) ≤ (finrank K (LinearMap.ker F) : ℤ) := by
      rw [hD]
      unfold deficiency
      omega
    exact_mod_cast h'
  have hβ : ∀ U : ∀ c, Submodule K (A c).carrier,
      ∑ c, m c * finrank K (U c) ≤ finrank K (jointImage A U Y) + D := by
    intro U
    have h := hU₀ U
    have hD' := hD
    unfold deficiency at h hD'
    omega
  obtain ⟨F₁, hF₁⟩ := hk.2 D hβ
  have hex : ∃ n, ∃ F : (∀ c, Fin (m c) → (A c).carrier) →ₗ[R] Y.carrier,
      finrank K (LinearMap.ker F) = n := ⟨_, F₁, rfl⟩
  obtain ⟨F₀, hF₀⟩ := Nat.find_spec hex
  have hmin : ∀ F : (∀ c, Fin (m c) → (A c).carrier) →ₗ[R] Y.carrier,
      finrank K (LinearMap.ker F₀) ≤ finrank K (LinearMap.ker F) := by
    intro F
    rw [hF₀]
    exact Nat.find_min' hex ⟨F, rfl⟩
  refine ⟨D, F₀, fun U => ?_, ⟨U₀, hD.symm⟩, hmin, hlow F₀, ?_⟩
  · rw [hD]
    exact hU₀ U
  · have hq : 1 < Fintype.card K := Fintype.one_lt_card
    have hle : Fintype.card K ^ finrank K (LinearMap.ker F₀) ≤
        Nat.card (∀ c, Submodule K (A c).carrier) * Fintype.card K ^ D :=
      (Nat.pow_le_pow_right (by omega) (hmin F₁)).trans hF₁
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (hlow F₀)
    have hle' : Fintype.card K ^ r * Fintype.card K ^ D ≤
        Nat.card (∀ c, Submodule K (A c).carrier) * Fintype.card K ^ D := by
      rw [← pow_add, add_comm, ← hr]
      exact hle
    have hpos : 0 < Fintype.card K ^ D := pow_pos (by omega) D
    have hr' : Fintype.card K ^ r ≤ Nat.card (∀ c, Submodule K (A c).carrier) :=
      le_of_mul_le_mul_right hle' hpos
    rw [hr]
    exact Nat.add_le_add_left (Nat.le_log_of_pow_le hq hr') D

def imageSum {t : ℕ} (A : Fin t → FinMod.{u, v, w} K R) (m : Fin t → ℕ)
    (Y : FinMod.{u, v, w} K R) (X : Submodule K (∀ p : (Σ c, Fin (m c)), (A p.1).carrier)) :
    Submodule K Y.carrier :=
  ⨆ F : (∀ p : (Σ c, Fin (m c)), (A p.1).carrier) →ₗ[R] Y.carrier, X.map (F.restrictScalars K)

theorem cor_deficiency_subspaces {t : ℕ} (A : Fin t → FinMod.{u, v, w} K R) (m : Fin t → ℕ)
    (Y : FinMod.{u, v, w} K R) :
    (∀ X : Submodule K (∀ p : (Σ c, Fin (m c)), (A p.1).carrier),
      ∃ U : ∀ c, Submodule K (A c).carrier,
        (finrank K X : ℤ) - finrank K (imageSum A m Y X) ≤ deficiency A m Y U) ∧
    ∀ U : ∀ c, Submodule K (A c).carrier,
      ∃ X : Submodule K (∀ p : (Σ c, Fin (m c)), (A p.1).carrier),
        deficiency A m Y U ≤ (finrank K X : ℤ) - finrank K (imageSum A m Y X) := by
  classical
  refine ⟨fun X => ?_, fun U => ?_⟩
  · let U : ∀ c, Submodule K (A c).carrier := fun c => ⨆ j : Fin (m c),
      X.map (LinearMap.proj (R := K) (φ := fun p : (Σ c, Fin (m c)) => (A p.1).carrier) ⟨c, j⟩)
    refine ⟨U, ?_⟩
    have hX : X ≤ piU A (Sigma.fst : (Σ c, Fin (m c)) → Fin t) U :=
      fun x hx p _ => Submodule.mem_iSup_of_mem p.2 ⟨x, hx, rfl⟩
    have h1 : finrank K X ≤ ∑ c, m c * finrank K (U c) := by
      have h := Submodule.finrank_mono hX
      rwa [finrank_piU, sigmaU_sigma] at h
    have hle : ∀ c (f : (A c).carrier →ₗ[R] Y.carrier),
        (U c).map (f.restrictScalars K) ≤ imageSum A m Y X := by
      intro c f
      rw [Submodule.map_iSup]
      refine iSup_le fun j => ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem
        (f ∘ₗ LinearMap.proj (R := R) (φ := fun p : (Σ c, Fin (m c)) => (A p.1).carrier) ⟨c, j⟩)
        ⟨x, hx, rfl⟩
    have h2 : finrank K (jointImage A U Y) ≤ finrank K (imageSum A m Y X) :=
      Submodule.finrank_mono (iSup_le fun c => iSup_le fun f => hle c f)
    unfold deficiency
    omega
  · obtain ⟨X, hXdef⟩ : ∃ X : Submodule K (∀ p : (Σ c, Fin (m c)), (A p.1).carrier),
        X = piU A (Sigma.fst : (Σ c, Fin (m c)) → Fin t) U := ⟨_, rfl⟩
    refine ⟨X, ?_⟩
    have h1 : finrank K X = ∑ c, m c * finrank K (U c) := by
      rw [hXdef, finrank_piU, sigmaU_sigma]
    have h2 : imageSum A m Y X ≤ jointImage A U Y := by
      rw [hXdef]
      refine iSup_le fun F => ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [LinearMap.restrictScalars_apply, ← Finset.univ_sum_single x, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      exact Submodule.mem_iSup_of_mem i.1 (Submodule.mem_iSup_of_mem
        (F ∘ₗ LinearMap.single R (fun j : (Σ c, Fin (m c)) => (A j.1).carrier) i)
        ⟨x i, hx i trivial, rfl⟩)
    have h3 := Submodule.finrank_mono h2
    unfold deficiency
    omega

theorem finrank_ker_comp_equiv {X Z Y : Type*} [AddCommGroup X] [Module R X] [Module K X]
    [IsScalarTower K R X] [AddCommGroup Z] [Module R Z] [Module K Z] [IsScalarTower K R Z]
    [AddCommGroup Y] [Module R Y] (f : X ≃ₗ[R] Z) (F : Z →ₗ[R] Y) :
    finrank K ↥(LinearMap.ker (F ∘ₗ (f : X →ₗ[R] Z))) = finrank K ↥(LinearMap.ker F) := by
  rw [LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm]
  exact ((f.symm.submoduleMap (LinearMap.ker F)).restrictScalars K).finrank_eq.symm

theorem common_map_kernel_general :
    (∀ (K : Type u) (R : Type v) [Field K] [Ring R] [Algebra K R] (t : ℕ)
      (A : Fin t → FinMod.{u, v, w} K R) (m : Fin t → ℕ) (Y : FinMod.{u, v, w} K R)
      (F : (∀ c, Fin (m c) → (A c).carrier) →ₗ[R] Y.carrier)
      (U : ∀ c, Submodule K (A c).carrier),
      ∑ c, m c * finrank K (U c) ≤ finrank K (LinearMap.ker F) + finrank K (jointImage A U Y)) ∧
    ∀ (K : Type u) (R : Type v) [Field K] [Fintype K] [Ring R] [Algebra K R] (t : ℕ)
      (A : Fin t → FinMod.{u, v, w} K R) (m : Fin t → ℕ) (Y : FinMod.{u, v, w} K R) (β : ℕ),
      (∀ U : ∀ c, Submodule K (A c).carrier,
        ∑ c, m c * finrank K (U c) ≤ finrank K (jointImage A U Y) + β) →
      ∃ F : (∀ c, Fin (m c) → (A c).carrier) →ₗ[R] Y.carrier,
        Fintype.card K ^ finrank K (LinearMap.ker F) ≤
          Nat.card (∀ c, Submodule K (A c).carrier) * Fintype.card K ^ β := by
  refine ⟨fun K R _ _ _ t A m Y F U => ?_, fun K R _ _ _ _ t A m Y β h => ?_⟩
  · let e : (∀ p : Σ c, Fin (m c), (A p.1).carrier) ≃ₗ[R] (∀ c, Fin (m c) → (A c).carrier) :=
      LinearEquiv.piCurry R (fun c (_ : Fin (m c)) => (A c).carrier)
    have h1 := lower_bound A (Sigma.fst : (Σ c, Fin (m c)) → Fin t) Y (F ∘ₗ (e : _ →ₗ[R] _)) U
    rw [sigmaU_sigma, finrank_ker_comp_equiv] at h1
    exact h1
  · let e : (∀ p : Σ c, Fin (m c), (A p.1).carrier) ≃ₗ[R] (∀ c, Fin (m c) → (A c).carrier) :=
      LinearEquiv.piCurry R (fun c (_ : Fin (m c)) => (A c).carrier)
    obtain ⟨θ, hθ⟩ := exists_small_kernel A (Sigma.fst : (Σ c, Fin (m c)) → Fin t) Y β
      (fun U => by rw [sigmaU_sigma]; exact h U)
    refine ⟨sumHom A Sigma.fst Y θ ∘ₗ (e.symm : _ →ₗ[R] _), ?_⟩
    rw [finrank_ker_comp_equiv, ← Nat.card_eq_fintype_card]
    exact hθ

theorem kernel_zero_of_le [Fintype K] {t : ℕ} (A : Fin t → FinMod.{u, v, w} K R)
    (m : Fin t → ℕ) (Y : FinMod.{u, v, w} K R) (β : ℕ) (hβ : ∑ c, m c * (A c).dim ≤ β) :
    Fintype.card K ^ finrank K
        (LinearMap.ker (0 : (∀ c, Fin (m c) → (A c).carrier) →ₗ[R] Y.carrier)) ≤
      Nat.card (∀ c, Submodule K (A c).carrier) * Fintype.card K ^ β := by
  have h1 : finrank K
      (LinearMap.ker (0 : (∀ c, Fin (m c) → (A c).carrier) →ₗ[R] Y.carrier)) =
        ∑ c, m c * (A c).dim := by
    rw [LinearMap.ker_zero, finrank_top_restrictScalars, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Module.finrank_pi_fintype]
    simp [FinMod.dim]
  have hq : 0 < Fintype.card K := Fintype.card_pos
  have hL : 0 < Nat.card (∀ c, Submodule K (A c).carrier) := Nat.card_pos
  rw [h1]
  calc Fintype.card K ^ (∑ c, m c * (A c).dim) ≤ Fintype.card K ^ β :=
        Nat.pow_le_pow_right hq hβ
    _ ≤ Nat.card (∀ c, Submodule K (A c).carrier) * Fintype.card K ^ β :=
        Nat.le_mul_of_pos_left _ hL

end

end P0032
