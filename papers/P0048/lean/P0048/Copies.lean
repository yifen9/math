module

public import P0048.Gap

@[expose] public section

namespace P0048

open Module Finset LinearMap B0139

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h m : ℕ}

def copyProj (a : Fin m) : PiLp 2 (fun _ : Fin m => V) →ₗ[ℂ] V :=
  LinearMap.proj a ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin m → V)).toLinearMap

def copyIncl (a : Fin m) : V →ₗ[ℂ] PiLp 2 (fun _ : Fin m => V) :=
  (WithLp.linearEquiv 2 ℂ (Fin m → V)).symm.toLinearMap ∘ₗ
    LinearMap.single ℂ (fun _ : Fin m => V) a

def diagCopies (m : ℕ) (A : V ≃ₗᵢ[ℂ] V) :
    PiLp 2 (fun _ : Fin m => V) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin m => V) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ => A

def copiesFamily (m : ℕ) (U : Fin h → V ≃ₗᵢ[ℂ] V) :
    Fin h → PiLp 2 (fun _ : Fin m => V) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin m => V) :=
  fun j => diagCopies m (U j)

omit [FiniteDimensional ℂ V] in
theorem copyProj_apply (a : Fin m) (x : PiLp 2 (fun _ : Fin m => V)) :
    copyProj a x = x a := rfl

omit [FiniteDimensional ℂ V] in
theorem copyIncl_apply (a : Fin m) (v : V) (b : Fin m) :
    copyIncl a v b = (Pi.single a v : Fin m → V) b := rfl

omit [FiniteDimensional ℂ V] in
theorem diagCopies_apply (A : V ≃ₗᵢ[ℂ] V) (x : PiLp 2 (fun _ : Fin m => V)) (a : Fin m) :
    diagCopies m A x a = A (x a) := rfl

omit [FiniteDimensional ℂ V] in
theorem copiesFamily_apply (U : Fin h → V ≃ₗᵢ[ℂ] V) (j : Fin h)
    (x : PiLp 2 (fun _ : Fin m => V)) (a : Fin m) :
    copiesFamily m U j x a = U j (x a) := rfl

theorem adjoint_copyIncl (a : Fin m) :
    LinearMap.adjoint (copyIncl (V := V) a) = copyProj a := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x v
  rw [PiLp.inner_apply, Finset.sum_eq_single a]
  · rw [copyProj_apply, copyIncl_apply, Pi.single_eq_same]
  · intro b _ hb
    rw [copyIncl_apply, Pi.single_eq_of_ne hb, inner_zero_right]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

theorem adjoint_copyProj (a : Fin m) :
    LinearMap.adjoint (copyProj (V := V) a) = copyIncl a := by
  rw [← adjoint_copyIncl, LinearMap.adjoint_adjoint]

omit [FiniteDimensional ℂ V] in
theorem hilbertSchmidtNormSq_into_copies {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (S : E →ₗ[ℂ] PiLp 2 (fun _ : Fin m => V)) :
    hilbertSchmidtNormSq S = ∑ a, hilbertSchmidtNormSq (copyProj a ∘ₗ S) := by
  simp only [hilbertSchmidtNormSq, LinearMap.comp_apply, copyProj_apply,
    PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_comm

theorem hilbertSchmidtNormSq_copies
    (T : PiLp 2 (fun _ : Fin m => V) →ₗ[ℂ] PiLp 2 (fun _ : Fin m => V)) :
    hilbertSchmidtNormSq T =
      ∑ a, ∑ b, hilbertSchmidtNormSq (copyProj a ∘ₗ T ∘ₗ copyIncl b) := by
  rw [hilbertSchmidtNormSq_into_copies]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hilbertSchmidtNormSq_adjoint (copyProj a ∘ₗ T), hilbertSchmidtNormSq_into_copies]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hilbertSchmidtNormSq_adjoint (copyProj b ∘ₗ LinearMap.adjoint (copyProj a ∘ₗ T))]
  simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, adjoint_copyProj,
    adjoint_copyIncl, LinearMap.comp_assoc]

omit [FiniteDimensional ℂ V] in
theorem diagCopies_copyIncl (A : V ≃ₗᵢ[ℂ] V) (d : Fin m) (v : V) :
    diagCopies m A (copyIncl d v) = copyIncl d (A v) := by
  refine PiLp.ext fun b => ?_
  rw [diagCopies_apply, copyIncl_apply, copyIncl_apply]
  by_cases hb : b = d
  · subst hb
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hb, map_zero]

omit [FiniteDimensional ℂ V] in
theorem copies_block_commutator (A : V ≃ₗᵢ[ℂ] V)
    (T : PiLp 2 (fun _ : Fin m => V) →ₗ[ℂ] PiLp 2 (fun _ : Fin m => V)) (c d : Fin m) :
    copyProj c ∘ₗ commutator (diagCopies m A) T ∘ₗ copyIncl d =
      commutator A (copyProj c ∘ₗ T ∘ₗ copyIncl d) := by
  refine LinearMap.ext fun v => ?_
  simp only [B0139.commutator, LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, map_sub, diagCopies_copyIncl, copyProj_apply,
    diagCopies_apply]

theorem cor_copies_gap {U : Fin h → V ≃ₗᵢ[ℂ] V} {κ : ℝ} (hG : HasSpectralGap U κ) (m : ℕ) :
    HasSpectralGap (copiesFamily m U) κ := by
  intro T
  choose Z hZc hZ using fun ab : Fin m × Fin m => hG (copyProj ab.1 ∘ₗ T ∘ₗ copyIncl ab.2)
  let Z' : PiLp 2 (fun _ : Fin m => V) →ₗ[ℂ] PiLp 2 (fun _ : Fin m => V) :=
    (WithLp.linearEquiv 2 ℂ (Fin m → V)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun c => ∑ b, Z (c, b) ∘ₗ copyProj b
  have hZ'app : ∀ x c, Z' x c = ∑ b, Z (c, b) (x b) := by
    intro x c
    show (∑ b, Z (c, b) ∘ₗ copyProj b) x = _
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, copyProj_apply]
  have hblockZ : ∀ c d, copyProj c ∘ₗ Z' ∘ₗ copyIncl d = Z (c, d) := by
    intro c d
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, copyProj_apply, hZ'app,
      Finset.sum_eq_single d]
    · rw [copyIncl_apply, Pi.single_eq_same]
    · intro b _ hb
      rw [copyIncl_apply, Pi.single_eq_of_ne hb, map_zero]
    · intro hd
      exact absurd (Finset.mem_univ d) hd
  refine ⟨Z', fun j x => ?_, ?_⟩
  · refine PiLp.ext fun c => ?_
    rw [copiesFamily_apply, hZ'app, hZ'app, map_sum]
    exact Finset.sum_congr rfl fun b _ => hZc (c, b) j (x b)
  · have hc : ∀ j, hilbertSchmidtNormSq (commutator (copiesFamily m U j) T) =
        ∑ c, ∑ d, hilbertSchmidtNormSq (commutator (U j) (copyProj c ∘ₗ T ∘ₗ copyIncl d)) := by
      intro j
      rw [hilbertSchmidtNormSq_copies]
      simp only [copiesFamily, copies_block_commutator]
    have hsum : ∑ j, hilbertSchmidtNormSq (commutator (copiesFamily m U j) T) =
        ∑ c, ∑ d, ∑ j,
          hilbertSchmidtNormSq (commutator (U j) (copyProj c ∘ₗ T ∘ₗ copyIncl d)) := by
      simp only [hc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    have hd : ∀ c d, copyProj c ∘ₗ (T - Z') ∘ₗ copyIncl d =
        copyProj c ∘ₗ T ∘ₗ copyIncl d - Z (c, d) := by
      intro c d
      rw [LinearMap.sub_comp, LinearMap.comp_sub, hblockZ]
    rw [hilbertSchmidtNormSq_copies (T - Z'), hsum]
    simp only [hd]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => hZ (c, d)

theorem finrank_copies (m : ℕ) :
    finrank ℂ (PiLp 2 (fun _ : Fin m => V)) = m * finrank ℂ V := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℂ (Fin m → V)), Module.finrank_pi_fintype]
  simp

theorem cor_copies (U : Fin h → V ≃ₗᵢ[ℂ] V) {κ : ℝ} (hh : 0 < h) (hκ : 0 < κ)
    (hG : HasSpectralGap U κ) (m : ℕ) :
    HasSpectralGap (copiesFamily m U) κ ∧
    (∀ W, ∃ Y, IsInvariantUnder (copiesFamily m U) Y ∧
      κ * h * subspaceDistance W Y ≤ 2 * mapDefect (copiesFamily m U) W) ∧
    (∀ X, ∃ Z, IsCommuting (copiesFamily m U) Z ∧
      κ * h * finrank ℂ (LinearMap.range (X - Z)) ≤
        4 * ∑ j, (finrank ℂ (LinearMap.range (commutator (copiesFamily m U j) X)) : ℝ)) ∧
    ∀ W, (∀ Y, IsInvariantUnder (copiesFamily m U) Y →
        m * finrank ℂ V * finrank ℂ ↥(W ⊓ Y) ≤ finrank ℂ W * finrank ℂ Y) →
      κ * h * finrank ℂ W * (((m * finrank ℂ V : ℕ) : ℝ) - finrank ℂ W) ≤
        ((m * finrank ℂ V : ℕ) : ℝ) * mapDefect (copiesFamily m U) W := by
  have hG' := cor_copies_gap hG m
  refine ⟨hG', fun W => ?_, fun X => exists_commuting_rank_le _ hh hκ hG' X, fun W hW => ?_⟩
  · obtain ⟨Y, hY, -, hYd⟩ := (invariant_subspace_approximation _ hh hκ hG' _ ⊤
      (isInvariantUnder_top _) rfl W le_top).2
    exact ⟨Y, hY, hYd⟩
  · have := semistable_mapDefect _ hh hκ hG' W fun Y hY => by
      rw [finrank_copies]
      exact hW Y hY
    rw [finrank_copies] at this
    exact this

end

end P0048
