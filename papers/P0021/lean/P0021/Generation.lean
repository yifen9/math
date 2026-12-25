module

public import P0021.Expander
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

namespace P0021

open B0080

noncomputable section

section Coset

variable {G : Type} [Group G] (K : Subgroup G)

theorem memℓp_comp_smul (g : G) (f : lp (fun _ : G ⧸ K => ℂ) 2) :
    Memℓp (fun c : G ⧸ K => f (g⁻¹ • c)) 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  exact (memℓp_gen_iff hp).mpr
    ((MulAction.toPerm g⁻¹).summable_iff.mpr ((memℓp_gen_iff hp).mp (lp.memℓp f)))

def lpAction (g : G) (f : lp (fun _ : G ⧸ K => ℂ) 2) : lp (fun _ : G ⧸ K => ℂ) 2 :=
  ⟨fun c => f (g⁻¹ • c), memℓp_comp_smul K g f⟩

theorem lpAction_apply (g : G) (f : lp (fun _ : G ⧸ K => ℂ) 2) (c : G ⧸ K) :
    lpAction K g f c = f (g⁻¹ • c) :=
  rfl

theorem lpAction_mul (g₁ g₂ : G) (f : lp (fun _ : G ⧸ K => ℂ) 2) :
    lpAction K (g₁ * g₂) f = lpAction K g₁ (lpAction K g₂ f) := by
  refine lp.ext (funext fun c => ?_)
  rw [lpAction_apply, lpAction_apply, lpAction_apply, mul_inv_rev, mul_smul]

theorem lpAction_one (f : lp (fun _ : G ⧸ K => ℂ) 2) : lpAction K 1 f = f := by
  refine lp.ext (funext fun c => ?_)
  rw [lpAction_apply, inv_one, one_smul]

theorem lpAction_add (g : G) (f f' : lp (fun _ : G ⧸ K => ℂ) 2) :
    lpAction K g (f + f') = lpAction K g f + lpAction K g f' := by
  refine lp.ext (funext fun c => ?_)
  simp only [lpAction_apply, lp.coeFn_add, Pi.add_apply]

theorem lpAction_smul (g : G) (r : ℂ) (f : lp (fun _ : G ⧸ K => ℂ) 2) :
    lpAction K g (r • f) = r • lpAction K g f := by
  refine lp.ext (funext fun c => ?_)
  simp only [lpAction_apply, lp.coeFn_smul, Pi.smul_apply]

theorem norm_lpAction (g : G) (f : lp (fun _ : G ⧸ K => ℂ) 2) : ‖lpAction K g f‖ = ‖f‖ := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  congr 1
  exact (MulAction.toPerm g⁻¹).tsum_eq (fun c => ‖f c‖ ^ (2 : ENNReal).toReal)

def lpRepresentation :
    G →* (lp (fun _ : G ⧸ K => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : G ⧸ K => ℂ) 2) where
  toFun g :=
    { toFun := lpAction K g
      invFun := lpAction K g⁻¹
      left_inv := fun F => by rw [← lpAction_mul, inv_mul_cancel, lpAction_one]
      right_inv := fun F => by rw [← lpAction_mul, mul_inv_cancel, lpAction_one]
      map_add' := lpAction_add K g
      map_smul' := lpAction_smul K g
      norm_map' := norm_lpAction K g }
  map_one' := LinearIsometryEquiv.ext fun F => lpAction_one K F
  map_mul' g₁ g₂ := LinearIsometryEquiv.ext fun F => lpAction_mul K g₁ g₂ F

theorem lpRepresentation_apply (g : G) (F : lp (fun _ : G ⧸ K => ℂ) 2) (c : G ⧸ K) :
    lpRepresentation K g F c = F (g⁻¹ • c) :=
  rfl

theorem smul_mk_one (a : G) : a • ((1 : G) : G ⧸ K) = (a : G ⧸ K) := by
  show ((a * 1 : G) : G ⧸ K) = _
  rw [mul_one]

theorem inv_smul_eq_mk_one {q : G} (hq : q ∈ K) (c : G ⧸ K) :
    q⁻¹ • c = ((1 : G) : G ⧸ K) ↔ c = ((1 : G) : G ⧸ K) := by
  rw [inv_smul_eq_iff, smul_mk_one]
  have h : (q : G ⧸ K) = ((1 : G) : G ⧸ K) :=
    QuotientGroup.eq.mpr (by simpa using K.inv_mem hq)
  rw [h]

theorem lp_eq_zero_of_invariant [Infinite (G ⧸ K)] (η : lp (fun _ : G ⧸ K => ℂ) 2)
    (hinv : ∀ g, lpRepresentation K g η = η) : η = 0 := by
  have hconst : ∀ c : G ⧸ K, η c = η ((1 : G) : G ⧸ K) := by
    intro c
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    have h1 : lpRepresentation K a⁻¹ η ((1 : G) : G ⧸ K) = η ((1 : G) : G ⧸ K) := by
      rw [hinv a⁻¹]
    rw [lpRepresentation_apply, inv_inv, smul_mk_one] at h1
    exact h1
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hs : Summable fun _ : G ⧸ K => ‖η ((1 : G) : G ⧸ K)‖ ^ (2 : ENNReal).toReal :=
    ((memℓp_gen_iff hp).mp (lp.memℓp η)).congr fun c => by rw [hconst c]
  have h0 := (summable_const_iff _).mp hs
  have h00 : η ((1 : G) : G ⧸ K) = 0 :=
    norm_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).mp h0).1
  refine lp.ext (funext fun c => ?_)
  rw [hconst c, h00, lp.coeFn_zero, Pi.zero_apply]

end Coset

theorem false_of_fixed {G : Type} [Group G] {Q : Finset G} {κ : ℝ} (hκ : 0 < κ)
    (hQ : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H), ‖ξ‖ = 1 → (∀ q ∈ Q, ‖π q ξ - ξ‖ < κ) →
        ∃ η : H, η ≠ 0 ∧ ∀ g, π g η = η)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H ≃ₗᵢ[ℂ] H)) (hno : ∀ η : H, (∀ g, π g η = η) → η = 0) (v : H) (hv : v ≠ 0)
    (hfix : ∀ q ∈ Q, π q v = v) : False := by
  obtain ⟨q, hq, h⟩ := exists_moved_of_noInvariant hQ π hno v hv
  rw [hfix q hq, sub_self, norm_zero] at h
  exact absurd h (not_le.mpr (mul_pos hκ (norm_pos_iff.mpr hv)))

theorem closure_eq_top_of_kazhdan {G : Type} [Group G] {Q : Finset G} {κ : ℝ} (hκ : 0 < κ)
    (hQ : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H), ‖ξ‖ = 1 → (∀ q ∈ Q, ‖π q ξ - ξ‖ < κ) →
        ∃ η : H, η ≠ 0 ∧ ∀ g, π g η = η) :
    Subgroup.closure (Q : Set G) = ⊤ := by
  classical
  by_contra hne
  have hQK : ∀ q ∈ Q, q ∈ Subgroup.closure (Q : Set G) := fun q hq => Subgroup.subset_closure hq
  rcases finite_or_infinite (G ⧸ Subgroup.closure (Q : Set G)) with hfin | hinf
  · let _ : Fintype (G ⧸ Subgroup.closure (Q : Set G)) := Fintype.ofFinite _
    have : CompleteSpace (meanZero (Subgroup.closure (Q : Set G))) :=
      FiniteDimensional.completeSpace ℂ _
    obtain ⟨c₀, hc₀⟩ : ∃ c : G ⧸ Subgroup.closure (Q : Set G),
        c ≠ ((1 : G) : G ⧸ Subgroup.closure (Q : Set G)) := by
      by_contra h
      apply hne
      refine eq_top_iff.mpr fun g _ => ?_
      have h2 := QuotientGroup.eq.mp
        (not_not.mp (not_exists.mp h (g : G ⧸ Subgroup.closure (Q : Set G))))
      simpa using (Subgroup.closure (Q : Set G)).inv_mem h2
    have hn : (Fintype.card (G ⧸ Subgroup.closure (Q : Set G)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let F : PiLp 2 (fun _ : G ⧸ Subgroup.closure (Q : Set G) => ℂ) := WithLp.toLp 2 (fun c =>
      (if c = ((1 : G) : G ⧸ Subgroup.closure (Q : Set G)) then 1 else 0) -
        (Fintype.card (G ⧸ Subgroup.closure (Q : Set G)) : ℂ)⁻¹)
    have hFapp : ∀ c, F c = (if c = ((1 : G) : G ⧸ Subgroup.closure (Q : Set G)) then 1 else 0) -
        (Fintype.card (G ⧸ Subgroup.closure (Q : Set G)) : ℂ)⁻¹ := fun c => rfl
    have hF : F ∈ meanZero (Subgroup.closure (Q : Set G)) := by
      rw [mem_meanZero]
      simp only [hFapp, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn, sub_self]
    have hv : (⟨F, hF⟩ : meanZero (Subgroup.closure (Q : Set G))) ≠ 0 := by
      intro h
      have h1 : F c₀ = 0 :=
        congrArg (fun x : meanZero (Subgroup.closure (Q : Set G)) =>
          (x : PiLp 2 (fun _ : G ⧸ Subgroup.closure (Q : Set G) => ℂ)) c₀) h
      have h2 : (if c₀ = ((1 : G) : G ⧸ Subgroup.closure (Q : Set G)) then (1 : ℂ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h => absurd h hc₀
      rw [hFapp, h2, zero_sub, neg_eq_zero, inv_eq_zero] at h1
      exact hn h1
    refine false_of_fixed hκ hQ (meanZeroRepresentation (Subgroup.closure (Q : Set G)))
      (eq_zero_of_invariant (Subgroup.closure (Q : Set G)))
      (⟨F, hF⟩ : meanZero (Subgroup.closure (Q : Set G))) hv fun q hq => ?_
    apply Subtype.ext
    refine PiLp.ext fun c => ?_
    show F (q⁻¹ • c) = F c
    simp only [hFapp, inv_smul_eq_mk_one _ (hQK q hq) c]
  · refine false_of_fixed hκ hQ (lpRepresentation (Subgroup.closure (Q : Set G)))
      (lp_eq_zero_of_invariant (Subgroup.closure (Q : Set G)))
      (lp.single 2 ((1 : G) : G ⧸ Subgroup.closure (Q : Set G)) (1 : ℂ)) ?_ fun q hq => ?_
    · intro h
      have h1 := congrArg (fun F : lp (fun _ : G ⧸ Subgroup.closure (Q : Set G) => ℂ) 2 =>
        F ((1 : G) : G ⧸ Subgroup.closure (Q : Set G))) h
      simp at h1
    · refine lp.ext (funext fun c => ?_)
      simp only [lpRepresentation_apply, lp.coeFn_single, Pi.single_apply,
        inv_smul_eq_mk_one _ (hQK q hq) c]

theorem closure_eq_top_of_hasPropertyT {G : Type} [Group G] (hT : HasPropertyT G) :
    ∃ (Q : Finset G) (κ : ℝ), 0 < κ ∧ Subgroup.closure (Q : Set G) = ⊤ ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H), ‖ξ‖ = 1 → (∀ q ∈ Q, ‖π q ξ - ξ‖ < κ) →
          ∃ η : H, η ≠ 0 ∧ ∀ g, π g η = η := by
  obtain ⟨Q, κ, hκ, hQ⟩ := hT
  exact ⟨Q, κ, hκ, closure_eq_top_of_kazhdan hκ hQ, hQ⟩

end

end P0021
