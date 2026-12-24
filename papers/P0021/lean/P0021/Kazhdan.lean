module

public import P0021.Theorems

@[expose] public section

namespace P0021

open B0080 GroupApproximation KazhdanFixedSpace

theorem isKazhdanPair_finiteIndex {G : Type} [Group G] (H : Subgroup G) [Fintype (G ⧸ H)]
    [DecidableEq H] {Q : Finset G} {ε : ℝ} (hG : IsKazhdanPair.{0, 0} G Q ε) :
    IsKazhdanPair.{0, 0} H
      ((Q ×ˢ Finset.univ).image fun x : G × (G ⧸ H) => cocycle H x.1 x.2) ε := by
  obtain ⟨hε, hQ⟩ := hG
  refine ⟨hε, ?_⟩
  intro E _ _ _ π ξ hξ hnear
  have hn : (0 : ℝ) < Fintype.card (G ⧸ H) := Nat.cast_pos.mpr Fintype.card_pos
  set a : ℝ := (Real.sqrt (Fintype.card (G ⧸ H)))⁻¹ with ha_def
  have ha : (Fintype.card (G ⧸ H) : ℝ) * a ^ 2 = 1 := by
    rw [ha_def, inv_pow, Real.sq_sqrt hn.le]
    field_simp
  let F₀ : PiLp 2 (fun _ : G ⧸ H => E) := WithLp.toLp 2 (fun _ => a • ξ)
  have hF₀ : ‖F₀‖ = 1 := by
    refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [F₀, norm_smul, hξ, mul_one, Real.norm_eq_abs, sq_abs,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_pow]
    exact ha
  have hnear' : ∀ q ∈ Q, ‖inducedRepresentation H π q F₀ - F₀‖ < ε := by
    intro q hq
    have hsq : ‖inducedRepresentation H π q F₀ - F₀‖ ^ 2 < ε ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ c : G ⧸ H,
          ‖(inducedRepresentation H π q F₀ - F₀) c‖ ^ 2 < a ^ 2 * ε ^ 2 := by
        intro c
        have hmem : cocycle H q c ∈
            (Q ×ˢ Finset.univ).image (fun x : G × (G ⧸ H) => cocycle H x.1 x.2) :=
          Finset.mem_image.mpr ⟨(q, c), Finset.mem_product.mpr ⟨hq, Finset.mem_univ _⟩, rfl⟩
        have hlt := hnear _ hmem
        have heq : (inducedRepresentation H π q F₀ - F₀) c =
            a • (π (cocycle H q c) ξ - ξ) := by
          rw [PiLp.sub_apply, inducedRepresentation_apply]
          simp only [F₀, map_smul, smul_sub]
        rw [heq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        have h0 := norm_nonneg (π (cocycle H q c) ξ - ξ)
        have ha2 : 0 < a ^ 2 := by positivity
        have hsq' : ‖π (cocycle H q c) ξ - ξ‖ ^ 2 < ε ^ 2 := by nlinarith
        exact mul_lt_mul_of_pos_left hsq' ha2
      calc ∑ c, ‖(inducedRepresentation H π q F₀ - F₀) c‖ ^ 2
          < ∑ _c : G ⧸ H, a ^ 2 * ε ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hterm c)
        _ = ε ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ha, one_mul]
    have h0 := norm_nonneg (inducedRepresentation H π q F₀ - F₀)
    nlinarith
  obtain ⟨y, hy, hinv⟩ := hQ _ (inducedRepresentation H π) F₀ hF₀ hnear'
  set c₀ : G ⧸ H := ((1 : G) : G ⧸ H) with hc₀
  obtain ⟨s, hs⟩ : ∃ s : G, Quotient.out c₀ = s := ⟨_, rfl⟩
  have hsH : s ∈ H := by
    have h1 : ((s : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
      rw [← hs]
      exact QuotientGroup.out_eq' _
    have h2 := QuotientGroup.eq.mp h1
    rw [mul_one] at h2
    exact inv_mem_iff.mp h2
  have hy0 : y c₀ ≠ 0 := by
    intro h0
    apply hy
    refine PiLp.ext fun c => ?_
    have h1 := congrArg (fun F => F c) (hinv (Quotient.out c))
    simp only [inducedRepresentation_apply] at h1
    have h2 : (Quotient.out c)⁻¹ • c = c₀ := by
      have h3 : ((Quotient.out c : G) : G ⧸ H) = c := QuotientGroup.out_eq' c
      calc (Quotient.out c)⁻¹ • c = (Quotient.out c)⁻¹ • ((Quotient.out c : G) : G ⧸ H) := by
            rw [h3]
        _ = c₀ := by
          show (((Quotient.out c)⁻¹ * Quotient.out c : G) : G ⧸ H) = c₀
          rw [inv_mul_cancel]
    rw [h2, h0, map_zero] at h1
    rw [← h1]
    rfl
  refine ⟨y c₀, hy0, fun h' => ?_⟩
  obtain ⟨h, hh⟩ : ∃ h : G, h = s * h' * s⁻¹ := ⟨_, rfl⟩
  have hhH : h ∈ H := by
    rw [hh]
    exact H.mul_mem (H.mul_mem hsH h'.2) (H.inv_mem hsH)
  have hfix : h⁻¹ • c₀ = c₀ := by
    show ((h⁻¹ * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    apply QuotientGroup.eq.mpr
    simpa using hhH
  have hcoc : cocycle H h c₀ = h' := by
    apply Subtype.ext
    simp only [cocycle, hfix, hs]
    rw [hh]
    group
  have h1 := congrArg (fun F => F c₀) (hinv h)
  simp only [inducedRepresentation_apply] at h1
  rw [hfix, hcoc] at h1
  exact h1

theorem isKazhdanPair_prod {G P : Type} [Group G] [Group P] [Fintype P] [DecidableEq G]
    [DecidableEq P] {Q : Finset G} {ε : ℝ} (hpair : IsKazhdanPair.{0, 0} G Q ε) :
    IsKazhdanPair.{0, 0} (G × P)
      (Q.image (MonoidHom.inl G P) ∪ Finset.univ.image (MonoidHom.inr G P))
      (min (ε / 2) (1 / 4)) := by
  have hε := hpair.1
  refine ⟨lt_min (by linarith) (by norm_num), ?_⟩
  intro E _ _ _ ρ ξ hξ hnear
  set H := (MonoidHom.snd G P).ker
  set a : E := (fixedProjection ρ H ξ : E) with ha_def
  set m : E := subgroupMovingProjection ρ H ξ with hm_def
  have hξam : ξ = a + m := by
    rw [hm_def, ha_def, subgroupMovingProjection_eq_sub_fixedProjection]
    abel
  have hafix : ∀ g : G, ρ (MonoidHom.inl G P g) a = a := fun g =>
    fixedProjection_mem ρ H ξ ⟨MonoidHom.inl G P g, MonoidHom.mem_ker.mpr rfl⟩
  have hnearl : ∀ q ∈ Q, ‖ρ (MonoidHom.inl G P q) ξ - ξ‖ < ε / 2 := fun q hq =>
    (hnear _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))).trans_le
      (min_le_left _ _)
  have hnearr : ∀ c : P, ‖ρ (MonoidHom.inr G P c) ξ - ξ‖ < 1 / 4 := fun c =>
    (hnear _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))).trans_le
      (min_le_right _ _)
  have hm : ‖m‖ < 1 / 2 := by
    by_contra hge
    replace hge := not_lt.mp hge
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hge
      norm_num at hge
    have : CompleteSpace (subgroupMovingSubspace ρ H) :=
      (Submodule.isClosed_orthogonal (fixedSubspace ρ H)).completeSpace_coe
    let ρ' := (subgroupMovingRepresentation ρ H).comp (leftFactor (G := G) (P := P))
    have hno : IsKazhdanPair.HasNoInvariantVectors G ρ' := by
      intro y hy
      refine subgroupMovingRepresentation_hasNoInvariantVectors ρ H y fun x => ?_
      obtain ⟨⟨g, c⟩, hgc⟩ := x
      have hc : c = 1 := MonoidHom.mem_ker.mp hgc
      subst hc
      exact hy g
    obtain ⟨q, hq, hmove⟩ := hpair.exists_moved_mul_norm_of_noInvariant ρ' hno
      ⟨m, subgroupMovingProjection_mem ρ H ξ⟩ fun h0 => hm0 (congrArg Subtype.val h0)
    have e : ρ (MonoidHom.inl G P q) ξ - ξ = ρ (MonoidHom.inl G P q) m - m := by
      rw [hξam, map_add, hafix]
      abel
    have hmove' : ε * ‖m‖ ≤ ‖ρ (MonoidHom.inl G P q) m - m‖ := hmove
    have := hnearl q hq
    rw [e] at this
    nlinarith
  have ha : 1 / 2 < ‖a‖ := by
    have h1 := norm_sub_norm_le ξ m
    rw [hξam, add_sub_cancel_right] at h1
    rw [← hξam, hξ] at h1
    linarith
  have hc : ∀ c : P, ‖ρ (MonoidHom.inr G P c) a - a‖ < 1 / 4 := by
    intro c
    have e : ρ (MonoidHom.inr G P c) a - a =
        (fixedProjection ρ H (ρ (MonoidHom.inr G P c) ξ - ξ) : E) := by
      rw [map_sub, Submodule.coe_sub, fixedProjection_equivariant_of_normal]
    rw [e]
    refine lt_of_le_of_lt ?_ (hnearr c)
    have h2 := norm_sq_fixedProjection_add_movingProjection ρ H (ρ (MonoidHom.inr G P c) ξ - ξ)
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    nlinarith [sq_nonneg ‖subgroupMovingProjection ρ H (ρ (MonoidHom.inr G P c) ξ - ξ)‖]
  set η : E := ∑ c : P, ρ (MonoidHom.inr G P c) a
  have hcard : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have hη : η ≠ 0 := by
    have h1 : ‖η - (Fintype.card P : ℝ) • a‖ ≤ Fintype.card P * (1 / 4) := by
      have e : η - (Fintype.card P : ℝ) • a = ∑ c : P, (ρ (MonoidHom.inr G P c) a - a) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℝ]
      rw [e]
      calc ‖∑ c : P, (ρ (MonoidHom.inr G P c) a - a)‖
          ≤ ∑ c : P, ‖ρ (MonoidHom.inr G P c) a - a‖ := norm_sum_le _ _
        _ ≤ ∑ _c : P, (1 / 4 : ℝ) := Finset.sum_le_sum fun c _ => (hc c).le
        _ = Fintype.card P * (1 / 4) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    intro h0
    rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
    nlinarith
  have hinr : ∀ c' : P, ρ (MonoidHom.inr G P c') η = η := by
    intro c'
    simp only [η, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft c') _ _ fun c => ?_
    rw [← representation_mul_apply, ← map_mul]
    rfl
  have hinl : ∀ g : G, ρ (MonoidHom.inl G P g) η = η := by
    intro g
    simp only [η, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← representation_mul_apply, ((MonoidHom.commute_inl_inr g c).eq),
      representation_mul_apply, hafix]
  refine ⟨η, hη, fun x => ?_⟩
  rw [show x = MonoidHom.inl G P x.1 * MonoidHom.inr G P x.2 from Prod.ext (by simp) (by simp),
    representation_mul_apply, hinr, hinl]

end P0021
