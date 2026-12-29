module

public import P0055.Theorems

public section

namespace P0055

open B0169

section

open Module LinearMap

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem eq_sum_of_mul_eq_four {B : Submodule K (W →ₗ[K] W →ₗ[K] K)} (hB : HasSlopeGT B 4) {b : ℕ}
    (β : Fin b → (W →ₗ[K] W →ₗ[K] K)) (hβB : ∀ i, β i ∈ B) (hβ : LinearIndependent K β)
    (c : W →ₗ[K] W →ₗ[K] K) (ℓ : Dual K W) (z₀ : W) (hz₀ : ℓ z₀ = 1)
    (m : Fin 3 → Fin b → Dual K W)
    (h : ∀ y₀ y₁ y₂, c y₀ y₁ * ℓ y₂ = ∑ i, β i y₁ y₂ * m 0 i y₀ + ∑ i, β i y₀ y₂ * m 1 i y₁ +
      ∑ i, β i y₀ y₁ * m 2 i y₂) :
    c = ∑ i, m 2 i z₀ • β i := by
  have ha : ∀ x, finrank K (range (∑ i, m 0 i x • β i)) ≤
      finrank K (range (LinearMap.pi (m 2))) + finrank K (range (LinearMap.pi (m 1))) + 1 := by
    intro x
    have e : ∑ i, m 0 i x • β i = (∑ i, m 0 i x • β i - (c x).smulRight ℓ) +
      (c x).smulRight ℓ := by abel
    rw [e]
    refine (finrank_range_add_le_add _ _).trans (Nat.add_le_add ?_
      (finrank_range_smulRight_le _ _))
    refine finrank_range_le_of_apply_eq _ (m 2) (m 1) (fun u i => -β i x u)
      (fun v i => -β i x v) fun u v => ?_
    have e₁ := h x u v
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      smulRight_apply, neg_mul, Finset.sum_neg_distrib]
    simp only [mul_comm (m 0 _ x)]
    linear_combination -e₁
  have hb : ∀ w, finrank K (range (∑ i, m 1 i w • β i)) ≤
      finrank K (range (LinearMap.pi (m 2))) + finrank K (range (LinearMap.pi (m 0))) + 1 := by
    intro w
    have e : ∑ i, m 1 i w • β i = (∑ i, m 1 i w • β i - (c.flip w).smulRight ℓ) +
      (c.flip w).smulRight ℓ := by abel
    rw [e]
    refine (finrank_range_add_le_add _ _).trans (Nat.add_le_add ?_
      (finrank_range_smulRight_le _ _))
    refine finrank_range_le_of_apply_eq _ (m 2) (m 0) (fun u i => -β i u w)
      (fun v i => -β i w v) fun u v => ?_
    have e₁ := h u w v
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      smulRight_apply, neg_mul, Finset.sum_neg_distrib, LinearMap.flip_apply]
    simp only [mul_comm (m 1 _ w)]
    linear_combination -e₁
  let m₂ : Fin b → Dual K W := fun i => m 2 i - m 2 i z₀ • ℓ
  have hm₂ : ∀ i z, m₂ i z = m 2 i (z - ℓ z • z₀) := by
    intro i z
    simp only [m₂, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_sub, map_smul]
    ring
  have hc : ∀ z, finrank K (range (∑ i, m₂ i z • β i)) ≤
      finrank K (range (LinearMap.pi (m 1))) + finrank K (range (LinearMap.pi (m 0))) := by
    intro z
    have hz' : ℓ (z - ℓ z • z₀) = 0 := by simp [hz₀]
    refine finrank_range_le_of_apply_eq _ (m 1) (m 0) (fun u i => -β i u (z - ℓ z • z₀))
      (fun v i => -β i v (z - ℓ z • z₀)) fun u v => ?_
    have e₁ := h u v (z - ℓ z • z₀)
    rw [hz', mul_zero] at e₁
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, neg_mul,
      Finset.sum_neg_distrib, hm₂]
    simp only [mul_comm (m 2 _ (z - ℓ z • z₀))]
    linear_combination -e₁
  have hd : finrank K (range (LinearMap.pi (m 2))) ≤ finrank K (range (LinearMap.pi m₂)) + 1 := by
    have e : LinearMap.pi (m 2) = LinearMap.pi m₂ + ℓ.smulRight (fun i => m 2 i z₀) := by
      ext v i
      simp only [LinearMap.pi_apply, LinearMap.add_apply, Pi.add_apply, smulRight_apply,
        Pi.smul_apply, smul_eq_mul, m₂, LinearMap.sub_apply, LinearMap.smul_apply]
      ring
    rw [e]
    exact (finrank_range_add_le_add _ _).trans (Nat.add_le_add_left
      (finrank_range_smulRight_le _ _) _)
  rcases finrank_range_pi_eq_zero_or_lt hB β hβB hβ (m 0) _ ha with ha' | ha' <;>
  rcases finrank_range_pi_eq_zero_or_lt hB β hβB hβ (m 1) _ hb with hb' | hb' <;>
  rcases finrank_range_pi_eq_zero_or_lt hB β hβB hβ m₂ _ hc with hc' | hc'
  all_goals
    have h0 : m 0 = 0 := eq_zero_of_finrank_range_pi_eq_zero (by omega)
    have h1 : m 1 = 0 := eq_zero_of_finrank_range_pi_eq_zero (by omega)
    ext y₀ y₁
    have e₁ := h y₀ y₁ z₀
    simp only [h0, h1, Pi.zero_apply, LinearMap.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_add, hz₀, mul_one] at e₁
    simp only [e₁, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end

section

open Module Finset

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {b : ℕ} [FiniteDimensional F W]
  {B : Submodule F (W →ₗ[F] W →ₗ[F] F)} {β : Fin b → W →ₗ[F] W →ₗ[F] F}

theorem mem_of_quartic_sum_eq_zero_four (hB : HasSlopeGT B 4) (hβB : ∀ i, β i ∈ B)
    (hβ : LinearIndependent F β)
    (hsyz : ∀ G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F, (∀ h, pairExpansion β G h = 0) →
      ∀ j i, G j i ∈ LinearMap.range (pairSum β))
    (c : Fin 10 → Fin b → W →ₗ[F] W →ₗ[F] F)
    (hc : ∀ h : Fin 5 → W, ∑ j, ∑ i, (if pairSecond j = 4 then 0 else
      β i (h (pairFirst j)) (h (pairSecond j)) *
        c j i (h (pairComplement j 0)) (h (pairComplement j 1))) = 0)
    (j : Fin 10) (hj : pairSecond j ≠ 4) (i : Fin b) : c j i ∈ B := by
  by_cases hW : ∃ z₀ : W, z₀ ≠ 0
  · obtain ⟨z₀, hz₀⟩ := hW
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one F hz₀
    let G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F := fun j i =>
      if pairSecond j = 4 then 0 else pairTerm (c j i) ℓ 2
    have hG : ∀ h, pairExpansion β G h = 0 := by
      intro h
      have e : pairExpansion β G h = (∑ j, ∑ i, (if pairSecond j = 4 then 0 else
          β i (h (pairFirst j)) (h (pairSecond j)) *
            c j i (h (pairComplement j 0)) (h (pairComplement j 1)))) * ℓ (h 4) := by
        unfold pairExpansion
        rw [sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        by_cases hj : pairSecond j = 4
        · simp [G, hj]
        · simp only [G, hj, ↓reduceIte, pairTerm_apply, Function.comp_apply]
          rw [(by decide : pairFst 2 = 0), (by decide : pairSnd 2 = 1),
            pairComplement_two_eq j hj]
          ring
      rw [e, hc h, zero_mul]
    obtain ⟨m, hm⟩ := hsyz G hG j i
    have hm' : pairSum β m = pairTerm (c j i) ℓ 2 := by
      rw [hm]
      simp [G, hj]
    have key := eq_sum_of_mul_eq_four hB β hβB hβ (c j i) ℓ z₀ hℓ m fun y₀ y₁ y₂ => by
      have e := congrArg (fun f => f ![y₀, y₁, y₂]) hm'
      simp only [pairSum_apply, pairTerm_apply, Fin.sum_univ_three, pairFst, pairSnd] at e
      simpa using e.symm
    rw [key]
    exact B.sum_mem fun i _ => B.smul_mem _ (hβB i)
  · push Not at hW
    have e : c j i = 0 := by
      ext u v
      rw [hW u]
      simp
    rw [e]
    exact B.zero_mem

theorem eq_zero_of_matchingExpansion_eq_zero_four (hB : HasSlopeGT B 4) (hβB : ∀ i, β i ∈ B)
    (hβ : LinearIndependent F β)
    (hsyz : ∀ G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F, (∀ h, pairExpansion β G h = 0) →
      ∀ j i, G j i ∈ LinearMap.range (pairSum β))
    (y : Fin 15 → Fin b → Fin b → Dual F W) (hy : ∀ h, matchingExpansion β y h = 0) :
    y = 0 := by
  have hq : ∀ z j, pairSecond j ≠ 4 → ∀ i, quarticForm β y z j i ∈ B := fun z =>
    mem_of_quartic_sum_eq_zero_four hB hβB hβ hsyz (quarticForm β y z) fun h => by
      rw [quarticForm_sum, hy]
  have hlin : ∀ j, pairSecond j ≠ 4 → ∀ i, quarticCoefficient y (firstMatching j) i = 0 ∧
      quarticCoefficient y (secondMatching j) i = 0 := by
    intro j hj i
    refine eq_zero_of_forall_exists_mem (hB.mono (by norm_num)) β hβB hβ _ _ fun z => ?_
    have hQ : (∑ x, (if quarticPair x = j ∧ matchingPoint x = 4 then
        ∑ l, y x i l z • β l else 0)) ∈ B := by
      refine B.sum_mem fun x _ => ?_
      split_ifs
      · exact B.sum_mem fun l _ => B.smul_mem _ (hβB l)
      · exact B.zero_mem
    have hγ := sub_mem_of_mem_of_mem (hq z j hj i) hQ
    refine ⟨_, hγ, fun u w => ?_⟩
    · fin_cases j <;>
        first
          | exact absurd (by decide) hj
          | (rw [quarticForm, Finset.sum_filter]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero];
              simp [quarticPair, linearPair, quarticContribution, quarticCoefficient,
                firstMatching, secondMatching, matchingFirst, matchingSecond, matchingPoint,
                pairFirst, pairSecond, pairComplement, LinearMap.sum_apply])
  have hmid : ∀ x, matchingPoint x ≠ 4 → y x = 0 := by
    intro x hx
    have hq0 : ∀ i, quarticCoefficient y x i = 0 := fun i => by
      rcases matching_of_matchingPoint_ne x hx with e | e
      · have := (hlin _ (pairSecond_quarticPair x) i).1
        rwa [e] at this
      · have := (hlin _ (pairSecond_quarticPair x) i).2
        rwa [e] at this
    funext a c
    by_cases hx4 : pairSecond (matchingFirst x) = 4
    · have := congrFun (hq0 c) a
      simpa [quarticCoefficient, hx4] using this
    · have := congrFun (hq0 a) c
      simpa [quarticCoefficient, hx4] using this
  have hfour : ∀ z w, (∀ k, ∑ l, y 0 k l z • (β l).flip w = 0) ∧
      (∀ k, ∑ l, y 1 k l z • (β l).flip w = 0) ∧ (∀ l, ∑ k, y 2 k l z • (β k).flip w = 0) := by
    intro z w
    let ℓ₃ : Fin b → Dual F W := fun k => ∑ l, y 0 k l z • (β l).flip w
    let ℓ₂ : Fin b → Dual F W := fun k => ∑ l, y 1 k l z • (β l).flip w
    let ℓ₁ : Fin b → Dual F W := fun l => ∑ k, y 2 k l z • (β k).flip w
    have hrel : ∀ a a' c, ∑ i, (β i a a' * ℓ₃ i c + β i a c * ℓ₂ i a' + β i a' c * ℓ₁ i a) = 0 := by
      intro a a' c
      have e := hy ![a, a', c, w, z]
      rw [matchingExpansion_eq_of_eq_zero β y hmid] at e
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at e
      rw [← e]
      simp only [ℓ₁, ℓ₂, ℓ₃, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.flip_apply, mul_sum, sum_add_distrib]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      · rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    obtain ⟨h₁, h₂, h₃⟩ := eq_zero_of_sum_eq_zero (hB.mono (show 2 ≤ 4 by norm_num)) le_rfl β
      hβB hβ ℓ₁ ℓ₂ ℓ₃ hrel
    exact ⟨fun k => congrFun h₃ k, fun k => congrFun h₂ k, fun l => congrFun h₁ l⟩
  funext x
  by_cases hx : matchingPoint x = 4
  · funext k l
    ext z
    simp only [Pi.zero_apply, LinearMap.zero_apply]
    rcases matchingPoint_eq_four x hx with rfl | rfl | rfl
    · exact congrFun (eq_zero_of_forall_sum_flip β hβ (fun l => y 0 k l z)
        fun w => (hfour z w).1 k) l
    · exact congrFun (eq_zero_of_forall_sum_flip β hβ (fun l => y 1 k l z)
        fun w => (hfour z w).2.1 k) l
    · exact congrFun (eq_zero_of_forall_sum_flip β hβ (fun k => y 2 k l z)
        fun w => (hfour z w).2.2 l) k
  · exact hmid x hx

theorem freeCoordinates_of_firstSyzygies_four (hB : HasSlopeGT B 4) (hβB : ∀ i, β i ∈ B)
    (hβ : LinearIndependent F β)
    (hsyz : ∀ G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F, (∀ h, pairExpansion β G h = 0) →
      ∀ j i, G j i ∈ LinearMap.range (pairSum β)) :
    FreeCoordinates β :=
  ⟨fun G y hGy => mem_range_of_pairExpansion_eq hsyz G y hGy,
    fun y hy => eq_zero_of_matchingExpansion_eq_zero_four hB hβB hβ hsyz y hy⟩

end

end P0055
