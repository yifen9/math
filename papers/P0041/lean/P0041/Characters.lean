module

public import B0120

public section

namespace P0041

open Module B0120

theorem finrank_range_smul_id_fin_one {K : Type*} [Field K] [DecidableEq K] (s : K) :
    finrank K ↥(LinearMap.range (s • (LinearMap.id : (Fin 1 → K) →ₗ[K] Fin 1 → K))) =
      if s = 0 then 0 else 1 := by
  split_ifs with hs
  · exact finrank_range_smul_id_of_eq K 1 hs
  · exact finrank_range_smul_id_of_ne K 1 hs

theorem one_le_ncRank_smul_id {K ι : Type*} [Field K] (a : ι → K) (ha : a ≠ 0) :
    1 ≤ ncRank fun i => a i • (LinearMap.id : (Fin 1 → K) →ₗ[K] Fin 1 → K) := by
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := Function.ne_iff.1 ha
  refine le_ncRank _ fun U => ?_
  have hU : U ≤ ⨆ i, U.map (a i • (LinearMap.id : (Fin 1 → K) →ₗ[K] Fin 1 → K)) := by
    have e : U.map (a j • (LinearMap.id : (Fin 1 → K) →ₗ[K] Fin 1 → K)) = U := by
      rw [Submodule.map_smul _ _ _ hj, Submodule.map_id]
    calc U = U.map (a j • (LinearMap.id : (Fin 1 → K) →ₗ[K] Fin 1 → K)) := e.symm
      _ ≤ _ := le_iSup (fun i => U.map (a i • (LinearMap.id : (Fin 1 → K) →ₗ[K] Fin 1 → K))) j
  have h3 := Submodule.finrank_mono hU
  have h4 := Submodule.finrank_le U
  rw [Module.finrank_fin_fun] at h4 ⊢
  omega

theorem sum_ite_eq_card_filter {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] (f : ι → K) :
    (∑ i, if f i = 0 then 0 else 1) = (Finset.univ.filter fun i => f i ≠ 0).card := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : f i = 0 <;> simp [h]

theorem cor_scalar {K G ι : Type} [Field K] [DecidableEq K] [Group G] [Fintype G] [Fintype ι]
    (χ : ι → G →* Kˣ) (hχ : Function.Injective χ) (a : ι → K) (ha : a ≠ 0) :
    Fintype.card G ≤ (Finset.univ.filter fun i => a i ≠ 0).card *
      (Finset.univ.filter fun t => ∑ i, (χ i t : K) * a i ≠ 0).card := by
  have h := rankUncertaintyCharactersBound K (Fin 1 → K) (Fin 1 → K) G ι χ hχ
    (fun i => a i • LinearMap.id)
  simp only [finrank_range_smul_id_fin_one, sum_ite_eq_card_filter] at h
  have hν := one_le_ncRank_smul_id a ha
  calc Fintype.card G ≤ Fintype.card G * ncRank (fun i => a i • (LinearMap.id :
        (Fin 1 → K) →ₗ[K] Fin 1 → K)) ^ 2 :=
        Nat.le_mul_of_pos_right _ (pow_pos hν 2)
    _ ≤ _ := h
    _ = _ := by
      congr 1
      rw [← sum_ite_eq_card_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      have e : ∑ i, ((χ i t : Kˣ) : K) • a i • (LinearMap.id : (Fin 1 → K) →ₗ[K] Fin 1 → K) =
          (∑ i, ((χ i t : Kˣ) : K) * a i) • LinearMap.id := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _
      rw [e, finrank_range_smul_id_fin_one]

theorem cor_gauss_scalar {F K : Type} [Field F] [Fintype F] [Field K] [DecidableEq K]
    [Fintype (MulChar F K)] (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (hcard : Fintype.card (MulChar F K) = Fintype.card F - 1) (a : MulChar F K → K)
    (ha : a ≠ 0) :
    ((Fintype.card F : ℝ) - 1) ^ 2 ≤ Fintype.card F *
      ((Finset.univ.filter fun γ => a γ ≠ 0).card : ℝ) *
        ((Finset.univ.filter fun t => ∑ γ, gaussSum (t * γ) ψ * a γ ≠ 0).card : ℝ) := by
  have h := gaussCirculantRankBound F K (Fin 1 → K) (Fin 1 → K) ψ hψ hcard
    (fun γ => a γ • LinearMap.id)
  simp only [finrank_range_smul_id_fin_one] at h
  rw [← Nat.cast_sum, sum_ite_eq_card_filter, ← Nat.cast_sum] at h
  have hν : (1 : ℝ) ≤ (ncRank (fun γ => a γ • (LinearMap.id :
      (Fin 1 → K) →ₗ[K] Fin 1 → K)) : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast one_le_ncRank_smul_id a ha)
  calc ((Fintype.card F : ℝ) - 1) ^ 2 ≤ ((Fintype.card F : ℝ) - 1) ^ 2 *
        (ncRank (fun γ => a γ • (LinearMap.id : (Fin 1 → K) →ₗ[K] Fin 1 → K)) : ℝ) ^ 2 :=
        le_mul_of_one_le_right (sq_nonneg _) hν
    _ ≤ _ := h
    _ = _ := by
      congr 2
      rw [← sum_ite_eq_card_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      have e : ∑ γ, gaussSum (t * γ) ψ • a γ • (LinearMap.id : (Fin 1 → K) →ₗ[K] Fin 1 → K) =
          (∑ γ, gaussSum (t * γ) ψ * a γ) • LinearMap.id := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun γ _ => smul_smul _ _ _
      rw [e, finrank_range_smul_id_fin_one]

theorem finrank_range_le_ncRank {K X Y ι : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (M : ι → X →ₗ[K] Y) (i : ι) : finrank K ↥(LinearMap.range (M i)) ≤ ncRank M := by
  refine le_ncRank M fun U => ?_
  have h1 := finrank_map_add_finrank_inf_ker (M i) U
  have h2 : finrank K ↥(U ⊓ LinearMap.ker (M i)) ≤ finrank K ↥(LinearMap.ker (M i)) :=
    Submodule.finrank_mono inf_le_right
  have h3 := LinearMap.finrank_range_add_finrank_ker (M i)
  have h4 : finrank K ↥(U.map (M i)) ≤ finrank K ↥(⨆ j, U.map (M j)) :=
    Submodule.finrank_mono (le_iSup (fun j => U.map (M j)) i)
  have h5 := Submodule.finrank_le U
  omega

theorem ncRank_eq_of_forall_eq {K X Y ι : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] [Nonempty ι]
    (M : ι → X →ₗ[K] Y) (f : X →ₗ[K] Y) (h : ∀ i, M i = f) :
    ncRank M = finrank K ↥(LinearMap.range f) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine le_antisymm ((ncRank_le_finrank_iSup M).trans (le_of_eq ?_)) ?_
  · rw [show (⨆ i, LinearMap.range (M i)) = LinearMap.range f by simp only [h, iSup_const]]
  · have := finrank_range_le_ncRank M i
    rwa [h i] at this

theorem gauss_two {F K X Y : Type*} [Field F] [Fintype F] [Field K] [AddCommGroup X]
    [Module K X] [FiniteDimensional K X] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [Fintype (MulChar F K)] (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (hcard : Fintype.card (MulChar F K) = 1) (M : MulChar F K → X →ₗ[K] Y) :
    ncRank M ^ 2 = (∑ γ, finrank K ↥(LinearMap.range (M γ))) *
      ∑ t, finrank K ↥(LinearMap.range (∑ γ, gaussSum (t * γ) ψ • M γ)) := by
  have h1 : ∀ γ : MulChar F K, γ = 1 := fun γ => Fintype.card_le_one_iff.1 hcard.le γ 1
  have hs : ∀ f : MulChar F K → ℕ, ∑ γ, f γ = f 1 := fun f =>
    Finset.sum_eq_single 1 (fun γ _ hγ => absurd (h1 γ) hγ)
      (fun h => absurd (Finset.mem_univ 1) h)
  have hsum : ∀ t : MulChar F K, ∑ γ, gaussSum (t * γ) ψ • M γ = -M 1 := fun t => by
    rw [Finset.sum_eq_single 1 (fun γ _ hγ => absurd (h1 γ) hγ)
      (fun h => absurd (Finset.mem_univ 1) h), h1 t, mul_one, gaussSum_one_left hψ,
      neg_one_smul]
  have hν : ncRank M = finrank K ↥(LinearMap.range (M 1)) :=
    ncRank_eq_of_forall_eq M (M 1) fun γ => by rw [h1 γ]
  have hr : ∀ t : MulChar F K, finrank K ↥(LinearMap.range (∑ γ, gaussSum (t * γ) ψ • M γ)) =
      finrank K ↥(LinearMap.range (M 1)) := fun t => by rw [hsum t, LinearMap.range_neg]
  rw [Finset.sum_congr rfl fun t _ => hr t, hs, hs, hν, sq]

theorem natCast_card_ne_zero_of_addChar {F K : Type*} [Field F] [Fintype F] [Field K]
    (ψ : AddChar F K) (hψ : ψ ≠ 1) : (Fintype.card F : K) ≠ 0 := by
  intro hq
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  obtain ⟨n, -, hcard⟩ := FiniteField.card F (ringChar F)
  rw [hcard, Nat.cast_pow, pow_eq_zero_iff n.ne_zero] at hq
  have : CharP K (ringChar F) := (CharP.charP_iff_prime_eq_zero hp).2 hq
  refine hψ (DFunLike.ext _ _ fun x => ?_)
  have hpow : ψ x ^ ringChar F = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
      AddChar.map_zero_eq_one]
  have h : (ψ x - 1) ^ ringChar F = 0 := by rw [sub_pow_char, one_pow, hpow, sub_self]
  rw [pow_eq_zero_iff hp.ne_zero, sub_eq_zero] at h
  rw [h, _root_.one_apply]

theorem gaussSum_ne_zero {F K : Type*} [Field F] [Fintype F] [Field K] (ψ : AddChar F K)
    (hψ : ψ ≠ 1) (χ : MulChar F K) : gaussSum χ ψ ≠ 0 := by
  by_cases hχ : χ = 1
  · rw [hχ, gaussSum_one_left hψ]
    exact neg_ne_zero.2 one_ne_zero
  · intro h
    have e := gaussSum_mul_gaussSum_eq_card hχ (AddChar.IsPrimitive.of_ne_one hψ)
    rw [h, zero_mul] at e
    exact natCast_card_ne_zero_of_addChar ψ hψ e.symm

theorem cor_gauss_scalar_nat {F K : Type} [Field F] [Fintype F] [Field K] [DecidableEq K]
    [Fintype (MulChar F K)] (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (hcard : Fintype.card (MulChar F K) = Fintype.card F - 1) (a : MulChar F K → K)
    (ha : a ≠ 0) :
    Fintype.card F - 1 ≤ (Finset.univ.filter fun γ => a γ ≠ 0).card *
      (Finset.univ.filter fun t => ∑ γ, gaussSum (t * γ) ψ * a γ ≠ 0).card := by
  have h := cor_gauss_scalar ψ hψ hcard a ha
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card F = r + 1 := ⟨Fintype.card F - 1, by
    have := Fintype.card_pos (α := F)
    omega⟩
  rw [hr, Nat.add_sub_cancel]
  rw [hr] at h
  push_cast at h
  have hN : (r : ℝ) ^ 2 ≤ ((r : ℝ) + 1) *
      (((Finset.univ.filter fun γ => a γ ≠ 0).card : ℝ) *
        ((Finset.univ.filter fun t => ∑ γ, gaussSum (t * γ) ψ * a γ ≠ 0).card : ℝ)) := by
    linarith
  have hN' : r ^ 2 ≤ (r + 1) * ((Finset.univ.filter fun γ => a γ ≠ 0).card *
      (Finset.univ.filter fun t => ∑ γ, gaussSum (t * γ) ψ * a γ ≠ 0).card) := by
    exact_mod_cast hN
  by_contra hlt
  have hlt' := Nat.mul_le_mul_left (r + 1) (Nat.succ_le_of_lt (not_le.1 hlt))
  nlinarith

theorem cor_gauss_scalar_eq {F K : Type} [Field F] [Fintype F] [Field K] [DecidableEq K]
    [Fintype (MulChar F K)] [DecidableEq (MulChar F K)] (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (hcard : Fintype.card (MulChar F K) = Fintype.card F - 1) (γ₀ : MulChar F K) :
    (Finset.univ.filter fun γ => (if γ = γ₀ then (1 : K) else 0) ≠ 0).card = 1 ∧
    (Finset.univ.filter fun t =>
      ∑ γ, gaussSum (t * γ) ψ * (if γ = γ₀ then (1 : K) else 0) ≠ 0).card =
        Fintype.card F - 1 ∧
    Fintype.card F - 1 =
      (Finset.univ.filter fun γ => (if γ = γ₀ then (1 : K) else 0) ≠ 0).card *
        (Finset.univ.filter fun t =>
          ∑ γ, gaussSum (t * γ) ψ * (if γ = γ₀ then (1 : K) else 0) ≠ 0).card := by
  have h1 : (Finset.univ.filter fun γ => (if γ = γ₀ then (1 : K) else 0) ≠ 0) = {γ₀} := by
    ext γ
    by_cases hγ : γ = γ₀ <;> simp [hγ]
  have h2 : (Finset.univ.filter fun t =>
      ∑ γ, gaussSum (t * γ) ψ * (if γ = γ₀ then (1 : K) else 0) ≠ 0) = Finset.univ := by
    refine Finset.filter_true_of_mem fun t _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact gaussSum_ne_zero ψ hψ _
  rw [h1, h2, Finset.card_singleton, Finset.card_univ, hcard, one_mul]
  exact ⟨rfl, rfl, rfl⟩

end P0041
