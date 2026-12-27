module

public import B0120

public section

namespace P0041

open Module B0120

theorem cor_cyclic {K X Y : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] {m : ℕ} {ζ : K} (hm : 0 < m)
    (hζ : IsPrimitiveRoot ζ m) [Fintype (rootsOfUnity m K)] (M : Fin m → X →ₗ[K] Y) :
    m * ncRank M ^ 2 ≤ (∑ j, finrank K ↥(LinearMap.range (M j))) *
      ∑ t : rootsOfUnity m K,
        finrank K ↥(LinearMap.range (∑ j : Fin m, ((t : Kˣ) : K) ^ (j : ℕ) • M j)) := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Fin m → rootsOfUnity m K →* Kˣ,
      ∀ j t, ((χ j t : Kˣ) : K) = ((t : Kˣ) : K) ^ (j : ℕ) :=
    ⟨fun j => (powMonoidHom (j : ℕ)).comp (rootsOfUnity m K).subtype, fun j t => by simp⟩
  have hinj : Function.Injective χ := by
    intro j j' h
    have h1 := congrArg (fun φ : rootsOfUnity m K →* Kˣ => ((φ hζ.toRootsOfUnity : Kˣ) : K)) h
    simp only [hχ, IsPrimitiveRoot.val_toRootsOfUnity_coe] at h1
    exact Fin.ext (hζ.pow_inj j.isLt j'.isLt h1)
  have hcard : Fintype.card (rootsOfUnity m K) = m := by
    rw [← Nat.card_eq_fintype_card]
    exact hζ.card_rootsOfUnity
  have h := rankUncertaintyCharactersBound K X Y (rootsOfUnity m K) (Fin m) χ hinj M
  rw [hcard] at h
  refine h.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : ∑ i, ((χ i t : Kˣ) : K) • M i = ∑ j : Fin m, ((t : Kˣ) : K) ^ (j : ℕ) • M j :=
    Finset.sum_congr rfl fun j _ => by rw [hχ]
  rw [e]

theorem cor_cyclic_sharp {K : Type} [Field K] {m : ℕ} {ζ : K} (hm : 0 < m)
    (hζ : IsPrimitiveRoot ζ m) [Fintype (rootsOfUnity m K)] (r : ℕ) :
    ncRank (fun _ : Fin m => (LinearMap.id : (Fin r → K) →ₗ[K] Fin r → K)) = r ∧
      m * r ^ 2 = (∑ _j : Fin m,
        finrank K ↥(LinearMap.range (LinearMap.id : (Fin r → K) →ₗ[K] Fin r → K))) *
        ∑ t : rootsOfUnity m K, finrank K ↥(LinearMap.range
          (∑ j : Fin m, ((t : Kˣ) : K) ^ (j : ℕ) •
            (LinearMap.id : (Fin r → K) →ₗ[K] Fin r → K))) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have hm0 : NeZero ((m : ℕ) : K) := hζ.neZero'
  refine ⟨ncRank_identity K m r hm, ?_⟩
  have hsum : ∀ t : rootsOfUnity m K,
      finrank K ↥(LinearMap.range (∑ j : Fin m, ((t : Kˣ) : K) ^ (j : ℕ) •
        (LinearMap.id : (Fin r → K) →ₗ[K] Fin r → K))) = if t = 1 then r else 0 := by
    intro t
    rw [← Finset.sum_smul]
    by_cases ht : t = 1
    · rw [ite_eq_left ht]
      apply finrank_range_smul_id_of_ne
      subst ht
      simp only [OneMemClass.coe_one, Units.val_one, one_pow, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact hm0.ne
    · rw [ite_eq_right ht]
      apply finrank_range_smul_id_of_eq
      have hx1 : ((t : Kˣ) : K) ≠ 1 := by
        intro h1
        apply ht
        exact Subtype.ext (Units.ext h1)
      have hxm : ((t : Kˣ) : K) ^ m = 1 := by
        have := (mem_rootsOfUnity m (t : Kˣ)).1 t.2
        rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
      exact sum_pow_root_of_unity _ hxm hx1
  have e1 : finrank K ↥(LinearMap.range (LinearMap.id : (Fin r → K) →ₗ[K] Fin r → K)) = r := by
    rw [LinearMap.range_id, finrank_top, Module.finrank_fin_fun]
  simp only [hsum, e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem cor_additive {F K W : Type} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (hq : (Fintype.card F : K) ≠ 0) (N : F → W →ₗ[K] W) (T : (F → W) →ₗ[K] F → W)
    (hT : ∀ η u, T η u = ∑ y, N y (η (u + y))) :
    Fintype.card F * ncRank N ^ 2 ≤
      (∑ y, finrank K ↥(LinearMap.range (N y))) * finrank K ↥(LinearMap.range T) := by
  have hT' : T = translationOperator 0 N 1 := by
    refine LinearMap.ext fun η => funext fun u => ?_
    rw [hT, translationOperator_apply]
    simp
  have h := rankUncertaintyCharactersBound K W W (Multiplicative F) F (mulShiftChar ψ)
    (mulShiftChar_injective hψ) N
  have e : ∀ t : Multiplicative F, ∑ y, ((mulShiftChar ψ y t : Kˣ) : K) • N y =
      0 + ∑ y, ψ (Multiplicative.toAdd t * (1 * y)) • N y := fun t => by
    rw [zero_add]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [one_mul]
    rfl
  rw [hT', finrank_range_translationOperator ψ hψ hq]
  rw [Fintype.card_multiplicative] at h
  refine h.trans_eq ?_
  congr 1
  exact Fintype.sum_equiv Multiplicative.toAdd _ _ fun t =>
    congrArg (fun L : W →ₗ[K] W => finrank K ↥(LinearMap.range L)) (e t)

end P0041
