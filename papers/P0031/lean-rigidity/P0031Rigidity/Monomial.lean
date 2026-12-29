module

public import P0031Rigidity.Theorems

public section

namespace P0031Rigidity

open Finset Matrix B0092

variable {n : ℕ}

theorem mulVec_monomialMatrix {R : Type*} [CommSemiring R] (τ : Equiv.Perm (Fin n))
    (c v : Fin n → R) (i : Fin n) :
    (monomialMatrix τ c *ᵥ v) i = c (τ.symm i) * v (τ.symm i) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (τ.symm i)]
  · simp [monomialMatrix]
  · intro j _ hj
    have h : i ≠ τ j := fun h => hj (by rw [h, Equiv.symm_apply_apply])
    simp [monomialMatrix, h]
  · intro h
    exact absurd (mem_univ _) h

theorem exists_cycle_reps (π : Equiv.Perm (Fin n)) :
    ∃ R : Finset (Fin n), 2 * R.card ≤ (univ.filter fun i => π i ≠ i).card ∧
      ∀ i, π i ≠ i → ∃ r ∈ R, ∃ k : ℕ, (π ^ k) r = i := by
  classical
  have ho : 0 < orderOf π := orderOf_pos π
  have hshift : ∀ (k m : ℕ) (x : Fin n), (π ^ k) ((π ^ m) x) = (π ^ (k + m)) x := by
    intro k m x
    rw [pow_add, Equiv.Perm.mul_apply]
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n),
      R = univ.filter fun i => π i ≠ i ∧ ∀ k : ℕ, i ≤ (π ^ k) i := ⟨_, rfl⟩
  have hmem : ∀ i, i ∈ R ↔ π i ≠ i ∧ ∀ k : ℕ, i ≤ (π ^ k) i := by
    intro i
    rw [hR, mem_filter]
    simp only [mem_univ, true_and]
  refine ⟨R, ?_, ?_⟩
  · have hdisj : Disjoint R (R.image π) := by
      rw [Finset.disjoint_left]
      intro r hr hr'
      obtain ⟨s, hs, hsr⟩ := mem_image.mp hr'
      rw [hmem] at hr
      rw [hmem] at hs
      have h1 : s ≤ r := by
        have h := hs.2 1
        rwa [pow_one, hsr] at h
      have e : (π ^ (orderOf π - 1)) (π s) = s := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel ho, pow_orderOf_eq_one,
          Equiv.Perm.one_apply]
      have h2 : r ≤ s := by
        have h := hr.2 (orderOf π - 1)
        rw [← hsr, e] at h
        rw [← hsr]
        exact h
      exact hs.1 (hsr.trans (le_antisymm h1 h2).symm)
    have hsub : R ∪ R.image π ⊆ univ.filter fun i => π i ≠ i := by
      intro i hi
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hi with h | h
      · exact ((hmem i).mp h).1
      · obtain ⟨s, hs, rfl⟩ := mem_image.mp h
        intro h'
        exact ((hmem s).mp hs).1 (π.injective h')
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ π.injective] at hcard
    omega
  · intro i hi
    obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n),
        T = (range (orderOf π)).image fun k => (π ^ k) i := ⟨_, rfl⟩
    have hTne : T.Nonempty := ⟨i, by rw [hT]; exact mem_image.mpr ⟨0, mem_range.mpr ho, by simp⟩⟩
    have hmin : T.min' hTne ∈ (range (orderOf π)).image fun k => (π ^ k) i := by
      rw [← hT]
      exact T.min'_mem hTne
    obtain ⟨k0, hk0, hr⟩ := mem_image.mp hmin
    refine ⟨(π ^ k0) i, ?_, orderOf π - k0, ?_⟩
    · rw [hmem]
      refine ⟨fun h => hi ?_, fun k => ?_⟩
      · have e1 : π ((π ^ k0) i) = (π ^ k0) (π i) := by
          have a1 := hshift 1 k0 i
          have a2 := hshift k0 1 i
          rw [pow_one] at a1 a2
          rw [a1, a2, add_comm]
        exact (π ^ k0).injective (by rw [← e1]; exact h)
      · calc (π ^ k0) i = T.min' hTne := hr
          _ ≤ (π ^ k) ((π ^ k0) i) := by
            apply T.min'_le
            rw [hshift, ← pow_mod_orderOf π (k + k0), hT]
            exact mem_image.mpr ⟨_, mem_range.mpr (Nat.mod_lt _ ho), rfl⟩
    · rw [hshift, Nat.sub_add_cancel (mem_range.mp hk0).le, pow_orderOf_eq_one,
        Equiv.Perm.one_apply]

theorem card_differingColumns_le_two_mul_rank {K : Type*} [Field K] [DecidableEq K]
    (τ ρ : Equiv.Perm (Fin n)) (a b : Fin n → K) (ha : ∀ j, a j ≠ 0) :
    (differingColumns (monomialMatrix τ a) (monomialMatrix ρ b)).card ≤
      2 * (monomialMatrix τ a - monomialMatrix ρ b).rank := by
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin n), ∀ j, π j = τ.symm (ρ j) :=
    ⟨ρ.trans τ.symm, fun _ => rfl⟩
  obtain ⟨R, hR2, hRcov⟩ := exists_cycle_reps π
  obtain ⟨D, hD⟩ : ∃ D : Finset (Fin n),
      D = differingColumns (monomialMatrix τ a) (monomialMatrix ρ b) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) K,
      M = monomialMatrix τ a - monomialMatrix ρ b := ⟨_, rfl⟩
  rw [← hD, ← hM]
  have hSD : (univ.filter fun i => π i ≠ i) ⊆ D := by
    intro i hi
    rw [mem_filter] at hi
    rw [hD, mem_differingColumns_monomialMatrix (ha i)]
    rintro ⟨h1, -⟩
    apply hi.2
    rw [hπ, ← h1, Equiv.symm_apply_apply]
  have hker : ∀ v : Fin n → K, M *ᵥ v = 0 → ∀ j, a (π j) * v (π j) = b j * v j := by
    intro v hv j
    have h := congrFun hv (ρ j)
    rw [hM, Matrix.sub_mulVec, Pi.sub_apply, mulVec_monomialMatrix, mulVec_monomialMatrix,
      Equiv.symm_apply_apply, Pi.zero_apply, sub_eq_zero] at h
    rw [hπ]
    exact h
  have hzero : ∀ v : Fin n → K, M *ᵥ v = 0 → (∀ t ∈ Dᶜ ∪ R, v t = 0) → v = 0 := by
    intro v hv ht
    have hstep : ∀ j, v j = 0 → v (π j) = 0 := by
      intro j hj
      have h := hker v hv j
      rw [hj, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (ha _)
    have hpow : ∀ r, v r = 0 → ∀ k : ℕ, v ((π ^ k) r) = 0 := by
      intro r hr k
      induction k with
      | zero => simpa using hr
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hstep _ ih
    funext i
    rw [Pi.zero_apply]
    by_cases hiD : i ∈ D
    · by_cases hπi : π i = i
      · have h := hker v hv i
        rw [hπi] at h
        have h1 : ρ i = τ i := by
          have h' := congrArg τ ((hπ i).symm.trans hπi)
          rwa [Equiv.apply_symm_apply] at h'
        have hne : a i ≠ b i := by
          rw [hD, mem_differingColumns_monomialMatrix (ha i)] at hiD
          exact fun hab => hiD ⟨h1.symm, hab⟩
        have h2 : (a i - b i) * v i = 0 := by rw [sub_mul, h, sub_self]
        exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
      · obtain ⟨r, hr, k, hk⟩ := hRcov i hπi
        rw [← hk]
        exact hpow r (ht r (mem_union_right _ hr)) k
    · exact ht i (mem_union_left _ (mem_compl.mpr hiD))
  have hf : Function.Injective ((LinearMap.pi fun t : (Dᶜ ∪ R : Finset (Fin n)) =>
      (LinearMap.proj (R := K) (φ := fun _ : Fin n => K) (t : Fin n))).comp
      (LinearMap.ker M.mulVecLin).subtype) := by
    intro w1 w2 hw
    have hw1 := w1.2
    have hw2 := w2.2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw1 hw2
    have hsub : M *ᵥ ((w1 : Fin n → K) - w2) = 0 := by
      rw [Matrix.mulVec_sub, hw1, hw2, sub_self]
    have h0 := hzero _ hsub fun t ht => by
      show (w1 : Fin n → K) t - (w2 : Fin n → K) t = 0
      exact sub_eq_zero.mpr (by simpa using congrFun hw ⟨t, ht⟩)
    exact Subtype.ext (sub_eq_zero.mp h0)
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2' : Module.finrank K (Fin n → K) = n := by simp
  rw [h2'] at h2
  have hr : M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := rfl
  have h3 := card_union_le Dᶜ R
  have h4 := Finset.card_compl D
  have h5 := Finset.card_le_univ D
  rw [Fintype.card_fin] at h4 h5
  have h6 := hR2.trans (card_le_card hSD)
  omega

theorem swap_sub_one_apply {K : Type*} [Field K] {i j : Fin n} (hij : i ≠ j) (r c : Fin n) :
    ((monomialMatrix (Equiv.swap i j) (fun _ => (1 : K)) - monomialMatrix 1 fun _ => (1 : K) :
      Matrix (Fin n) (Fin n) K)) r c =
      (if c = i then 1 else if c = j then -1 else 0) *
        ((if r = j then 1 else 0) - (if r = i then 1 else 0)) := by
  simp only [Matrix.sub_apply, monomialMatrix, Matrix.of_apply, Equiv.Perm.one_apply]
  by_cases hci : c = i <;> by_cases hcj : c = j <;> by_cases hri : r = i <;>
    by_cases hrj : r = j <;> by_cases hrc : r = c <;>
    simp_all [Equiv.swap_apply_def, hij.symm]

theorem card_differingColumns_swap {K : Type*} [Field K] [DecidableEq K] {i j : Fin n}
    (hij : i ≠ j) :
    (differingColumns (monomialMatrix (Equiv.swap i j) fun _ => (1 : K))
        (monomialMatrix 1 fun _ => (1 : K))).card = 2 ∧
      (monomialMatrix (Equiv.swap i j) (fun _ => (1 : K)) -
        monomialMatrix 1 fun _ => (1 : K)).rank = 1 := by
  have hD : differingColumns (monomialMatrix (Equiv.swap i j) fun _ => (1 : K))
      (monomialMatrix 1 fun _ => (1 : K)) = {i, j} := by
    ext l
    rw [mem_differingColumns_monomialMatrix (τ := Equiv.swap i j) (ρ := 1)
      (a := fun _ => (1 : K)) (b := fun _ => (1 : K)) one_ne_zero, mem_insert, mem_singleton,
      Equiv.Perm.one_apply]
    constructor
    · intro h
      exact (Equiv.swap_apply_ne_self_iff.mp fun h' => h ⟨h', rfl⟩).2
    · rintro h ⟨h1, -⟩
      exact Equiv.swap_apply_ne_self_iff.mpr ⟨hij, h⟩ h1
  have hcard : (differingColumns (monomialMatrix (Equiv.swap i j) fun _ => (1 : K))
      (monomialMatrix 1 fun _ => (1 : K))).card = 2 := by
    rw [hD, card_pair_eq_two_iff.mpr hij]
  refine ⟨hcard, ?_⟩
  have hge := card_differingColumns_le_two_mul_rank (Equiv.swap i j) 1 (fun _ => (1 : K))
    (fun _ => (1 : K)) fun _ => one_ne_zero
  rw [hcard] at hge
  have hu : (fun r : Fin n => (if r = j then (1 : K) else 0) - (if r = i then 1 else 0)) ≠ 0 := by
    intro h
    have h' := congrFun h i
    simp [hij] at h'
  have hle : (monomialMatrix (Equiv.swap i j) (fun _ => (1 : K)) -
      monomialMatrix 1 fun _ => (1 : K)).rank ≤ 1 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    refine le_trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_))
      (finrank_span_singleton hu).le
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨if c = i then 1 else if c = j then -1 else 0, ?_⟩
    funext r
    rw [Pi.smul_apply, smul_eq_mul]
    exact (swap_sub_one_apply (K := K) hij r c).symm
  omega

end P0031Rigidity
