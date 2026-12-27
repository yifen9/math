module

public import P0032.Theorems

@[expose] public section

namespace P0032

open Module B0037 B0037.Statements

noncomputable section

universe u v w w₁

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

theorem blocks_of_injective {t : ℕ} (A : Fin t → FinMod.{u, v, w} K R) {s : ℕ}
    (τ : Fin s → Fin t) (M : FinMod.{u, v, w₁} K R)
    (j : (∀ i, (A (τ i)).carrier) →ₗ[R] M.carrier) (hj : Function.Injective j) :
    ∃ (s' : ℕ) (P : Fin s' → Submodule R M.carrier), iSupIndep P ∧
      (∀ i, ∃ c, finrank K (P i) ≤ (A c).dim) ∧
      finrank K (LinearMap.range j) ≤ finrank K ↥(⨆ i, P i) := by
  classical
  let S : Finset (Fin s) := Finset.univ
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  refine ⟨S.card, fun k => (supported A τ {(e k).1}).map j,
    pieces_indep A τ M j S (fun x _ hx => hj (by rw [hx, map_zero])) e,
    fun k => ⟨τ (e k).1, ?_⟩, ?_⟩
  · show finrank K ↥((supported A τ {(e k).1}).map j) ≤ (A (τ (e k).1)).dim
    rw [← ((Submodule.equivMapOfInjective j hj (supported A τ {(e k).1})).restrictScalars
      K).finrank_eq]
    exact finrank_supported_single_le A τ (e k).1
  · have htop : supported A τ S = ⊤ :=
      eq_top_iff.mpr fun x _ i hi => absurd (Finset.mem_univ i) hi
    have h := map_supported_le_iSup A τ M j S e
    rw [htop, Submodule.map_top] at h
    exact finrank_mono_restrictScalars h

theorem cor_hyperfinite_iff_list [Finite K] [FiniteDimensional K R]
    (H : Set (FinMod.{u, v, w} K R)) :
    Hyperfinite H ↔ ∀ η : ℝ, 0 < η → ∃ (t L : ℕ) (A : Fin t → FinMod.{u, v, w} K R),
      (∀ c, (A c).dim ≤ L) ∧ ∀ M ∈ H, ∃ (s : ℕ) (τ : Fin s → Fin t)
        (j : (∀ i, (A (τ i)).carrier) →ₗ[R] M.carrier),
        Function.Injective j ∧ (1 - η) * M.dim ≤ finrank K (LinearMap.range j) := by
  refine ⟨fun hH η hη => B0037.Hyperfinite.exists_list hH hη, fun h => ?_⟩
  intro η hη
  obtain ⟨t, L, A, hA, hM⟩ := h η hη
  refine ⟨L, fun M hMH => ?_⟩
  obtain ⟨s, τ, j, hj, hdim⟩ := hM M hMH
  obtain ⟨s', P, hind, hP, hsum⟩ := blocks_of_injective A τ M j hj
  refine ⟨s', P, hind, fun i => ?_, hdim.trans (by exact_mod_cast hsum)⟩
  obtain ⟨c, hc⟩ := hP i
  exact hc.trans (hA c)

theorem cor_single_list [Finite K] [FiniteDimensional K R] {t : ℕ}
    (A : Fin t → FinMod.{u, v, w} K R)
    (h : ∀ M : FinMod.{u, v, w} K R, ∃ (s : ℕ) (τ : Fin s → Fin t),
      Nonempty ((∀ i, (A (τ i)).carrier) ≃ₗ[R] M.carrier)) :
    Hyperfinite (Set.univ : Set (FinMod.{u, v, w} K R)) := by
  rw [cor_hyperfinite_iff_list]
  intro η hη
  refine ⟨t, Finset.univ.sup fun c => (A c).dim, A,
    fun c => Finset.le_sup (f := fun c => (A c).dim) (Finset.mem_univ c), fun M _ => ?_⟩
  obtain ⟨s, τ, ⟨e⟩⟩ := h M
  refine ⟨s, τ, e.toLinearMap, e.injective, ?_⟩
  rw [LinearMap.range_eq_top.mpr e.surjective, finrank_top_restrictScalars]
  have h0 : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  have h1 : (1 - η) * (M.dim : ℝ) ≤ M.dim := by nlinarith
  exact h1

theorem cor_all_close [Fintype K] [FiniteDimensional K R]
    (hall : Hyperfinite (Set.univ : Set (FinMod.{u, v, w} K R))) (ε : ℝ) (hε : 0 < ε) :
    ∃ (t : ℕ) (T : Fin t → Mat R) (δ : ℝ), 0 < δ ∧
      ∀ M N : FinMod.{u, v, w} K R, 0 < N.dim →
        1 - δ ≤ (M.dim : ℝ) / N.dim → (M.dim : ℝ) / N.dim ≤ 1 + δ →
        (∀ i, |normRank M (T i) - normRank N (T i)| < δ) → EpsClose ε M N := by
  obtain ⟨t, T, δ, hδ, h⟩ := (thm_close.{u, v, w}.1 K R _ hall).2.1 ε hε
  exact ⟨t, T, δ, hδ, fun M N => h M (Set.mem_univ M) N⟩

theorem cor_all_close_dist [Fintype K] [FiniteDimensional K R]
    (hall : Hyperfinite (Set.univ : Set (FinMod.{u, v, w} K R))) (d : MetricSpace (Syl R))
    (hd : d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Syl R)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M N : FinMod.{u, v, w} K R, ∀ x y : Syl R,
      x.1 = normRank M → y.1 = normRank N → 0 < N.dim →
      1 - δ ≤ (M.dim : ℝ) / N.dim → (M.dim : ℝ) / N.dim ≤ 1 + δ →
      @dist (Syl R) d.toDist x y < δ → EpsClose ε M N := by
  obtain ⟨δ, hδ, h⟩ := (thm_close.{u, v, w}.1 K R _ hall).2.2 d hd ε hε
  exact ⟨δ, hδ, fun M N => h M (Set.mem_univ M) N⟩

theorem cor_all_testable [Fintype K] [FiniteDimensional K R]
    (hall : Hyperfinite (Set.univ : Set (FinMod.{u, v, w} K R)))
    (p : FinMod.{u, v, w} K R → ℝ) (hp : IsStableParameter p) : IsTestable p :=
  thm_testable.{u, v, w} K R hall p hp

theorem kmod2_span {F : Type u} [Field F] (x : F) (w : (kmod2 x).carrier) (hw : w 0 ≠ 0)
    (v : (kmod2 x).carrier) :
    (v 0 / w 0) • (kel (1 : F) 0 0 0 • w) + (v 1 / w 0) • (kel (0 : F) 1 0 0 • w) = v := by
  rw [kel_smul, kel_smul]
  funext i
  fin_cases i
  · show v 0 / w 0 * (1 * w 0) + v 1 / w 0 * (0 * w 0) = v 0
    simp only [mul_zero, zero_mul, add_zero, one_mul]
    exact div_mul_cancel₀ _ hw
  · show v 0 / w 0 * ((0 + x * 0) * w 0 + 0 * w 1) +
        v 1 / w 0 * ((1 + x * 0) * w 0 + 0 * w 1) = v 1
    simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul]
    exact div_mul_cancel₀ _ hw

theorem not_finite_list_kmod2 (F : Type u) [Field F] [Infinite F] {η : ℝ} (hη : η < 1 / 2) :
    ¬ ∃ (t L : ℕ) (A : Fin t → FinMod.{u, u, u} F ↥(kronecker F 2)),
      (∀ c, (A c).dim ≤ L) ∧
      ∀ M ∈ Set.range (kmod2 : F → FinMod.{u, u, u} F ↥(kronecker F 2)),
        ∃ (s : ℕ) (τ : Fin s → Fin t)
          (j : (∀ i, (A (τ i)).carrier) →ₗ[↥(kronecker F 2)] M.carrier),
          Function.Injective j ∧ (1 - η) * M.dim ≤ finrank F (LinearMap.range j) := by
  rintro ⟨t, L, A, -, hA⟩
  have key : ∀ x : F, ∃ c : Fin t,
      Nonempty ((A c).carrier ≃ₗ[↥(kronecker F 2)] (kmod2 x).carrier) := by
    intro x
    obtain ⟨s, τ, j, hj, hdim⟩ := hA (kmod2 x) ⟨x, rfl⟩
    have hfull : finrank F (LinearMap.range j) = 2 := by
      have hle := finrank_submodule_le (K := F) (LinearMap.range j)
      rw [show finrank F (kmod2 x).carrier = 2 from kmod2_dim x] at hle
      rw [kmod2_dim] at hdim
      push_cast at hdim
      have h1 : (1 : ℝ) < finrank F (LinearMap.range j) := by linarith
      have h2 : 1 < finrank F (LinearMap.range j) := by exact_mod_cast h1
      omega
    have htop : LinearMap.range j = ⊤ := by
      have h1 : (LinearMap.range j).restrictScalars F = ⊤ := Submodule.eq_top_of_finrank_eq
        (by rw [show finrank F (kmod2 x).carrier = 2 from kmod2_dim x]; exact hfull)
      exact Submodule.restrictScalars_injective F _ _ (by rw [h1, Submodule.restrictScalars_top])
    let w : (kmod2 x).carrier := ![1, 0]
    obtain ⟨b, hb⟩ : ∃ b, j b = w := by
      have hm : w ∈ LinearMap.range j := by
        rw [htop]
        exact Submodule.mem_top
      exact LinearMap.mem_range.mp hm
    let ev0 : (kmod2 x).carrier →ₗ[F] F :=
      { toFun := fun v => v 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsum : j b = ∑ i, j (Pi.single i (b i)) := by
      conv_lhs => rw [← Finset.univ_sum_single b]
      rw [map_sum]
    obtain ⟨i, hi⟩ : ∃ i, ev0 (j (Pi.single i (b i))) ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      have h0 : ev0 (j b) = 0 := by
        rw [hsum, map_sum]
        exact Finset.sum_eq_zero fun i _ => hall i
      have h1 : ev0 (j b) = 1 := by
        rw [hb]
        rfl
      exact one_ne_zero (h1.symm.trans h0)
    let g : (A (τ i)).carrier →ₗ[↥(kronecker F 2)] (kmod2 x).carrier :=
      j ∘ₗ LinearMap.single ↥(kronecker F 2) (fun i' => (A (τ i')).carrier) i
    have hgw : g (b i) = j (Pi.single i (b i)) := rfl
    have hinj : Function.Injective g := by
      intro a a' h
      have h' : j (Pi.single i a) = j (Pi.single i a') := h
      exact Pi.single_injective i (hj h')
    have hsurj : Function.Surjective g := by
      intro v
      have hw : (g (b i) : (kmod2 x).carrier) 0 ≠ 0 := hi
      refine ⟨(v 0 / g (b i) 0) • (kel (1 : F) 0 0 0 • b i) +
        (v 1 / g (b i) 0) • (kel (0 : F) 1 0 0 • b i), ?_⟩
      have hs : ∀ (c : F) (z : (A (τ i)).carrier), g (c • z) = c • g z :=
        fun c z => (g.restrictScalars F).map_smul c z
      rw [map_add, hs, hs, map_smul, map_smul]
      exact kmod2_span x (g (b i)) hw v
    exact ⟨τ i, ⟨LinearEquiv.ofBijective g ⟨hinj, hsurj⟩⟩⟩
  choose c hc using key
  obtain ⟨x, y, hxy, he⟩ := Finite.exists_ne_map_eq_of_infinite c
  have hx := hc x
  have hy := hc y
  rw [he] at hx
  obtain ⟨ex⟩ := hx
  obtain ⟨ey⟩ := hy
  exact hxy (eq_of_kmod2_iso (ex.symm.trans ey))

end

end P0032
