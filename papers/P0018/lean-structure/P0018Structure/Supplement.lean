module

public import P0018Structure.Corollaries
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Compact

public section

namespace P0018Structure

open B0058 B0063

universe u

theorem addCircle_rat_nsmul_eq_zero (z : AddCircle (1 : ℚ)) : ∃ n : ℕ, 0 < n ∧ n • z = 0 := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨q.den, q.den_pos, ?_⟩
  change ((q.den • q : ℚ) : AddCircle (1 : ℚ)) = 0
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨q.num, ?_⟩
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, Rat.den_mul_eq_num]

theorem pi_addCircle_rat_nsmul_eq_zero {r : ℕ} (y : Fin r → AddCircle (1 : ℚ)) :
    ∃ n : ℕ, 0 < n ∧ n • y = 0 := by
  choose m hm0 hm using fun i => addCircle_rat_nsmul_eq_zero (y i)
  refine ⟨∏ i, m i, Finset.prod_pos fun i _ => hm0 i, funext fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  show (∏ j, m j) • y i = 0
  rw [hc, mul_nsmul, hm i, nsmul_zero]

theorem isMorphism_degree_comp {X A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (C : CubeStructure X) (k : ℕ) (f : X → A) (hm : C.IsMorphism (CubeStructure.degree k A) f)
    (φ : A →+ B) : C.IsMorphism (CubeStructure.degree k B) (fun x => φ (f x)) := fun n c hc =>
  mem_degree_iff.2 (IsDegreeLT.map (mem_degree_iff.1 (hm n c hc)) φ)

theorem cor_subabelian_finite : ∀ (p : ℕ), p.Prime → ∀ (k : ℕ), k ≤ p + 2 → ∀ (X : Type u)
    [Finite X] (N : Nilspace X), N.IsStep k → N.IsHomogeneous p →
      ∃ (A : Type u) (_ : AddCommGroup A), Finite A ∧ ∃ f : X → A, Function.Injective f ∧
        N.toCubeStructure.IsMorphism (CubeStructure.degree k A) f := by
  intro p hp k hk X _ N hN hNp
  obtain ⟨r, F, hF, hm⟩ := cor_subabelian_circle p hp k hk X N hN hNp
  have hH : ∀ x, F x ∈ AddSubgroup.closure (Set.range F) := fun x =>
    AddSubgroup.subset_closure ⟨x, rfl⟩
  have htor : ∀ h : AddSubgroup.closure (Set.range F), IsOfFinAddOrder h := fun h => by
    obtain ⟨n, hn, hy⟩ := pi_addCircle_rat_nsmul_eq_zero (h : Fin r → AddCircle (1 : ℚ))
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, Subtype.ext (by simpa using hy)⟩
  have hfin : Finite (AddSubgroup.closure (Set.range F)) :=
    AddCommGroup.finite_of_fg_isAddTorsion _ htor
  let ψ : AddSubgroup.closure (Set.range F) →+ ULift.{u} (AddSubgroup.closure (Set.range F)) :=
    { toFun := ULift.up
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨ULift.{u} (AddSubgroup.closure (Set.range F)), inferInstance,
    Finite.of_equiv _ Equiv.ulift.symm, fun x => ψ ⟨F x, hH x⟩, fun x y hxy => hF ?_,
    isMorphism_degree_comp _ k _ (isMorphism_degree_restrict _ k F hm _ hH) ψ⟩
  exact congrArg (fun z : ULift.{u} (AddSubgroup.closure (Set.range F)) =>
    (z.down : Fin r → AddCircle (1 : ℚ))) hxy

theorem cor_subabelian_finite_topology : ∀ (p : ℕ), p.Prime → ∀ (k : ℕ), k ≤ p + 2 →
    ∀ (X : Type u) [Finite X] (N : Nilspace X), N.IsStep k → N.IsHomogeneous p →
      ∃ (A : Type u) (_ : AddCommGroup A) (_ : TopologicalSpace A), DiscreteTopology A ∧
        Finite A ∧ CompactSpace A ∧ SecondCountableTopology A ∧ IsTopologicalAddGroup A ∧
          ∃ f : X → A, Function.Injective f ∧ @Continuous X A ⊥ _ f ∧
            N.toCubeStructure.IsMorphism (CubeStructure.degree k A) f := by
  intro p hp k hk X _ N hN hNp
  obtain ⟨A, _, hA, f, hf, hm⟩ := cor_subabelian_finite p hp k hk X N hN hNp
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  exact ⟨A, inferInstance, inferInstance, inferInstance, hA, inferInstance, inferInstance,
    inferInstance, f, hf, continuous_of_discreteTopology, hm⟩

theorem cor_adapted_coefficient_equiv {A : Type*} [AddCommGroup A] {G : ℕ → AddSubgroup A}
    {p k : ℕ} (hp : p.Prime) (hG : IsFiltration G) (hk : G (k + 1) = ⊥)
    (hH : IsHomogeneousFiltration p G) {n : ℕ} (e : Fin n → A) (ℓ : Fin n → ℕ)
    (he : ∀ i, e i ∈ G (ℓ i)) (h1 : ∀ a, ∃ m : Fin n → ℤ, a = ∑ i, m i • e i)
    (h2 : ∀ (m : Fin n → ℤ) (j : ℕ), ∑ i, m i • e i ∈ G j → ∀ i, m i • e i ∈ G j)
    (h3 : ∀ i (j : ℕ) (m : ℤ), j ≤ k + 1 → m • e i ∈ G j →
      (p : ℤ) ^ ceilExponent p (ℓ i) j ∣ m) :
    ∃ φ : CyclicProduct p k ℓ ≃+ A, (∀ m, φ m = ∑ i, (m i).val • e i) ∧
      ∀ j, (cyclicFiltration p k ℓ j).map φ.toAddMonoidHom = G j := by
  have : Fact p.Prime := ⟨hp⟩
  have hR : ∀ i, NeZero (p ^ ceilExponent p (ℓ i) (k + 1)) := fun i =>
    ⟨pow_ne_zero _ hp.ne_zero⟩
  have hz : ∀ i, ((p : ℤ) ^ ceilExponent p (ℓ i) (k + 1)) • e i = 0 := fun i => by
    have h := hH.zpow_smul_mem hp.two_le hG (m := k + 1) (he i)
    rwa [hk, AddSubgroup.mem_bot] at h
  have hcast : ∀ i (x y : ℤ), (x : ZMod (p ^ ceilExponent p (ℓ i) (k + 1))) = y →
      x • e i = y • e i := by
    intro i x y hxy
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x y _).1 hxy
    have h : (y - x) • e i = 0 := by
      rw [hq, mul_zsmul', Nat.cast_pow, hz i, zsmul_zero]
    rw [sub_zsmul, add_neg_eq_zero] at h
    exact h.symm
  have hval : ∀ i (a : ZMod (p ^ ceilExponent p (ℓ i) (k + 1))) (x : ℤ),
      (x : ZMod (p ^ ceilExponent p (ℓ i) (k + 1))) = a → a.val • e i = x • e i := by
    intro i a x hx
    have := hR i
    rw [← natCast_zsmul]
    apply hcast
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hx]
  let ψ : CyclicProduct p k ℓ →+ A :=
    { toFun := fun m => ∑ i, (m i).val • e i
      map_zero' := by
        show ∑ i, ((0 : CyclicProduct p k ℓ) i).val • e i = 0
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hval i ((0 : CyclicProduct p k ℓ) i) 0 (by simp), zero_zsmul]
      map_add' := fun m m' => by
        show ∑ i, ((m + m') i).val • e i = ∑ i, (m i).val • e i + ∑ i, (m' i).val • e i
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hR i
        have hc : (((m i).val + (m' i).val : ℤ) : ZMod (p ^ ceilExponent p (ℓ i) (k + 1))) =
            (m + m') i := by
          rw [Pi.add_apply, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [hval i ((m + m') i) _ hc, add_zsmul, natCast_zsmul, natCast_zsmul] }
  have hinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun m hm => funext fun i => ?_
    have := hR i
    have hs : ∑ j, ((m j).val : ℤ) • e j ∈ G (k + 1) := by
      have h : ∑ j, ((m j).val : ℤ) • e j = ψ m :=
        Finset.sum_congr rfl fun j _ => natCast_zsmul _ _
      rw [h, hm]
      exact zero_mem _
    have hd := h3 i (k + 1) _ le_rfl (h2 _ _ hs i)
    show m i = 0
    rw [← ZMod.natCast_zmod_val (m i), ← Int.cast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Nat.cast_pow]
    exact hd
  have hsurj : Function.Surjective ψ := by
    intro a
    obtain ⟨m, rfl⟩ := h1 a
    refine ⟨fun i => (m i : ZMod (p ^ ceilExponent p (ℓ i) (k + 1))), ?_⟩
    show ∑ i, ((m i : ZMod (p ^ ceilExponent p (ℓ i) (k + 1)))).val • e i = ∑ i, m i • e i
    exact Finset.sum_congr rfl fun i _ => hval i _ (m i) rfl
  refine ⟨AddEquiv.ofBijective ψ ⟨hinj, hsurj⟩, fun m => rfl, fun j => le_antisymm ?_ ?_⟩
  · rw [AddSubgroup.map_le_iff_le_comap]
    intro m hm
    rw [AddSubgroup.mem_comap]
    show ∑ i, (m i).val • e i ∈ G j
    refine sum_mem fun i _ => ?_
    rw [mem_cyclicFiltration_iff] at hm
    obtain ⟨q, hq⟩ := hm i
    have hc : ((q * (p : ℤ) ^ ceilExponent p (ℓ i) j : ℤ) :
        ZMod (p ^ ceilExponent p (ℓ i) (k + 1))) = m i := by
      rw [← hq]
      push_cast
      rw [zsmul_eq_mul]
    rw [hval i (m i) _ hc, mul_comm q, mul_zsmul']
    exact zsmul_mem (hH.zpow_smul_mem hp.two_le hG (he i)) q
  · intro a ha
    by_cases hj : j ≤ k + 1
    · obtain ⟨m, rfl⟩ := h1 a
      refine AddSubgroup.mem_map.2
        ⟨fun i => (m i : ZMod (p ^ ceilExponent p (ℓ i) (k + 1))), ?_, ?_⟩
      · rw [mem_cyclicFiltration_iff]
        intro i
        exact (intCast_mem_zmultiples_pow_iff (ceilExponent_mono hp.two_le _ hj) (m i)).2
          (h3 i j (m i) hj (h2 m j ha i))
      · show ∑ i, ((m i : ZMod (p ^ ceilExponent p (ℓ i) (k + 1)))).val • e i = ∑ i, m i • e i
        exact Finset.sum_congr rfl fun i _ => hval i _ (m i) rfl
    · have h0 : a = 0 := by
        have h := hG.antitone (show k + 1 ≤ j by omega) ha
        rwa [hk, AddSubgroup.mem_bot] at h
      rw [h0]
      exact zero_mem _

end P0018Structure
