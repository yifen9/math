module

public import P0018Structure.Corollaries
public import B0058.Lattice.Newton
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

theorem cor_cyclic_single_equiv {p k ℓ₀ : ℕ} (hp : p.Prime) (hk : ℓ₀ ≤ k) :
    ∃ φ : CyclicProduct p k (fun _ : Fin 1 => ℓ₀) ≃+ ZMod (p ^ ((k - ℓ₀) / (p - 1) + 1)),
      ∀ i, (cyclicFiltration p k (fun _ : Fin 1 => ℓ₀) i).map φ.toAddMonoidHom =
        if i ≤ ℓ₀ then ⊤ else AddSubgroup.zmultiples
          ((p : ZMod (p ^ ((k - ℓ₀) / (p - 1) + 1))) ^ ((i - ℓ₀ - 1) / (p - 1) + 1)) := by
  have hp2 := hp.two_le
  have hexp : ∀ i, ceilExponent p ℓ₀ i = if i ≤ ℓ₀ then 0 else (i - ℓ₀ - 1) / (p - 1) + 1 := by
    intro i
    by_cases h : i ≤ ℓ₀
    · simp only [h, ↓reduceIte]
      exact ceilExponent_eq_zero hp2 h
    · simp only [h, ↓reduceIte]
      unfold ceilExponent
      rw [show i - ℓ₀ + (p - 2) = (i - ℓ₀ - 1) + (p - 1) by omega,
        Nat.add_div_right _ (by omega)]
  have he : ceilExponent p ℓ₀ (k + 1) = (k - ℓ₀) / (p - 1) + 1 := by
    have hk1 : ¬k + 1 ≤ ℓ₀ := by omega
    rw [hexp]
    simp only [hk1, ↓reduceIte]
    rw [show k + 1 - ℓ₀ - 1 = k - ℓ₀ by omega]
  have : NeZero (p ^ ceilExponent p ℓ₀ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨c⟩ : Nonempty (ZMod (p ^ ceilExponent p ℓ₀ (k + 1)) ≃+*
      ZMod (p ^ ((k - ℓ₀) / (p - 1) + 1))) := ⟨ZMod.ringEquivCongr (by rw [he])⟩
  let φ : CyclicProduct p k (fun _ : Fin 1 => ℓ₀) ≃+ ZMod (p ^ ((k - ℓ₀) / (p - 1) + 1)) :=
    { toFun := fun m => c (m 0)
      invFun := fun z _ => c.symm z
      left_inv := fun m => funext fun j => by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        exact c.symm_apply_apply _
      right_inv := fun z => c.apply_symm_apply z
      map_add' := fun m m' => map_add c (m 0) (m' 0) }
  refine ⟨φ, fun i => ?_⟩
  ext y
  rw [AddSubgroup.mem_map_equiv, mem_cyclicFiltration_iff]
  simp only [Fin.forall_fin_one]
  change c.symm y ∈ AddSubgroup.zmultiples
    ((p : ZMod (p ^ ceilExponent p ℓ₀ (k + 1))) ^ ceilExponent p ℓ₀ i) ↔ _
  rw [hexp i]
  split_ifs
  · rw [pow_zero, zmultiples_one_eq_top]
    exact iff_of_true (AddSubgroup.mem_top _) (AddSubgroup.mem_top _)
  · rw [AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [← c.apply_symm_apply y, ← hm, map_zsmul, map_pow, map_natCast]
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [← hm, map_zsmul, map_pow, map_natCast]

theorem zmod_nsmul_self_eq_zero (n : ℕ) (x : ZMod n) : n • x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem cyclicProduct_single_nsmul_eq_zero {p k ℓ : ℕ}
    (a : CyclicProduct p k fun _ : Fin 1 => ℓ) : p ^ ceilExponent p ℓ (k + 1) • a = 0 := by
  funext i
  show p ^ ceilExponent p ℓ (k + 1) • a i = 0
  exact zmod_nsmul_self_eq_zero _ _

theorem dvd_of_cyclicProduct_single_nsmul_eq_zero {p k ℓ n : ℕ}
    (h : n • (fun _ => 1 : CyclicProduct p k fun _ : Fin 1 => ℓ) = 0) :
    p ^ ceilExponent p ℓ (k + 1) ∣ n := by
  have h1 : n • (1 : ZMod (p ^ ceilExponent p ℓ (k + 1))) = 0 := congrFun h 0
  rw [nsmul_eq_mul, mul_one] at h1
  exact (ZMod.natCast_eq_zero_iff _ _).1 h1

theorem cor_cyclic_exponent_sharp {p k : ℕ} [hp : Fact p.Prime] :
    (∀ a : CyclicProduct p k fun _ : Fin 1 => 1, p ^ ((k + p - 2) / (p - 1)) • a = 0) ∧
      addOrderOf (fun _ => 1 : CyclicProduct p k fun _ : Fin 1 => 1) =
        p ^ ((k + p - 2) / (p - 1)) := by
  have hp2 := hp.out.two_le
  have he : ceilExponent p 1 (k + 1) = (k + p - 2) / (p - 1) := by
    unfold ceilExponent
    congr 1
    omega
  rw [← he]
  exact ⟨cyclicProduct_single_nsmul_eq_zero, Nat.dvd_antisymm
    (addOrderOf_dvd_of_nsmul_eq_zero (cyclicProduct_single_nsmul_eq_zero _))
    (dvd_of_cyclicProduct_single_nsmul_eq_zero (addOrderOf_nsmul_eq_zero _))⟩

theorem addRight_pow_apply {A : Type*} [AddCommGroup A] (g : A) (n : ℕ) (x : A) :
    (Equiv.addRight g ^ n) x = x + n • g := by
  induction n generalizing x with
  | zero => rw [pow_zero, Equiv.Perm.one_apply, zero_nsmul, add_zero]
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, succ_nsmul]
    show x + g + n • g = x + (n • g + g)
    rw [add_assoc, add_comm g]

theorem cor_translation_order_sharp {p k ℓ : ℕ} [hp : Fact p.Prime] (hℓ : 1 ≤ ℓ) :
    Finite (CyclicProduct p k fun _ : Fin 1 => ℓ) ∧
      (Nilspace.ofFiltration (cyclicFiltration p k fun _ : Fin 1 => ℓ)
        (isFiltration_cyclicFiltration fun _ => hℓ)).IsStep k ∧
      (Nilspace.ofFiltration (cyclicFiltration p k fun _ : Fin 1 => ℓ)
        (isFiltration_cyclicFiltration fun _ => hℓ)).IsHomogeneous p ∧
      B0063.Nilspace.IsTranslationOfHeight (Nilspace.ofFiltration
        (cyclicFiltration p k fun _ : Fin 1 => ℓ) (isFiltration_cyclicFiltration fun _ => hℓ)) ℓ
        ⇑(Equiv.addRight (fun _ => 1 : CyclicProduct p k fun _ : Fin 1 => ℓ)) ∧
      orderOf (Equiv.addRight (fun _ => 1 : CyclicProduct p k fun _ : Fin 1 => ℓ)) =
        p ^ ((k + 1 - ℓ + (p - 2)) / (p - 1)) := by
  have hp2 := hp.out.two_le
  have hG := isFiltration_cyclicFiltration (p := p) (k := k) fun _ : Fin 1 => hℓ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hg : (fun _ => 1 : CyclicProduct p k fun _ : Fin 1 => ℓ) ∈
      cyclicFiltration p k (fun _ : Fin 1 => ℓ) (Fintype.card (Fin ℓ)) := by
    rw [Fintype.card_fin, mem_cyclicFiltration_iff]
    intro i
    rw [ceilExponent_eq_zero hp2 (le_refl ℓ), pow_zero]
    exact AddSubgroup.mem_zmultiples _
  refine ⟨inferInstance, isStep_ofFiltration hG cyclicFiltration_eq_bot,
    isHomogeneous_ofFiltration hp.out hG cyclicFiltration_eq_bot
      isHomogeneousFiltration_cyclicFiltration, fun _ c hc => ?_, ?_⟩
  · have h := (mem_filtered_iff.1 hc).arrow_add (α := Fin ℓ) hG.antitone hg
    exact (mem_cubeOn_ofFiltration_iff hG).2 h
  show orderOf _ = p ^ ceilExponent p ℓ (k + 1)
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (Equiv.ext fun x => ?_))
    (dvd_of_cyclicProduct_single_nsmul_eq_zero ?_)
  · rw [addRight_pow_apply, cyclicProduct_single_nsmul_eq_zero, add_zero, Equiv.Perm.one_apply]
  · have h : (Equiv.addRight (fun _ => 1 : CyclicProduct p k fun _ : Fin 1 => ℓ) ^
        orderOf (Equiv.addRight (fun _ => 1 : CyclicProduct p k fun _ : Fin 1 => ℓ))) 0 =
        (1 : Equiv.Perm (CyclicProduct p k fun _ : Fin 1 => ℓ)) 0 := by
      rw [pow_orderOf_eq_one]
    rw [addRight_pow_apply, zero_add, Equiv.Perm.one_apply] at h
    exact h

theorem cor_lift_not_periodic_step {p : ℕ} (hp : p.Prime) :
    ∃ N : Nilspace (ZMod p), N = degreeNilspace (ZMod p) p hp.one_lt.le ∧ Finite (ZMod p) ∧
      N.IsStep p ∧ N.IsHomogeneous p ∧ N.HasPeriodicLifts p (p - 1) ∧
      ∃ (b : (Fin 1 → ℤ) → N.Factor (p - 1)) (f : (Fin 1 → ℤ) → ZMod p),
        f = (fun x => Ring.choose (x 0) p • (1 : ZMod p)) ∧
        (N.factor (p - 1)).IsPolynomialMap b ∧ IsPeriodic p b ∧ N.IsPolynomialMap f ∧
        (∀ x, N.factorMap (p - 1) (f x) = b x) ∧
        (∀ x, f (x + (p : ℤ) • unitVector 0) = f x + 1) ∧ ¬ IsPeriodic p f := by
  have h1 : 1 ≤ p := hp.one_lt.le
  have hG := isFiltration_degreeFiltration (A := ZMod p) h1
  have hcube : ∀ (m : ℕ) (c : (Fin m → Fin 2) → ZMod p), IsDegreeLT (Fin m) (p + 1) c →
      c ∈ (degreeNilspace (ZMod p) p h1).cube m :=
    fun _ _ hc => mem_degreeNilspace_cube_iff.2 hc
  have hall : ∀ x y : ZMod p, (degreeNilspace (ZMod p) p h1).factorMap (p - 1) x =
      (degreeNilspace (ZMod p) p h1).factorMap (p - 1) y := by
    intro x y
    refine Nilspace.factorMap_eq_iff.2 ((rel_ofFiltration_iff hG).2 ?_)
    show y - x ∈ (if p - 1 + 1 ≤ p then ⊤ else ⊥ : AddSubgroup (ZMod p))
    rw [ite_eq_left (by omega)]
    exact AddSubgroup.mem_top _
  have hf : IsPolynomialLT (p + 1) (fun x : Fin 1 → ℤ => Ring.choose (x 0) p • (1 : ZMod p)) := by
    have h := (isPolynomialLT_choose (0 : Fin 1) p).smul (IsPolynomialLT.const (1 : ZMod p))
    rwa [Nat.add_sub_cancel] at h
  have hstep : ∀ x : Fin 1 → ℤ,
      Ring.choose ((x + (p : ℤ) • unitVector (0 : Fin 1) : Fin 1 → ℤ) 0) p • (1 : ZMod p) =
        Ring.choose (x 0) p • (1 : ZMod p) + 1 := by
    intro x
    have hx : (x + (p : ℤ) • unitVector (0 : Fin 1) : Fin 1 → ℤ) 0 = x 0 + p := by simp [unitVector]
    have h := choose_add_prime_add_smul hp (zmod_nsmul_self_eq_zero p 1) (x 0) 0
    rw [Nat.zero_add, Ring.choose_zero_right, one_smul] at h
    rw [hx, h]
  refine ⟨degreeNilspace (ZMod p) p h1, rfl, ?_, isStep_degreeNilspace h1, ?_, ?_,
    fun _ => (degreeNilspace (ZMod p) p h1).factorMap (p - 1) 0,
    fun x => Ring.choose (x 0) p • (1 : ZMod p), rfl,
    fun m _ _ => ⟨fun _ => 0, hcube m _ (IsDegreeLT.zero _), rfl⟩, fun _ _ => rfl,
    fun m x h => hcube m _ (hf m x h), fun _ => hall _ _, hstep, fun h => ?_⟩
  · have : NeZero p := ⟨hp.ne_zero⟩
    infer_instance
  · refine isHomogeneous_ofFiltration hp hG (k := p) ?_ fun _ a _ => ?_
    · show (if p + 1 ≤ p then ⊤ else ⊥ : AddSubgroup (ZMod p)) = ⊥
      rw [ite_eq_right (by omega)]
    · rw [zmod_nsmul_self_eq_zero]
      exact zero_mem _
  · exact fun _ b _ _ => ⟨fun _ => 0, fun m _ _ => hcube m _ (IsDegreeLT.zero _),
      fun _ _ => rfl, fun x => (hall 0 (Quotient.out (b x))).trans (Nilspace.factorMap_out _)⟩
  · have h2 := (hstep 0).symm.trans (h 0 0)
    have h3 : (1 : ZMod p) = 0 := add_left_cancel (h2.trans (add_zero _).symm)
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero h3

end P0018Structure
