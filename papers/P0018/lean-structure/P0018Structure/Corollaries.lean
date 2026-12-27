module

public import P0018Structure.Theorems
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Finiteness

public section

namespace P0018Structure

open B0058 B0063

universe u

theorem subsingleton_of_isStep_zero {X : Type*} (N : Nilspace X) (hN : N.IsStep 0) :
    Subsingleton X := by
  refine ⟨fun x y => ?_⟩
  have h := hN (fun _ => x) (N.ergodic _) (fun v => if v = 1 then y else x) (N.ergodic _)
    fun v hv => by simp [hv]
  simpa using congrFun h 1

theorem filtered_isMorphism_degree {A : Type*} [AddCommGroup A] {G : ℕ → AddSubgroup A}
    (hG : IsFiltration G) {k : ℕ} (hk : G (k + 1) = ⊥) :
    (CubeStructure.filtered G).IsMorphism (CubeStructure.degree k A) id := fun _ _ hc =>
  mem_degree_iff.2 ((mem_filtered_iff.1 hc).isDegreeLT hG.antitone hk)

theorem isMorphism_degree_restrict {X A : Type*} [AddCommGroup A] (C : CubeStructure X) (k : ℕ)
    (f : X → A) (hm : C.IsMorphism (CubeStructure.degree k A) f) (H : AddSubgroup A)
    (hH : ∀ x, f x ∈ H) : C.IsMorphism (CubeStructure.degree k H) (fun x => ⟨f x, hH x⟩) := by
  intro n c hc
  obtain ⟨a, ha, hca⟩ := mem_degree_iff.1 (hm n c hc)
  refine mem_degree_iff.2 ⟨mobius (fun v => (⟨f (c v), hH (c v)⟩ : H)), fun S hS => ?_,
    fun v => (sum_mobius (fun v => (⟨f (c v), hH (c v)⟩ : H)) v).symm⟩
  exact Subtype.ext (((mobius_map H.subtype (fun v => (⟨f (c v), hH (c v)⟩ : H)) S).symm.trans
    (mobius_eq_of_sum (f := fun v => f (c v)) (a := a) hca S)).trans (ha S hS))

theorem cor_abelian_empty (p k : ℕ) : ∃ N : Nilspace PEmpty.{u + 1}, N.IsStep k ∧
    N.IsHomogeneous p ∧ ¬ ∃ (A : Type u) (_ : AddCommGroup A) (G : ℕ → AddSubgroup A),
      IsFiltration G ∧ IsHomogeneousFiltration p G ∧ G (k + 1) = ⊥ ∧ ∃ e : PEmpty.{u + 1} ≃ A,
        CubeStructure.IsIsomorphism N.toCubeStructure (CubeStructure.filtered G) e := by
  refine ⟨{ cube := fun _ => Set.univ
            comp_mem := fun _ _ _ _ => Set.mem_univ _
            ergodic := fun _ => Set.mem_univ _
            corner_completion := fun _ c _ => ⟨c, Set.mem_univ _, fun _ _ => rfl⟩ },
    fun c _ _ _ _ => funext fun v => (c v).elim, fun _ _ _ _ _ _ => Set.mem_univ _, ?_⟩
  rintro ⟨A, _, G, -, -, -, e, -⟩
  exact (e.symm 0).elim

theorem cor_group_homogeneous {A : Type*} [AddCommGroup A] {G : ℕ → AddSubgroup A} {p : ℕ}
    (hp : p.Prime) (hG : IsFiltration G) {k : ℕ} (hk : G (k + 1) = ⊥) :
    (Nilspace.ofFiltration G hG).IsHomogeneous p ↔ IsHomogeneousFiltration p G :=
  ⟨isHomogeneousFiltration_of_isHomogeneous hp hG, isHomogeneous_ofFiltration hp hG hk⟩

theorem cor_abelian_iff {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≤ p + 1) {X : Type u} [Finite X]
    [Nonempty X] (N : Nilspace X) (hN : N.IsStep k) :
    N.IsHomogeneous p ↔ ∃ (A : Type u) (_ : AddCommGroup A) (G : ℕ → AddSubgroup A),
      IsFiltration G ∧ IsHomogeneousFiltration p G ∧ G (k + 1) = ⊥ ∧ ∃ e : X ≃ A,
        CubeStructure.IsIsomorphism N.toCubeStructure (CubeStructure.filtered G) e := by
  refine ⟨fun h => thm_abelian p hp k hk X N hN h, ?_⟩
  rintro ⟨A, _, G, hG, hH, hGk, e, he⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  refine B0063.Nilspace.isHomogeneous_of_isIsomorphism (N := Nilspace.ofFiltration G hG)
    (e := e.symm) ⟨he.2, ?_⟩ (isHomogeneous_ofFiltration hp hG hGk hH)
  rw [Equiv.symm_symm]
  exact he.1

theorem cor_abelian_degree : ∀ (p : ℕ), p.Prime → ∀ (k : ℕ), k ≤ p + 1 → ∀ (X : Type u)
    [Finite X] [Nonempty X] (N : Nilspace X), N.IsStep k → N.IsHomogeneous p →
      ∃ (A : Type u) (_ : AddCommGroup A) (G : ℕ → AddSubgroup A), IsFiltration G ∧
        IsHomogeneousFiltration p G ∧ G (k + 1) = ⊥ ∧ ∃ e : X ≃ A,
          CubeStructure.IsIsomorphism N.toCubeStructure (CubeStructure.filtered G) e ∧
            N.toCubeStructure.IsMorphism (CubeStructure.degree k A) e := by
  intro p hp k hk X _ _ N hN hNp
  obtain ⟨A, _, G, hG, hH, hGk, e, he⟩ := thm_abelian p hp k hk X N hN hNp
  exact ⟨A, inferInstance, G, hG, hH, hGk, e, he, fun n c hc =>
    filtered_isMorphism_degree hG hGk n _ (he.1 n c hc)⟩

theorem cor_subabelian_of_abelian : ∀ (p : ℕ), p.Prime → ∀ (k : ℕ), k ≤ p + 1 →
    ∀ (X : Type u) [Finite X] (N : Nilspace X), N.IsStep k → N.IsHomogeneous p →
      ∃ (A : Type u) (_ : AddCommGroup A) (f : X → A), Function.Injective f ∧
        N.toCubeStructure.IsMorphism (CubeStructure.degree k A) f := by
  intro p hp k hk X _ N hN hNp
  rcases isEmpty_or_nonempty X with _ | _
  · exact ⟨PUnit, inferInstance, fun _ => PUnit.unit, fun x => isEmptyElim x,
      fun _ c _ => isEmptyElim (c 0)⟩
  · obtain ⟨A, _, G, -, -, -, e, -, hm⟩ := cor_abelian_degree p hp k hk X N hN hNp
    exact ⟨A, inferInstance, e, e.injective, hm⟩

theorem cor_abelian_exponent : ∀ (p : ℕ), p.Prime → ∀ (k : ℕ), k ≤ p + 1 → ∀ (X : Type u)
    [Finite X] [Nonempty X] (N : Nilspace X), N.IsStep k → N.IsHomogeneous p →
      ∃ (A : Type u) (_ : AddCommGroup A) (G : ℕ → AddSubgroup A), IsFiltration G ∧
        IsHomogeneousFiltration p G ∧ G (k + 1) = ⊥ ∧ (∃ e : X ≃ A,
          CubeStructure.IsIsomorphism N.toCubeStructure (CubeStructure.filtered G) e) ∧
            ∀ a : A, p ^ ((k + p - 2) / (p - 1)) • a = 0 := by
  intro p hp k hk X _ _ N hN hNp
  obtain ⟨A, _, G, hG, hH, hGk, he⟩ := thm_abelian p hp k hk X N hN hNp
  refine ⟨A, inferInstance, G, hG, hH, hGk, he, fun a => ?_⟩
  have hp2 := hp.two_le
  have h1 : a ∈ G 1 := by
    rw [hG.2.1]
    exact AddSubgroup.mem_top a
  have h2 := hH.zpow_smul_mem hp2 hG (m := k + 1) h1
  have h3 : ceilExponent p 1 (k + 1) = (k + p - 2) / (p - 1) := by
    unfold ceilExponent
    congr 1
    omega
  rw [h3, ← Nat.cast_pow, natCast_zsmul, hGk, AddSubgroup.mem_bot] at h2
  exact h2

theorem cor_card : ∀ (p : ℕ), p.Prime → ∀ (k : ℕ) (X : Type u) [Finite X] [Nonempty X]
    (N : Nilspace X), N.IsStep k → N.IsHomogeneous p → ∃ n, Nat.card X = p ^ n := by
  intro p hp k
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  induction k with
  | zero =>
    intro X _ _ N hN _
    have := subsingleton_of_isStep_zero N hN
    have : Unique X := uniqueOfSubsingleton (Classical.arbitrary X)
    exact ⟨0, by rw [pow_zero]; exact Nat.card_unique⟩
  | succ m ih =>
    intro X _ _ N hN hNp
    have : Finite (N.Factor m) := inferInstanceAs (Finite (Quotient (N.relSetoid m)))
    have : Nonempty (N.Factor m) := ⟨N.factorMap m (Classical.arbitrary X)⟩
    obtain ⟨a, ha⟩ := ih (N.Factor m) (N.factor m) (Nilspace.factor_isStep m)
      (B0063.Nilspace.IsHomogeneous.factor hp hN hNp m)
    have hZ : Finite (N.StructureGroup m hN) :=
      inferInstanceAs (Finite {τ : X → X // N.IsTranslation (m + 1) τ})
    have : Finite (Multiplicative (N.StructureGroup m hN)) := hZ
    have htor : ∀ τ : N.StructureGroup m hN, p • τ = 0 := fun τ =>
      Nilspace.nsmul_eq_zero_of_isWeaklyHomogeneousInDimension hN
        (Nilspace.isWeaklyHomogeneousInDimension_of_isHomogeneous hp.two_le hN hNp (m + 1)) τ
    have hP : IsPGroup p (Multiplicative (N.StructureGroup m hN)) := fun g =>
      ⟨1, Multiplicative.toAdd.injective (by rw [pow_one, toAdd_pow, toAdd_one]; exact htor _)⟩
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 hP
    have hb' : Nat.card (N.StructureGroup m hN) = p ^ b := hb
    have hinj : Function.Injective (fun z : N.StructureGroup m hN × N.Factor m =>
        z.1 +ᵥ Quotient.out z.2) := by
      rintro ⟨τ, q⟩ ⟨τ', q'⟩ h
      dsimp only at h
      have e1 := Nilspace.factorMap_eq_iff.2 (Nilspace.StructureGroup.rel_vadd τ (Quotient.out q))
      have e2 :=
        Nilspace.factorMap_eq_iff.2 (Nilspace.StructureGroup.rel_vadd τ' (Quotient.out q'))
      rw [Nilspace.factorMap_out] at e1 e2
      have hq : q = q' := e1.trans ((congrArg (N.factorMap m) h).trans e2.symm)
      subst hq
      rw [Nilspace.StructureGroup.eq_of_vadd_eq h]
    have hsurj : Function.Surjective (fun z : N.StructureGroup m hN × N.Factor m =>
        z.1 +ᵥ Quotient.out z.2) := by
      intro x
      obtain ⟨τ, hτ⟩ := Nilspace.StructureGroup.exists_vadd_eq (hk := hN)
        (Nilspace.factorMap_eq_iff.1 (Nilspace.factorMap_out (N.factorMap m x)))
      exact ⟨(τ, N.factorMap m x), hτ⟩
    refine ⟨b + a, ?_⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩), Nat.card_prod, hb', ha, pow_add]

theorem cor_structureGroup_torsion : ∀ (p : ℕ), p.Prime → ∀ (k : ℕ) (X : Type u)
    (N : Nilspace X), N.IsStep k → N.IsHomogeneous p → ∀ (s : ℕ)
      (τ : (N.factor (s + 1)).StructureGroup s (Nilspace.factor_isStep (s + 1))), p • τ = 0 := by
  intro p hp _ X N hN hNp s τ
  have : NeZero p := ⟨hp.ne_zero⟩
  exact Nilspace.nsmul_eq_zero_of_isWeaklyHomogeneousInDimension (Nilspace.factor_isStep (s + 1))
    (Nilspace.isWeaklyHomogeneousInDimension_of_isHomogeneous hp.two_le
      (Nilspace.factor_isStep (s + 1)) (B0063.Nilspace.IsHomogeneous.factor hp hN hNp (s + 1))
      (s + 1)) τ

theorem cor_translation_order {X : Type*} [Finite X] {N : Nilspace X} {k : ℕ} (hN : N.IsStep k)
    {p : ℕ} (hp : p.Prime) (hNp : N.IsHomogeneous p) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {σ : Equiv.Perm X}
    (hσ : B0063.Nilspace.IsTranslationOfHeight N ℓ σ) :
    orderOf σ ∣ p ^ ((k + 1 - ℓ + (p - 2)) / (p - 1)) := by
  apply orderOf_dvd_of_pow_eq_one
  have h := hσ.zpow_eq_one hN hp hNp hℓ (n := ((p ^ ceilExponent p ℓ (k + 1) : ℕ) : ℤ))
    (dvd_of_eq (Nat.cast_pow p _).symm)
  rw [zpow_natCast] at h
  exact h

theorem cor_subabelian_fg : ∀ (p : ℕ), p.Prime → ∀ (k : ℕ), k ≤ p + 2 → ∀ (X : Type u)
    [Finite X] (N : Nilspace X), N.IsStep k → N.IsHomogeneous p →
      ∃ (A : Type u) (_ : AddCommGroup A), AddGroup.FG A ∧ ∃ f : X → A, Function.Injective f ∧
        N.toCubeStructure.IsMorphism (CubeStructure.degree k A) f := by
  intro p hp k hk X _ N hN hNp
  obtain ⟨A, _, f, hf, hm⟩ := thm_subabelian p hp k hk X N hN hNp
  exact ⟨AddSubgroup.closure (Set.range f), inferInstance, inferInstance,
    fun x => ⟨f x, AddSubgroup.subset_closure ⟨x, rfl⟩⟩,
    fun x y h => hf (congrArg Subtype.val h),
    isMorphism_degree_restrict _ k f hm (AddSubgroup.closure (Set.range f))
      fun x => AddSubgroup.subset_closure ⟨x, rfl⟩⟩

theorem cor_subabelian_empty (k : ℕ) {X : Type u} [IsEmpty X] (N : Nilspace X) :
    ∃ (A : Type u) (_ : AddCommGroup A) (f : X → A), Function.Injective f ∧
      N.toCubeStructure.IsMorphism (CubeStructure.degree k A) f :=
  ⟨PUnit, inferInstance, fun _ => PUnit.unit, fun x => isEmptyElim x,
    fun _ c _ => isEmptyElim (c 0)⟩

theorem cor_subabelian_circle : ∀ (p : ℕ), p.Prime → ∀ (k : ℕ), k ≤ p + 2 → ∀ (X : Type u)
    [Finite X] (N : Nilspace X), N.IsStep k → N.IsHomogeneous p →
      ∃ (r : ℕ) (f : X → Fin r → AddCircle (1 : ℚ)), Function.Injective f ∧
        N.toCubeStructure.IsMorphism (CubeStructure.degree k (Fin r → AddCircle (1 : ℚ))) f := by
  intro p hp k hk X _ N hN hNp
  classical
  obtain ⟨A, _, f, hf, hm⟩ := thm_subabelian p hp k hk X N hN hNp
  have : Fintype X := Fintype.ofFinite X
  have hχ : ∀ q : {q : X × X // q.1 ≠ q.2}, ∃ χ : CharacterModule A,
      χ (f q.1.1 - f q.1.2) ≠ 0 := fun q =>
    CharacterModule.exists_character_apply_ne_zero_of_ne_zero
      (sub_ne_zero.2 fun h => q.2 (hf h))
  choose χ hχ using hχ
  let e := Fintype.equivFin {q : X × X // q.1 ≠ q.2}
  let F : X → Fin (Fintype.card {q : X × X // q.1 ≠ q.2}) → AddCircle (1 : ℚ) :=
    fun x i => χ (e.symm i) (f x)
  refine ⟨_, F, fun x y hxy => ?_, fun d c hc => ?_⟩
  · by_contra hne
    apply hχ ⟨(x, y), hne⟩
    have h1 := congrFun hxy (e ⟨(x, y), hne⟩)
    simp only [F, Equiv.symm_apply_apply] at h1
    show χ ⟨(x, y), hne⟩ (f x - f y) = 0
    rw [map_sub, h1, sub_self]
  · refine mem_degree_iff.2 (isDegreeLT_iff.2 fun S hS => ?_)
    funext i
    have hi : (mobius (fun v => F (c v)) S) i = mobius (fun v => F (c v) i) S :=
      (mobius_map (Pi.evalAddMonoidHom (fun _ => AddCircle (1 : ℚ)) i) (fun v => F (c v)) S).symm
    show mobius (fun v => F (c v)) S i = 0
    rw [hi]
    exact isDegreeLT_iff.1 (IsDegreeLT.map (mem_degree_iff.1 (hm d c hc)) (χ (e.symm i))) S hS

theorem arrow_empty_not_symm : ∃ (X : Type) (N : Nilspace X) (f₀ f₁ : (Fin 2 → Fin 2) → X),
    Nilspace.arrow (α := Empty) f₀ f₁ ∈ N.cubeOn (Empty ⊕ Fin 2) ∧
      Nilspace.arrow (α := Empty) f₁ f₀ ∉ N.cubeOn (Empty ⊕ Fin 2) := by
  have harrow : ∀ f g : (Fin 2 → Fin 2) → ℤ,
      Nilspace.arrow (α := Empty) f g = fun v => g (fun b => v (Sum.inr b)) :=
    fun _ _ => funext fun _ => Nilspace.arrow_of_forall fun a : Empty => a.elim
  refine ⟨ℤ, degreeNilspace ℤ 1 le_rfl, fun v => if v = 1 then 1 else 0, fun _ => 0, ?_, ?_⟩
  · rw [harrow]
    exact Nilspace.comp_mem_cubeOn
      (Nilspace.const_mem_cubeOn (N := degreeNilspace ℤ 1 le_rfl) (ι := Fin 2) (0 : ℤ))
      (IsDiscreteCubeMorphism.reindex (Sum.inr : Fin 2 → Empty ⊕ Fin 2))
  · rw [harrow]
    intro h
    have h2 := Nilspace.comp_mem_cubeOn h
      (IsDiscreteCubeMorphism.reindex (Sum.elim Empty.elim id : Empty ⊕ Fin 2 → Fin 2))
    have h3 : (fun v : Fin 2 → Fin 2 => if v = 1 then (1 : ℤ) else 0) ∈
        (degreeNilspace ℤ 1 le_rfl).cubeOn (Fin 2) := h2
    have h4 := isDegreeLT_iff.1 (mem_degreeNilspace_cubeOn_iff.1 h3) Finset.univ (by simp)
    have h5 : mobius (fun v : Fin 2 → Fin 2 => if v = 1 then (1 : ℤ) else 0) Finset.univ = 1 :=
      mobius_univ_single_one 1
    rw [h5] at h4
    exact one_ne_zero h4

theorem isHomogeneousFiltration_of_le_one {A : Type*} [AddCommGroup A] {p : ℕ} (hp : p ≤ 1)
    (G : ℕ → AddSubgroup A) : IsHomogeneousFiltration p G := by
  intro i a ha
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · rw [zero_nsmul]
    exact zero_mem _
  · rw [one_nsmul, Nat.add_sub_cancel]
    exact ha

theorem Nilspace.isHomogeneous_one {X : Type*} (N : Nilspace X) : N.IsHomogeneous 1 := by
  intro n f _ m c _
  have h0 : (fun _ : Fin m → Fin 2 => f 0) ∈ N.cube m :=
    Nilspace.mem_cubeOn_fin.1 (Nilspace.const_mem_cubeOn (f 0))
  convert h0 using 1
  funext v
  refine congrArg f (funext fun i => ?_)
  have h1 : (c v i).val = 0 := by
    have := ZMod.val_lt (c v i)
    omega
  simp [h1]

theorem ceilExponent_of_le_one {p : ℕ} (hp : p ≤ 1) (ℓ j : ℕ) : ceilExponent p ℓ j = 0 := by
  unfold ceilExponent
  rw [show p - 1 = 0 by omega, Nat.div_zero]

theorem subsingleton_cyclicProduct_of_le_one {p : ℕ} (hp : p ≤ 1) (k : ℕ) {n : ℕ}
    (ℓ : Fin n → ℕ) : Subsingleton (CyclicProduct p k ℓ) := by
  have h : ∀ i, Subsingleton (ZMod (p ^ ceilExponent p (ℓ i) (k + 1))) := fun i =>
    ZMod.subsingleton_iff.2 (by rw [ceilExponent_of_le_one hp, pow_zero])
  exact ⟨fun x y => funext fun i => @Subsingleton.elim _ (h i) (x i) (y i)⟩

theorem mem_cubeOn_iff_faces {W E A : Type*} [AddCommGroup A] [AddAction A E] {NW : Nilspace W}
    {NE : Nilspace E} {P : E → W} {t : ℕ} (hP : IsExtension A NW NE.toCubeStructure P t)
    (ht : 1 ≤ t) {ι : Type*} [Fintype ι] [DecidableEq ι] {c : (ι → Fin 2) → E} :
    c ∈ NE.cubeOn ι ↔ (fun v => P (c v)) ∈ NW.cubeOn ι ∧
      ∀ T : Finset ι, T.card = t + 1 → ∀ b : ι → Fin 2,
        (fun w : T → Fin 2 => c (faceMap T b w)) ∈ NE.cubeOn T := by
  constructor
  · intro hc
    exact ⟨hP.map_mem_cubeOn hc, fun T _ b =>
      Nilspace.comp_mem_cubeOn hc (IsDiscreteCubeMorphism.faceMap T b)⟩
  · rintro ⟨h1, h2⟩
    exact hP.mem_cubeOn_of_faces ht h1 h2

theorem isParallel_zero {X : Type*} {N : Nilspace X} (x y x' y' : X) :
    N.IsParallel 0 x y x' y' := by
  show _ ∈ N.cubeOn (Fin 0 ⊕ Unit)
  exact Nilspace.mem_cubeOn_of_card_le_one (by simp) _

theorem cor_exists_isLayerFamily {p : ℕ} [Fact p.Prime] {B : Type*} [AddCommGroup B] [Finite B]
    {H : ℕ → AddSubgroup B} (hH : IsFiltration H) (hHp : IsHomogeneousFiltration p H) {m : ℕ}
    (hm : H (m + 1) = ⊥) {j₀ : ℕ} (hj₁ : 1 ≤ j₀) (hj₂ : j₀ ≤ m + 1) :
    ∃ (n : ℕ) (b : Fin n → B) (ℓ : Fin n → ℕ), IsLayerFamily p H j₀ m b ℓ :=
  exists_isLayerFamily hH hHp hm (m + 1 - j₀) j₀ hj₁ (by omega)

end P0018Structure
