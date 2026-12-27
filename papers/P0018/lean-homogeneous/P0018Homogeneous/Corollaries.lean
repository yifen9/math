module

public import P0018Homogeneous.Theorems
public import Mathlib.GroupTheory.PGroup

@[expose] public section

namespace P0018Homogeneous

open B0058 B0058.Nilspace

universe u

theorem cor_homogeneity_forms {p : ℕ} (hp : p.Prime) {k : ℕ} {X : Type u} (N : Nilspace X)
    (hk : N.IsStep k) :
    (N.IsHomogeneous p ↔ N.IsWeaklyHomogeneous p) ∧
      (N.IsWeaklyHomogeneous p ↔ N.IsWeaklyHomogeneousInDimension p k) := by
  have h1 : N.IsHomogeneous p → N.IsWeaklyHomogeneous p := by
    intro h n
    exact isWeaklyHomogeneousInDimension_of_isHomogeneous hp.two_le hk h n
  refine ⟨⟨h1, thm_weakly_homogeneous p hp X N⟩, ⟨fun h => h k, fun h => h1 ?_⟩⟩
  exact (thm_step_homogeneous p hp k X N hk).2 h

theorem cor_cube_extension {k : ℕ} {X : Type u} (N : Nilspace X) (hk : N.IsStep k) {n : ℕ}
    {c : (Fin n → Fin 2) → X} (hc : c ∈ N.cube n) :
    ∃ g : (Fin n → ℤ) → X,
      (CubeStructure.degree 1 (Fin n → ℤ)).IsMorphism N.toCubeStructure g ∧
        ∀ v, g (fun i => ((v i : ℕ) : ℤ)) = c v := by
  obtain ⟨g, hg, hgc⟩ := exists_isPolynomialMap_eq k N hk hc
  exact ⟨g, isMorphism_degree_one_iff.2 hg, hgc⟩

theorem cor_structure_group_top {p : ℕ} (hp : p.Prime) {m : ℕ} {X : Type u} (N : Nilspace X)
    (hk : N.IsStep (m + 1)) (h : N.IsHomogeneous p) (τ : N.StructureGroup m hk) :
    p • τ = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact nsmul_eq_zero_of_isWeaklyHomogeneousInDimension hk
    (isWeaklyHomogeneousInDimension_of_isHomogeneous hp.two_le hk h (m + 1)) τ

theorem cor_structure_group_factor {p : ℕ} (hp : p.Prime) {k : ℕ} {X : Type u}
    (N : Nilspace X) (hk : N.IsStep k) (h : N.IsHomogeneous p) (s : ℕ)
    (τ : (N.factor (s + 1)).StructureGroup s (factor_isStep (s + 1))) : p • τ = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact nsmul_eq_zero_of_isWeaklyHomogeneousInDimension (factor_isStep (s + 1))
    ((isWeaklyHomogeneousInDimension_of_isHomogeneous hp.two_le hk h (s + 1)).factor (s + 1)) τ

theorem card_eq_mul {m : ℕ} {X : Type u} (N : Nilspace X) (hk : N.IsStep (m + 1)) :
    Nat.card X = Nat.card (N.Factor m) * Nat.card (N.StructureGroup m hk) := by
  have hr : ∀ x : X, N.Rel m (Quotient.out (N.factorMap m x)) x := fun x =>
    factorMap_eq_iff.1 (factorMap_out (N.factorMap m x))
  have hq : ∀ (a : N.Factor m) (τ : N.StructureGroup m hk),
      N.factorMap m (τ +ᵥ Quotient.out a) = a := fun a τ =>
    (factorMap_eq_iff.2 (StructureGroup.rel_vadd τ (Quotient.out a)).symm).trans
      (factorMap_out a)
  have e : X ≃ N.Factor m × N.StructureGroup m hk :=
    { toFun := fun x => (N.factorMap m x, difference hk (Quotient.out (N.factorMap m x)) x)
      invFun := fun q => q.2 +ᵥ Quotient.out q.1
      left_inv := fun x => difference_vadd (hr x)
      right_inv := fun q => Prod.ext (hq q.1 q.2) (by
        show difference hk (Quotient.out (N.factorMap m (q.2 +ᵥ Quotient.out q.1)))
          (q.2 +ᵥ Quotient.out q.1) = q.2
        rw [hq q.1 q.2]
        exact difference_eq rfl) }
  rw [Nat.card_congr e, Nat.card_prod]

theorem card_eq_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) {X : Type u} (N : Nilspace X), N.IsStep k → N.IsHomogeneous p → Finite X →
      Nonempty X → ∃ n : ℕ, Nat.card X = p ^ n
  | 0, _, _, hk, _, _, ⟨x⟩ => ⟨0, by
      rw [pow_zero, Nat.card_eq_one_iff_unique]
      exact ⟨⟨eq_of_isStep_zero hk⟩, ⟨x⟩⟩⟩
  | m + 1, _, N, hk, h, hX, ⟨x⟩ => by
    have := hX
    have : Fact p.Prime := ⟨hp⟩
    have hF : (N.factor m).IsHomogeneous p :=
      (thm_step_homogeneous p hp m _ (N.factor m) (factor_isStep m)).2
        ((isWeaklyHomogeneousInDimension_of_isHomogeneous hp.two_le hk h m).factor m)
    have hFin : Finite (N.Factor m) :=
      Finite.of_surjective (N.factorMap m) fun q => ⟨Quotient.out q, factorMap_out q⟩
    obtain ⟨a, ha⟩ := card_eq_prime_pow hp m (N.factor m) (factor_isStep m) hF hFin
      ⟨N.factorMap m x⟩
    have hG : Finite (N.StructureGroup m hk) :=
      Finite.of_injective (fun τ => τ +ᵥ x) fun _ _ hab => StructureGroup.eq_of_vadd_eq hab
    have : Finite (Multiplicative (N.StructureGroup m hk)) := hG
    have hP : IsPGroup p (Multiplicative (N.StructureGroup m hk)) := fun g => ⟨1, by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, pow_one]
      exact cor_structure_group_top hp N hk h _⟩
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 hP
    have hb' : Nat.card (N.StructureGroup m hk) = p ^ b := hb
    refine ⟨a + b, ?_⟩
    rw [card_eq_mul N hk, ha, hb', pow_add]

theorem cor_card {p : ℕ} (hp : p.Prime) {k : ℕ} {X : Type u} [Finite X] [Nonempty X]
    (N : Nilspace X) (hk : N.IsStep k) (h : N.IsHomogeneous p) : ∃ n : ℕ, Nat.card X = p ^ n :=
  card_eq_prime_pow hp k N hk h inferInstance inferInstance

theorem cor_step_zero {X : Type u} (N : Nilspace X) (hk : N.IsStep 0) :
    Subsingleton X ∧ ∀ p : ℕ, p.Prime → N.IsHomogeneous p := by
  refine ⟨⟨eq_of_isStep_zero hk⟩, fun p hp => ?_⟩
  refine (thm_step_homogeneous p hp 0 X N hk).2 ?_
  intro c _
  refine ⟨fun _ => c 0, ?_, fun _ => eq_of_isStep_zero hk _ _⟩
  intro m c' _
  have h0 := mem_cubeOn_fin.1 (const_mem_cubeOn (N := N) (ι := Fin m) (c 0))
  exact h0

theorem cor_empty {X : Type u} [IsEmpty X] :
    Nonempty (Nilspace X) ∧
      ∀ (N : Nilspace X) (p k : ℕ), N.IsStep k ∧ N.IsHomogeneous p ∧ N.IsWeaklyHomogeneous p := by
  refine ⟨⟨{ cube := fun _ => Set.univ,
              comp_mem := fun _ _ _ _ => Set.mem_univ _,
              ergodic := fun _ => Set.mem_univ _,
              corner_completion := fun _ c _ => (IsEmpty.false (c 0)).elim }⟩, ?_⟩
  intro N p k
  refine ⟨?_, ?_, ?_⟩
  · intro c _ c' _ _
    funext v
    exact (IsEmpty.false (c v)).elim
  · intro n f _
    exact (IsEmpty.false (f 0)).elim
  · intro n c _
    exact (IsEmpty.false (c 0)).elim

theorem subsingleton_factor_zero {X : Type u} (N : Nilspace X) : Subsingleton (N.Factor 0) :=
  (cor_step_zero (N.factor 0) (factor_isStep 0)).1

theorem periodize_zero {n : ℕ} {α : Type*} (f : (Fin n → ℤ) → α) (x : Fin n → ℤ) :
    B0058.periodize 0 f x = f (fun i => ((x i).natAbs : ℤ)) :=
  rfl

theorem cocycle_eq_zero_of_fin_zero {A : Type*} [AddCommGroup A] {r : ℕ}
    (ε : (Fin 0 → ℤ) → (Fin (r + 1) → Fin 0 → ℤ) → A)
    (hadd : ∀ x (h : Fin r → Fin 0 → ℤ) a b, ε x (Fin.snoc h (a + b)) =
      ε x (Fin.snoc h a) + ε (x + a) (Fin.snoc h b))
    (x : Fin 0 → ℤ) (h : Fin (r + 1) → Fin 0 → ℤ) : ε x h = 0 := by
  rw [← Fin.snoc_init_self h]
  exact B0058.cocycle_last_eq_zero ε hadd _ (fun _ i => i.elim0) x _

theorem mem_cubeOn_of_faces_of_card_le {X : Type u} {N : Nilspace X} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (hι : Fintype.card ι ≤ k + 1) {c : (ι → Fin 2) → X}
    (hc : ∀ T : Finset ι, T.card ≤ k + 1 → ∀ b : ι → Fin 2,
      (fun w : T → Fin 2 => c (B0058.faceMap T b w)) ∈ N.cubeOn T) : c ∈ N.cubeOn ι := by
  have e : (fun v : ι → Fin 2 =>
      c (B0058.faceMap Finset.univ 0 (v ∘ fun t : (Finset.univ : Finset ι) => t.1))) = c :=
    funext fun v => congrArg c (funext fun i => dite_eq_left (Finset.mem_univ i))
  rw [← e]
  exact comp_mem_cubeOn (hc Finset.univ (by rwa [Finset.card_univ]) 0)
    (IsDiscreteCubeMorphism.reindex (fun t : (Finset.univ : Finset ι) => t.1))

theorem exists_cube_of_downward_closed_of_forall_not {X : Type u} {N : Nilspace X} {ι : Type*}
    [Fintype ι] (H : Finset ι → Prop) (hH : ∀ T, ¬ H T) (f : (ι → Fin 2) → X) :
    (fun _ : ι → Fin 2 => f 0) ∈ N.cubeOn ι ∧ ∀ v, H (B0058.support v) → f 0 = f v :=
  ⟨const_mem_cubeOn (f 0), fun _ hv => (hH _ hv).elim⟩

theorem tricube_mem_partial_of_forall {X : Type u} {N : Nilspace X} {ι : Type*} [Fintype ι]
    (P : ι → Prop) [DecidablePred P] (hP : ∀ i, P i) (G : (ι → Fin 3) → X) :
    (fun v : ι → Fin 2 => G (fun i => B0058.finAdd (if P i then 0 else v i) (v i))) ∈
        N.cubeOn ι ↔
      (fun v : ι → Fin 2 => G (fun i => B0058.finAdd ((0 : ι → Fin 2) i) (v i))) ∈
        N.cubeOn ι := by
  simp [hP]

theorem isDegreeLT_zero_iff {ι A : Type*} [Fintype ι] [AddCommGroup A] {f : (ι → Fin 2) → A} :
    B0058.IsDegreeLT ι 0 f ↔ ∀ v, f v = 0 := by
  constructor
  · rintro ⟨a, ha, hf⟩ v
    rw [hf v]
    unfold B0058.monomialSum
    exact Finset.sum_eq_zero fun S _ => by rw [ha S (Nat.zero_le _), ite_self]
  · intro h
    exact ⟨0, fun _ _ => rfl, fun v => by simp [B0058.monomialSum, h v]⟩

theorem isPeriodic_zero {n : ℕ} {α : Type*} (F : (Fin n → ℤ) → α) : B0058.IsPeriodic 0 F := by
  intro x i
  simp

theorem periodDifference_zero {X : Type u} {N : Nilspace X} {m : ℕ} (hk : N.IsStep (m + 1))
    {n : ℕ} (f : (Fin n → ℤ) → X) (u x : Fin n → ℤ) : periodDifference hk 0 f u x = 0 := by
  unfold periodDifference
  simp only [Nat.cast_zero, zero_smul, add_zero]
  exact difference_self (hk := hk) _

theorem fin_zero_false (r : Fin 0) : False :=
  r.elim0

theorem subsingleton_of_forall_one_nsmul {A : Type*} [AddCommGroup A] (h : ∀ z : A, 1 • z = 0) :
    Subsingleton A :=
  ⟨fun a b => by
    have ha := h a
    have hb := h b
    rw [one_nsmul] at ha hb
    rw [ha, hb]⟩

theorem rel_zero {X : Type u} (N : Nilspace X) (x y : X) : N.Rel 0 x y := by
  show pointArrow (α := Fin (0 + 1)) x y ∈ N.cubeOn (Fin (0 + 1))
  exact mem_cubeOn_of_card_le_one (N := N) (by simp) _

theorem cor_degree_zero_ergodic_iff {A : Type u} [AddCommGroup A] :
    ((∀ c : (Fin 1 → Fin 2) → A, c ∈ (CubeStructure.degree 0 A).cube 1) ↔ Subsingleton A) ∧
      ((∃ N : Nilspace A, N.toCubeStructure = CubeStructure.degree 0 A) ↔ Subsingleton A) := by
  have hmem : Subsingleton A → ∀ (n : ℕ) (c : (Fin n → Fin 2) → A),
      c ∈ (CubeStructure.degree 0 A).cube n :=
    fun _ _ _ => ⟨0, fun _ _ => rfl, fun _ => Subsingleton.elim _ _⟩
  have h1 : (∀ c : (Fin 1 → Fin 2) → A, c ∈ (CubeStructure.degree 0 A).cube 1) →
      Subsingleton A := by
    intro h
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, ha, hc⟩ := h fun v => if v 0 = 1 then y else x
    have hv : ∀ v : Fin 1 → Fin 2,
        (fun v : Fin 1 → Fin 2 => if v 0 = 1 then y else x) v = a ∅ := by
      intro v
      rw [hc v, Finset.sum_eq_single ∅]
      · exact ite_eq_left fun i hi => by simp at hi
      · intro S _ hS
        rw [ha S (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS)), ite_self]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    have hx := hv 0
    have hy := hv 1
    simp at hx hy
    exact hx.trans hy.symm
  refine ⟨⟨h1, fun hA c => hmem hA 1 c⟩, ⟨?_, fun hA => ?_⟩⟩
  · rintro ⟨N, hN⟩
    refine h1 fun c => ?_
    rw [← hN]
    exact N.ergodic c
  · exact ⟨⟨CubeStructure.degree 0 A, fun _ _ _ _ => hmem hA _ _, fun c => hmem hA 1 c,
      fun _ c _ => ⟨c, hmem hA _ c, fun _ _ => rfl⟩⟩, rfl⟩

def indiscreteNilspace (X : Type u) : Nilspace X where
  cube _ := Set.univ
  comp_mem _ _ _ _ := Set.mem_univ _
  ergodic _ := Set.mem_univ _
  corner_completion _ c _ := ⟨c, Set.mem_univ _, fun _ _ => rfl⟩

theorem cor_lift_not_periodic {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∃ (X : Type) (N : Nilspace X), N.IsHomogeneous p ∧ N.HasPeriodicLifts p m ∧
      ∃ (b : (Fin 1 → ℤ) → N.Factor m) (f : (Fin 1 → ℤ) → X),
        (N.factor m).IsPolynomialMap b ∧ IsPeriodic p b ∧ N.IsPolynomialMap f ∧
          (∀ x, N.factorMap m (f x) = b x) ∧ ¬ IsPeriodic p f := by
  refine ⟨Fin 1 → ℤ, indiscreteNilspace _, fun _ _ _ _ _ _ => Set.mem_univ _,
    fun _ b _ hb => ⟨fun x => Quotient.out (b x), fun _ _ _ => Set.mem_univ _,
      fun x i => congrArg Quotient.out (hb x i), fun x => factorMap_out (b x)⟩,
    fun x => (indiscreteNilspace _).factorMap m x, fun x => x,
    fun _ x h => ⟨fun v => parallelepiped x h v, Set.mem_univ _, rfl⟩,
    fun _ _ => factorMap_eq_iff.2 ⟨m + 1, Equiv.refl _, Set.mem_univ _⟩,
    fun _ _ _ => Set.mem_univ _, fun _ => rfl, ?_⟩
  intro h
  have h1 := congrFun (h 0 0) 0
  have h2 : ((0 : Fin 1 → ℤ) + (p : ℤ) • unitVector (0 : Fin 1)) 0 = (p : ℤ) := by
    simp [unitVector]
  have h3 : (p : ℤ) = 0 := h2.symm.trans h1
  exact hp.ne_zero (by exact_mod_cast h3)

end P0018Homogeneous
