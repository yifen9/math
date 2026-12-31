module

public import P0071.Theorems

@[expose] public section

namespace P0071

open B0192 B0192.CrossedProduct MulAction

universe u

variable {K G : Type u} [DivisionRing K] [Group G]

inductive HomogeneousTreeRel (X : CrossedProduct K G) (T : TreeAction G)
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))) :
    FreeAlgebra ℤ (X.TreeGenerator T i) → FreeAlgebra ℤ (X.TreeGenerator T i) → Prop
  | zero : HomogeneousTreeRel X T i (FreeAlgebra.ι ℤ (.inl 0)) 0
  | one : HomogeneousTreeRel X T i (FreeAlgebra.ι ℤ (.inl 1)) 1
  | add (a b : X.R) : HomogeneousTreeRel X T i (FreeAlgebra.ι ℤ (.inl (a + b)))
      (FreeAlgebra.ι ℤ (.inl a) + FreeAlgebra.ι ℤ (.inl b))
  | mul (a b : X.R) : HomogeneousTreeRel X T i (FreeAlgebra.ι ℤ (.inl (a * b)))
      (FreeAlgebra.ι ℤ (.inl a) * FreeAlgebra.ι ℤ (.inl b))
  | vertexZero (v : T.V) : HomogeneousTreeRel X T i (FreeAlgebra.ι ℤ (.inr ⟨v, 0⟩)) 0
  | vertexOne (v : T.V) : HomogeneousTreeRel X T i (FreeAlgebra.ι ℤ (.inr ⟨v, 1⟩)) 1
  | vertexAdd (v : T.V) (a b : (i v).D) :
      HomogeneousTreeRel X T i (FreeAlgebra.ι ℤ (.inr ⟨v, a + b⟩))
        (FreeAlgebra.ι ℤ (.inr ⟨v, a⟩) + FreeAlgebra.ι ℤ (.inr ⟨v, b⟩))
  | vertexMul (v : T.V) (a b : (i v).D) :
      HomogeneousTreeRel X T i (FreeAlgebra.ι ℤ (.inr ⟨v, a * b⟩))
        (FreeAlgebra.ι ℤ (.inr ⟨v, a⟩) * FreeAlgebra.ι ℤ (.inr ⟨v, b⟩))
  | restrict (v : T.V) (s : X.sub (stabilizer G v)) :
      HomogeneousTreeRel X T i (FreeAlgebra.ι ℤ (.inr ⟨v, (i v).map s⟩))
        (FreeAlgebra.ι ℤ (.inl s))
  | conj (h : X.Rˣ) (a : K) (g : G) (hh : (h : X.R) = X.coeff a * X.unit g) (v : T.V)
      (φ : (i v).D ≃+* (i (g • v)).D)
      (hφ : ∀ (s : X.sub (stabilizer G v)) (s' : X.sub (stabilizer G (g • v))),
        (s' : X.R) = h * s * h⁻¹ → φ ((i v).map s) = (i (g • v)).map s')
      (d : (i v).D) :
      HomogeneousTreeRel X T i
        (FreeAlgebra.ι ℤ (.inl (h : X.R)) * FreeAlgebra.ι ℤ (.inr ⟨v, d⟩) *
          FreeAlgebra.ι ℤ (.inl ((h⁻¹ : X.Rˣ) : X.R)))
        (FreeAlgebra.ι ℤ (.inr ⟨g • v, φ d⟩))

variable (X : CrossedProduct K G) (T : TreeAction G)
  (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)))

theorem homogeneousTreeRel_of_treeRel {x y : FreeAlgebra ℤ (X.TreeGenerator T i)}
    (h : X.TreeRel T i x y) : HomogeneousTreeRel X T i x y := by
  cases h with
  | zero => exact .zero
  | one => exact .one
  | add a b => exact .add a b
  | mul a b => exact .mul a b
  | vertexZero v => exact .vertexZero v
  | vertexOne v => exact .vertexOne v
  | vertexAdd v a b => exact .vertexAdd v a b
  | vertexMul v a b => exact .vertexMul v a b
  | restrict v s => exact .restrict v s
  | conj g v φ hφ d => exact .conj (X.unit g) 1 g (by rw [map_one, one_mul]) v φ hφ d

theorem unit_inv_eq_of_eq {h : X.Rˣ} {a : K} {g : G} (ha : a ≠ 0)
    (hh : (h : X.R) = X.coeff a * X.unit g) :
    ((h⁻¹ : X.Rˣ) : X.R) = ((X.unit g)⁻¹ : X.Rˣ) * X.coeff a⁻¹ :=
  Units.inv_eq_of_mul_eq_one_left (by
    rw [hh, mul_assoc, ← mul_assoc (X.coeff a⁻¹), ← map_mul, inv_mul_cancel₀ ha, map_one,
      one_mul, Units.inv_mul])

theorem coeff_ne_zero_of_eq {h : X.Rˣ} {a : K} {g : G}
    (hh : (h : X.R) = X.coeff a * X.unit g) : a ≠ 0 := by
  have := X.nontrivial
  rintro rfl
  exact h.ne_zero (by rw [hh, map_zero, zero_mul])

theorem cor_homogeneous_conj (h : X.Rˣ) (a : K) (g : G) (hh : (h : X.R) = X.coeff a * X.unit g)
    (v : T.V) (φ : (i v).D ≃+* (i (g • v)).D)
    (hφ : ∀ (s : X.sub (stabilizer G v)) (s' : X.sub (stabilizer G (g • v))),
      (s' : X.R) = h * s * h⁻¹ → φ ((i v).map s) = (i (g • v)).map s')
    (d : (i v).D) :
    X.treeRingOf T i h * X.vertexMap T i v d * X.treeRingOf T i ((h⁻¹ : X.Rˣ) : X.R) =
      X.vertexMap T i (g • v) (φ d) := by
  have ha := coeff_ne_zero_of_eq X hh
  have hinv := unit_inv_eq_of_eq X ha hh
  let c : X.sub (stabilizer G (g • v)) := ⟨X.coeff a, X.coeff_mem_sub _ a⟩
  let c' : X.sub (stabilizer G (g • v)) := ⟨X.coeff a⁻¹, X.coeff_mem_sub _ a⁻¹⟩
  have hc : c' * c = 1 := Subtype.ext (by
    show X.coeff a⁻¹ * X.coeff a = 1
    rw [← map_mul, inv_mul_cancel₀ ha, map_one])
  obtain ⟨e, hed⟩ : ∃ e, (i (g • v)).map c = e := ⟨_, rfl⟩
  obtain ⟨e', hed'⟩ : ∃ e', (i (g • v)).map c' = e' := ⟨_, rfl⟩
  have he : e' * e = 1 := by rw [← hed, ← hed', ← map_mul, hc, map_one]
  have he' : e * e' = 1 := by
    rw [← hed, ← hed', ← map_mul]
    have hc' : c * c' = 1 := Subtype.ext (by
      show X.coeff a * X.coeff a⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ ha, map_one])
    rw [hc', map_one]
  let κ : (i (g • v)).D ≃+* (i (g • v)).D :=
    { toFun := fun y => e' * y * e
      invFun := fun y => e * y * e'
      left_inv := fun y => by
        show e * (e' * y * e) * e' = y
        rw [← mul_assoc, ← mul_assoc, he', one_mul, mul_assoc, he', mul_one]
      right_inv := fun y => by
        show e' * (e * y * e') * e = y
        rw [← mul_assoc, ← mul_assoc, he, one_mul, mul_assoc, he, mul_one]
      map_mul' := fun x y => by
        show e' * (x * y) * e = e' * x * e * (e' * y * e)
        calc e' * (x * y) * e = e' * x * (e * e') * y * e := by
              rw [he', mul_one]
              simp only [mul_assoc]
          _ = e' * x * e * (e' * y * e) := by simp only [mul_assoc]
      map_add' := fun x y => by
        show e' * (x + y) * e = e' * x * e + e' * y * e
        rw [mul_add, add_mul] }
  obtain ⟨ψ, hψd⟩ : ∃ ψ : (i v).D ≃+* (i (g • v)).D, ∀ y, ψ y = e' * φ y * e :=
    ⟨φ.trans κ, fun _ => rfl⟩
  have hψ : ∀ (s : X.sub (stabilizer G v)) (s' : X.sub (stabilizer G (g • v))),
      (s' : X.R) = X.unit g * s * (X.unit g)⁻¹ → ψ ((i v).map s) = (i (g • v)).map s' := by
    intro s s' hs
    let s'' : X.sub (stabilizer G (g • v)) := c * s' * c'
    have h2 : (s'' : X.R) = h * s * h⁻¹ := by
      show X.coeff a * (s' : X.R) * X.coeff a⁻¹ = h * s * h⁻¹
      rw [hs, hinv, hh]
      simp only [mul_assoc]
    have hs3 : c' * s'' * c = s' := by
      show c' * (c * s' * c') * c = s'
      rw [← mul_assoc, ← mul_assoc, hc, one_mul, mul_assoc, hc, mul_one]
    rw [hψd, hφ s s'' h2, ← hed, ← hed', ← map_mul, ← map_mul, hs3]
  have h1 : X.treeRingOf T i (X.unit g) * X.vertexMap T i v d *
      X.treeRingOf T i ((X.unit g)⁻¹ : X.Rˣ) = X.vertexMap T i (g • v) (ψ d) := by
    have h0 := RingQuot.mkRingHom_rel (TreeRel.conj (X := X) (T := T) (i := i) g v ψ hψ d)
    rw [map_mul, map_mul] at h0
    exact h0
  have hca : X.treeRingOf T i (X.coeff a) = X.vertexMap T i (g • v) e := by
    rw [← hed]
    exact (X.vertexMap_apply T i (g • v) c).symm
  have hca' : X.treeRingOf T i (X.coeff a⁻¹) = X.vertexMap T i (g • v) e' := by
    rw [← hed']
    exact (X.vertexMap_apply T i (g • v) c').symm
  have hk : e * (e' * φ d * e) * e' = φ d := by
    rw [← mul_assoc, ← mul_assoc, he', one_mul, mul_assoc, he', mul_one]
  calc X.treeRingOf T i h * X.vertexMap T i v d * X.treeRingOf T i ((h⁻¹ : X.Rˣ) : X.R)
      = X.treeRingOf T i (X.coeff a) * (X.treeRingOf T i (X.unit g) * X.vertexMap T i v d *
          X.treeRingOf T i ((X.unit g)⁻¹ : X.Rˣ)) * X.treeRingOf T i (X.coeff a⁻¹) := by
        rw [hh, hinv, map_mul, map_mul]
        simp only [mul_assoc]
    _ = X.vertexMap T i (g • v) (e * (e' * φ d * e) * e') := by
        rw [h1, hca, hca', hψd, ← map_mul, ← map_mul]
    _ = X.vertexMap T i (g • v) (φ d) := by rw [hk]

theorem treeRel_eq_of_homogeneousTreeRel {x y : FreeAlgebra ℤ (X.TreeGenerator T i)}
    (h : HomogeneousTreeRel X T i x y) :
    RingQuot.mkRingHom (X.TreeRel T i) x = RingQuot.mkRingHom (X.TreeRel T i) y := by
  cases h with
  | zero => exact RingQuot.mkRingHom_rel .zero
  | one => exact RingQuot.mkRingHom_rel .one
  | add a b => exact RingQuot.mkRingHom_rel (.add a b)
  | mul a b => exact RingQuot.mkRingHom_rel (.mul a b)
  | vertexZero v => exact RingQuot.mkRingHom_rel (.vertexZero v)
  | vertexOne v => exact RingQuot.mkRingHom_rel (.vertexOne v)
  | vertexAdd v a b => exact RingQuot.mkRingHom_rel (.vertexAdd v a b)
  | vertexMul v a b => exact RingQuot.mkRingHom_rel (.vertexMul v a b)
  | restrict v s => exact RingQuot.mkRingHom_rel (.restrict v s)
  | conj h a g hh v φ hφ d =>
    rw [map_mul, map_mul]
    exact cor_homogeneous_conj X T i h a g hh v φ hφ d

noncomputable def toHomogeneous : X.treeRing T i →+* RingQuot (HomogeneousTreeRel X T i) :=
  RingQuot.lift ⟨RingQuot.mkRingHom (HomogeneousTreeRel X T i),
    fun _ _ h => RingQuot.mkRingHom_rel (homogeneousTreeRel_of_treeRel X T i h)⟩

noncomputable def fromHomogeneous : RingQuot (HomogeneousTreeRel X T i) →+* X.treeRing T i :=
  RingQuot.lift ⟨RingQuot.mkRingHom (X.TreeRel T i),
    fun _ _ h => treeRel_eq_of_homogeneousTreeRel X T i h⟩

theorem toHomogeneous_mk (z : FreeAlgebra ℤ (X.TreeGenerator T i)) :
    toHomogeneous X T i (RingQuot.mkRingHom (X.TreeRel T i) z) =
      RingQuot.mkRingHom (HomogeneousTreeRel X T i) z :=
  RingQuot.lift_mkRingHom_apply _ _ _

theorem fromHomogeneous_mk (z : FreeAlgebra ℤ (X.TreeGenerator T i)) :
    fromHomogeneous X T i (RingQuot.mkRingHom (HomogeneousTreeRel X T i) z) =
      RingQuot.mkRingHom (X.TreeRel T i) z :=
  RingQuot.lift_mkRingHom_apply _ _ _

theorem cor_homogeneous_presentation :
    ∃ e : X.treeRing T i ≃+* RingQuot (HomogeneousTreeRel X T i),
      (∀ x : X.R, e (X.treeRingOf T i x) =
        RingQuot.mkRingHom (HomogeneousTreeRel X T i) (FreeAlgebra.ι ℤ (.inl x))) ∧
      ∀ (v : T.V) (d : (i v).D), e (X.vertexMap T i v d) =
        RingQuot.mkRingHom (HomogeneousTreeRel X T i) (FreeAlgebra.ι ℤ (.inr ⟨v, d⟩)) := by
  have h₁ : (toHomogeneous X T i).comp (fromHomogeneous X T i) = RingHom.id _ := by
    refine RingHom.ext fun x => ?_
    obtain ⟨z, rfl⟩ := RingQuot.mkRingHom_surjective (HomogeneousTreeRel X T i) x
    rw [RingHom.comp_apply, fromHomogeneous_mk, toHomogeneous_mk, RingHom.id_apply]
  have h₂ : (fromHomogeneous X T i).comp (toHomogeneous X T i) = RingHom.id _ := by
    refine RingHom.ext fun x => ?_
    obtain ⟨z, rfl⟩ := RingQuot.mkRingHom_surjective (X.TreeRel T i) x
    exact (congrArg (fromHomogeneous X T i) (toHomogeneous_mk X T i z)).trans
      (fromHomogeneous_mk X T i z)
  refine ⟨RingEquiv.ofRingHom _ _ h₁ h₂, fun x => ?_, fun v d => ?_⟩
  · rw [RingEquiv.ofRingHom_apply]
    exact toHomogeneous_mk X T i (FreeAlgebra.ι ℤ (.inl x))
  · rw [RingEquiv.ofRingHom_apply]
    exact toHomogeneous_mk X T i (FreeAlgebra.ι ℤ (.inr ⟨v, d⟩))

end P0071
