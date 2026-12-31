module

public import P0071.Theorems
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Tactic.FinCases

public section

namespace P0071

open B0192 B0192.CrossedProduct MulAction

universe u

theorem cor_locally_cyclic_embeddable (G : Type u) [Group G] (T : TreeAction G)
    (he : ∀ v w : T.V, T.graph.Adj v w → IsLocallyCyclic ↥(stabilizer G v ⊓ stabilizer G w))
    (hv : ∀ v : T.V, IsHughesFreeEmbeddable (stabilizer G v)) :
    IsHughesFreeEmbeddable G :=
  (thm_tree_combination.2.1 G T hv).2 ((thm_locally_cyclic_edges G T he).1 fun v => (hv v).1)

theorem cor_locally_cyclic_hereditary (G : Type u) [Group G] (T : TreeAction G)
    (he : ∀ v w : T.V, T.graph.Adj v w → IsLocallyCyclic ↥(stabilizer G v ⊓ stabilizer G w))
    (hv : ∀ v : T.V, IsHereditarilyHughesFreeEmbeddable (stabilizer G v)) :
    IsHereditarilyHughesFreeEmbeddable G :=
  thm_tree_combination.2.2 G T ((thm_locally_cyclic_edges G T he).1 fun v =>
    (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (hv v ⊤)).1) hv

theorem finiteIndex_locallyIndicable_of_locallyIndicable {G : Type u} [Group G]
    (hG : IsLocallyIndicable G) :
    ∀ M : Subgroup G, M.FG → ∃ N : Subgroup M, N.FiniteIndex ∧ IsLocallyIndicable N :=
  fun M _ => ⟨⊤, inferInstance,
    isLocallyIndicable_of_injective (M.subtype.comp (⊤ : Subgroup M).subtype)
      (M.subtype_injective.comp (⊤ : Subgroup M).subtype_injective) hG⟩

theorem cor_tree_ring_sylvester (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G)
    (X : CrossedProduct K G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)))
    (hG : IsLocallyIndicable G) (hi : ∀ v, X.IsHughesFree _ (i v)) :
    IsSylvesterDomain (X.treeRing T i) ∧ (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      (∀ U : DivRep (X.treeRing T i), U.IsUniversal →
        X.IsHughesFree ⊤ (X.treeRep T i U) ∧ X.IsLinnell ⊤ (X.treeRep T i U) ∧
        (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (X.treeRing T i)),
          rightRank (A.map U.map) = innerRank A ∧
          ∀ (B : Type u) [DivisionRing B] (d : ℕ)
            (ρ : X.treeRing T i →+* Matrix (Fin d) (Fin d) B),
            blockRank (A.map ρ) ≤ d * rightRank (A.map U.map)) ∧
        ∀ (N : Subgroup G) (ι : Type u) [Finite ι] (s : ι → G),
          (∀ g : G, ∃ a, g * (s a)⁻¹ ∈ N) → (∀ a b, s a * (s b)⁻¹ ∈ N → a = b) →
          LinearIndependent (X.coefficientField (X.treeRep T i U) N)
            (fun a => (X.treeRep T i U).map (X.subUnit ⊤ ⟨s a, Subgroup.mem_top _⟩)) ∧
          Submodule.span (X.coefficientField (X.treeRep T i U) N)
            (Set.range fun a => (X.treeRep T i U).map (X.subUnit ⊤ ⟨s a, Subgroup.mem_top _⟩)) =
            ⊤) ∧
      ∀ j : ∀ v : T.V, DivRep (X.sub (stabilizer G v)), (∀ v, X.IsHughesFree _ (j v)) →
        ∃! e : X.treeRing T i ≃+* X.treeRing T j,
          ∀ x, e (X.treeRingOf T i x) = X.treeRingOf T j x := by
  have hl : ∀ v, X.IsLinnell _ (i v) := fun v => X.isLinnell_of_isHughesFree (hi v)
  obtain ⟨hs, hu, hU⟩ := (thm_linnell_descent G K T X
    (finiteIndex_locallyIndicable_of_locallyIndicable hG)).2 i hl
  have hT : IsLocallyIndicable (⊤ : Subgroup G) :=
    isLocallyIndicable_of_injective _ (⊤ : Subgroup G).subtype_injective hG
  refine ⟨hs, hu, fun U hU' => ⟨(thm_tree_combination.1 G K T X i hG hi).2 U hU', hU U hU'⟩,
    fun j hj => ?_⟩
  exact treeRingUniqueness G K T ⊤ X i j hT hl fun v => X.isLinnell_of_isHughesFree (hj v)

theorem unique_linnell_of_embeddable {H : Type u} [Group H] (hH : IsHughesFreeEmbeddable H) :
    (∀ (K : Type u) [DivisionRing K] (X : CrossedProduct K H), X.HasUniqueLinnell) ∧
    ∀ (K : Type u) [DivisionRing K],
      ∃ (D : Type u) (_ : DivisionRing D) (f : MonoidAlgebra K H →+* D),
        Function.Injective f ∧ Subfield.closure (Set.range f) = ⊤ ∧
          ∀ (L : Subgroup H) (n : ℕ) (g : Fin n → H),
            (∀ a b, g a * (g b)⁻¹ ∈ L → a = b) →
            LinearIndependent
              (Subfield.closure (f '' {x | x ∈ (groupAlgebra K H).sub L}))
              (fun j => f (MonoidAlgebra.of K H (g j))) := by
  refine ⟨fun K _ X => ?_, fun K _ => exists_divisionRing_groupAlgebra K H hH⟩
  obtain ⟨i, hi⟩ := hH.2 K X
  exact X.hasUniqueLinnell_of_isHughesFree hi

theorem cor_one_relator_unique_linnell (ι : Type u) (r : FreeGroup ι)
    (ht : IsTorsionFreeGroup (FreeGroup ι ⧸ Subgroup.normalClosure {r}))
    (H : Subgroup (FreeGroup ι ⧸ Subgroup.normalClosure {r})) :
    (∀ (K : Type u) [DivisionRing K] (X : CrossedProduct K H), X.HasUniqueLinnell) ∧
    ∀ (K : Type u) [DivisionRing K],
      ∃ (D : Type u) (_ : DivisionRing D) (f : MonoidAlgebra K H →+* D),
        Function.Injective f ∧ Subfield.closure (Set.range f) = ⊤ ∧
          ∀ (L : Subgroup H) (n : ℕ) (g : Fin n → H),
            (∀ a b, g a * (g b)⁻¹ ∈ L → a = b) →
            LinearIndependent
              (Subfield.closure (f '' {x | x ∈ (groupAlgebra K H).sub L}))
              (fun j => f (MonoidAlgebra.of K H (g j))) :=
  unique_linnell_of_embeddable ((thm_one_relator_groups ι r).1 ht H)

theorem cor_complex_unique_linnell (X : PolygonalComplex.{u}) (hn : X.HasNoProperPowers)
    (hr : ∀ S : Set X.D, S.Finite → S.Nonempty → ∃ d ∈ S, ∃ e ∈ (X.boundary d).edges,
      (∀ a ∈ S \ {d}, e ∉ (X.boundary a).edges) ∧
      ∀ (y : X.V) (p : X.Path (X.start d) y) (q : X.Path y y), e ∉ q.edges →
        X.projection (S \ {d}) (X.boundary d).word ≠
          X.projection (S \ {d}) (p.word * q.word * p.word⁻¹))
    (x : X.V) (H : Subgroup (X.FundamentalGroup x)) :
    (∀ (K : Type u) [DivisionRing K] (Y : CrossedProduct K H), Y.HasUniqueLinnell) ∧
    ∀ (K : Type u) [DivisionRing K],
      ∃ (D : Type u) (_ : DivisionRing D) (f : MonoidAlgebra K H →+* D),
        Function.Injective f ∧ Subfield.closure (Set.range f) = ⊤ ∧
          ∀ (L : Subgroup H) (n : ℕ) (g : Fin n → H),
            (∀ a b, g a * (g b)⁻¹ ∈ L → a = b) →
            LinearIndependent
              (Subfield.closure (f '' {x | x ∈ (groupAlgebra K H).sub L}))
              (fun j => f (MonoidAlgebra.of K H (g j))) :=
  unique_linnell_of_embeddable (thm_reducible_complexes.1 X hn hr x H)

theorem cor_free_vertices_lewin (G : Type u) [Group G] (T : TreeAction G)
    (hv : ∀ x : T.V, IsFreeGroup (stabilizer G x))
    (he : ∀ x y : T.V, T.graph.Adj x y → IsLocallyCyclic ↥(stabilizer G x ⊓ stabilizer G y))
    (H : Subgroup G) : IsLewin H :=
  lewin_subgroups_of_free_stabilizers T hv he H

theorem cor_two_relator_families (ι : Type u) (a b w : FreeGroup ι) (ha : a ≠ 1) (hb : b ≠ 1)
    (hw : (∃ s : Set ι, a ∈ Subgroup.closure (FreeGroup.of '' s) ∧
        b ∈ Subgroup.closure (FreeGroup.of '' sᶜ) ∧ w = a * b⁻¹) ∨
      (∃ t : ι, a ∈ Subgroup.closure (FreeGroup.of '' {t}ᶜ) ∧
        b ∈ Subgroup.closure (FreeGroup.of '' {t}ᶜ) ∧
        w = a * FreeGroup.of t * b⁻¹ * (FreeGroup.of t)⁻¹))
    (n : ℕ) (hn : 0 < n) (H : Subgroup (FreeGroup ι ⧸ Subgroup.normalClosure {w ^ n})) :
    (∀ (k : Type u) [Field k], IsCoherent (MonoidAlgebra k H)) ∧
    (IsHereditarilyHughesFreeEmbeddable H ↔ IsTorsionFreeGroup H) ∧
    (n = 1 → IsLewin H) :=
  powerRelatorSubgroups ι a b w ha hb hw n hn H

theorem cor_product_quotient (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B)
    (ha : IsLocallyIndicable A) (hb : IsLocallyIndicable B)
    (hl : ∀ a : A, ¬ IsConj w (Monoid.Coprod.inl a))
    (hr : ∀ b : B, ¬ IsConj w (Monoid.Coprod.inr b))
    (hp : ∀ (z : Monoid.Coprod A B) (n : ℕ), 2 ≤ n → w ≠ z ^ n) :
    Function.Injective ((QuotientGroup.mk' (Subgroup.normalClosure {w})).comp
      (Monoid.Coprod.inl : A →* Monoid.Coprod A B)) ∧
    Function.Injective ((QuotientGroup.mk' (Subgroup.normalClosure {w})).comp
      (Monoid.Coprod.inr : B →* Monoid.Coprod A B)) ∧
    IsLocallyIndicable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w}) ∧
    ∃ (s : (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w}) → Monoid.Coprod A B)
      (e : FreeGroup (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w}) ≃*
        Subgroup.normalClosure {w}),
      (∀ g, QuotientGroup.mk' (Subgroup.normalClosure {w}) (s g) = g) ∧
      ∀ g, (e (FreeGroup.of g)).val = s g * w * (s g)⁻¹ := by
  obtain ⟨h₁, h₂, h₃⟩ := oneRelatorProductIndicability A B w ha hb hl hr hp
  exact ⟨h₁, h₂, h₃, productBasis A B w ha hb hl hr hp⟩

theorem cor_tree_relator : TreeRelator.{u} := treeRelator

theorem cor_product_hereditary : OneRelatorProductHereditary.{u} := oneRelatorProductHereditary

theorem cor_exact_order {ι : Type u} (w : FreeGroup ι) (hw : w ≠ 1) (n : ℕ) (hn : 0 < n) :
    orderOf (QuotientGroup.mk' (Subgroup.normalClosure {w ^ n}) w) = n ∧
    ∃ (F : Type) (_ : Group F) (_ : Finite F)
      (q : (FreeGroup ι ⧸ Subgroup.normalClosure {w ^ n}) →* F),
      Function.Surjective q ∧ orderOf (q (QuotientGroup.mk w)) = n :=
  ⟨orderOf_power_relator hw hn, finite_quotient_power_relator hw hn⟩

theorem cor_power_relator_torsion {ι : Type u} (w : FreeGroup ι) (hw : w ≠ 1) (n : ℕ)
    (hn : 2 ≤ n) : ¬ IsTorsionFreeGroup (FreeGroup ι ⧸ Subgroup.normalClosure {w ^ n}) :=
  not_torsionFree_power_relator hw hn

theorem cor_fg_eventually_le {G Λ : Type*} [Group G] (l : Filter Λ) (H : Λ → Subgroup G)
    (hH : ∀ g, ∀ᶠ x in l, g ∈ H x) : ∀ M : Subgroup G, M.FG → ∀ᶠ x in l, M ≤ H x := by
  intro M hM
  obtain ⟨S, rfl, hS⟩ := (Subgroup.fg_iff M).1 hM
  filter_upwards [hS.eventually_all.2 fun g _ => hH g] with x hx
  exact (Subgroup.closure_le _).2 fun g hg => hx g hg

theorem cor_torsionFree_of_embedding (G k : Type u) [Group G] [Field k] (D : Type u)
    [DivisionRing D] (φ : MonoidAlgebra k G →+* D) (hφ : Function.Injective φ) :
    IsTorsionFreeGroup G := by
  classical
  intro g hg
  by_contra hne
  have hpos : 0 < orderOf g := hg.orderOf_pos
  have hx : MonoidAlgebra.of k G g ^ orderOf g = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have h1 : (1 - MonoidAlgebra.of k G g) *
      ∑ i ∈ Finset.range (orderOf g), MonoidAlgebra.of k G g ^ i = 0 := by
    rw [mul_neg_geom_sum, hx, sub_self]
  have ha : 1 - MonoidAlgebra.of k G g ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    apply hne
    apply MonoidAlgebra.of_injective (R := k) (M := G)
    rw [map_one]
    exact h.symm
  have hb : ∑ i ∈ Finset.range (orderOf g), MonoidAlgebra.of k G g ^ i ≠ 0 := by
    intro h
    have hc := congrArg (fun y : MonoidAlgebra k G => y.coeff 1) h
    simp only [MonoidAlgebra.coeff_sum, Finset.sum_apply'] at hc
    rw [Finset.sum_eq_single 0] at hc
    · simp [MonoidAlgebra.coeff_one_one] at hc
    · intro i hi hi0
      rw [← map_pow, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right (pow_ne_one_of_lt_orderOf hi0 (Finset.mem_range.1 hi))]
    · intro h0
      exact absurd (Finset.mem_range.2 hpos) h0
  have h2 : φ (1 - MonoidAlgebra.of k G g) *
      φ (∑ i ∈ Finset.range (orderOf g), MonoidAlgebra.of k G g ^ i) = 0 := by
    rw [← map_mul, h1, map_zero]
  rcases mul_eq_zero.1 h2 with h | h
  · exact ha (hφ (h.trans (map_zero φ).symm))
  · exact hb (hφ (h.trans (map_zero φ).symm))

theorem cor_epsilonZero_least {U : Type*} [Group U] (u : U) (a : NatOrdinal)
    (ha : a < NatOrdinal.epsilonZero) : ∃ t : RationalTerm U, a < t.tree := by
  obtain ⟨n, hn⟩ := NatOrdinal.lt_epsilonZero_iff.1 ha
  have key : ∀ m : ℕ, NatOrdinal.tower m ≤
      (RationalTerm.star^[m] (RationalTerm.ofUnit u)).tree.toOrdinal := by
    intro m
    induction m with
    | zero => exact _root_.zero_le
    | succ m ih =>
      rw [Function.iterate_succ_apply', RationalTerm.tree_star, NatOrdinal.toOrdinal_omegaPow,
        NatOrdinal.toOrdinal_omegaPow]
      exact (Ordinal.opow_le_opow_right Ordinal.omega0_pos ih).trans
        (Ordinal.opow_le_opow_right Ordinal.omega0_pos
          (Ordinal.right_le_opow _ Ordinal.one_lt_omega0))
  exact ⟨RationalTerm.star^[n] (RationalTerm.ofUnit u),
    NatOrdinal.toOrdinal_lt_toOrdinal.1 (hn.trans_le (key n))⟩

theorem cor_degree_ker {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
    (L : Subgroup G) :
    (∀ u : X.homogeneousUnits L,
      X.degree L u = 1 ↔ ∃ a : K, a ≠ 0 ∧ X.homogeneousValue u = X.coeff a) ∧
    ∀ a : K, a ≠ 0 → ∃ u : X.homogeneousUnits L,
      X.degree L u = 1 ∧ X.homogeneousValue u = X.coeff a := by
  obtain ⟨c, hc0, hc⟩ := X.exists_unit_one
  have hdeg : ∀ (u : X.homogeneousUnits L) (a : K), X.homogeneousValue u = X.coeff a →
      X.degree L u = 1 := by
    intro u a ha
    apply Subtype.ext
    rw [coe_degree, OneMemClass.coe_one]
    apply X.degreeFun_eq (a := a * c⁻¹)
    rw [ha, hc, ← map_mul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  refine ⟨fun u => ⟨fun h => ?_, fun ⟨a, _, ha⟩ => hdeg u a ha⟩, fun a ha => ?_⟩
  · have hv := X.homogeneousValue_eq u
    have h1 : X.degreeFun u = 1 := congrArg Subtype.val h
    rw [h1, hc, ← map_mul] at hv
    refine ⟨(mem_homogeneousUnits.1 u.2).choose * c, fun h0 => ?_, hv⟩
    apply X.val_ne_zero (u : (X.sub L)ˣ)
    change X.homogeneousValue u = 0
    rw [hv, h0, map_zero]
  · have hmem : ∀ b : K, X.coeff b ∈ X.sub L := fun b =>
      Subring.subset_closure (Or.inl ⟨b, rfl⟩)
    let w : (X.sub L)ˣ :=
      { val := ⟨X.coeff a, hmem a⟩
        inv := ⟨X.coeff a⁻¹, hmem a⁻¹⟩
        val_inv := Subtype.ext (by
          change X.coeff a * X.coeff a⁻¹ = 1
          rw [← map_mul, mul_inv_cancel₀ ha, map_one])
        inv_val := Subtype.ext (by
          change X.coeff a⁻¹ * X.coeff a = 1
          rw [← map_mul, inv_mul_cancel₀ ha, map_one]) }
    have hw : w ∈ X.homogeneousUnits L := ⟨a * c⁻¹, 1, L.one_mem, by
      change X.coeff a = X.coeff (a * c⁻¹) * X.unit 1
      rw [hc, ← map_mul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]⟩
    exact ⟨⟨w, hw⟩, hdeg _ a rfl, rfl⟩

theorem rightRank_one_one (D : Type*) [DivisionRing D] :
    rightRank (1 : Matrix (Fin 1) (Fin 1) D) = 1 := by
  unfold rightRank
  rw [Set.range_unique]
  refine finrank_span_singleton ?_
  intro h
  have h0 := congrFun h 0
  simp [Matrix.one_apply] at h0

theorem blockRank_one_one (D : Type*) [DivisionRing D] (d : ℕ) :
    blockRank (1 : Matrix (Fin 1) (Fin 1) (Matrix (Fin d) (Fin d) D)) = d := by
  have hli : LinearIndependent Dᵐᵒᵖ (fun j : Fin 1 × Fin d => fun i : Fin 1 × Fin d =>
      (1 : Matrix (Fin 1) (Fin 1) (Matrix (Fin d) (Fin d) D)) i.1 j.1 i.2 j.2) := by
    rw [linearIndependent_iff']
    intro s c hs i hi
    have h := congrFun hs i
    rw [Finset.sum_apply, Finset.sum_eq_single i] at h
    · simpa [Matrix.one_apply, MulOpposite.smul_eq_mul_unop] using h
    · intro j _ hj
      have h2 : i.2 ≠ j.2 := fun h' => hj (Prod.ext (Subsingleton.elim _ _) h'.symm)
      simp [Matrix.one_apply, h2, Subsingleton.elim i.1 j.1]
    · intro h'
      exact absurd hi h'
  unfold blockRank
  rw [finrank_span_eq_card hli]
  simp

theorem cor_flat_bound_sharp (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G)
    (X : CrossedProduct K G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)))
    (U : DivRep (X.treeRing T i)) (d : ℕ) :
    rightRank ((1 : Matrix (Fin 1) (Fin 1) (X.treeRing T i)).map U.map) = 1 ∧
      blockRank ((1 : Matrix (Fin 1) (Fin 1) (X.treeRing T i)).map
        ((Matrix.scalar (Fin d)).comp U.map)) =
        d * rightRank ((1 : Matrix (Fin 1) (Fin 1) (X.treeRing T i)).map U.map) := by
  rw [Matrix.map_one _ (map_zero U.map) (map_one U.map),
    Matrix.map_one _ (map_zero ((Matrix.scalar (Fin d)).comp U.map))
      (map_one ((Matrix.scalar (Fin d)).comp U.map)), rightRank_one_one, blockRank_one_one,
    mul_one]
  exact ⟨rfl, rfl⟩

@[expose] noncomputable def realC2Unit (g : Multiplicative (ZMod 2)) : ℂˣ :=
  if g = 1 then 1 else Units.mk0 Complex.I Complex.I_ne_zero

theorem realC2_cases (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h (Multiplicative.toAdd g) with hx | hx
  · left
    rw [show g = Multiplicative.ofAdd (Multiplicative.toAdd g) from rfl, hx, ofAdd_zero]
  · right
    rw [show g = Multiplicative.ofAdd (Multiplicative.toAdd g) from rfl, hx]

theorem realC2_gen_ne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide

theorem realC2Unit_one : (realC2Unit 1 : ℂ) = 1 := by
  rw [realC2Unit, ite_eq_left rfl, Units.val_one]

theorem realC2Unit_gen : (realC2Unit (Multiplicative.ofAdd 1) : ℂ) = Complex.I := by
  rw [realC2Unit, ite_eq_right realC2_gen_ne, Units.val_mk0]

theorem realC2_sum (f : Multiplicative (ZMod 2) →₀ ℝ) :
    (f.sum fun g a => algebraMap ℝ ℂ a * (realC2Unit g : ℂ)) =
      (f 1 : ℂ) + (f (Multiplicative.ofAdd 1) : ℂ) * Complex.I := by
  classical
  have hA : ∀ r : ℝ, algebraMap ℝ ℂ r = (r : ℂ) := fun r => congrFun Complex.coe_algebraMap r
  have hs : f.support ⊆ {1, Multiplicative.ofAdd 1} := fun g _ => by
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact realC2_cases g
  rw [Finsupp.sum_of_support_subset f hs _ (fun _ _ => by simp),
    Finset.sum_pair realC2_gen_ne.symm]
  simp only [hA, realC2Unit_one, realC2Unit_gen, mul_one]

theorem realC2_bijective : Function.Bijective fun f : Multiplicative (ZMod 2) →₀ ℝ =>
    f.sum fun g a => algebraMap ℝ ℂ a * (realC2Unit g : ℂ) := by
  refine ⟨fun f f' h => ?_, fun z => ?_⟩
  · simp only [realC2_sum] at h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    ext g
    rcases realC2_cases g with rfl | rfl
    · exact h1
    · exact h2
  · refine ⟨Finsupp.single 1 z.re + Finsupp.single (Multiplicative.ofAdd 1) z.im, ?_⟩
    simp only [realC2_sum]
    simp [realC2_gen_ne.symm, Complex.re_add_im]

theorem realC2_mul (g h : Multiplicative (ZMod 2)) :
    ∃ c : ℝ, (realC2Unit g : ℂ) * realC2Unit h = algebraMap ℝ ℂ c * realC2Unit (g * h) := by
  have hA : ∀ r : ℝ, algebraMap ℝ ℂ r = (r : ℂ) := fun r => congrFun Complex.coe_algebraMap r
  have hss : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  rcases realC2_cases g with rfl | rfl <;> rcases realC2_cases h with rfl | rfl
  · exact ⟨1, by simp [realC2Unit_one, hA]⟩
  · exact ⟨1, by simp [realC2Unit_one, hA]⟩
  · exact ⟨1, by simp [realC2Unit_one, hA]⟩
  · exact ⟨-1, by simp [hss, realC2Unit_one, realC2Unit_gen, hA, Complex.I_mul_I]⟩

@[expose] noncomputable def realC2 : CrossedProduct ℝ (Multiplicative (ZMod 2)) where
  R := ℂ
  coeff := algebraMap ℝ ℂ
  unit := realC2Unit
  bijective := realC2_bijective
  conj _ a := ⟨a, mul_comm _ _⟩
  mul := realC2_mul

theorem realC2_mem_sub (z : ℂ) : z ∈ realC2.sub ⊤ := by
  rw [← Complex.re_add_im z]
  refine add_mem ?_ (mul_mem ?_ ?_)
  · exact Subring.subset_closure (Or.inl ⟨z.re, congrFun Complex.coe_algebraMap z.re⟩)
  · exact Subring.subset_closure (Or.inl ⟨z.im, congrFun Complex.coe_algebraMap z.im⟩)
  · exact Subring.subset_closure
      (Or.inr ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _, realC2Unit_gen⟩)

theorem realC2_coefficientField_le (M : Subgroup (Multiplicative (ZMod 2)))
    (hM : Multiplicative.ofAdd (1 : ZMod 2) ∉ M) :
    realC2.coefficientField (⟨ℂ, (realC2.sub ⊤).subtype⟩ : DivRep (realC2.sub ⊤)) M ≤
      Complex.ofRealHom.fieldRange := by
  have hsub : realC2.sub M ≤ Complex.ofRealHom.range := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨r, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact RingHom.mem_range.2 ⟨r, (congrFun Complex.coe_algebraMap r).symm⟩
    · rcases realC2_cases g with rfl | rfl
      · exact RingHom.mem_range.2 ⟨1, (map_one Complex.ofRealHom).trans realC2Unit_one.symm⟩
      · exact absurd hg hM
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨r, hr⟩ := RingHom.mem_range.1 (hsub hs)
  exact RingHom.mem_fieldRange.2 ⟨r, hr⟩

theorem realC2_li (F : Subfield ℂ) : ∀ (n : ℕ) (g : Fin n → Multiplicative (ZMod 2)),
    Function.Injective g → (n = 2 → F ≤ Complex.ofRealHom.fieldRange) →
      LinearIndependent F fun j => (realC2Unit (g j) : ℂ)
  | 0, _, _, _ => linearIndependent_empty_type
  | 1, _, _, _ => linearIndependent_unique_iff.2 (Units.ne_zero _)
  | 2, g, hg, hF => by
    have hF' := hF rfl
    have hv : (fun j => (realC2Unit (g j) : ℂ)) =
        ![(realC2Unit (g 0) : ℂ), (realC2Unit (g 1) : ℂ)] := by
      ext j
      fin_cases j <;> rfl
    rw [hv, LinearIndependent.pair_iff]
    intro a b hab
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (hF' a.2)
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 (hF' b.2)
    rw [Subfield.smul_def, Subfield.smul_def, smul_eq_mul, smul_eq_mul, ← hx, ← hy] at hab
    have h01 : g 0 ≠ g 1 := fun h => absurd (hg h) (by decide)
    have hxy : x = 0 ∧ y = 0 := by
      rcases realC2_cases (g 0) with h0 | h0 <;> rcases realC2_cases (g 1) with h1 | h1
      · exact absurd (h0.trans h1.symm) h01
      · rw [h0, h1, realC2Unit_one, realC2Unit_gen] at hab
        have hr := congrArg Complex.re hab
        have hi := congrArg Complex.im hab
        simp at hr hi
        exact ⟨hr, hi⟩
      · rw [h0, h1, realC2Unit_one, realC2Unit_gen] at hab
        have hr := congrArg Complex.re hab
        have hi := congrArg Complex.im hab
        simp at hr hi
        exact ⟨hi, hr⟩
      · exact absurd (h0.trans h1.symm) h01
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [← hx, hxy.1, map_zero, ZeroMemClass.coe_zero]
    · rw [← hy, hxy.2, map_zero, ZeroMemClass.coe_zero]
  | k + 3, g, hg, _ => by
    exfalso
    let i0 : Fin (k + 3) := ⟨0, by omega⟩
    let i1 : Fin (k + 3) := ⟨1, by omega⟩
    let i2 : Fin (k + 3) := ⟨2, by omega⟩
    have h01 : g i0 ≠ g i1 := fun h =>
      absurd (show (0 : ℕ) = 1 from congrArg Fin.val (hg h)) (by decide)
    have h02 : g i0 ≠ g i2 := fun h =>
      absurd (show (0 : ℕ) = 2 from congrArg Fin.val (hg h)) (by decide)
    have h12 : g i1 ≠ g i2 := fun h =>
      absurd (show (1 : ℕ) = 2 from congrArg Fin.val (hg h)) (by decide)
    rcases realC2_cases (g i0) with h0 | h0 <;> rcases realC2_cases (g i1) with h1 | h1 <;>
      rcases realC2_cases (g i2) with h2 | h2 <;>
      first
        | exact absurd (h0.trans h1.symm) h01
        | exact absurd (h0.trans h2.symm) h02
        | exact absurd (h1.trans h2.symm) h12

theorem realC2_isLinnell : realC2.IsLinnell ⊤ ⟨ℂ, (realC2.sub ⊤).subtype⟩ := by
  refine ⟨fun a b h => Subtype.ext h, ?_, ?_⟩
  · exact eq_top_iff.2 fun z _ => Subfield.subset_closure ⟨⟨z, realC2_mem_sub z⟩, rfl⟩
  · intro M _ n g hg
    have hinj : Function.Injective fun j => (g j : Multiplicative (ZMod 2)) := fun a b h =>
      hg a b (by
        rw [show (g a : Multiplicative (ZMod 2)) = g b from h, mul_inv_cancel]
        exact M.one_mem)
    refine realC2_li _ n (fun j => (g j : Multiplicative (ZMod 2))) hinj fun hn => ?_
    subst hn
    apply realC2_coefficientField_le
    intro hs
    have h01 : (g 0 : Multiplicative (ZMod 2)) ≠ g 1 := fun h => absurd (hinj h) (by decide)
    have hq : (g 0 : Multiplicative (ZMod 2)) * (g 1 : Multiplicative (ZMod 2))⁻¹ =
        Multiplicative.ofAdd 1 := by
      rcases realC2_cases (g 0 : Multiplicative (ZMod 2)) with h0 | h0 <;>
        rcases realC2_cases (g 1 : Multiplicative (ZMod 2)) with h1 | h1
      · exact absurd (h0.trans h1.symm) h01
      · rw [h0, h1]
        decide
      · rw [h0, h1]
        decide
      · exact absurd (h0.trans h1.symm) h01
    exact absurd (hg 0 1 (by rw [hq]; exact hs)) (by decide)

theorem realC2_not_embedding (D : Type) [DivisionRing D]
    (φ : MonoidAlgebra ℝ (Multiplicative (ZMod 2)) →+* D) : ¬ Function.Injective φ := by
  intro hφ
  have hpow : Multiplicative.ofAdd (1 : ZMod 2) ^ 2 = 1 := by decide
  exact realC2_gen_ne (cor_torsionFree_of_embedding _ ℝ D φ hφ (Multiplicative.ofAdd 1)
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, hpow⟩))

theorem cor_real_C2_example :
    (∀ a : ℝ, realC2.coeff a = (a : ℂ)) ∧
      ((realC2.unit (Multiplicative.ofAdd 1) : realC2.Rˣ) : realC2.R) = Complex.I ∧
      realC2.IsLinnell ⊤ ⟨ℂ, (realC2.sub ⊤).subtype⟩ ∧
      ∀ (D : Type) [DivisionRing D] (φ : MonoidAlgebra ℝ (Multiplicative (ZMod 2)) →+* D),
        ¬ Function.Injective φ :=
  ⟨fun a => congrFun Complex.coe_algebraMap a, realC2Unit_gen, realC2_isLinnell,
    fun D _ φ => realC2_not_embedding D φ⟩

end P0071
