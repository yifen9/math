module

public import P0075Components.Corollaries
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

noncomputable section

namespace P0075Components

open B0198.Arithmetic B0198.Twists B0204 NumberField Filter Topology TensorProduct

section Tensor

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem endAction_eq_sum (A : AbelianRealization F L) {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℚ A.Endomorphisms) (u : A.Endomorphisms) :
    A.endAction u = ∑ i, ((b.repr u i : ℚ) : ℚ_[2]) • A.endAction (b i) := by
  conv_lhs => rw [← b.sum_repr u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Algebra.smul_def, map_mul, endAction_algebraMap]

theorem exists_tensor_equiv (A : AbelianRealization F L) (hF : Faltings A)
    [FiniteDimensional ℚ A.Endomorphisms] :
    ∃ Φ : ℚ_[2] ⊗[ℚ] A.Endomorphisms →ₗ[ℚ_[2]] Module.End ℚ_[2] (Space (2 * A.dimension)),
      (∀ q u, Φ (q ⊗ₜ u) = q • A.endAction u) ∧ (∀ x y, Φ (x * y) = Φ x * Φ y) ∧
      Function.Injective Φ ∧ LinearMap.range Φ = endSpan A := by
  let b := Module.finBasis ℚ A.Endomorphisms
  let v : Fin (Module.finrank ℚ A.Endomorphisms) → Module.End ℚ_[2] (Space (2 * A.dimension)) :=
    fun i => A.endAction (b i)
  have hli : LinearIndependent ℚ_[2] v := hF.2.2 _ b b.linearIndependent
  let Φ := Finsupp.linearCombination ℚ_[2] v ∘ₗ
    (Algebra.TensorProduct.basis ℚ_[2] b).repr.toLinearMap
  have htmul : ∀ q u, Φ (q ⊗ₜ u) = q • A.endAction u := fun q u => by
    rw [endAction_eq_sum A b u]
    simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Algebra.TensorProduct.basis_repr_tmul, map_smul, Finsupp.linearCombination_apply,
      v]
    rw [Finsupp.sum_fintype _ (fun i r => r • A.endAction (b i)) fun i => zero_smul _ _]
    simp only [Finsupp.mapRange_apply, eq_ratCast]
  refine ⟨Φ, htmul, fun x y => ?_,
    hli.finsuppLinearCombination_injective.comp
      (Algebra.TensorProduct.basis ℚ_[2] b).repr.injective, ?_⟩
  · induction x using TensorProduct.inductionOn with
    | tmul q u =>
      induction y using TensorProduct.inductionOn with
      | tmul q' u' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, htmul, htmul, htmul, map_mul,
          smul_mul_smul_comm]
      | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      Finsupp.range_linearCombination]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨b i, rfl⟩
    · rintro _ ⟨u, rfl⟩
      rw [SetLike.mem_coe, endAction_eq_sum A b u]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Tensor

section Factors

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

abbrev endCommRing (A : AbelianRealization F L) (hc : ∀ x y : A.Endomorphisms, x * y = y * x) :
    CommRing (endAlgebra A) :=
  { (inferInstance : Ring (endAlgebra A)) with
    mul_comm := fun x y => Subtype.ext (mul_comm_endSpan A hc x.2 y.2) }

theorem coe_mem_endSpan (A : AbelianRealization F L) (x : endAlgebra A) :
    (x : Module.End ℚ_[2] (Space (2 * A.dimension))) ∈ endSpan A :=
  x.2

theorem exists_field_factors (A : AbelianRealization F L) (hA : Equivariance A) (hF : Faltings A)
    (hc : ∀ x y : A.Endomorphisms, x * y = y * x) :
    ∃ (J : Type) (_ : Fintype J) (K : J → Type) (_ : ∀ j, Field (K j))
      (_ : ∀ j, Algebra ℚ_[2] (K j)),
      (∀ j, FiniteDimensional ℚ_[2] (K j)) ∧
        Nonempty (endAlgebra A ≃ₐ[ℚ_[2]] ((j : J) → K j)) := by
  let := endCommRing A hc
  let S := endAlgebra A
  have : Module.Finite ℚ_[2] S :=
    Module.Finite.of_injective S.val.toLinearMap fun x y h => Subtype.ext h
  have : IsArtinianRing S := IsArtinianRing.of_finite ℚ_[2] S
  have : IsReduced S := (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx =>
    Subtype.ext (eq_zero_of_mul_self A hA hF hc x.2 (by
      have := congrArg Subtype.val hx
      rwa [pow_two] at this))
  have : Fintype (MaximalSpectrum S) := Fintype.ofFinite _
  refine ⟨MaximalSpectrum S, inferInstance, fun I => S ⧸ I.asIdeal,
    fun I => Ideal.Quotient.field I.asIdeal, fun I => inferInstance, fun I => ?_,
    ⟨AlgEquiv.ofRingEquiv (f := (IsArtinianRing.equivPi S).toRingEquiv) fun q => ?_⟩⟩
  · exact Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℚ_[2] I.asIdeal).toLinearMap
      (Ideal.Quotient.mkₐ_surjective ℚ_[2] I.asIdeal)
  · funext I
    change Ideal.Quotient.mk I.asIdeal (algebraMap ℚ_[2] S q) =
      algebraMap ℚ_[2] (S ⧸ I.asIdeal) q
    exact Ideal.Quotient.mk_algebraMap ..

theorem factor_single (A : AbelianRealization F L) {J : Type} [DecidableEq J] {K : J → Type}
    [∀ j, Field (K j)] [∀ j, Algebra ℚ_[2] (K j)] (ψ : endAlgebra A ≃ₐ[ℚ_[2]] ((j : J) → K j))
    (j : J) (x : endAlgebra A) :
    ψ.symm (Pi.single j (ψ x j)) = ψ.symm (Pi.single j 1) * x := by
  apply ψ.injective
  rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  funext k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk]

theorem factor_idempotent (A : AbelianRealization F L) {J : Type} [DecidableEq J]
    {K : J → Type} [∀ j, Field (K j)] [∀ j, Algebra ℚ_[2] (K j)]
    (ψ : endAlgebra A ≃ₐ[ℚ_[2]] ((j : J) → K j)) (j : J) :
    ψ.symm (Pi.single j 1) * ψ.symm (Pi.single j 1) = ψ.symm (Pi.single j 1) := by
  rw [← map_mul, ← Pi.single_mul, one_mul]

theorem factor_field (A : AbelianRealization F L) {J : Type} [DecidableEq J] {K : J → Type}
    [∀ j, Field (K j)] [∀ j, Algebra ℚ_[2] (K j)] (ψ : endAlgebra A ≃ₐ[ℚ_[2]] ((j : J) → K j))
    (j : J) : ∀ f ∈ endSpan A,
      ((ψ.symm (Pi.single j 1) : endAlgebra A) : Module.End ℚ_[2] (Space (2 * A.dimension))) *
        f ≠ 0 → ∃ g ∈ endSpan A,
      g * f * ((ψ.symm (Pi.single j 1) : endAlgebra A) :
        Module.End ℚ_[2] (Space (2 * A.dimension))) = ψ.symm (Pi.single j 1) := by
  intro f hf hpf
  let x : endAlgebra A := ⟨f, hf⟩
  have hx : ψ x j ≠ 0 := by
    intro h0
    apply hpf
    have h := factor_single A ψ j x
    rw [h0, Pi.single_zero, map_zero] at h
    exact (congrArg Subtype.val h).symm
  have key : ψ.symm (Pi.single j (ψ x j)⁻¹) * x * ψ.symm (Pi.single j 1) =
      ψ.symm (Pi.single j 1) := by
    apply ψ.injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    funext k
    by_cases hk : k = j
    · subst hk
      simp [inv_mul_cancel₀ hx]
    · simp [hk]
  exact ⟨_, (coe_mem_endSpan A (ψ.symm (Pi.single j (ψ x j)⁻¹))), congrArg Subtype.val key⟩

theorem componentDegree_factor (A : AbelianRealization F L) {J : Type} [DecidableEq J]
    {K : J → Type} [∀ j, Field (K j)] [∀ j, Algebra ℚ_[2] (K j)]
    (ψ : endAlgebra A ≃ₐ[ℚ_[2]] ((j : J) → K j)) (j : J) :
    componentDegree A (ψ.symm (Pi.single j 1)) = Module.finrank ℚ_[2] (K j) := by
  rw [componentDegree]
  set p : Module.End ℚ_[2] (Space (2 * A.dimension)) :=
    ((ψ.symm (Pi.single j 1) : endAlgebra A) : Module.End ℚ_[2] (Space (2 * A.dimension)))
  let θ : K j →ₗ[ℚ_[2]] Module.End ℚ_[2] (Space (2 * A.dimension)) :=
    (endAlgebra A).val.toLinearMap ∘ₗ ψ.symm.toLinearMap ∘ₗ LinearMap.single ℚ_[2] K j
  have hθ : Function.Injective θ := fun k k' h =>
    Pi.single_injective j (ψ.symm.injective (Subtype.ext h))
  have hrange : LinearMap.range θ =
      Submodule.span ℚ_[2] (Set.range fun u => p * A.endAction u) := by
    have himage : (Set.range fun u => p * A.endAction u) =
        (LinearMap.mulLeft ℚ_[2] p) '' Set.range A.endAction := by
      rw [← Set.range_comp]
      rfl
    rw [himage, Submodule.span_image]
    refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    · intro y hy
      obtain ⟨k, rfl⟩ := LinearMap.mem_range.mp hy
      have h1 : ψ.symm (Pi.single j k) = ψ.symm (Pi.single j 1) * ψ.symm (Pi.single j k) := by
        rw [← map_mul, ← Pi.single_mul, one_mul]
      have h2 : p * θ k = θ k := (congrArg Subtype.val h1).symm
      exact Submodule.mem_map.mpr ⟨θ k, (coe_mem_endSpan A (ψ.symm (Pi.single j k))), h2⟩
    · rintro _ ⟨u, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      exact LinearMap.mem_range.mpr ⟨ψ ⟨A.endAction u, endAction_mem A u⟩ j,
        congrArg Subtype.val (factor_single A ψ j ⟨A.endAction u, endAction_mem A u⟩)⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hθ]

end Factors

section Action

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L) (hA : Equivariance A) (hK : KummerDescent A)
  (hc : ∀ x y : A.Endomorphisms, x * y = y * x) {p : Module.End ℚ_[2] (Space (2 * A.dimension))}
  (hp : IsCommutantIdempotent A p) (hpR : p ∈ endSpan A) (a : SquareClass F)

include hK hc hp hpR in
theorem endH1_factor_mem {f : Module.End ℚ_[2] (Space (2 * A.dimension))} (hf : f ∈ endSpan A)
    {c : H1 (twist A.rep (quadraticCharacter L a))} (hcS : c ∈ componentSelmer A p a) :
    endH1 A.rep (quadraticCharacter L a) f (fun g x => endSpan_commute A hA hf g x) c ∈
      componentSelmer A p a := by
  rw [mem_componentSelmer_iff A hA hK hp hpR] at hcS ⊢
  refine ⟨endH1_mem_selmer A hA hK hf a hcS.1, ?_⟩
  have hpf := mul_mem_endSpan A hpR hf
  have hfp := mul_mem_endSpan A hf hpR
  have hcongr : ∀ (f₁ f₂ : Module.End ℚ_[2] (Space (2 * A.dimension))) (_ : f₁ = f₂)
      (h₁ : ∀ g x, f₁ (A.rep g x) = A.rep g (f₁ x)) (h₂ : ∀ g x, f₂ (A.rep g x) = A.rep g (f₂ x)),
      endH1 A.rep (quadraticCharacter L a) f₁ h₁ c =
        endH1 A.rep (quadraticCharacter L a) f₂ h₂ c := by
    rintro _ _ rfl _ _
    rfl
  rw [← endH1_mul _ (commute_apply A hp.2) _ (fun g x => endSpan_commute A hA hpf g x),
    hcongr _ _ (mul_comm_endSpan A hc hpR hf) _ (fun g x => endSpan_commute A hA hfp g x),
    endH1_mul _ (fun g x => endSpan_commute A hA hf g x) (commute_apply A hp.2), hcS.2]

def factorAction (f : Module.End ℚ_[2] (Space (2 * A.dimension))) (hf : f ∈ endSpan A) :
    Module.End ℚ_[2] (componentSelmer A p a) :=
  (endH1 A.rep (quadraticCharacter L a) f fun g x => endSpan_commute A hA hf g x).restrict
    fun _ hc' => endH1_factor_mem A hA hK hc hp hpR a hf hc'

theorem factorAction_congr {f f' : Module.End ℚ_[2] (Space (2 * A.dimension))} (h : f = f')
    (hf : f ∈ endSpan A) (hf' : f' ∈ endSpan A) :
    factorAction A hA hK hc hp hpR a f hf = factorAction A hA hK hc hp hpR a f' hf' := by
  subst h
  rfl

theorem factorAction_mul {f f' : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (hf : f ∈ endSpan A) (hf' : f' ∈ endSpan A) :
    factorAction A hA hK hc hp hpR a (f * f') (mul_mem_endSpan A hf hf') =
      factorAction A hA hK hc hp hpR a f hf * factorAction A hA hK hc hp hpR a f' hf' :=
  LinearMap.ext fun c => Subtype.ext (endH1_mul (quadraticCharacter L a)
    (fun g x => endSpan_commute A hA hf g x) (fun g x => endSpan_commute A hA hf' g x)
    (fun g x => endSpan_commute A hA (mul_mem_endSpan A hf hf') g x) c.1)

theorem factorAction_add {f f' : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (hf : f ∈ endSpan A) (hf' : f' ∈ endSpan A) :
    factorAction A hA hK hc hp hpR a (f + f') (add_mem hf hf') =
      factorAction A hA hK hc hp hpR a f hf + factorAction A hA hK hc hp hpR a f' hf' :=
  LinearMap.ext fun c => Subtype.ext (endH1_add (quadraticCharacter L a)
    (fun g x => endSpan_commute A hA hf g x) (fun g x => endSpan_commute A hA hf' g x)
    (fun g x => endSpan_commute A hA (add_mem hf hf') g x) c.1)

theorem factorAction_smul (q : ℚ_[2]) {f : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (hf : f ∈ endSpan A) :
    factorAction A hA hK hc hp hpR a (q • f) (Submodule.smul_mem _ q hf) =
      q • factorAction A hA hK hc hp hpR a f hf :=
  LinearMap.ext fun c => Subtype.ext (endH1_smul (quadraticCharacter L a) q
    (fun g x => endSpan_commute A hA hf g x)
    (fun g x => endSpan_commute A hA (Submodule.smul_mem _ q hf) g x) c.1)

theorem factorAction_zero :
    factorAction A hA hK hc hp hpR a 0 (zero_mem _) = 0 :=
  LinearMap.ext fun c => Subtype.ext (endH1_zero (quadraticCharacter L a)
    (fun g x => endSpan_commute A hA (zero_mem (endSpan A)) g x) c.1)

theorem factorAction_self : factorAction A hA hK hc hp hpR a p hpR = 1 :=
  LinearMap.ext fun c => Subtype.ext (endH1_of_mem_componentSelmer A hp.2 a c.2)

end Action

section Hom

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L) (hA : Equivariance A) (hK : KummerDescent A)
  (hc : ∀ x y : A.Endomorphisms, x * y = y * x) {J : Type} [DecidableEq J] {K : J → Type}
  [∀ j, Field (K j)] [∀ j, Algebra ℚ_[2] (K j)] (ψ : endAlgebra A ≃ₐ[ℚ_[2]] ((j : J) → K j))
  (j : J) (hp : IsCommutantIdempotent A (ψ.symm (Pi.single j 1))) (a : SquareClass F)

def factorHom : K j →ₐ[ℚ_[2]] Module.End ℚ_[2]
    (componentSelmer A (ψ.symm (Pi.single j 1) : Module.End ℚ_[2] (Space (2 * A.dimension))) a)
    where
  toFun k := factorAction A hA hK hc hp (coe_mem_endSpan A (ψ.symm (Pi.single j 1))) a
    (ψ.symm (Pi.single j k)).1 (coe_mem_endSpan A (ψ.symm (Pi.single j k)))
  map_one' := factorAction_self A hA hK hc hp _ a
  map_mul' k k' := by
    have h : ψ.symm (Pi.single j (k * k')) =
        ψ.symm (Pi.single j k) * ψ.symm (Pi.single j k') := by
      rw [Pi.single_mul, map_mul]
    exact (factorAction_congr A hA hK hc hp _ a
      (f' := (ψ.symm (Pi.single j k)).1 * (ψ.symm (Pi.single j k')).1)
      (congrArg Subtype.val h) _
      (mul_mem_endSpan A (coe_mem_endSpan A (ψ.symm (Pi.single j k)))
        (coe_mem_endSpan A (ψ.symm (Pi.single j k'))))).trans
      (factorAction_mul A hA hK hc hp _ a _ _)
  map_zero' := by
    have h : ψ.symm (Pi.single j (0 : K j)) = 0 := by
      rw [Pi.single_zero, map_zero]
    exact (factorAction_congr A hA hK hc hp _ a
      (f' := (0 : Module.End ℚ_[2] (Space (2 * A.dimension))))
      (congrArg Subtype.val h) _ (zero_mem _)).trans (factorAction_zero A hA hK hc hp _ a)
  map_add' k k' := by
    have h : ψ.symm (Pi.single j (k + k')) =
        ψ.symm (Pi.single j k) + ψ.symm (Pi.single j k') := by
      rw [Pi.single_add, map_add]
    exact (factorAction_congr A hA hK hc hp _ a
      (f' := (ψ.symm (Pi.single j k)).1 + (ψ.symm (Pi.single j k')).1)
      (congrArg Subtype.val h) _
      (add_mem (coe_mem_endSpan A (ψ.symm (Pi.single j k)))
        (coe_mem_endSpan A (ψ.symm (Pi.single j k'))))).trans
      (factorAction_add A hA hK hc hp _ a _ _)
  commutes' q := by
    have h1 : ψ.symm (Pi.single j (algebraMap ℚ_[2] (K j) q)) =
        q • ψ.symm (Pi.single j 1) := by
      rw [Algebra.algebraMap_eq_smul_one, Pi.single_smul, map_smul]
    exact (factorAction_congr A hA hK hc hp (coe_mem_endSpan A (ψ.symm (Pi.single j 1))) a
      (f' := q • (ψ.symm (Pi.single j 1)).1) (congrArg Subtype.val h1)
      (coe_mem_endSpan A (ψ.symm (Pi.single j (algebraMap ℚ_[2] (K j) q))))
      (Submodule.smul_mem _ q (coe_mem_endSpan A (ψ.symm (Pi.single j 1))))).trans
      ((factorAction_smul A hA hK hc hp _ a q (coe_mem_endSpan A (ψ.symm (Pi.single j 1)))).trans
        ((congrArg (q • ·) (factorAction_self A hA hK hc hp _ a)).trans
          (Algebra.algebraMap_eq_smul_one q).symm))

theorem factorHom_apply (x : endAlgebra A)
    (c : componentSelmer A
      (ψ.symm (Pi.single j 1) : Module.End ℚ_[2] (Space (2 * A.dimension))) a) :
    (factorHom A hA hK hc ψ j hp a (ψ x j) c : H1 (twist A.rep (quadraticCharacter L a))) =
      endH1 A.rep (quadraticCharacter L a) x
        (fun g y => endSpan_commute A hA (coe_mem_endSpan A x) g y) c := by
  have h := factorAction_congr A hA hK hc hp (coe_mem_endSpan A (ψ.symm (Pi.single j 1))) a
    (f' := (ψ.symm (Pi.single j 1)).1 * x.1) (congrArg Subtype.val (factor_single A ψ j x))
    (coe_mem_endSpan A (ψ.symm (Pi.single j (ψ x j))))
    (mul_mem_endSpan A (coe_mem_endSpan A (ψ.symm (Pi.single j 1))) (coe_mem_endSpan A x))
  change (factorAction A hA hK hc hp (coe_mem_endSpan A (ψ.symm (Pi.single j 1))) a
    (ψ.symm (Pi.single j (ψ x j))).1 (coe_mem_endSpan A (ψ.symm (Pi.single j (ψ x j)))) c :
      H1 (twist A.rep (quadraticCharacter L a))) = _
  rw [h, factorAction_mul A hA hK hc hp _ a (coe_mem_endSpan A _) (coe_mem_endSpan A x)]
  exact endH1_of_mem_componentSelmer A hp.2 a
    (endH1_factor_mem A hA hK hc hp (coe_mem_endSpan A (ψ.symm (Pi.single j 1))) a
      (coe_mem_endSpan A x) c.2)

end Hom

def factorRank {M : Type} [AddCommGroup M] [Module ℚ_[2] M] {K : Type} [Field K]
    [Algebra ℚ_[2] K] (σ : K →ₐ[ℚ_[2]] Module.End ℚ_[2] M) : ℕ :=
  letI := Module.compHom M σ.toRingHom
  Module.finrank K M

theorem finrank_mul_factorRank {M : Type} [AddCommGroup M] [Module ℚ_[2] M] {K : Type} [Field K]
    [Algebra ℚ_[2] K] (σ : K →ₐ[ℚ_[2]] Module.End ℚ_[2] M) :
    Module.finrank ℚ_[2] K * factorRank σ = Module.finrank ℚ_[2] M := by
  let := Module.compHom M σ.toRingHom
  have : IsScalarTower ℚ_[2] K M := ⟨fun q k m => show σ (q • k) m = q • σ k m by
    simp only [map_smul, LinearMap.smul_apply]⟩
  exact Module.finrank_mul_finrank ℚ_[2] K M

theorem factor_totallyReal (𝒜 : RealizationClass) (hE : SemisimpleAbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (A : AbelianRealization F L) (hA : A ∈ 𝒜 F L) (hT : IsTotallyRealField A.Endomorphisms)
    {J : Type} [Fintype J] [DecidableEq J] {K : J → Type} [∀ j, Field (K j)]
    [∀ j, Algebra ℚ_[2] (K j)] [∀ j, FiniteDimensional ℚ_[2] (K j)]
    (ψ : endAlgebra A ≃ₐ[ℚ_[2]] ((j : J) → K j))
    (σ : ∀ j a, K j →ₐ[ℚ_[2]] Module.End ℚ_[2] (componentSelmer A
      (ψ.symm (Pi.single j 1) : Module.End ℚ_[2] (Space (2 * A.dimension))) a))
    (hrank : ∀ j a, componentRank A (ψ.symm (Pi.single j 1)) a =
      Module.finrank ℚ_[2] (K j) * factorRank (σ j a))
    (U : Set (SquareClass F)) (hU : PositiveLowerDensity U) :
    Vanishes U (fun a => ∑ j, Module.finrank ℚ_[2] (K j) * (factorRank (σ j a) - 1)) ∧
      Tendsto (mass U fun a => ∀ j, factorRank (σ j a) ≤ 1) atTop (𝓝 1) := by
  have hAe := hE.equivariance F L A hA
  have hF := hE.faltings F L A hA
  have hP := hE.polarisation F L A hA
  have hrs := rosati_eq_self A hP hF (hE.rosatiPositive F L A hA) hT
  have hpp : ∀ j, IsCommutantIdempotent A (ψ.symm (Pi.single j 1)) := fun j =>
    isCommutantIdempotent_of_mem A hAe (coe_mem_endSpan A _)
      (congrArg Subtype.val (factor_idempotent A ψ j))
  have hdeg := componentDegree_factor A ψ
  have hpos : ∀ j, 0 < Module.finrank ℚ_[2] (K j) := fun j => Module.finrank_pos
  refine ⟨?_, ?_⟩
  · have heq : (fun a => ∑ j, Module.finrank ℚ_[2] (K j) * (factorRank (σ j a) - 1)) =
        fun a => ∑ j, (componentRank A (ψ.symm (Pi.single j 1)) a -
          componentDegree A (ψ.symm (Pi.single j 1))) :=
      funext fun a => Finset.sum_congr rfl fun j _ => by rw [hrank, hdeg, Nat.mul_sub_one]
    rw [heq]
    exact vanishes_sum Finset.univ _ fun j _ => vanishes_of_density hU
      (vanishes_component A B0198.Moment.generatingClasses hE hA hT.1 (hpp j)
        (weil_endSpan A hP hrs (coe_mem_endSpan A _)) (factor_field A ψ j))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (cor_components_event 𝒜 hE F L 1 (fun _ => A) U (fun _ => hA) (fun _ => hT) hU)
      tendsto_const_nhds (fun X => mass_mono (fun a ha j => ?_) X) (fun X => mass_le_one U _ X)
    have h1 : componentRank A (ψ.symm (Pi.single j 1)) a ≤
        componentDegree A (ψ.symm (Pi.single j 1)) := ha 0 _ (hpp j)
    rw [hrank, hdeg] at h1
    exact Nat.le_of_mul_le_mul_left (by rwa [mul_one]) (hpos j)

set_option maxHeartbeats 1600000 in
theorem cor_field_factors (𝒜 : RealizationClass) (hE : SemisimpleAbelianHypotheses 𝒜)
    (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (A : AbelianRealization F L) (hA : A ∈ 𝒜 F L)
    (hc : ∀ x y : A.Endomorphisms, x * y = y * x) :
    (∃ Φ : ℚ_[2] ⊗[ℚ] A.Endomorphisms →ₗ[ℚ_[2]] Module.End ℚ_[2] (Space (2 * A.dimension)),
      (∀ q u, Φ (q ⊗ₜ u) = q • A.endAction u) ∧ (∀ x y, Φ (x * y) = Φ x * Φ y) ∧
      Function.Injective Φ ∧ LinearMap.range Φ = endSpan A) ∧
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (K : J → Type) (_ : ∀ j, Field (K j))
      (_ : ∀ j, Algebra ℚ_[2] (K j)) (ψ : endAlgebra A ≃ₐ[ℚ_[2]] ((j : J) → K j))
      (σ : ∀ j a, K j →ₐ[ℚ_[2]] Module.End ℚ_[2] (componentSelmer A
        (ψ.symm (Pi.single j 1) : Module.End ℚ_[2] (Space (2 * A.dimension))) a)),
      (∀ j, FiniteDimensional ℚ_[2] (K j)) ∧
      (∀ j, componentDegree A (ψ.symm (Pi.single j 1)) = Module.finrank ℚ_[2] (K j)) ∧
      (∀ j a (x : endAlgebra A) c,
        (σ j a (ψ x j) c : H1 (twist A.rep (quadraticCharacter L a))) =
          endH1 A.rep (quadraticCharacter L a) x
            (fun g y => endSpan_commute A (hE.equivariance F L A hA) (coe_mem_endSpan A x) g y)
            c) ∧
      (∀ j a, componentRank A (ψ.symm (Pi.single j 1)) a =
        Module.finrank ℚ_[2] (K j) * factorRank (σ j a)) ∧
      (IsTotallyRealField A.Endomorphisms → ∀ U : Set (SquareClass F), PositiveLowerDensity U →
        Vanishes U (fun a => ∑ j, Module.finrank ℚ_[2] (K j) * (factorRank (σ j a) - 1)) ∧
        Tendsto (mass U fun a => ∀ j, factorRank (σ j a) ≤ 1) atTop (𝓝 1)) := by
  have hAe := hE.equivariance F L A hA
  have hF := hE.faltings F L A hA
  have := finiteDimensional_endomorphisms A (hE.rosatiPositive F L A hA)
  refine ⟨exists_tensor_equiv A hF, ?_⟩
  obtain ⟨J, _, K, _, _, hfin, ⟨ψ⟩⟩ := exists_field_factors A hAe hF hc
  let : DecidableEq J := Classical.decEq J
  have hpp : ∀ j, IsCommutantIdempotent A (ψ.symm (Pi.single j 1)) := fun j =>
    isCommutantIdempotent_of_mem A hAe (coe_mem_endSpan A _)
      (congrArg Subtype.val (factor_idempotent A ψ j))
  refine ⟨J, inferInstance, inferInstance, K, inferInstance, inferInstance, ψ,
    fun j a => factorHom A hAe (hE.kummerDescent F L A hA) hc ψ j (hpp j) a, hfin,
    componentDegree_factor A ψ, ?_, ?_, ?_⟩
  · exact fun j a x c => factorHom_apply A hAe (hE.kummerDescent F L A hA) hc ψ j (hpp j) a x c
  · exact fun j a => (finrank_mul_factorRank _).symm
  · exact fun hT U hU => factor_totallyReal 𝒜 hE F L A hA hT ψ _
      (fun j a => (finrank_mul_factorRank _).symm) U hU

end P0075Components
