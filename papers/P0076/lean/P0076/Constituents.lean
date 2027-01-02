module

public import P0076.Theorems
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.NumberTheory.Padics.PadicIntegers

public section

namespace P0076

open B0199 B0199.Cyclic B0198.Arithmetic B0198.Twists NumberField Filter Topology

theorem irreducible_cyclotomic_padic (p : ℕ) [Fact p.Prime] :
    Irreducible (Polynomial.cyclotomic p ℚ_[p]) := by
  have hp := (Fact.out : p.Prime)
  have hφ : Function.Injective (Int.castRingHom ℤ_[p]) := (Int.castRingHom ℤ_[p]).injective_int
  have hZ := cyclotomic_comp_X_add_one_isEisensteinAt p
  have hgmap : (Polynomial.cyclotomic p ℤ_[p]).comp (Polynomial.X + 1) =
      ((Polynomial.cyclotomic p ℤ).comp (Polynomial.X + 1)).map (Int.castRingHom ℤ_[p]) := by
    rw [Polynomial.map_comp, Polynomial.map_cyclotomic, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one]
  have hdeg : ((Polynomial.cyclotomic p ℤ_[p]).comp (Polynomial.X + 1)).natDegree =
      ((Polynomial.cyclotomic p ℤ).comp (Polynomial.X + 1)).natDegree := by
    rw [hgmap, Polynomial.natDegree_map_eq_of_injective hφ]
  have hmonic : ((Polynomial.cyclotomic p ℤ_[p]).comp (Polynomial.X + 1)).Monic := by
    simpa using (Polynomial.cyclotomic.monic p ℤ_[p]).comp_X_add_C 1
  have hnat : ((Polynomial.cyclotomic p ℤ_[p]).comp (Polynomial.X + 1)).natDegree = p - 1 := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp,
      show (Polynomial.X + 1 : Polynomial ℤ_[p]) = Polynomial.X + Polynomial.C 1 by simp,
      Polynomial.natDegree_X_add_C, mul_one]
  have hp0 : (p : ℤ_[p]) ≠ 0 := PadicInt.prime_p.ne_zero
  have hnu : ¬ IsUnit (p : ℤ_[p]) := PadicInt.prime_p.not_isUnit
  have hE : ((Polynomial.cyclotomic p ℤ_[p]).comp (Polynomial.X + 1)).IsEisensteinAt
      (Ideal.span {(p : ℤ_[p])}) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hmonic.leadingCoeff, Ideal.mem_span_singleton']
      rintro ⟨a, ha⟩
      exact hnu ⟨⟨(p : ℤ_[p]), a, by rw [mul_comm]; exact ha, ha⟩, rfl⟩
    · intro n hn
      rw [hdeg] at hn
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hZ.mem hn)
      rw [hgmap, Polynomial.coeff_map, ← ha, map_mul, map_natCast]
      exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
    · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, zero_add, Polynomial.eval_one_cyclotomic_prime,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton']
      rintro ⟨a, ha⟩
      have h1 : (p : ℤ_[p]) * (a * p - 1) = 0 := by linear_combination ha
      rcases mul_eq_zero.mp h1 with h | h
      · exact hp0 h
      · have h2 : a * p = 1 := sub_eq_zero.mp h
        exact hnu ⟨⟨(p : ℤ_[p]), a, by rw [mul_comm]; exact h2, h2⟩, rfl⟩
  have hirr : Irreducible ((Polynomial.cyclotomic p ℤ_[p]).comp (Polynomial.X + 1)) :=
    hE.irreducible ((Ideal.span_singleton_prime hp0).mpr PadicInt.prime_p) hmonic.isPrimitive
      (by rw [hnat]; have := hp.two_le; omega)
  have hQ := (hmonic.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).mp hirr
  rw [Polynomial.map_comp, Polynomial.map_cyclotomic, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_one] at hQ
  have ht : Polynomial.taylorEquiv (1 : ℚ_[p]) (Polynomial.cyclotomic p ℚ_[p]) =
      (Polynomial.cyclotomic p ℚ_[p]).comp (Polynomial.X + 1) := by
    show Polynomial.taylor (1 : ℚ_[p]) (Polynomial.cyclotomic p ℚ_[p]) = _
    rw [Polynomial.taylor_apply, map_one]
  rw [← ht] at hQ
  exact (MulEquiv.irreducible_iff (Polynomial.taylorEquiv (1 : ℚ_[p]))).mp hQ

theorem aeval_restrict_coe {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℚ_[p] M]
    (Z : Module.End ℚ_[p] M) (W : Submodule ℚ_[p] M) (hZW : ∀ x ∈ W, Z x ∈ W)
    (q : Polynomial ℚ_[p]) (w : W) :
    ((Polynomial.aeval (Z.restrict hZW) q) w : M) = Polynomial.aeval Z q (w : M) := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, hf, hg]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_apply_eq_comp,
      mul_apply_eq_comp, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      Submodule.coe_smul, Module.End.pow_restrict, LinearMap.coe_restrict_apply]

theorem le_finrank_of_invariant {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M]
    [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M] (Z : Module.End ℚ_[p] M)
    (hZ : Polynomial.aeval Z (Polynomial.cyclotomic p ℚ_[p]) = 0) (W : Submodule ℚ_[p] M)
    (hW : W ≠ ⊥) (hZW : ∀ x ∈ W, Z x ∈ W) : p - 1 ≤ Module.finrank ℚ_[p] W := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  have haeval : Polynomial.aeval (Z.restrict hZW) (Polynomial.cyclotomic p ℚ_[p]) = 0 := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    rw [aeval_restrict_coe, hZ]
    rfl
  have hmin := minpoly.eq_of_irreducible_of_monic (irreducible_cyclotomic_padic p) haeval
    (Polynomial.cyclotomic.monic p ℚ_[p])
  have hle := Polynomial.natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly (Z.restrict hZW))
    (LinearMap.charpoly_monic (Z.restrict hZW)).ne_zero
  rw [← hmin, Polynomial.natDegree_cyclotomic, Nat.totient_prime (Fact.out : p.Prime),
    LinearMap.charpoly_natDegree] at hle
  exact hle

theorem mul_le_finrank_of_decomposition {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M]
    [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M] (Z : Module.End ℚ_[p] M)
    (hZ : Polynomial.aeval Z (Polynomial.cyclotomic p ℚ_[p]) = 0) {k : ℕ}
    (W : Fin k → Submodule ℚ_[p] M) (hW : ∀ i, W i ≠ ⊥ ∧ ∀ x ∈ W i, Z x ∈ W i)
    (hind : iSupIndep W) (htop : ⨆ i, W i = ⊤) : k * (p - 1) ≤ Module.finrank ℚ_[p] M := by
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let b := hint.collectedBasis fun i => Module.finBasis ℚ_[p] (W i)
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc k * (p - 1) = ∑ _i : Fin k, (p - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ i, Module.finrank ℚ_[p] (W i) :=
        Finset.sum_le_sum fun i _ => le_finrank_of_invariant Z hZ (W i) (hW i).1 (hW i).2

theorem constituentCount_le_of_cyclotomic {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {m : ℕ}
    (ρ : Representation ℚ_[p] G (SpaceP p (m * (p - 1))))
    (Z : Module.End ℚ_[p] (SpaceP p (m * (p - 1))))
    (hZ : Polynomial.aeval Z (Polynomial.cyclotomic p ℚ_[p]) = 0) (hm : 0 < m) :
    1 ≤ constituentCount p ρ Z ∧ constituentCount p ρ Z ≤ m := by
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hbound : ∀ k ∈ {k | ∃ W : Fin k → Submodule ℚ_[p] (SpaceP p (m * (p - 1))),
      (∀ i, W i ≠ ⊥ ∧ (∀ g, ∀ x ∈ W i, ρ g x ∈ W i) ∧ ∀ x ∈ W i, Z x ∈ W i) ∧
        iSupIndep W ∧ ⨆ i, W i = ⊤}, k ≤ m := by
    rintro k ⟨W, hW, hind, htop⟩
    have h := mul_le_finrank_of_decomposition Z hZ W (fun i => ⟨(hW i).1, (hW i).2.2⟩) hind htop
    rw [Module.finrank_fin_fun] at h
    exact Nat.le_of_mul_le_mul_right h hp1
  have hone : 1 ∈ {k | ∃ W : Fin k → Submodule ℚ_[p] (SpaceP p (m * (p - 1))),
      (∀ i, W i ≠ ⊥ ∧ (∀ g, ∀ x ∈ W i, ρ g x ∈ W i) ∧ ∀ x ∈ W i, Z x ∈ W i) ∧
        iSupIndep W ∧ ⨆ i, W i = ⊤} := by
    have : Nontrivial (SpaceP p (m * (p - 1))) := by
      have : NeZero (m * (p - 1)) := ⟨(Nat.mul_pos hm hp1).ne'⟩
      infer_instance
    refine ⟨fun _ => ⊤, fun _ => ⟨top_ne_bot, fun _ _ _ => Submodule.mem_top,
      fun _ _ => Submodule.mem_top⟩, iSupIndep_subsingleton _, ?_⟩
    exact iSup_const
  unfold constituentCount
  exact ⟨le_csSup ⟨m, hbound⟩ hone, csSup_le ⟨1, hone⟩ hbound⟩

theorem constituentCount_bounds {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsAlgClosure F L] (A : CyclicRealization p F L)
    (hA : 0 < A.dimension) :
    1 ≤ constituentCount p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) ∧
      constituentCount p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) ≤ 2 * A.dimension :=
  constituentCount_le_of_cyclotomic _ _ (aeval_zetaOp_cyclotomic p) (by omega)

end P0076
