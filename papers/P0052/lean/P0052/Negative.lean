module

public import P0052.Degrees
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace P0052

open B0163.Statements Matrix Polynomial

universe u

noncomputable def mulRep {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K] {D : ℕ}
    (b : Module.Basis (Fin D) k K) (α : Kˣ) : Multiplicative ℤ →* GL (Fin D) k :=
  (Units.map (Algebra.leftMulMatrix b).toMonoidHom).comp (zpowersHom Kˣ α)

theorem mulRep_one {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K] {D : ℕ}
    (b : Module.Basis (Fin D) k K) (α : Kˣ) :
    ((mulRep b α (Multiplicative.ofAdd 1) : GL (Fin D) k) : Matrix (Fin D) (Fin D) k) =
      Algebra.leftMulMatrix b (α : K) := by
  simp [mulRep, zpowersHom_apply]

theorem isIrreducibleRep_mulRep {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]
    {D : ℕ} (b : Module.Basis (Fin D) k K) (α : Kˣ)
    (hα : Algebra.adjoin k {(α : K)} = ⊤) : IsIrreducibleRep (mulRep b α) := by
  intro S hS
  have hM : ∀ v ∈ S, Algebra.leftMulMatrix b (α : K) *ᵥ v ∈ S := by
    intro v hv
    have h := hS (Multiplicative.ofAdd 1) (Submodule.mem_map_of_mem hv)
    rwa [mulRep_one, Matrix.toLin'_apply] at h
  let T : Submodule k K := S.comap (b.equivFun : K →ₗ[k] (Fin D → k))
  have hTα : ∀ y ∈ T, (α : K) * y ∈ T := by
    intro y hy
    show b.equivFun ((α : K) * y) ∈ S
    rw [Module.Basis.equivFun_apply, ← Algebra.leftMulMatrix_mulVec_repr]
    exact hM _ hy
  have hTz : ∀ z : K, ∀ y ∈ T, z * y ∈ T := by
    intro z
    have hz : z ∈ Algebra.adjoin k {(α : K)} := by
      rw [hα]
      exact Algebra.mem_top
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      exact hTα
    | algebraMap c =>
      intro y hy
      rw [← Algebra.smul_def]
      exact T.smul_mem c hy
    | add x z _ _ hx hz =>
      intro y hy
      rw [add_mul]
      exact T.add_mem (hx y hy) (hz y hy)
    | mul x z _ _ hx hz =>
      intro y hy
      rw [mul_assoc]
      exact hx _ (hz y hy)
  by_cases h0 : T = ⊥
  · left
    refine eq_bot_iff.2 fun v hv => ?_
    have h1 : b.equivFun.symm v ∈ T := by
      show b.equivFun (b.equivFun.symm v) ∈ S
      rwa [LinearEquiv.apply_symm_apply]
    rw [h0, Submodule.mem_bot] at h1
    rw [Submodule.mem_bot, ← b.equivFun.apply_symm_apply v, h1, map_zero]
  · right
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    refine eq_top_iff.2 fun v _ => ?_
    have h1 : (b.equivFun.symm v * y⁻¹) * y ∈ T := hTz _ y hy
    rw [inv_mul_cancel_right₀ hy0] at h1
    have h2 : b.equivFun (b.equivFun.symm v) ∈ S := h1
    rwa [LinearEquiv.apply_symm_apply] at h2

theorem exists_irreducibleRep_of_irreducible {k : Type u} [Field k] (P : k[X])
    (hP : Irreducible P) (h2 : 2 ≤ P.natDegree) :
    ∃ π : Multiplicative ℤ →* GL (Fin P.natDegree) k, IsIrreducibleRep π := by
  have : Fact (Irreducible P) := ⟨hP⟩
  have hroot : AdjoinRoot.root P ≠ 0 := by
    intro h
    rw [← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_zero] at h
    have := Polynomial.natDegree_le_of_dvd h Polynomial.X_ne_zero
    rw [Polynomial.natDegree_X] at this
    omega
  have hdim : (AdjoinRoot.powerBasis hP.ne_zero).dim = P.natDegree :=
    AdjoinRoot.powerBasis_dim hP.ne_zero
  refine ⟨mulRep ((AdjoinRoot.powerBasis hP.ne_zero).basis.reindex (finCongr hdim))
    (Units.mk0 _ hroot), isIrreducibleRep_mulRep _ _ ?_⟩
  rw [Units.val_mk0]
  exact AdjoinRoot.adjoinRoot_eq_top

theorem exists_irreducibleRep_finite (k : Type u) [Field k] [Finite k] (n : ℕ) (hn : 0 < n) :
    ∃ π : Multiplicative ℤ →* GL (Fin n) k, IsIrreducibleRep π := by
  obtain ⟨p, hchar⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (FiniteField.Extension k p n)ˣ)
  have hadj : Algebra.adjoin k {(g : FiniteField.Extension k p n)} = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    by_cases hz : z = 0
    · rw [hz]
      exact Subalgebra.zero_mem _
    · obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.2 (hg (Units.mk0 z hz))
      have hm' : g ^ m = Units.mk0 z hz := hm
      have hzm : z = (g : FiniteField.Extension k p n) ^ m := by
        rw [← Units.val_pow_eq_pow_val, hm', Units.val_mk0]
      rw [hzm]
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) m
  have hdim : Module.finrank k (FiniteField.Extension k p n) = n :=
    FiniteField.finrank_extension k p n
  exact ⟨mulRep ((Module.finBasis k (FiniteField.Extension k p n)).reindex (finCongr hdim)) g,
    isIrreducibleRep_mulRep _ g hadj⟩

theorem cor_int_of_unbounded (k : Type u) [Field k]
    (h : ∀ N : ℕ, ∃ D : ℕ, N < D ∧ ∃ π : Multiplicative ℤ →* GL (Fin D) k, IsIrreducibleRep π) :
    ¬ NormalisedUniformRankStable k (Multiplicative ℤ) ∧
      (∀ C : ℕ, ¬ LinearRankStable k (Multiplicative ℤ) C) ∧
      ∀ C : ℕ, ¬ AddLinearRankStable k ℤ C := by
  obtain ⟨h1, h2⟩ := cor_unbounded.{u, 0} k (Multiplicative ℤ) h
  exact ⟨h1, h2, fun C hC => h2 C (linearRankStable_of_add_int hC)⟩

theorem cor_int_of_irreducible (k : Type u) [Field k]
    (h : ∀ N : ℕ, ∃ P : k[X], Irreducible P ∧ N < P.natDegree) :
    ¬ NormalisedUniformRankStable k (Multiplicative ℤ) ∧
      (∀ C : ℕ, ¬ LinearRankStable k (Multiplicative ℤ) C) ∧
      ∀ C : ℕ, ¬ AddLinearRankStable k ℤ C := by
  refine cor_int_of_unbounded k fun N => ?_
  obtain ⟨P, hP, hN⟩ := h (N + 1)
  obtain ⟨π, hπ⟩ := exists_irreducibleRep_of_irreducible P hP (by omega)
  exact ⟨P.natDegree, by omega, π, hπ⟩

theorem cor_int_rat :
    ¬ NormalisedUniformRankStable ℚ (Multiplicative ℤ) ∧
      (∀ C : ℕ, ¬ LinearRankStable ℚ (Multiplicative ℤ) C) ∧
      ∀ C : ℕ, ¬ AddLinearRankStable ℚ ℤ C := by
  refine cor_int_of_irreducible ℚ fun N => ?_
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (N + 2)
  refine ⟨cyclotomic p ℚ, cyclotomic.irreducible_rat hpp.pos, ?_⟩
  rw [natDegree_cyclotomic, Nat.totient_prime hpp]
  omega

theorem cor_int_finite (k : Type u) [Field k] [Finite k] :
    ¬ NormalisedUniformRankStable k (Multiplicative ℤ) ∧
      (∀ C : ℕ, ¬ LinearRankStable k (Multiplicative ℤ) C) ∧
      ∀ C : ℕ, ¬ AddLinearRankStable k ℤ C := by
  refine cor_int_of_unbounded k fun N => ?_
  obtain ⟨π, hπ⟩ := exists_irreducibleRep_finite k (N + 1) (by omega)
  exact ⟨N + 1, by omega, π, hπ⟩

theorem exists_irreducible_of_infinite_closure (k : Type u) [Field k]
    (h : ¬ FiniteDimensional k (AlgebraicClosure k)) :
    ∀ N : ℕ, ∃ P : k[X], Irreducible P ∧ N < P.natDegree := by
  intro N
  by_contra hcon
  push Not at hcon
  have hint : ∀ x : AlgebraicClosure k, IsIntegral k x := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
  have hdeg : ∀ x : AlgebraicClosure k, (minpoly k x).natDegree ≤ N := fun x =>
    hcon _ (minpoly.irreducible (hint x))
  obtain ⟨q, hq⟩ := ExpChar.exists k
  have key : ∀ x : AlgebraicClosure k, ∃ n : ℕ, q ^ n ≤ N ∧
      x ^ q ^ n ∈ separableClosure k (AlgebraicClosure k) := by
    intro x
    obtain ⟨n, c, hc⟩ :=
      IsPurelyInseparable.minpoly_eq_X_pow_sub_C (separableClosure k (AlgebraicClosure k)) q x
    have hroot := minpoly.aeval (separableClosure k (AlgebraicClosure k)) x
    rw [hc, map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, sub_eq_zero] at hroot
    have hdvd := minpoly.dvd_map_of_isScalarTower k (separableClosure k (AlgebraicClosure k)) x
    have h1 := Polynomial.natDegree_le_of_dvd hdvd
      (Polynomial.map_ne_zero (minpoly.ne_zero (hint x)))
    rw [Polynomial.natDegree_map, hc, Polynomial.natDegree_X_pow_sub_C] at h1
    refine ⟨n, h1.trans (hdeg x), ?_⟩
    rw [hroot]
    exact c.2
  have hsep : ∀ y : AlgebraicClosure k, IsSeparable k y := by
    intro y
    rw [← mem_separableClosure_iff]
    rcases expChar_is_prime_or_one k q with hp | h1
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y (pow_pos hp.pos N)
      obtain ⟨n, hnq, hn⟩ := key x
      have hnN : n ≤ N := (Nat.lt_pow_self hp.one_lt).le.trans hnq
      have e : x ^ q ^ N = (x ^ q ^ n) ^ q ^ (N - n) := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hnN]
      rw [← hx, e]
      exact pow_mem hn _
    · obtain ⟨n, -, hn⟩ := key y
      rw [h1, one_pow, pow_one] at hn
      exact hn
  have hbdd : BddAbove {e | ∃ α : AlgebraicClosure k, (minpoly k α).natDegree = e} := ⟨N, by
    rintro _ ⟨α, rfl⟩
    exact hdeg α⟩
  obtain ⟨α, hα⟩ := Nat.sSup_mem
    (s := {e | ∃ α : AlgebraicClosure k, (minpoly k α).natDegree = e}) ⟨_, 0, rfl⟩ hbdd
  have hmax : ∀ β : AlgebraicClosure k,
      (minpoly k β).natDegree ≤ (minpoly k α).natDegree := fun β => by
    rw [hα]
    exact le_csSup hbdd ⟨β, rfl⟩
  have hall : ∀ β : AlgebraicClosure k, β ∈ IntermediateField.adjoin k {α} := by
    intro β
    have := IntermediateField.isSeparable_adjoin_pair_of_isSeparable k (AlgebraicClosure k)
      (hsep α) (hsep β)
    have : FiniteDimensional k (IntermediateField.adjoin k {α, β}) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => hint x
    obtain ⟨γ, hγ⟩ := Field.exists_primitive_element k (IntermediateField.adjoin k {α, β})
    have h1 : Module.finrank k (IntermediateField.adjoin k {α, β}) =
        (minpoly k (γ : AlgebraicClosure k)).natDegree := by
      rw [← IntermediateField.finrank_top', ← hγ,
        IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral γ),
        ← minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin k {α, β})
          (AlgebraicClosure k)).injective γ, IntermediateField.algebraMap_apply]
    have hle : IntermediateField.adjoin k {α} ≤ IntermediateField.adjoin k {α, β} :=
      IntermediateField.adjoin_simple_le_iff.2
        (IntermediateField.subset_adjoin k _ (Set.mem_insert α {β}))
    have heq := IntermediateField.eq_of_le_of_finrank_le hle (by
      rw [h1, IntermediateField.adjoin.finrank (hint α)]
      exact hmax _)
    rw [heq]
    exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem α (Set.mem_singleton β))
  have htop : IntermediateField.adjoin k {α} = ⊤ := eq_top_iff.2 fun β _ => hall β
  have h2 : FiniteDimensional k (IntermediateField.adjoin k {α}) :=
    IntermediateField.adjoin.finiteDimensional (hint α)
  rw [htop] at h2
  exact h (IntermediateField.topEquiv.toLinearEquiv.finiteDimensional)

theorem cor_int_of_infinite_closure (k : Type u) [Field k]
    (h : ¬ FiniteDimensional k (AlgebraicClosure k)) :
    ¬ NormalisedUniformRankStable k (Multiplicative ℤ) ∧
      (∀ C : ℕ, ¬ LinearRankStable k (Multiplicative ℤ) C) ∧
      ∀ C : ℕ, ¬ AddLinearRankStable k ℤ C :=
  cor_int_of_irreducible k (exists_irreducible_of_infinite_closure k h)

end P0052
