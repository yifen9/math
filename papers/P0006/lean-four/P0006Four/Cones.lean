module

public import B0145.Verify
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace P0006Four

open B0017.Statements Finset

def IsRankFunctionOn (N : Type) (r : Finset N → ℝ) : Prop :=
  ∃ (K V : Type) (_ : DivisionRing K) (_ : AddCommGroup V) (_ : Module K V)
    (_ : FiniteDimensional K V) (v : N → Submodule K V), r = fun s => dim (s.sup v)

def rankCone (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {r | ∃ m : ℕ, ∃ a : Fin m → ℝ, ∃ h : Fin m → Finset (Fin n) → ℝ,
    (∀ i, 0 ≤ a i ∧ IsRankFunctionOn (Fin n) (h i)) ∧ r = ∑ i, a i • h i}

def closedConeOn (N : Type) (P : (Finset N → ℝ) → Prop) : Set (Finset N → ℝ) :=
  closure {r | ∃ m : ℕ, ∃ a : Fin m → ℝ, ∃ h : Fin m → Finset N → ℝ,
    (∀ i, 0 ≤ a i ∧ P (h i)) ∧ r = ∑ i, a i • h i}

def IsFiniteFieldProfileOn (N : Type) (r : Finset N → ℝ) : Prop :=
  ∃ (K V : Type) (_ : Field K) (_ : Finite K) (_ : AddCommGroup V)
    (_ : Module K V) (_ : FiniteDimensional K V) (_ : Finite V)
    (U : N → Submodule K V), r = logIndex 2 fun i => (U i).toAddSubgroup

def IsFiniteFieldRankOn (N : Type) (r : Finset N → ℝ) : Prop :=
  ∃ (K V : Type) (_ : Field K) (_ : Finite K) (_ : AddCommGroup V) (_ : Module K V)
    (_ : FiniteDimensional K V) (v : N → Submodule K V), r = fun s => dim (s.sup v)

theorem inf_toAddSubgroup {I K M : Type} [Ring K] [AddCommGroup M] [Module K M]
    (U : I → Submodule K M) (s : Finset I) :
    s.inf (fun i => (U i).toAddSubgroup) = (s.inf U).toAddSubgroup := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [inf_empty, inf_empty]; rfl
  | @insert i a hi ih => rw [inf_insert, inf_insert, ih]; rfl

theorem dualAnnihilator_finset_inf {I K M : Type} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (U : I → Submodule K M) (s : Finset I) :
    (s.inf U).dualAnnihilator = s.sup fun i => (U i).dualAnnihilator := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [inf_empty, sup_empty]; exact Submodule.dualAnnihilator_top
  | @insert i a hi ih => rw [inf_insert, sup_insert, Subspace.dualAnnihilator_inf_eq, ih]

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem natCard_cast_eq_zero (K : Type) [Ring K] [Finite K] : (Nat.card K : K) = 0 := by
  rw [← nsmul_one]
  exact card_nsmul_eq_zero'

theorem logIndex_eq_smul_logIndex_two {I G : Type} [AddCommGroup G] (p : ℕ)
    (H : I → AddSubgroup G) : logIndex p H = (Real.log 2 / Real.log p) • logIndex 2 H := by
  funext s
  simp only [Pi.smul_apply, smul_eq_mul, logIndex, Nat.cast_ofNat]
  rw [div_mul_div_comm, mul_comm (Real.log 2),
    mul_div_mul_right _ _ log_two_pos.ne']

theorem logIndex_two_eq {I K V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : I → Submodule K V) (s : Finset I) :
    logIndex 2 (fun i => (U i).toAddSubgroup) s =
      Real.log (Nat.card K) / Real.log 2 * dim (s.sup fun i => (U i).dualAnnihilator) := by
  rw [logIndex, inf_toAddSubgroup U s, ← dualAnnihilator_finset_inf U s]
  change (Real.log (Nat.card V) - Real.log (Nat.card ↥(s.inf U))) / Real.log ((2 : ℕ) : ℝ) = _
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V),
    Module.natCard_eq_pow_finrank (K := K) (V := ↥(s.inf U)),
    Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, dim,
    ← Subspace.finrank_add_finrank_dualAnnihilator_eq (s.inf U), Nat.cast_add]
  simp only [Nat.cast_ofNat]
  ring

theorem logIndex_card_eq {I K V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : I → Submodule K V) (s : Finset I) :
    logIndex (Nat.card K) (fun i => (U i).toAddSubgroup) s =
      dim (s.sup fun i => (U i).dualAnnihilator) := by
  have lq : Real.log (Nat.card K) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card K))).ne'
  rw [logIndex_eq_smul_logIndex_two, Pi.smul_apply, logIndex_two_eq, smul_eq_mul,
    ← mul_assoc, div_mul_div_comm, mul_comm (Real.log 2) (Real.log (Nat.card K)),
    div_self (mul_ne_zero lq log_two_pos.ne'), one_mul]

theorem logIndex_prime_eq {I M : Type} {p : ℕ} [Fact p.Prime] [AddCommGroup M] [Finite M]
    [Module (ZMod p) M] (U : I → Submodule (ZMod p) M) (s : Finset I) :
    logIndex p (fun i => (U i).toAddSubgroup) s =
      dim (s.sup fun i => (U i).dualAnnihilator) := by
  have : FiniteDimensional (ZMod p) M := Module.Finite.of_finite
  have h := logIndex_card_eq U s
  rwa [Nat.card_zmod] at h

theorem exists_rank_of_representable {I : Type} {q : ℕ} [Fact q.Prime] {h : Finset I → ℝ}
    (lin : IsRepresentable q h) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod q) V)
      (_ : FiniteDimensional (ZMod q) V) (U : I → Submodule (ZMod q) V),
      ∀ s, h s = dim (s.sup U) := by
  obtain ⟨M, _, _, _, U, rfl⟩ := lin
  have : FiniteDimensional (ZMod q) M := Module.Finite.of_finite
  exact ⟨Module.Dual (ZMod q) M, inferInstance, inferInstance, inferInstance,
    fun i => (U i).dualAnnihilator, logIndex_prime_eq U⟩

theorem exists_smul_of_representable {N : Type} {p : ℕ} [Fact p.Prime] {h : Finset N → ℝ}
    (lin : IsRepresentable p h) :
    ∃ c : ℝ, 0 < c ∧ ∃ u, IsFiniteFieldProfileOn N u ∧ h = c • u := by
  obtain ⟨M, _, _, _, U, rfl⟩ := lin
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨Real.log 2 / Real.log p, div_pos log_two_pos
    (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)), _,
    ⟨ZMod p, M, inferInstance, inferInstance, inferInstance, inferInstance,
      Module.Finite.of_finite, inferInstance, U, rfl⟩, logIndex_eq_smul_logIndex_two p _⟩

theorem rank_finiteField {N K V : Type} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (v : N → Submodule K V) :
    ∃ c : ℝ, 0 < c ∧ ∃ u, IsFiniteFieldProfileOn N u ∧
      (fun s => dim (s.sup v)) = c • u := by
  have q : (1 : ℝ) < Nat.card K := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card K)
  refine ⟨Real.log 2 / Real.log (Nat.card K), div_pos log_two_pos (Real.log_pos q), _,
    ⟨K, Module.Dual K V, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Module.finite_of_finite (R := K), fun i => (v i).dualAnnihilator, rfl⟩, ?_⟩
  funext s
  have inf_eq : s.inf (fun i => (v i).dualAnnihilator) = (s.sup v).dualAnnihilator := by
    simp only [Finset.inf_eq_iInf, Finset.sup_eq_iSup, Submodule.dualAnnihilator_iSup_eq]
  rw [Pi.smul_apply, smul_eq_mul, logIndex, inf_toAddSubgroup (fun i => (v i).dualAnnihilator) s,
    inf_eq]
  change _ = _ * ((Real.log (Nat.card (Module.Dual K V)) -
    Real.log (Nat.card ↥((s.sup v).dualAnnihilator))) / Real.log ((2 : ℕ) : ℝ))
  rw [Module.natCard_eq_pow_finrank (K := K) (V := Module.Dual K V),
    Module.natCard_eq_pow_finrank (K := K) (V := ↥((s.sup v).dualAnnihilator)),
    Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Subspace.dual_finrank_eq,
    ← Subspace.finrank_add_finrank_dualAnnihilator_eq (s.sup v), dim, Nat.cast_add]
  have lq : Real.log (Nat.card K) ≠ 0 := (Real.log_pos q).ne'
  have l2 := log_two_pos.ne'
  simp only [Nat.cast_ofNat]
  field_simp
  ring

theorem closedConeOn_subset_of_smul {N : Type} {P Q : (Finset N → ℝ) → Prop}
    (h : ∀ r, P r → ∃ c : ℝ, 0 ≤ c ∧ ∃ u, Q u ∧ r = c • u) :
    closedConeOn N P ⊆ closedConeOn N Q := by
  apply closure_mono
  rintro _ ⟨m, a, g, valid, rfl⟩
  choose c hc u hu eq using fun i => h (g i) (valid i).2
  exact ⟨m, fun i => a i * c i, u, fun i => ⟨mul_nonneg (valid i).1 (hc i), hu i⟩,
    sum_congr rfl fun i _ => by rw [eq i, smul_smul]⟩

theorem finiteField_cone_eq_rank (N : Type) :
    closedConeOn N (IsFiniteFieldProfileOn N) = closedConeOn N (IsFiniteFieldRankOn N) := by
  refine Set.Subset.antisymm (closedConeOn_subset_of_smul ?_) (closedConeOn_subset_of_smul ?_)
  · rintro _ ⟨K, V, _, _, _, _, _, _, U, rfl⟩
    refine ⟨Real.log (Nat.card K) / Real.log 2,
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Nat.card_pos))
        (Real.log_nonneg one_le_two), _,
      ⟨K, Module.Dual K V, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, fun i => (U i).dualAnnihilator, rfl⟩, ?_⟩
    funext s
    rw [logIndex_two_eq]
    rfl
  · rintro _ ⟨K, V, _, _, _, _, _, v, rfl⟩
    obtain ⟨c, pos, u, hu, eq⟩ := rank_finiteField v
    exact ⟨c, pos.le, u, hu, eq⟩

theorem finiteField_cone_subset_rank_cone (N : Type) :
    closedConeOn N (IsFiniteFieldProfileOn N) ⊆ closedConeOn N (IsRankFunctionOn N) := by
  rw [finiteField_cone_eq_rank]
  apply closure_mono
  rintro _ ⟨m, a, g, valid, rfl⟩
  refine ⟨m, a, g, fun i => ⟨(valid i).1, ?_⟩, rfl⟩
  obtain ⟨K, V, _, _, _, _, _, v, eq⟩ := (valid i).2
  exact ⟨K, V, inferInstance, inferInstance, inferInstance, inferInstance, v, eq⟩

theorem mixed_iff {I : Type} (h : Finset I → ℝ) :
    IsMixedRepresentable h ↔ ∃ f g, IsRepresentable 2 f ∧ IsRepresentable 7 g ∧ h = f + g := by
  constructor
  · rintro (lin | ⟨f, g, a, b | b, rfl⟩)
    · exact ⟨h, 0, lin, B0145.FourFactors.representable_zero 7, (add_zero h).symm⟩
    · exact ⟨f + g, 0, B0145.FourFactors.representable_add a b,
        B0145.FourFactors.representable_zero 7, (add_zero _).symm⟩
    · exact ⟨f, g, a, b, rfl⟩
  · rintro ⟨f, g, a, b, rfl⟩
    exact Or.inr ⟨f, g, a, Or.inr b, rfl⟩

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem mixed_cone {I : Type} {h : Finset I → ℝ} (mix : IsMixedRepresentable h) :
    h ∈ closedConeOn I (IsFiniteFieldProfileOn I) := by
  obtain ⟨f, g, a, b, rfl⟩ := (mixed_iff h).mp mix
  obtain ⟨c, hc, u, hu, rfl⟩ := exists_smul_of_representable a
  obtain ⟨d, hd, w, hw, rfl⟩ := exists_smul_of_representable b
  apply subset_closure
  refine ⟨2, ![c, d], ![u, w], Fin.forall_fin_two.mpr ⟨⟨hc.le, hu⟩, ⟨hd.le, hw⟩⟩, ?_⟩
  rw [Fin.sum_univ_two]
  rfl

theorem coset_entropy {I G : Type} [AddCommGroup G] [Fintype G] (H : I → AddSubgroup G)
    (s : Finset I) [DecidableEq ((i : s) → G ⧸ H i)] :
    entropy (fun (g : G) (i : s) => (g : G ⧸ H i)) = logIndex 2 H s := by
  have term (g : G) : -Real.log (((univ.filter fun g' : G =>
      (fun i : s => (g' : G ⧸ H i)) = fun i : s => (g : G ⧸ H i)).card : ℝ) /
        Fintype.card G) / Real.log 2 = logIndex 2 H s := by
    have c : (univ.filter fun g' : G =>
        (fun i : s => (g' : G ⧸ H i)) = fun i : s => (g : G ⧸ H i)).card =
          Nat.card ↥(s.inf H) := by
      classical
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine card_equiv (Equiv.subRight g) fun g' => ?_
      simp only [mem_filter, mem_univ, true_and, Equiv.subRight_apply]
      rw [B0017.Z4Cube.mem_meet, funext_iff]
      simp only [QuotientAddGroup.eq_iff_sub_mem, Subtype.forall]
    rw [c, logIndex, Real.log_div (by exact_mod_cast (Nat.card_pos (α := ↥(s.inf H))).ne')
      (by exact_mod_cast Fintype.card_ne_zero), Nat.card_eq_fintype_card (α := G)]
    simp only [Nat.cast_ofNat]
    ring
  change ∑ g : G, (1 / (Fintype.card G : ℝ)) * (-Real.log (((univ.filter fun g' : G =>
      (fun i : s => (g' : G ⧸ H i)) = fun i : s => (g : G ⧸ H i)).card : ℝ) /
        Fintype.card G) / Real.log 2) = _
  simp only [term, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_one_div_cancel (by exact_mod_cast Fintype.card_ne_zero), one_mul]

end P0006Four
