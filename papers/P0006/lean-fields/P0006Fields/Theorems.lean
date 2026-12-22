module

public import B0051.Verify
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section

namespace P0006Fields

open B0017.Statements B0051.Statements

theorem thm_oddprimes : OddPrimeSevenSubgroups := B0051.R0112

theorem representable_add {I : Type} {p : ℕ} {f g : Finset I → ℝ} (hf : IsRepresentable p f)
    (hg : IsRepresentable p g) : IsRepresentable p (f + g) := by
  obtain ⟨M, _, _, _, U, rfl⟩ := hf
  obtain ⟨N, _, _, _, U', rfl⟩ := hg
  refine ⟨M × N, inferInstance, inferInstance, inferInstance, fun i => (U i).prod (U' i), ?_⟩
  funext s
  have eq : s.inf (fun i => ((U i).prod (U' i)).toAddSubgroup) =
      (s.inf fun i => (U i).toAddSubgroup).prod (s.inf fun i => (U' i).toAddSubgroup) := by
    ext x
    simp only [Finset.inf_eq_iInf, AddSubgroup.mem_iInf, AddSubgroup.mem_prod]
    exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
      fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩
  rw [Pi.add_apply, logIndex, logIndex, logIndex, eq,
    Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Nat.card_prod,
    Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (Nat.card_pos (α := M)).ne')
      (by exact_mod_cast (Nat.card_pos (α := N)).ne'),
    Real.log_mul
      (by exact_mod_cast (Nat.card_pos (α := ↥(s.inf fun i => (U i).toAddSubgroup))).ne')
      (by exact_mod_cast (Nat.card_pos (α := ↥(s.inf fun i => (U' i).toAddSubgroup))).ne')]
  ring

theorem zero_representable (p : ℕ) {I : Type} : IsRepresentable p (0 : Finset I → ℝ) := by
  refine ⟨PUnit, inferInstance, inferInstance, inferInstance, fun _ => ⊤, ?_⟩
  funext s
  simp [logIndex]

theorem mixedOver_iff {I : Type} (q : ℕ) (h : Finset I → ℝ) :
    IsMixedRepresentableOver q h ↔
      ∃ f g, IsRepresentable 2 f ∧ IsRepresentable q g ∧ h = f + g := by
  constructor
  · rintro (lin | ⟨f, g, a, b | b, rfl⟩)
    · exact ⟨h, 0, lin, zero_representable q, (add_zero h).symm⟩
    · exact ⟨f + g, 0, representable_add a b, zero_representable q, (add_zero _).symm⟩
    · exact ⟨f, g, a, b, rfl⟩
  · rintro ⟨f, g, a, b, rfl⟩
    exact Or.inr ⟨f, g, a, Or.inr b, rfl⟩

theorem cor_oddprimes (q : ℕ) (hq : q.Prime) (odd : Odd q) (E : Type) [AddCommGroup E] [Finite E]
    (hE : ∀ t : E, t + t = 0) (n : ℕ) (small : n ≤ 7) (H : Fin n → AddSubgroup (Cube × E)) :
    ∃ f g, IsRepresentable 2 f ∧ IsRepresentable q g ∧ logIndex 2 H = f + g :=
  (mixedOver_iff q _).mp (thm_oddprimes q hq odd E hE n small H)

theorem inf_toAddSubgroup {I K M : Type} [Ring K] [AddCommGroup M] [Module K M]
    (U : I → Submodule K M) (s : Finset I) :
    s.inf (fun i => (U i).toAddSubgroup) = (s.inf U).toAddSubgroup := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.inf_empty]; rfl
  | @insert i a hi ih => rw [Finset.inf_insert, Finset.inf_insert, ih]; rfl

theorem dualAnnihilator_finset_inf {I K M : Type} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (U : I → Submodule K M) (s : Finset I) :
    (s.inf U).dualAnnihilator = s.sup fun i => (U i).dualAnnihilator := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.sup_empty]; exact Submodule.dualAnnihilator_top
  | @insert i a hi ih =>
    rw [Finset.inf_insert, Finset.sup_insert, Subspace.dualAnnihilator_inf_eq, ih]

theorem logIndex_prime_eq {I M : Type} {p : ℕ} [Fact p.Prime] [AddCommGroup M] [Finite M]
    [Module (ZMod p) M] (U : I → Submodule (ZMod p) M) (s : Finset I) :
    logIndex p (fun i => (U i).toAddSubgroup) s =
      Module.finrank (ZMod p) ↥(s.sup fun i => (U i).dualAnnihilator) := by
  have : FiniteDimensional (ZMod p) M := Module.Finite.of_finite
  have lp : Real.log p ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).ne'
  rw [logIndex, inf_toAddSubgroup U s, ← dualAnnihilator_finset_inf U s]
  change (Real.log (Nat.card M) - Real.log (Nat.card ↥(s.inf U))) / Real.log p = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := M),
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := ↥(s.inf U)), Nat.card_zmod,
    Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow,
    ← Subspace.finrank_add_finrank_dualAnnihilator_eq (s.inf U), div_eq_iff lp]
  push_cast
  ring

theorem exists_rank_of_representable {I : Type} {q : ℕ} [Fact q.Prime] {h : Finset I → ℝ}
    (lin : IsRepresentable q h) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod q) V)
      (_ : FiniteDimensional (ZMod q) V) (U : I → Submodule (ZMod q) V),
      ∀ s, h s = Module.finrank (ZMod q) ↥(s.sup U) := by
  obtain ⟨M, _, _, _, U, rfl⟩ := lin
  have : FiniteDimensional (ZMod q) M := Module.Finite.of_finite
  exact ⟨Module.Dual (ZMod q) M, inferInstance, inferInstance, inferInstance,
    fun i => (U i).dualAnnihilator, logIndex_prime_eq U⟩

theorem cor_oddprimes_rank (q : ℕ) (hq : q.Prime) (odd : Odd q) (E : Type) [AddCommGroup E]
    [Finite E] (hE : ∀ t : E, t + t = 0) (n : ℕ) (small : n ≤ 7)
    (H : Fin n → AddSubgroup (Cube × E)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V)
      (_ : Module.Finite (ZMod 2) V) (U : Fin n → Submodule (ZMod 2) V)
      (V' : Type) (_ : AddCommGroup V') (_ : Module (ZMod q) V')
      (_ : Module.Finite (ZMod q) V') (U' : Fin n → Submodule (ZMod q) V'),
      ∀ s, logIndex 2 H s =
        Module.finrank (ZMod 2) ↥(s.sup U) + Module.finrank (ZMod q) ↥(s.sup U') := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨f, g, a, b, eq⟩ := cor_oddprimes q hq odd E hE n small H
  obtain ⟨V, i₁, i₂, i₃, U, hU⟩ := exists_rank_of_representable a
  obtain ⟨V', j₁, j₂, j₃, U', hU'⟩ := exists_rank_of_representable b
  exact ⟨V, i₁, i₂, i₃, U, V', j₁, j₂, j₃, U', fun s => by rw [eq, Pi.add_apply, hU, hU']⟩

end P0006Fields
