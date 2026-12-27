module

public import B0096

@[expose] public section

namespace P0037

open B0096 Lueck

theorem thm_main : Statements.ChainDependence := B0096.R0224

theorem thm_specialRealisation : SpecialRealisation := specialRealisation

theorem thm_realisation : ∀ (p : ℕ) [Fact p.Prime] (r a b : ℕ) [Nonempty (Fin b)]
    (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r)))),
    ∃ (V : Type) (_ : DecidableEq V) (_ : MulAction (FreeGroup (Fin r)) V)
      (L : AbstractSimplicialComplex V) (_ : IsInvariant (FreeGroup (Fin r)) L),
      (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1) ∧
      Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V) ∧
      (∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) ∧
      IsGreatest (Finset.card '' L.faces) (3 + 1) ∧
      ∃ χ : ℤ, ∀ (N : Subgroup (FreeGroup (Fin r))) [N.Normal] [N.FiniteIndex],
        quotientBetti (ZMod p) L N 3 = nullity M N ∧
        (quotientBetti (ZMod p) L N 2 : ℤ) = nullity M N + χ * N.index :=
  by intro p _ _ _ _ _ M; exact exists_realisation (p := p) M

theorem thm_residuallyP : ∀ {W : Type} [DecidableEq W] [Fintype W] (Gr : SimpleGraph W)
    (p : ℕ) [Fact p.Prime] {a : RightAngledArtinGroup Gr}, a ≠ 1 →
    ∃ H : Subgroup (RightAngledArtinGroup Gr), H.Normal ∧ (∃ e : ℕ, H.index = p ^ e) ∧
      a ∉ H :=
  by intro _ _ _ Gr p _ _ ha; exact exists_normal_pPower_not_mem (Gr := Gr) (p := p) ha

theorem thm_counterexample : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p],
    ∃ (r a b : ℕ) (M : Matrix (Fin a) (Fin b) (MonoidAlgebra k (FreeGroup (Fin r)))),
      IsCounterexample p M :=
  by intro p _ k _ h; exact @Setting.exists_counterexample (Setting.ofPrime p) k _ h

end P0037
