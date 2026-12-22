import P0006.SevenMixed
import B0052.Verify

namespace P0006

open B0017.Statements B0017.Threshold

theorem logIndex_eq_profile : @B0052.Statements.logIndex = @B0017.Statements.profile := rfl

theorem isRepresentable_eq_isProfile :
    @B0052.Statements.IsRepresentable = @B0017.Statements.IsProfile := rfl

theorem thm_oddseven : ∀ (p : ℕ) (I E : Type) [Fintype I] [AddCommGroup E], p.Prime → Odd p →
    (∀ t : E, p • t = 0) → Fintype.card I ≤ 7 → ∀ H : I → AddSubgroup ((Fin 3 → ZMod (p ^ 2)) × E),
      B0052.Statements.Linearizable p H ∧
        (Finite E → IsProfile p (profile p H) ∧ profile 2 H = Real.logb 2 p • profile p H) :=
  B0052.R0113

theorem oddseven_space {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E]
    (hE : ∀ t : E, p • t = 0) :
    Nonempty (Module (ZMod p) (((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E)) ∧
    Subsingleton (Module (ZMod p) (((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E)) ∧
    ∀ [Module (ZMod p) (((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E)]
      (H : AddSubgroup (((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E)),
      ∃ U : Submodule (ZMod p) (((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E),
        U.toAddSubgroup = H := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have pv : ∀ v : Fin 3 → ZMod p, p • v = 0 := fun v => by
    funext i
    simp
  exact ⟨⟨AddCommGroup.zmodModule fun x => Prod.ext (Prod.ext (pv _) (pv _)) (hE _)⟩,
    inferInstance, fun H => ⟨AddSubgroup.toZModSubmodule p H, AddSubgroup.ext fun _ => Iff.rfl⟩⟩

theorem oddseven_in_mixed (p : ℕ) (hp : p.Prime) (odd : Odd p) (I E : Type) [Fintype I]
    [AddCommGroup E] [Finite E] (hE : ∀ t : E, p • t = 0) (small : Fintype.card I ≤ 7)
    (H : I → AddSubgroup ((Fin 3 → ZMod (p ^ 2)) × E)) :
    profile 2 H ∈ closedConeOn I (IsFiniteFieldProfileOn I) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨prof, eq⟩ := (thm_oddseven p I E hp odd hE small H).2 inferInstance
  obtain ⟨c, hc, u, hu, hcu⟩ := exists_smul_of_isProfile prof
  have lp : 0 ≤ Real.logb 2 p :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hp.one_lt.le)
  apply subset_closure
  refine ⟨1, ![Real.logb 2 p * c], ![u], Fin.forall_fin_one.mpr ⟨mul_nonneg lp hc.le, hu⟩, ?_⟩
  rw [Fin.sum_univ_one, eq, hcu, smul_smul]
  rfl

theorem oddseven_rank (p : ℕ) [Fact p.Prime] (odd : Odd p) (I E : Type) [Fintype I]
    [AddCommGroup E] [Finite E] (hE : ∀ t : E, p • t = 0) (small : Fintype.card I ≤ 7)
    (H : I → AddSubgroup ((Fin 3 → ZMod (p ^ 2)) × E)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V)
      (_ : FiniteDimensional (ZMod p) V) (U : I → Submodule (ZMod p) V),
      ∀ s, profile p H s = dim (s.sup U) :=
  exists_rank_of_isProfile ((thm_oddseven p I E Fact.out odd hE small H).2 inferInstance).1

def cubeEquiv : (Fin 3 → ZMod (2 ^ 2)) ≃+ Cube where
  toFun v := (v 0, v 1, v 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv v := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem not_linearizable_two (E : Type) [AddCommGroup E] [Finite E] :
    ¬ B0052.Statements.Linearizable 2 (fun i : Fin 7 =>
      ((kernels i.castSucc).prod (⊤ : AddSubgroup E)).comap
        (cubeEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id E))) := by
  intro lin
  let e : (Fin 3 → ZMod (2 ^ 2)) × E ≃ Cube × E := cubeEquiv.toEquiv.prodCongr (Equiv.refl E)
  have card : ∀ s : Finset (Fin 7),
      Nat.card ↥(s.inf fun i : Fin 7 => (kernels i.castSucc).prod (⊤ : AddSubgroup E)) =
        Nat.card ↥(s.inf fun i : Fin 7 => ((kernels i.castSucc).prod (⊤ : AddSubgroup E)).comap
          (cubeEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id E))) := fun s =>
    Nat.card_congr (e.symm.subtypeEquiv fun x => by
      simp [e, Finset.inf_eq_iInf, AddSubgroup.mem_iInf]
      exact Iff.rfl)
  have eq : profile 2 (fun i : Fin 7 => (kernels i.castSucc).prod (⊤ : AddSubgroup E)) =
      profile 2 (fun i : Fin 7 => ((kernels i.castSucc).prod (⊤ : AddSubgroup E)).comap
        (cubeEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id E))) := by
    funext s
    rw [profile, profile, Nat.card_congr e.symm, card]
  apply prop_seven_mixed_prod E
  rw [eq]
  exact B0052.isRepresentable_of_linearizable lin

end P0006
