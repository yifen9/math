module

public import P0034.Theorems

public section

namespace P0034

universe u

open B0081 MulAction

theorem cor_equiv_of_marks_eq {Γ : Type u} [Group Γ] {X Y : Type*} [Finite X] [Finite Y]
    [MulAction Γ X] [MulAction Γ Y] (hm : marks Γ X = marks Γ Y) :
    ∃ e : X ≃ Y, ∀ (g : Γ) (x : X), e (g • x) = g • e x := by
  generalize hn : Nat.card X = n
  induction n using Nat.strong_induction_on generalizing X Y with
  | _ n ih =>
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have hY : IsEmpty Y := by
      have := congrFun hm ⊥
      rw [marks_bot, marks_bot, Nat.card_of_isEmpty] at this
      exact Finite.card_eq_zero_iff.mp (by exact_mod_cast this.symm)
    exact ⟨Equiv.equivOfIsEmpty X Y, fun _ x ↦ isEmptyElim x⟩
  have hfin : (Set.range fun z : X ↦ stabilizer Γ z).Finite := Set.finite_range _
  obtain ⟨_, ⟨x, rfl⟩, hmax⟩ := hfin.exists_maximal ⟨_, x₀, rfl⟩
  obtain ⟨y, hy⟩ := exists_le_stabilizer_of_marks_pos (Z := Y)
    (show 0 < marks Γ Y (stabilizer Γ x) by rw [← hm]; exact marks_stabilizer_pos x)
  have hxy : stabilizer Γ x = stabilizer Γ y := by
    refine le_antisymm hy ?_
    obtain ⟨x', hx'⟩ := exists_le_stabilizer_of_marks_pos (Z := X)
      (show 0 < marks Γ X (stabilizer Γ y) by rw [hm]; exact marks_stabilizer_pos y)
    exact hx'.trans (hmax ⟨x', rfl⟩ (hy.trans hx'))
  let eo := orbitEquivOfStabilizerEq hxy
  have hmo : marks Γ (orbit Γ x) = marks Γ (orbit Γ y) :=
    marks_congr Γ eo (orbitEquivOfStabilizerEq_smul hxy)
  have hmc : marks Γ {z : X // z ∉ orbit Γ x} = marks Γ {z : Y // z ∉ orbit Γ y} := by
    have h1 := marks_congr Γ (orbitSumComplEquiv Γ x) (orbitSumComplEquiv_smul Γ x)
    have h2 := marks_congr Γ (orbitSumComplEquiv Γ y) (orbitSumComplEquiv_smul Γ y)
    rw [marks_sum] at h1 h2
    rw [← hm, ← h1, hmo] at h2
    exact (add_left_cancel h2).symm
  have hcard : Nat.card {z : X // z ∉ orbit Γ x} < n := by
    rw [← hn]
    exact Finite.card_subtype_lt (p := (· ∉ orbit Γ x)) (fun h ↦ h (mem_orbit_self x))
  obtain ⟨ec, hec⟩ := ih _ hcard hmc rfl
  refine ⟨(orbitSumComplEquiv Γ x).symm.trans ((Equiv.sumCongr eo ec).trans
    (orbitSumComplEquiv Γ y)), fun g z ↦ ?_⟩
  obtain ⟨w, rfl⟩ := (orbitSumComplEquiv Γ x).surjective z
  simp only [Equiv.trans_apply]
  rw [← orbitSumComplEquiv_smul Γ, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    ← orbitSumComplEquiv_smul Γ]
  congr 1
  rcases w with w | w
  · exact congrArg Sum.inl (orbitEquivOfStabilizerEq_smul hxy g w)
  · exact congrArg Sum.inr (hec g w)

theorem cor_mem_integralDifferences_iff {Γ : Type u} [Group Γ] (S T : Type u) [MulAction Γ S]
    [MulAction Γ T] [Finite S] [Finite T] :
    burnsideClass Γ S - burnsideClass Γ T ∈ integralDifferences Γ ↔
      ∃ (U : Type u) (_ : MulAction Γ U) (_ : Finite U),
        IsomorphicPermutationModules ℤ Γ (S ⊕ U) (T ⊕ U) := by
  constructor
  · rintro ⟨X, Y, _, _, _, _, h, hXY⟩
    have hm : marks Γ (S ⊕ Y) = marks Γ (T ⊕ X) := by
      have := congrArg Subtype.val hXY
      rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, coe_burnsideClass,
        coe_burnsideClass, coe_burnsideClass, coe_burnsideClass] at this
      rw [marks_sum, marks_sum]
      linear_combination this
    obtain ⟨e, he⟩ := cor_equiv_of_marks_eq hm
    exact ⟨Y, inferInstance, inferInstance,
      (isomorphicPermutationModules_of_equiv (R := ℤ) e he).trans
        (isomorphicPermutationModules_sum IsomorphicPermutationModules.refl h)⟩
  · rintro ⟨U, _, _, h⟩
    have := sub_mem_integralDifferences Γ h
    rwa [burnsideClass_sum, burnsideClass_sum, add_sub_add_right_eq_sub] at this

end P0034
