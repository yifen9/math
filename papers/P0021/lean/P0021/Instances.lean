module

public import P0021.Theorems

@[expose] public section

namespace P0021

open B0080

theorem wreathSubgroup_fg {F : Type*} [Group F] (S : Finset F) : Group.FG (wreathSubgroup S) :=
  inferInstance

theorem residualSubgroup_normal {F : Type*} [Group F] (S : Finset F) (N : Subgroup F) [N.Normal]
    (q : ℕ) [NeZero q] (hq : N.index ∣ q) : (residualSubgroup S N q hq).Normal :=
  inferInstance

theorem augmentationKernel_finiteIndex (p : ℕ) [Fact p.Prime] (P : Type) [Group P] :
    (augmentationKernel p P).FiniteIndex :=
  inferInstance

theorem augmentationKernel_fg (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [Group.FG P] :
    Group.FG (augmentationKernel p P) :=
  inferInstance

instance heisenbergGroup_group (n : Type*) [Fintype n] : Group (HeisenbergGroup n) :=
  inferInstance

theorem heisenbergGroup_group_eq (n : Type*) [Fintype n] :
    heisenbergGroup_group n = HeisenbergGroup.instGroup :=
  rfl

end P0021
