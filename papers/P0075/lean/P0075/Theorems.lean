module

public import B0198

public section

namespace P0075

open B0198

theorem thm_generating_classes : Statements.GeneratingClasses := B0198.R0540

theorem thm_minimal_rank : Statements.MinimalRank := B0198.R0541

theorem thm_elliptic_minimal_rank : Statements.EllipticMinimalRank := B0198.R0542

theorem thm_goldfeld_conjecture : Statements.GoldfeldConjecture := B0198.R0543

theorem thm_generating_classes_zero (β : LinearMap.BilinForm ℚ_[2] (Twists.Space 0)) :
    β = 0 :=
  LinearMap.ext fun x => LinearMap.ext fun y => by
    simp only [Subsingleton.elim x 0, LinearMap.map_zero₂, LinearMap.zero_apply]

end P0075
