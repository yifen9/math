module

public import P0020Product.Costs

@[expose] public section

namespace P0020Product

open B0076 B0076.Statements
open B0059.Statements (Op IsLOStar)
open scoped ENNReal

theorem cor_class_bound {A B A' B' : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Nonempty B] [Fintype A'] [Fintype B']
    (T : Map (A × B) (A' × B') → Prop) (hT : ∀ G, T G → IsSEPStar G)
    (N : Map (A × B) (A' × B')) :
    cost IsSignedLO N ≤ 16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B) * cost T N :=
  (thm_product_cost_bound A B A' B' N).trans
    (mul_le_mul_of_nonneg_left (cost_mono hT N) zero_le)

theorem cor_class_bound_square {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Nonempty B] (T : Op (A × B) → Prop) (hT : ∀ G, T G → IsSEPStar G)
    (N : Op (A × B)) :
    cost IsLOStar N ≤ 16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B) * cost T N :=
  (cost_mono (fun _ hG => isLOStar_of_isSignedLO hG) N).trans (cor_class_bound T hT N)

end P0020Product
