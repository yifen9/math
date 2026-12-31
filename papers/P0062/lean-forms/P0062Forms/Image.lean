module

public import P0062Forms.Theorems

public section

namespace P0062Forms

open B0177 Matrix

universe u

theorem cor_common_image {R : Type u} [Ring R] {m n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (r : SylvesterRank R) (X : RM R m n) (Y : RM R n m) (hX : X * Y * X = X)
    (A : Matrix (Fin m) ι R) (B : Matrix (Fin n) κ R) (C : Matrix ι (Fin n) R)
    (D : Matrix κ (Fin n) R) (hC : A * C = X) (hD : B * D = Y * X) :
    fromCols (1 : RM R m m) (0 : RM R m n) * fromRows (1 : RM R m m) (0 : RM R n m) = 1 ∧
      fromCols Y (1 : RM R n n) * fromRows X (1 - Y * X) = 1 ∧
      fromRows X (1 - Y * X) * (Y * X) = fromRows (1 : RM R m m) (0 : RM R n m) * X ∧
      r.rankOn (fromCols (fromRows (1 : RM R m m) (0 : RM R n m) * A)
        (fromRows X (1 - Y * X) * B)) + r.rank X = r.rankOn A + r.rankOn B :=
  ⟨B0179.RankProfile.left_inverse, B0179.RankProfile.right_inverse X Y,
    B0179.RankProfile.common_image X Y hX,
    B0179.RankProfile.extension_rank X Y hX r A B C D hC hD⟩

end P0062Forms
