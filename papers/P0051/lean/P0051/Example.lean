module

public import P0051.Theorems

@[expose] public section

namespace P0051

open B0162 B0162.Statements

theorem cor_face_example :
    alternatingTwist (![1, 0, -1] : Fin 3 → SignType) = ![-1, 0, 1] ∧
    alternation (![1, 0, -1] : Fin 3 → SignType) = 2 ∧
    firstSign (alternatingTwist (![1, 0, -1] : Fin 3 → SignType)) = -1 ∧
    (∀ v : Fin 3 → SignType, ((∀ j, v j ≠ 0) ∧
        3 - 1 ≤ signRunCount (List.ofFn (alternatingTwist v)) ∧
        IsOnFace (![1, 0, -1] : Fin 3 → SignType) v) ↔
      v = ![1, 1, -1] ∨ v = ![1, -1, -1]) ∧
    alternatingTwist (![1, 1, -1] : Fin 3 → SignType) = ![-1, 1, 1] ∧
    alternation (![1, 1, -1] : Fin 3 → SignType) = 2 ∧
    firstSign (alternatingTwist (![1, 1, -1] : Fin 3 → SignType)) = -1 ∧
    alternatingTwist (![1, -1, -1] : Fin 3 → SignType) = ![-1, -1, 1] ∧
    alternation (![1, -1, -1] : Fin 3 → SignType) = 2 ∧
    firstSign (alternatingTwist (![1, -1, -1] : Fin 3 → SignType)) = -1 := by
  unfold IsOnFace
  decide

end P0051
