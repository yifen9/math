module

public import P0031Entropy.Theorems

@[expose] public section

namespace P0031

open Finset B0034 B0139
open scoped symmDiff

theorem exists_pairingDistance_of_twoBases {n : ℕ} (T : TwoBases n) :
    ∃ D : PairingDistance n, ∀ I J,
      D.d I J = T.dist (I.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J) := by
  refine ⟨⟨fun I J => (T.d I J : ℝ), fun I J => ?_, ?_, fun I I' J J' => ?_, fun I J J' => ?_,
    fun I J J' => ?_, fun I I' J J' => ?_⟩, fun I J => ?_⟩
  · exact_mod_cast T.abs_card_sub_le_d I J
  · show (T.d ∅ ∅ : ℝ) = 0
    rw [T.d_empty, Int.cast_zero]
  · exact_mod_cast T.d_inter_add_d_union I I' J J'
  · exact_mod_cast T.d_le_d_add_card I J J'
  · exact_mod_cast T.card_le_d_add_d I J J'
  · exact_mod_cast T.card_le_d_add_card_add_d I I' J J'
  · show (T.d I J : ℝ) = _
    rw [T.dist_inl_inr]

end P0031
