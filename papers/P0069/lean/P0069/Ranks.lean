module

public import P0069.Theorems

public section

namespace P0069

open B0189 B0189.Statements

theorem cor_subspaceSpectrum :
    complementProjectiveRank ∈ asymptoticSpectrum SubspaceCohomomorphism ∧
    complementTracialRank ∈ asymptoticSpectrum SubspaceCohomomorphism := by
  have hP := thm_complementRanks.1
  have hT := thm_complementRanks.2.1
  have hM := thm_complementRanks.2.2.1
  exact ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1, hP.2.2⟩, ⟨hT.1, hT.2.1, hT.2.2.1, hM⟩⟩

theorem cor_signMatrix (G : Graph) (m n : ℕ) (h : IsSignConflictGraph G m n) (l : ℕ) :
    complementProjectiveRank (strongPower G l) = ((m : ℝ) * n) ^ l ∧
    complementTracialRank (strongPower G l) = ((m : ℝ) * n) ^ l ∧
    complementApproximateProjectiveRank (strongPower G l) = ((m : ℝ) * n) ^ l ∧
    IsLeast {j : ℕ | EntanglementAssisted (strongPower G l) (edgeless j)} ((m * n) ^ l) := by
  obtain ⟨ht, hm, hn⟩ := thm_complementRanks.2.2.2.2.2.2.1 G m n h
  have hr : (G.n : ℝ) / 2 = (m : ℝ) * n := by
    rw [hn]
    push_cast
    ring
  have hd : G.n / 2 = m * n := by
    rw [hn, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
  have hpt := thm_complementRanks.2.2.2.2.2.1 G ht hm l
  have ha := thm_complementRanks.2.2.2.2.1 G ht hm l
  have hl := (thm_complementRanks.2.2.2.1 G ht hm).2.2 l
  rw [hr] at hpt ha
  rw [hd] at hl
  exact ⟨hpt.1, hpt.2, ha, hl⟩

end P0069
