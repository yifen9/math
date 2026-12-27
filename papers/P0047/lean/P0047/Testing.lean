module

public import B0142

public section

namespace P0047

open MeasureTheory Set

variable {α : Type*} [MeasurableSpace α]

theorem sub_le_tvDist (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.real univ - ν.real univ ≤ tvDist μ ν := by
  have h := tvDist_triangle μ ν 0
  rw [tvDist_zero_right, tvDist_zero_right] at h
  linarith

theorem sub_le_totalVariation (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A) :
    μ.real A - ν.real A ≤ B0142.totalVariation μ ν := by
  have h1 := sub_le_tvDist (μ.restrict A) (ν.restrict A)
  have h2 := sub_le_tvDist (ν.restrict Aᶜ) (μ.restrict Aᶜ)
  rw [tvDist_comm] at h2
  have h3 := tvDist_restrict_add_compl (μ := μ) (ν := ν) hA
  simp only [measureReal_restrict_apply_univ] at h1 h2
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at h2
  unfold B0142.totalVariation
  linarith

theorem exists_sub_eq_totalVariation (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ∃ A, MeasurableSet A ∧ μ.real A - ν.real A = B0142.totalVariation μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition ν μ
  refine ⟨s, hs.measurableSet, ?_⟩
  have h := hs.tvDist_eq
  rw [probReal_compl_eq_one_sub hs.measurableSet, probReal_compl_eq_one_sub hs.measurableSet] at h
  unfold B0142.totalVariation
  rw [tvDist_comm, h]
  ring

theorem isGreatest_sub_totalVariation (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    IsGreatest {e | ∃ A, MeasurableSet A ∧ e = μ.real A - ν.real A}
      (B0142.totalVariation μ ν) := by
  constructor
  · obtain ⟨A, hA, h⟩ := exists_sub_eq_totalVariation μ ν
    exact ⟨A, hA, h.symm⟩
  · rintro e ⟨A, hA, rfl⟩
    exact sub_le_totalVariation μ ν hA

theorem isLeast_error_sum (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsLeast {e | ∃ A, MeasurableSet A ∧ e = ν.real A + μ.real Aᶜ}
      (1 - B0142.totalVariation μ ν) := by
  constructor
  · obtain ⟨A, hA, h⟩ := exists_sub_eq_totalVariation μ ν
    refine ⟨A, hA, ?_⟩
    rw [probReal_compl_eq_one_sub hA]
    linarith
  · rintro e ⟨A, hA, rfl⟩
    have h := sub_le_totalVariation μ ν hA
    rw [probReal_compl_eq_one_sub hA]
    linarith

end P0047
