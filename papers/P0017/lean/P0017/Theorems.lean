module

public import B0073

public section

universe u

namespace P0017

open B0073.Statements

theorem thm_girth_bound : GirthBound.{u} := B0073.R0154

theorem thm_weighted_girth_bound : WeightedGirthBound.{u} := B0073.R0155

theorem thm_braverman_he : BravermanHeCapacity.{u} := B0073.R0156

theorem thm_braverman_he_code :
    B0073.BravermanHe.network.AchievesRate (GaloisField 3 2) 1 1 :=
  thm_braverman_he.{0}.1

theorem thm_braverman_he_capacity : ∀ (K : Type u) [Field K] [CharZero K],
    B0073.BravermanHe.network.linearCodingCapacity K ≤ 147 / 157 :=
  thm_braverman_he.{u}.2

theorem thm_separation : CharacteristicSeparation.{u} := B0073.R0157

end P0017
