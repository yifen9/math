module

public import P0065.Limits

public section

noncomputable section

namespace P0065

open B0176 B0183 Filter Topology IsLocalRing

universe u v w z

theorem charP_residue (p : ℕ) [Fact p.Prime] {S : Type u} [CommRing S] [IsLocalRing S]
    (h : (p : S) ∈ maximalIdeal S) : CharP (ResidueField S) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (residue S), residue_eq_zero_iff]
    exact h)

theorem exists_local_model (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (hp : ¬IsUnit (p : R)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : IsPrincipalIdealRing S)
      (_ : IsLocalRing S) (_ : CharP (ResidueField S) p) (ι : R →+* S),
      Function.Injective ι := by
  by_cases hz : (p : R) = 0
  · refine ⟨FractionRing R, inferInstance, inferInstance, inferInstance, inferInstance,
      charP_residue p ?_, algebraMap R _, IsFractionRing.injective R _⟩
    rw [maximalIdeal_eq_bot, Ideal.mem_bot, ← map_natCast (algebraMap R (FractionRing R)), hz,
      map_zero]
  · obtain ⟨O, _, _, _, _, _, f, hf, hm, _⟩ := (thm_R0471.{u, 0, 0, 0}).1 R p hz hp
    rw [map_natCast] at hm
    exact ⟨O, inferInstance, inferInstance, inferInstance, inferInstance, charP_residue p hm,
      f, hf⟩

theorem cor_residual_net (p : ℕ) [Fact p.Prime] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (hG : IsProPGroup p G)
    (hc : CountablyBased G) (h : ∀ (k : Type u) [Field k] [CharP k p], HasIntegralApproximation G k)
    (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [CharP (ResidueField R) p] {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) :
    ∃ d : ℕ, RankLimit A d ∧ QuotientRankLimit A d ∧ IsLUB (Set.range (normalizedRank A)) d := by
  obtain ⟨d, hl, hb⟩ := (thm_R0475.{u, v, 0}).2.2.1 p G hG h R A
  obtain ⟨ch⟩ := hG.exists_separatingChain hc
  exact ⟨d, hl, cor_chain_package ch hl hb⟩

theorem cor_residue_net (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (hc : Nonempty (SeparatingChain G)) (R : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsPrincipalIdealRing R] (hm : maximalIdeal R ≠ ⊥)
    (h : HasIntegralApproximation G (ResidueField R)) {a c : ℕ}
    (A : Mat (LocalizedGroupAlgebra G R) a c) :
    ∃ d : ℕ, RankLimit A d ∧ QuotientRankLimit A d ∧ IsLUB (Set.range (normalizedRank A)) d := by
  obtain ⟨d, hl, hb⟩ := (thm_R0475.{u, v, 0}).2.2.2 G R hm h A
  exact ⟨d, hl, cor_chain_package hc.some hl hb⟩

theorem cor_residual_noetherian (p : ℕ) [Fact p.Prime] (G : Type v) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hG : IsProPGroup p G) (h : ∀ (k : Type u) [Field k] [CharP k p], HasIntegralApproximation G k)
    (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] (hp : ¬IsUnit (p : R)) :
    Statements.IntegralLimits G R := by
  intro a c A
  obtain ⟨S, _, _, _, _, _, ι, hι⟩ := exists_local_model p R hp
  obtain ⟨s, hs, M, hM⟩ := exists_smul_matrix_eq A
  let N := (M.map (mapCoefficients G ι)).map (toLocalization G S)
  obtain ⟨d, hl, hb⟩ := (thm_R0475.{u, v, 0}).2.2.1 p G hG h S N
  have he : normalizedRank N = normalizedRank A := by
    funext U
    rw [normalizedRank_mapCoefficients ι hι, ← hM, normalizedRank_smul hs]
  refine ⟨d, fun ch => ?_, fun U => ?_⟩
  · have hc := hl ch
    rw [he] at hc
    exact hc
  · rw [← he]
    exact hb U

theorem cor_specialization_bound (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] [IsDomain R]
    (k : Type z) [Field k] [CharP k p] (φ : R →+* k) (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (hG : IsProPGroup p G) {a c : ℕ}
    (D : Mat (completedGroupAlgebra G R) a c) {t : ℝ} (ht : ∀ U, integralRank D U ≤ t) :
    ∃ l : ℝ, QuotientRankLimit ((D.map (mapCoefficients G φ)).map (toLocalization G k)) l ∧
      IsLUB (Set.range (normalizedRank ((D.map (mapCoefficients G φ)).map
        (toLocalization G k)))) l ∧ l ≤ t := by
  have : Nonempty (OpenNormalSubgroup G) := nonempty_openNormalSubgroup
  let B := (D.map (mapCoefficients G φ)).map (toLocalization G k)
  obtain ⟨_, hl⟩ := (thm_R0475.{z, v, 0}).1 p k G hG B
  have hb : ∀ U, normalizedRank B U ≤ t := fun U => (integralRank_map_le φ D U).trans (ht U)
  have hbdd : BddAbove (Set.range (normalizedRank B)) := ⟨t, by rintro _ ⟨U, rfl⟩; exact hb U⟩
  refine ⟨⨆ U, normalizedRank B U, hl, isLUB_of_limit hl fun U => le_ciSup hbdd U, ?_⟩
  exact le_of_tendsto hl (Eventually.of_forall hb)

end P0065
