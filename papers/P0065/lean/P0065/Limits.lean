module

public import P0065.Theorems

public section

noncomputable section

namespace P0065

open B0176 B0183 Filter Topology

universe u v w

theorem nonempty_openNormalSubgroup {G : Type v} [Group G] [TopologicalSpace G] :
    Nonempty (OpenNormalSubgroup G) :=
  ⟨{ toOpenSubgroup := ⊤, isNormal' := ⟨fun n _ g => Set.mem_univ (g * n * g⁻¹)⟩ }⟩

section General

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] {a c : ℕ}

theorem cor_chain_of_net {A : Mat (LocalizedGroupAlgebra G R) a c} {t : ℝ}
    (h : QuotientRankLimit A t) : RankLimit A t :=
  fun ch => h.comp ch.tendsto_atBot

theorem cor_net_of_chain (ch₀ : SeparatingChain G) {A : Mat (LocalizedGroupAlgebra G R) a c}
    {t : ℝ} (h : RankLimit A t) : QuotientRankLimit A t := by
  unfold QuotientRankLimit
  rw [tendsto_def]
  intro s hs
  by_contra hne
  have hbad : ∀ U : OpenNormalSubgroup G, ∃ V, V ≤ U ∧ normalizedRank A V ∉ s := by
    intro U
    by_contra h'
    push Not at h'
    exact hne ((eventually_le_atBot U).mono h')
  choose f hf₁ hf₂ using hbad
  let V : ℕ → OpenNormalSubgroup G := fun n =>
    Nat.rec (motive := fun _ => OpenNormalSubgroup G) (f (ch₀.subgroup 0))
      (fun k W => f (W ⊓ ch₀.subgroup (k + 1))) n
  have hV : ∀ n, V n ≤ ch₀.subgroup n := by
    rintro (_ | n)
    · exact hf₁ _
    · exact (hf₁ _).trans inf_le_right
  have hm : Antitone V :=
    antitone_nat_of_succ_le fun n => (hf₁ (V n ⊓ ch₀.subgroup (n + 1))).trans inf_le_left
  let ch : SeparatingChain G :=
    ⟨V, hm, fun g hg => ch₀.separates g fun n => hV n (hg n)⟩
  obtain ⟨n, hn⟩ := ((h ch).eventually_mem hs).exists
  revert hn
  rcases n with _ | n
  · exact hf₂ _
  · exact hf₂ _

theorem isLUB_of_limit [Nonempty (OpenNormalSubgroup G)]
    {A : Mat (LocalizedGroupAlgebra G R) a c} {t : ℝ}
    (hl : QuotientRankLimit A t) (hb : QuotientRankBound A t) :
    IsLUB (Set.range (normalizedRank A)) t := by
  refine ⟨?_, fun y hy => le_of_tendsto hl (Eventually.of_forall fun U => hy ⟨U, rfl⟩)⟩
  rintro _ ⟨U, rfl⟩
  exact hb U

theorem limit_unique [Nonempty (OpenNormalSubgroup G)]
    {A : Mat (LocalizedGroupAlgebra G R) a c} {t t' : ℝ}
    (h : QuotientRankLimit A t) (h' : QuotientRankLimit A t') : t = t' :=
  tendsto_nhds_unique h h'

theorem cor_chain_package (ch₀ : SeparatingChain G) {A : Mat (LocalizedGroupAlgebra G R) a c}
    {t : ℝ} (hl : RankLimit A t) (hb : QuotientRankBound A t) :
    QuotientRankLimit A t ∧ IsLUB (Set.range (normalizedRank A)) t := by
  have : Nonempty (OpenNormalSubgroup G) := ⟨ch₀.subgroup 0⟩
  have hq := cor_net_of_chain ch₀ hl
  exact ⟨hq, isLUB_of_limit hq hb⟩

end General

theorem cor_countable_of_chain (p : ℕ) [Fact p.Prime] (G : Type v) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hG : IsProPGroup p G) (X : Type w) (b : FreeProPBasis p G X)
    (h : Nonempty (SeparatingChain G)) : Countable X :=
  FreeProPBasis.countable_of_chain hG b h.some

end P0065
