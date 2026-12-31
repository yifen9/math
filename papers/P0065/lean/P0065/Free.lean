module

public import P0065.Residual

public section

noncomputable section

namespace P0065

open B0176 B0183 Filter Topology IsLocalRing

universe u v w z

theorem cor_free_specialization (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (hp : ¬IsUnit (p : R)) (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (hG : IsProPGroup p G) (X : Type w)
    (b : FreeProPBasis p G X) {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) :
    ∃ d : ℕ, QuotientRankLimit A d ∧ IsLUB (Set.range (normalizedRank A)) d ∧
      ∀ (k : Type z) [Field k] [CharP k p] (φ : R →+* k) (s : R), s ≠ 0 →
        ∀ D : Mat (completedGroupAlgebra G R) a c, s • A = D.map (toLocalization G R) →
          ∃ l : ℝ, QuotientRankLimit ((D.map (mapCoefficients G φ)).map (toLocalization G k)) l ∧
            l ≤ d := by
  obtain ⟨_, _, d, hl, hb, _, hlub, _⟩ := (thm_R0471.{u, v, w, u}).2 p R hp G hG X b A
  refine ⟨d, hl, hlub, fun k _ _ φ s hs D hD => ?_⟩
  have ht : ∀ U, integralRank D U ≤ d := by
    intro U
    change normalizedRank (D.map (toLocalization G R)) U ≤ d
    rw [← hD, normalizedRank_smul hs]
    exact hb U
  obtain ⟨l, hl', _, hle⟩ := cor_specialization_bound p k φ G hG D ht
  exact ⟨l, hl', hle⟩

theorem cor_free_row_column (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (hp : ¬IsUnit (p : R)) (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (hG : IsProPGroup p G) (X : Type w)
    (b : FreeProPBasis p G X) {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) :
    ∃ d : ℕ, QuotientRankLimit A d ∧ IsLUB (Set.range (normalizedRank A)) d ∧
      d ≤ min a c ∧ (A ≠ 0 → (a = 1 ∨ c = 1) → d = 1) := by
  obtain ⟨_, _, d, hl, _, hle, hlub, h0, h1, _⟩ := (thm_R0471.{u, v, w, u}).2 p R hp G hG X b A
  have ha : innerRank A ≤ a := innerRank_le_of_eq_mul 1 A (Matrix.one_mul A).symm
  have hc : innerRank A ≤ c := innerRank_le_of_eq_mul A 1 (Matrix.mul_one A).symm
  refine ⟨d, hl, hlub, le_min (hle.trans ha) (hle.trans hc), fun hA hac => ?_⟩
  have hr : innerRank A ≤ 1 := by omega
  have hd := h1 hr
  have hne : d ≠ 0 := fun h => hA (h0.mp h)
  omega

theorem cor_principal_clearing (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [CharP (ResidueField R) p] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (hG : IsProPGroup p G) (X : Type w)
    (b : FreeProPBasis p G X) {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) (s : R)
    (hs : s ≠ 0) (D : Mat (completedGroupAlgebra G R) a c)
    (hD : s • A = D.map (toLocalization G R)) :
    innerRank A = innerRank D ∧ innerRank D = innerRank (D.map (toLocalization G R)) := by
  have : Nonempty (OpenNormalSubgroup G) := nonempty_openNormalSubgroup
  have h₁ := (((thm_R0472.{u, v, w}).2.2.1 p R G hG X b).2 A).1
  have h₂ := (((thm_R0472.{u, v, w}).2.2.1 p R G hG X b).1 D).1
  have h₃ := (((thm_R0472.{u, v, w}).2.2.1 p R G hG X b).2 (D.map (toLocalization G R))).1
  rw [← quotientRankLimit_smul_iff hs, hD] at h₁
  exact ⟨by exact_mod_cast limit_unique h₁ h₂, by exact_mod_cast limit_unique h₂ h₃⟩

open scoped Classical in
theorem cor_magnus_clearing (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [CharP (ResidueField R) p] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (hG : IsProPGroup p G) (X : Type w)
    (b : FreeProPBasis p G X) :
    ∃ e : completedGroupAlgebra G R ≃+* B0176.Series R X,
      (∀ s, e (algebraMap R _ s) = B0176.Series.C s) ∧
      (∀ x, e (groupElement R (b.generators x)) =
        1 + (⟨fun w => if w = [x] then 1 else 0⟩ : B0176.Series R X)) ∧
      ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) (s s' : R)
        (D D' : Mat (completedGroupAlgebra G R) a c), s ≠ 0 → s' ≠ 0 →
        s • A = D.map (toLocalization G R) → s' • A = D'.map (toLocalization G R) →
        innerRank ((D.map e).map (B0176.Series.map (algebraMap R (FractionRing R)))) =
          innerRank ((D'.map e).map (B0176.Series.map (algebraMap R (FractionRing R)))) := by
  have : Nonempty (OpenNormalSubgroup G) := nonempty_openNormalSubgroup
  obtain ⟨e, he₁, he₂, h⟩ := (thm_R0472.{u, v, w}).2.1 p R G hG X b
  refine ⟨e, he₁, he₂, fun A s s' D D' hs hs' hD hD' => ?_⟩
  have h₁ : QuotientRankLimit A
      (innerRank ((D.map e).map (B0176.Series.map (algebraMap R (FractionRing R))))) :=
    ((h A).2 s hs D hD).2.1
  have h₂ : QuotientRankLimit A
      (innerRank ((D'.map e).map (B0176.Series.map (algebraMap R (FractionRing R))))) :=
    ((h A).2 s' hs' D' hD').2.1
  exact_mod_cast limit_unique h₁ h₂

theorem cor_coefficient_change {R : Type u} [CommRing R] [IsDomain R] {O : Type w} [CommRing O]
    [IsDomain O] (f : R →+* O) (hf : Function.Injective f) {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {a c : ℕ}
    (A : Mat (LocalizedGroupAlgebra G R) a c) (s : R) (hs : s ≠ 0)
    (D : Mat (completedGroupAlgebra G R) a c) (hD : s • A = D.map (toLocalization G R)) :
    normalizedRank ((D.map (mapCoefficients G f)).map (toLocalization G O)) = normalizedRank A ∧
      (∀ t t' : ℝ, QuotientRankLimit A t →
        QuotientRankLimit ((D.map (mapCoefficients G f)).map (toLocalization G O)) t' → t = t') ∧
      (Nonempty (SeparatingChain G) → ∀ t t' : ℝ, RankLimit A t →
        RankLimit ((D.map (mapCoefficients G f)).map (toLocalization G O)) t' → t = t') := by
  have he : normalizedRank ((D.map (mapCoefficients G f)).map (toLocalization G O)) =
      normalizedRank A := by
    funext U
    rw [normalizedRank_mapCoefficients f hf, ← hD, normalizedRank_smul hs]
  refine ⟨he, fun t t' h h' => ?_, fun ⟨ch⟩ t t' h h' => ?_⟩
  · have : Nonempty (OpenNormalSubgroup G) := nonempty_openNormalSubgroup
    unfold QuotientRankLimit at h'
    rw [he] at h'
    exact tendsto_nhds_unique h h'
  · have h₂ := h' ch
    rw [he] at h₂
    exact tendsto_nhds_unique (h ch) h₂

end P0065
