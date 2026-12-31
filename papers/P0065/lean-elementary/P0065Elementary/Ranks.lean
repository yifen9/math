module

public import P0065Elementary.Theorems

@[expose] public section

noncomputable section

namespace P0065Elementary

open B0176 B0183 B0188 Filter Topology IsLocalRing

universe v u w z

section Nets

variable {G : Type v} [Group G] [TopologicalSpace G]

theorem cor_chain_of_net [IsTopologicalGroup G] [CompactSpace G] {Y : Type*}
    (f : OpenNormalSubgroup G → Y) (l : Filter Y) (h : Tendsto f atBot l) (ch : SeparatingChain G) :
    Tendsto (fun n => f (ch.subgroup n)) atTop l :=
  h.comp ch.tendsto_atBot

theorem cor_chain_iff_countable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (p : ℕ) [Fact p.Prime] (hg : IsProPGroup p G) (X : Type w) (b : FreeProPBasis p G X) :
    Nonempty (SeparatingChain G) ↔ Countable X :=
  FreeProPBasis.exists_chain_iff_countable hg b

variable [IsTopologicalGroup G] [CompactSpace G] {R : Type u} [CommRing R] [IsDomain R]

theorem cor_net_of_chain (ch : SeparatingChain G) {a c : ℕ}
    (A : Mat (LocalizedGroupAlgebra G R) a c) (t : ℝ) (hl : RankLimit A t)
    (hb : QuotientRankBound A t) :
    QuotientRankLimit A t ∧ IsLUB (Set.range (normalizedRank A)) t := by
  have := openNormal_nonempty G
  have ht := (rankLimit_iff_tendsto_atBot ch A t).mp hl
  refine ⟨ht, ?_, fun x hx => ?_⟩
  · rintro _ ⟨U, rfl⟩
    exact hb U
  exact le_of_tendsto ht (Eventually.of_forall fun U => hx ⟨U, rfl⟩)

end Nets

theorem cor_residual_fields_net (p : ℕ) [Fact p.Prime] (G : Type v) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hg : IsProPGroup p G) (hc : CountablyBased G)
    (hk : ∀ (k : Type u) [Field k] [CharP k p], HasIntegralApproximation G k)
    (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [CharP (ResidueField R) p] {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) :
    ∃ d : ℕ, QuotientRankLimit A d ∧ IsLUB (Set.range (normalizedRank A)) d := by
  obtain ⟨ch⟩ := hg.exists_separatingChain hc
  obtain ⟨d, hl, hb⟩ := (B0183.residualTransfer.{_, _, 0}).2.2.1 p G hg hk R A
  exact ⟨d, cor_net_of_chain ch A d hl hb⟩

theorem cor_residual_dvr_net (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (hch : Nonempty (SeparatingChain G))
    (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] [IsPrincipalIdealRing R]
    (hm : maximalIdeal R ≠ ⊥) (hk : HasIntegralApproximation G (ResidueField R))
    {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) :
    ∃ d : ℕ, QuotientRankLimit A d ∧ IsLUB (Set.range (normalizedRank A)) d := by
  obtain ⟨ch⟩ := hch
  obtain ⟨d, hl, hb⟩ := (B0183.residualTransfer.{_, _, 0}).2.2.2 G R hm hk A
  exact ⟨d, cor_net_of_chain ch A d hl hb⟩

section Packages

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] [IsDomain R]

theorem cor_rank_unique_sup {H : Subgroup G} (ho : IsOpen (H : Set G)) {q : ℕ}
    (h : RankLimits.{v, u, z} G R H q) :
    ∃ r : ∀ {a c : ℕ}, Mat (LocalizedGroupAlgebra G R) a c → ℝ, IsSylvesterMatrixRank @r ∧
      ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c), QuotientRankLimit A (r A) ∧
        IsLUB {x | ∃ U : OpenNormalSubgroup G, U.toSubgroup ≤ H ∧ normalizedRank A U = x} (r A) ∧
        ∀ x : ℝ, QuotientRankLimit A x → x = r A := by
  have := openNormal_nonempty G
  have hc : IsClosed (H : Set G) := (⟨H, ho⟩ : OpenSubgroup G).isClosed
  obtain ⟨W, hW⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    ⟨hc, ho⟩ (one_mem H)
  obtain ⟨⟨r, hs, hr, -, -⟩, -, -⟩ := h
  refine ⟨@r, hs, fun {a c} A => ?_⟩
  obtain ⟨-, hl, hb, -, -⟩ := hr A
  refine ⟨hl, ⟨?_, fun y hy => ?_⟩, fun x hx => tendsto_nhds_unique hx hl⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact hb U hU
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_le_atBot W] with U hU
  exact hy ⟨U, fun _ hx => hW (hU hx), rfl⟩

theorem cor_homology_block_values {H : Subgroup G} {q : ℕ} (hq : 0 < q)
    (h : RankLimits.{v, u, z} G R H q) :
    ∃ r : ∀ {a c : ℕ}, Mat (LocalizedGroupAlgebra G R) a c → ℝ,
      (∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c), QuotientRankLimit A (r A)) ∧
      (∀ {a b c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b)
        (B : Mat (LocalizedGroupAlgebra G R) b c), A * B = 0 →
        Tendsto (normalizedHomology A B) atBot (𝓝 (b - r A - r B)) ∧
          ∃ n : ℕ, (q : ℝ) * (b - r A - r B) = n) ∧
      (∀ (T : Type z) [Ring T] (d : ℕ), 0 < d →
        ∀ (f : T →+* Mat (LocalizedGroupAlgebra G R) d d) {a b : ℕ} (P : Mat T a b),
          Tendsto (fun U => normalizedRank (blockMatrix f P) U / d) atBot
              (𝓝 (r (blockMatrix f P) / d)) ∧
            ∃ n : ℕ, (q : ℝ) * r (blockMatrix f P) = n) ∧
      (q = 1 → ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c), A ≠ 0 →
        (a = 1 ∨ c = 1) → r A = 1) := by
  have := openNormal_nonempty G
  have hq' : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  obtain ⟨⟨r, -, hr, hh, -⟩, hn, hk⟩ := h
  refine ⟨@r, fun A => (hr A).2.1, fun A B hab => ?_, fun T _ d hd f a b P => ?_, ?_⟩
  · obtain ⟨n, hl⟩ := hn A B hab
    have e := tendsto_nhds_unique (hh A B hab) hl
    refine ⟨hh A B hab, n, ?_⟩
    rw [e]
    field_simp
  · have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    obtain ⟨n, hl⟩ := hk T d hd f P
    have ht := ((hr (blockMatrix f P)).2.1).div_const (d : ℝ)
    refine ⟨ht, n, ?_⟩
    have e := tendsto_nhds_unique ht hl
    rw [div_eq_div_iff hd' (mul_ne_zero hd' hq')] at e
    have he : (d : ℝ) * ((q : ℝ) * r (blockMatrix f P) - n) = 0 := by linear_combination e
    rcases mul_eq_zero.mp he with h0 | h0
    · exact absurd h0 hd'
    linarith
  intro hq1 a c A hA hac
  subst hq1
  obtain ⟨-, -, -, hpos, hle⟩ := hr A
  have h2 : innerRank A ≤ 1 := by
    rcases hac with rfl | rfl
    · exact innerRank_le_of_eq_mul (1 : Mat _ 1 1) A (Matrix.one_mul A).symm
    exact innerRank_le_width A
  have h1 := hpos hA
  rw [Nat.cast_one, div_one] at h1
  exact le_antisymm (hle.trans (by exact_mod_cast h2)) h1

theorem cor_card_dvd_of_eventually {H : Subgroup G} {q : ℕ} (hq : 0 < q)
    (h : RankLimits.{v, u, z} G R H q) (F : Type*) [Group F] [Fintype F] (f : F →* G)
    (l : Filter (OpenNormalSubgroup G)) [l.NeBot] (hl : l ≤ atBot)
    (he : ∀ᶠ U in l, normalizedRank (subgroupSum R f) U = 1 / (Fintype.card F : ℝ)) :
    Fintype.card F ∣ q := by
  obtain ⟨⟨r, -, hr, -, -⟩, -, -⟩ := h
  obtain ⟨⟨d, hd⟩, hlim, -, -, -⟩ := hr (subgroupSum R f)
  have ht : Tendsto (normalizedRank (subgroupSum R f)) l (𝓝 (r (subgroupSum R f))) :=
    hlim.mono_left hl
  have hc : Tendsto (normalizedRank (subgroupSum R f)) l
      (𝓝 (1 / (Fintype.card F : ℝ))) :=
    tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  have e := tendsto_nhds_unique ht hc
  rw [hd] at e
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [div_eq_div_iff (Nat.cast_pos.mpr hq).ne' hF.ne'] at e
  refine ⟨d, ?_⟩
  have hr : ((q : ℕ) : ℝ) = ((Fintype.card F * d : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hr

theorem cor_gcd_denominator {H₁ H₂ : Subgroup G} {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h₁ : RankLimits.{v, u, z} G R H₁ q₁) (h₂ : RankLimits.{v, u, z} G R H₂ q₂) :
    ∃ r : ∀ {a c : ℕ}, Mat (LocalizedGroupAlgebra G R) a c → ℝ,
      (∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c), QuotientRankLimit A (r A)) ∧
      ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c),
        ∃ n : ℕ, (Nat.gcd q₁ q₂ : ℝ) * r A = n := by
  have := openNormal_nonempty G
  obtain ⟨⟨r, -, hr, -, -⟩, -, -⟩ := h₁
  obtain ⟨⟨r', -, hr', -, -⟩, -, -⟩ := h₂
  refine ⟨@r, fun A => (hr A).2.1, fun {a c} A => ?_⟩
  obtain ⟨⟨d₁, hd₁⟩, hl₁, -, -, -⟩ := hr A
  obtain ⟨⟨d₂, hd₂⟩, hl₂, -, -, -⟩ := hr' A
  have he : r A = r' A := tendsto_nhds_unique hl₁ hl₂
  have hint : (Nat.gcd q₁ q₂ : ℝ) * r A =
      ((Nat.gcdA q₁ q₂ * d₁ + Nat.gcdB q₁ q₂ * d₂ : ℤ) : ℝ) := by
    have hg := congrArg (fun t : ℤ => (t : ℝ)) (Nat.gcd_eq_gcd_ab q₁ q₂)
    have e₁ : (q₁ : ℝ) * r A = d₁ := by
      rw [hd₁]
      field_simp
    have e₂ : (q₂ : ℝ) * r A = d₂ := by
      rw [he, hd₂]
      field_simp
    push_cast at hg ⊢
    linear_combination r A * hg + (Nat.gcdA q₁ q₂ : ℝ) * e₁ + (Nat.gcdB q₁ q₂ : ℝ) * e₂
  have hnn : (0 : ℝ) ≤ (Nat.gcd q₁ q₂ : ℝ) * r A :=
    mul_nonneg (Nat.cast_nonneg _) (by rw [hd₁]; positivity)
  rw [hint] at hnn ⊢
  have hz : (0 : ℤ) ≤ Nat.gcdA q₁ q₂ * d₁ + Nat.gcdB q₁ q₂ * d₂ := by exact_mod_cast hnn
  refine ⟨(Nat.gcdA q₁ q₂ * d₁ + Nat.gcdB q₁ q₂ * d₂).toNat, ?_⟩
  have ht := Int.toNat_of_nonneg hz
  exact_mod_cast ht.symm

end Packages

theorem cor_card_dvd_index (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R]
    (hR : IsNoetherianRing R ∨ CharP R p) (hp : ¬IsUnit (p : R)) (G : Type v) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (H : Subgroup G) [CompactSpace H] (ho : IsOpen (H : Set G)) (hH : IsProPGroup p H)
    (hE : FreeOrExtension.{v, w} p H) (F : Type z) [Group F] [Fintype F] (f : F →* G)
    (hf : Function.Injective f) : Fintype.card F ∣ H.index := by
  have := openNormal_nonempty G
  have hrl : RankLimits.{v, u, 0} G R H H.index :=
    (thm_rank_approximation.{v, u, w, 0} p R hR hp G).2.1 H ho hH hE
  have hev : ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)), ∀ x : F, f x ∈ U → x = 1 := by
    obtain ⟨W₀, _⟩ := hH.basis Set.univ Filter.univ_mem
    rw [eventually_all]
    intro x
    by_cases hx : x = 1
    · exact Eventually.of_forall fun _ _ => hx
    by_cases hmem : f x ∈ H
    · let y : H := ⟨f x, hmem⟩
      have hn : (1 : H) ≠ y := by
        intro he
        have he' : f x = 1 := congrArg Subtype.val he.symm
        exact hx (hf (he'.trans (map_one f).symm))
      obtain ⟨W, hw⟩ := hH.basis {y}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds hn)
      obtain ⟨U, _, hu⟩ := exists_subgroupIntersection_le H ho W
      exact (eventually_le_atBot U).mono fun _ hv hV =>
        False.elim (hw (show y ∈ W from hu (hv hV)) rfl)
    · obtain ⟨U, hu, _⟩ := exists_subgroupIntersection_le H ho W₀
      exact (eventually_le_atBot U).mono fun _ hv hV => False.elim (hmem (hu (hv hV)))
  have hi : 0 < H.index := by
    have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen ho
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos
  refine cor_card_dvd_of_eventually hi hrl F f atBot le_rfl ?_
  refine hev.mono fun U hU => normalizedRank_subgroupSum R f U ?_
  intro x y he
  apply inv_mul_eq_one.mp
  apply hU
  rw [map_mul, map_inv]
  exact QuotientGroup.eq.mp he

theorem cor_chain_card_eq_one {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (ch : SeparatingChain G) {R : Type u} [CommRing R]
    [IsDomain R] {H : Subgroup G} (hr : RankLimits.{v, u, z} G R H 1) (F : Type*) [Group F]
    [Fintype F] (f : F →* G) (hf : Function.Injective f) : Fintype.card F = 1 :=
  Nat.dvd_one.mp (cor_card_dvd_of_eventually Nat.zero_lt_one hr F f (map ch.subgroup atTop)
    ch.tendsto_atBot (eventually_map.mpr ((B0183.attainedDenominator R G F f hf).2.1 ch)))

theorem cor_compact_transfer_torsion (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (hch : Nonempty (SeparatingChain G))
    (k : Type u) [Field k] (hk : HasIntegralApproximation G k) :
    (∀ (F : Type z) [Group F] [Fintype F] (f : F →* G), Function.Injective f →
      Fintype.card F = 1) ∧ ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1 := by
  obtain ⟨ch⟩ := hch
  have hr : RankLimits.{v, u, 0} G k ⊤ 1 :=
    (thm_compact_transfer.{v, u, 0} G ⟨ch⟩).2.1 k hk k (RingHom.id k) Function.injective_id
  refine ⟨fun F _ _ f hf => cor_chain_card_eq_one ch hr F f hf, fun g n hn hg => ?_⟩
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hg⟩
  have : Finite (Subgroup.zpowers g) := hfin.finite_zpowers
  let _ := Fintype.ofFinite (Subgroup.zpowers g)
  have hc := cor_chain_card_eq_one ch hr (Subgroup.zpowers g) (Subgroup.zpowers g).subtype
    (Subgroup.zpowers g).subtype_injective
  have he := Fintype.card_le_one_iff.mp hc.le ⟨g, Subgroup.mem_zpowers g⟩ 1
  exact congrArg Subtype.val he

theorem cor_coefficient_independence {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {R : Type u} [CommRing R] [IsDomain R]
    {O : Type w} [CommRing O] [IsDomain O] (f : R →+* O) (hf : Function.Injective f)
    (r : ∀ {a c : ℕ}, Mat (LocalizedGroupAlgebra G R) a c → ℝ)
    (r' : ∀ {a c : ℕ}, Mat (LocalizedGroupAlgebra G O) a c → ℝ)
    (hr : ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c), QuotientRankLimit A (r A))
    (hr' : ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G O) a c), QuotientRankLimit A (r' A))
    {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) (s : R) (hs : s ≠ 0)
    (M : Mat (completedGroupAlgebra G R) a c) (hM : s • A = M.map (toLocalization G R)) :
    r A = r' ((M.map (mapCoefficients G f)).map (toLocalization G O)) := by
  have := openNormal_nonempty G
  refine tendsto_nhds_unique (hr A) ?_
  have he : normalizedRank ((M.map (mapCoefficients G f)).map (toLocalization G O)) =
      normalizedRank A := by
    funext U
    rw [normalizedRank_mapCoefficients f hf, ← hM, normalizedRank_smul hs]
  have ht := hr' ((M.map (mapCoefficients G f)).map (toLocalization G O))
  unfold QuotientRankLimit at ht
  rwa [he] at ht

theorem cor_direct_domain_net (p : ℕ) [Fact p.Prime] (G : Type v) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hg : IsProPGroup p G)
    (hd : ∃ f : G →* Multiplicative ℤ_[p], Continuous f ∧ Function.Surjective f ∧
      ∃ X : Type w, Nonempty (FreeProPBasis p f.ker X))
    (R : Type u) [CommRing R] [IsDomain R] [CharP R p] :
    IntegralNet G R ∧ ∀ {a c : ℕ} (M : Mat (completedGroupAlgebra G R) a c),
      QuotientRankLimit (M.map (toLocalization G R))
        (innerRank (M.map (mapCoefficients G (algebraMap R (FractionRing R))))) := by
  have := openNormal_nonempty G
  have : CharP (FractionRing R) p :=
    charP_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R)) p
  have hfr := (thm_field_approximation.{v, u, w, 0} p G hg (Or.inl hd) (FractionRing R)).1
  have hnet : IntegralNet G (FractionRing R) := by
    intro a c A
    obtain ⟨s, hs, M, hm⟩ := exists_smul_matrix_eq A
    refine ⟨innerRank M, ?_, ?_⟩
    · rw [← quotientRankLimit_smul_iff hs, hm]
      exact (hfr.2 M).1
    rw [← quotientRankBound_smul_iff hs, hm]
    exact (hfr.2 M).2
  refine ⟨IntegralNet.of_injective (algebraMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R)) hnet, fun {a c} M => ?_⟩
  have he : normalizedRank ((M.map (mapCoefficients G (algebraMap R (FractionRing R)))).map
      (toLocalization G (FractionRing R))) = normalizedRank (M.map (toLocalization G R)) :=
    funext fun U => normalizedRank_mapCoefficients (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R)) M U
  have ht := (hfr.2 (M.map (mapCoefficients G (algebraMap R (FractionRing R))))).1
  change Tendsto (normalizedRank _) atBot _ at ht
  rw [he] at ht
  exact ht

theorem cor_direct_domain (p : ℕ) [Fact p.Prime] (G : Type v) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hg : IsProPGroup p G)
    (hd : ∃ f : G →* Multiplicative ℤ_[p], Continuous f ∧ Function.Surjective f ∧
      ∃ X : Type w, Nonempty (FreeProPBasis p f.ker X))
    (R : Type u) [CommRing R] [IsDomain R] [CharP R p] :
    RankLimits.{v, u, z} G R ⊤ 1 ∧ ∀ {a c : ℕ} (M : Mat (completedGroupAlgebra G R) a c),
      QuotientRankLimit (M.map (toLocalization G R))
        (innerRank (M.map (mapCoefficients G (algebraMap R (FractionRing R))))) :=
  ⟨IntegralNet.limits (cor_direct_domain_net p G hg hd R).1,
    (cor_direct_domain_net p G hg hd R).2⟩

theorem cor_direct_domain_overgroup (p : ℕ) [Fact p.Prime] (G : Type v) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (H : Subgroup G) [CompactSpace H] (ho : IsOpen (H : Set G)) (hH : IsProPGroup p H)
    (hd : ∃ f : H →* Multiplicative ℤ_[p], Continuous f ∧ Function.Surjective f ∧
      ∃ X : Type w, Nonempty (FreeProPBasis p f.ker X))
    (R : Type u) [CommRing R] [IsDomain R] [CharP R p] :
    RankLimits.{v, u, z} G R H H.index :=
  IntegralNet.overgroup H ho (cor_direct_domain_net p H hH hd R).1

end P0065Elementary
