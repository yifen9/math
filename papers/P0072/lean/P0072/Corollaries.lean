module

public import P0072.Theorems
public import B0194.Rank.SubfieldGraphClass
public import B0194.Rank.SubfieldRelativeTree
public import B0194.Rank.IteratedApproximation
public import B0194.Rank.IteratedRanks
public import B0194.Rank.SubfieldQuotient
public import B0194.Rank.FieldRank
public import B0194.Rank.IndicableRank
public import B0194.Rank.IntegralCenter
public import B0194.Rank.CenterCut
public import B0194.Rank.CenterColumns
public import B0194.Analysis.IntegralStarRegularClosure

public section

namespace P0072

open B0194 B0194.Statements Filter
open scoped Classical

universe u v w z

theorem cor_subfield_preimages {G H : Type u} [Group G] [Group H] (hG : ClassLPlus G)
    (f : H →* G) (hf : LocallyIndicable f.ker) (k : Subfield ℂ) :
    IsMaximalRank (tauFun k H) :=
  hG.maximalPreimagesOver k H f hf

theorem cor_relative_subfield {G H : Type u} [Group G] [Group H] (hH : ClassB H) (f : G →* H)
    (k : Subfield ℂ) : RelativelyMaximal k G f.ker :=
  hH.relativeMaximalityOver k G f f.ker (RelativeExtensionOver.ker f k)

theorem cor_relative_quotient {G : Type u} [Group G] (K : Subgroup G) [K.Normal]
    (h : ClassB (G ⧸ K)) (k : Subfield ℂ) : RelativelyMaximal k G K :=
  relativeMaximality G K h k

theorem cor_marked_restriction {G H : Type u} [Group G] [Group H] (hH : ClassB H)
    (f : G →* H) {F : Type v} [Group F] {I : Type w} {Q : I → Type z} [∀ j, Group (Q j)]
    (q : F →* G) (p : ∀ j, F →* Q j) (l : Filter I)
    (hc : ∀ x, ∀ᶠ j in l, p j x = 1 ↔ q x = 1) :
    ConvergesInRank q p l ↔ ConvergesInRank (q.comp (f.ker.comap q).subtype)
      (fun j => (p j).comp (f.ker.comap q).subtype) l :=
  (complex_relative_transfer G H hH f).2.2 F I Q q p l hc

theorem cor_common_target {G : Type u} [Group G] {F : Type v} [Group F] {I : Type w}
    (q : F →* G) (l : Filter I)
    (hm : IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ q.range) m n) => vnRank A)) :
    (∀ (Q : I → Type z) [∀ j, Group (Q j)] (p : ∀ j, F →* Q j),
      (∀ x, ∀ᶠ j in l, p j x = 1 ↔ q x = 1) → ConvergesInRank q p l) ∧
    (∀ X : I → CommutingActions.{z} F, CommutingActions.Approximates q X l →
      CommutingActions.Converges q X l) ∧
    ∀ Y : I → TracialRepresentation.{z} F, TracialRepresentation.Approximates q Y l →
      TracialRepresentation.Converges q Y l :=
  approximation_of_maximal_range hm

theorem cor_common_target_classQ {G H : Type u} [Group G] [Group H] (hH : ClassQ H)
    (f : G →* H) (hk : ClassC f.ker) {F : Type v} [Group F] {I : Type w} (q : F →* G)
    (l : Filter I) :
    (∀ (Q : I → Type z) [∀ j, Group (Q j)] (p : ∀ j, F →* Q j),
      (∀ x, ∀ᶠ j in l, p j x = 1 ↔ q x = 1) → ConvergesInRank q p l) ∧
    (∀ X : I → CommutingActions.{z} F, CommutingActions.Approximates q X l →
      CommutingActions.Converges q X l) ∧
    ∀ Y : I → TracialRepresentation.{z} F, TracialRepresentation.Approximates q Y l →
      TracialRepresentation.Converges q Y l :=
  hH.approximation f hk q l

theorem cor_marked_restriction_classQ {G H : Type u} [Group G] [Group H] (hH : ClassQ H)
    (f : G →* H) (hi : IntegralRanks f.ker) {F : Type v} [Group F] {I : Type w}
    {Q : I → Type z} [∀ j, Group (Q j)] (q : F →* G) (p : ∀ j, F →* Q j) (l : Filter I)
    (hc : ∀ x, ∀ᶠ j in l, p j x = 1 ↔ q x = 1) :
    ConvergesInRank q p l ↔ ConvergesInRank (q.comp (f.ker.comap q).subtype)
      (fun j => (p j).comp (f.ker.comap q).subtype) l :=
  hH.rankConvergence_iff f hi hc

theorem cor_central_preimages {G Q : Type u} [Group G] [Group Q] (hQ : ClassT Q) (p : G →* Q)
    {e : ℕ} (he : 0 < e)
    (hr : ∀ L : Subgroup Q, Finite L → ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ (L.comap p)) m n),
      ∃ z : ℤ, (e : ℝ) * vnRank A = z)
    (hc : ∀ L : Subgroup Q, Finite L → CenterValuedAtiyah ⊤ (L.comap p)) :
    CenterValuedAtiyah ⊤ G :=
  hQ.center_of_finitePreimages p he hr hc

theorem cor_central_kernel {G Q : Type u} [Group G] [Group Q] (hQ : ClassT Q)
    (ht : IsTorsionFree Q) (p : G →* Q) {e : ℕ} (he : 0 < e)
    (hr : ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ p.ker) m n), ∃ z : ℤ, (e : ℝ) * vnRank A = z)
    (hc : CenterValuedAtiyah ⊤ p.ker) : CenterValuedAtiyah ⊤ G :=
  hQ.center_of_kernel ht p he hr hc

theorem cor_classT_classQ {G : Type u} [Group G] (h : ClassT G) (ht : IsTorsionFree G) :
    ClassQ G :=
  h.classQ_of_isTorsionFree ht

theorem integralRanks_ker_id (G : Type u) [Group G] : IntegralRanks (MonoidHom.id G).ker :=
  (locallyIndicable_ker_injective (f := MonoidHom.id G) Function.injective_id).integralRanks

theorem cor_integral_kernel {G H : Type u} [Group G] [Group H] (hH : ClassQ H) (f : G →* H) :
    IntegralRanks G ↔ IntegralRanks f.ker :=
  hH.integralRanks_ker_iff f

theorem cor_classQ_integral {G : Type u} [Group G] (h : ClassQ G) : IntegralRanks G :=
  (h.integralRanks_ker_iff (MonoidHom.id G)).mpr (integralRanks_ker_id G)

theorem cor_classQ_maximal {G : Type u} [Group G] (h : ClassQ G) (k : Subfield ℂ) :
    IsMaximalRank (tauFun k G) := by
  have : Subsingleton (MonoidHom.id G).ker :=
    ⟨fun x y => Subtype.ext ((show (x : G) = 1 from x.property).trans
      (show (y : G) = 1 from y.property).symm)⟩
  exact isMaximalRank_of_relativelyMaximal _ k
    (h.relativelyMaximal (MonoidHom.id G) (integralRanks_ker_id G) k)
    (maximalRank_of_subsingleton k)

theorem cor_classQ_twists {G : Type u} [Group G] (h : ClassQ G) (d : ℕ)
    (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) : Twists π ∧ BettiTwists π := by
  have : Subsingleton (⊥ : Subgroup G) :=
    ⟨fun x y => Subtype.ext ((Subgroup.mem_bot.mp x.2).trans (Subgroup.mem_bot.mp y.2).symm)⟩
  refine thm_D G d π (Or.inr (Or.inr (Or.inl ⟨⊥, inferInstance, ?_, Or.inr ⟨?_, ?_⟩⟩)))
  · refine twists_of_trivial _ fun g => ?_
    change π (g : G) = 1
    rw [Subgroup.mem_bot.mp g.2, map_one]
  · exact (locallyIndicable_of_subsingleton (G := (⊥ : Subgroup G))).integralRanks
  · exact classQ_isoClosed G (G ⧸ (⊥ : Subgroup G)) QuotientGroup.quotientBot.symm h

theorem cor_classQ_ranks {G : Type u} [Group G] (h : ClassQ G) :
    IntegralRanks G ∧ (∀ k : Subfield ℂ, IsMaximalRank (tauFun k G)) ∧
      (∀ k : Subfield ℂ, CenterValuedAtiyah k G) ∧
      ∀ (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ), Twists π ∧ BettiTwists π :=
  ⟨cor_classQ_integral h, cor_classQ_maximal h, (cor_classQ_integral h).centerValuedAtiyah,
    cor_classQ_twists h⟩

theorem cor_tree_tuples_ranks {G : Type u} [Group G] (n : ℕ) (T : Fin n → TreeAction G)
    (hT : ∀ x : (i : Fin n) → (T i).V, LocallyIndicable ↥(⨅ i, (T i).stab (x i))) :
    IntegralRanks G ∧ (∀ k : Subfield ℂ, IsMaximalRank (tauFun k G)) ∧
      (∀ k : Subfield ℂ, CenterValuedAtiyah k G) ∧
      ∀ (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ), Twists π ∧ BettiTwists π :=
  cor_classQ_ranks (thm_E.2.2.2.2.2.1 G n T hT)

theorem cor_positive_characteristic_ranks (n n' : ℕ) (K : Fin n → Type u)
    (K' : Fin n' → Type u) [∀ i, Field (K i)] [∀ j, Field (K' j)]
    (hK : ∀ i, ringChar (K i) ≠ 0) (hK' : ∀ j, ringChar (K' j) ≠ 0)
    (H : Subgroup (((i : Fin n) → Matrix.GeneralLinearGroup (Fin 2) (K i)) ×
      ((j : Fin n') → ProjectiveGeneralLinearGroupTwo (K' j))))
    (ht : IsTorsionFree H) :
    IntegralRanks H ∧ (∀ k : Subfield ℂ, IsMaximalRank (tauFun k H)) ∧
      (∀ k : Subfield ℂ, CenterValuedAtiyah k H) ∧
      ∀ (d : ℕ) (π : H →* Matrix.GeneralLinearGroup (Fin d) ℂ), Twists π ∧ BettiTwists π :=
  cor_classQ_ranks (thm_E.2.2.2.2.2.2.1 n n' K K' hK hK' H ht)

theorem cor_higman_ranks :
    ClassQ HigmanGroup ∧ IntegralRanks HigmanGroup ∧
      (∀ k : Subfield ℂ, IsMaximalRank (tauFun k HigmanGroup)) ∧
      (∀ k : Subfield ℂ, CenterValuedAtiyah k HigmanGroup) ∧
      ∀ (d : ℕ) (π : HigmanGroup →* Matrix.GeneralLinearGroup (Fin d) ℂ),
        Twists π ∧ BettiTwists π := by
  have hq : ClassQ HigmanGroup :=
    cor_classT_classQ thm_E.{0}.2.2.2.2.2.2.2.1 thm_E.{0}.2.2.2.2.2.2.2.2.isTorsionFree
  exact ⟨hq, cor_classQ_ranks hq⟩

theorem cor_integral_closure (G : Type u) [Group G] :
    ∃ (U : Type u) (_ : Ring U) (_ : StarRing U) (φ : MonoidAlgebra ℂ G →+* U),
      IsAffiliatedRing G φ ∧ Function.Injective φ ∧
      ∀ k : Subfield ℂ, IsConjugationStable k →
        ((∀ m n (A : Mat (MonoidAlgebra k G) m n), ∃ z : ℤ, tau k A = z) ↔
          ∀ x : starRegularClosure (φ.comp (MonoidAlgebra.mapRingHom G k.subtype)).range,
            x ≠ 0 → IsUnit x) ∧
        ((∀ m n (A : Mat (MonoidAlgebra k G) m n), ∃ z : ℤ, tau k A = z) →
          starRegularClosure (φ.comp (MonoidAlgebra.mapRingHom G k.subtype)).range =
            divisionClosure (φ.comp (MonoidAlgebra.mapRingHom G k.subtype)).range) :=
  GroupVonNeumannAlgebra.integralStarRegularClosure G

theorem cor_integral_closure_classT {G : Type u} [Group G] (hG : ClassT G)
    (hd : IsLcmFiniteSubgroupOrders G 1) :
    ∃ (U : Type u) (_ : Ring U) (_ : StarRing U) (φ : MonoidAlgebra ℂ G →+* U),
      IsAffiliatedRing G φ ∧ Function.Injective φ ∧
      ∀ k : Subfield ℂ, IsConjugationStable k →
        (∀ x : starRegularClosure (φ.comp (MonoidAlgebra.mapRingHom G k.subtype)).range,
          x ≠ 0 → IsUnit x) ∧
        starRegularClosure (φ.comp (MonoidAlgebra.mapRingHom G k.subtype)).range =
          divisionClosure (φ.comp (MonoidAlgebra.mapRingHom G k.subtype)).range := by
  obtain ⟨U, iR, iS, φ, ha, hi, h⟩ := cor_integral_closure G
  refine ⟨U, iR, iS, φ, ha, hi, fun k hk => ?_⟩
  have hz : ∀ m n (A : Mat (MonoidAlgebra k G) m n), ∃ z : ℤ, tau k A = z := by
    intro m n A
    obtain ⟨z, hz⟩ := ((thm_B.1 G hG 1 hd).1 k).1 m n A
    exact ⟨z, by simpa using hz⟩
  exact ⟨(h k hk).1.mp hz, (h k hk).2 hz⟩

theorem cor_kernel_center {G : Type u} [Group G] {k : Subfield ℂ}
    (h : CenterValuedAtiyah k G) {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    centerDim (convolveCLM (A.map (toComplex k))).ker ∈ centerTraceGroup k G := by
  have hr := (centerValuedAtiyah_iff k).mp h m n A
  have he := centerDim_rank_nullity (convolveCLM (A.map (toComplex k)))
    (convolveCLM_commutes _)
  rw [eq_sub_of_add_eq' he]
  exact AddSubgroup.sub_mem _ (AddSubgroup.nsmul_mem _ (centerTrace_one_mem k) _) hr

theorem cor_kernel_classT {G : Type u} [Group G] (hG : ClassT G) {d : ℕ}
    (hd : IsLcmFiniteSubgroupOrders G d) (k : Subfield ℂ)
    (hk : IsConjugationStable k ∨
      (∀ g : G, g ≠ 1 → (Set.range fun h : G => h * g * h⁻¹).Infinite) ∨
      (∀ H : Subgroup G, Finite H → ∀ g : H, g⁻¹ = g))
    {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    centerDim (convolveCLM (A.map (toComplex k))).ker ∈ centerTraceGroup k G :=
  cor_kernel_center (((thm_B.1 G hG d hd).1 k).2.2 hk) A

theorem cor_kernel_integral {G : Type u} [Group G] (hi : IntegralRanks G) (k : Subfield ℂ)
    {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    centerDim (convolveCLM (A.map (toComplex k))).ker ∈ centerTraceGroup k G :=
  cor_kernel_center (thm_E.1 G hi |>.2 k) A

theorem cor_window {G : Type u} [Group G] (H : Subgroup G) {m n : ℕ}
    (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G)
    (hS : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S) (P : Finset (G ⧸ H)) (hP : P.Nonempty)
    (c : G ⧸ H → G) (hc : ∀ x, ((c x : G) : G ⧸ H) = x) :
    0 ≤ vnRank (compress c hc A S P) / P.card - vnRank A ∧
      vnRank (compress c hc A S P) / P.card - vnRank A ≤
        m * (cosetBoundary H S P).card / P.card :=
  coamenable_compress_bounds c hc A S hS P hP

theorem cor_window_finite_index {G : Type u} [Group G] (H : Subgroup G) [Fintype (G ⧸ H)]
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G)
    (hS : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S)
    (c : G ⧸ H → G) (hc : ∀ x, ((c x : G) : G ⧸ H) = x) :
    vnRank (compress c hc A S Finset.univ) = Fintype.card (G ⧸ H) * vnRank A := by
  have hb : cosetBoundary H S (Finset.univ : Finset (G ⧸ H)) = ∅ := by
    simp [cosetBoundary]
  have hP : (Finset.univ : Finset (G ⧸ H)).Nonempty :=
    ⟨((1 : G) : G ⧸ H), Finset.mem_univ _⟩
  obtain ⟨h1, h2⟩ := coamenable_compress_bounds c hc A S hS Finset.univ hP
  rw [hb, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div] at h2
  have hp : (0 : ℝ) < (Finset.univ : Finset (G ⧸ H)).card := by exact_mod_cast hP.card_pos
  have he : vnRank (compress c hc A S Finset.univ) / (Finset.univ : Finset (G ⧸ H)).card =
      vnRank A := by linarith
  rw [div_eq_iff hp.ne', Finset.card_univ] at he
  rw [he, mul_comm]

theorem cor_classB_extension {G : Type (max u v)} {H : Type v} [Group G] [Group H]
    (hH : ClassB H) (f : G →* H) (hk : ClassB f.ker) : ClassB G :=
  amenable_class_extensions.{u, v}.1 G H hH f hk

end P0072
