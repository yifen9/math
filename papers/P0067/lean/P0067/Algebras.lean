module

public import P0067.Theorems
public import B0187.Rank.UniqueRank
public import B0187.Rank.LinearSofic
public import B0187.Rank.Relations
public import B0187.Rank.Field
public import B0187.Rank.Blocks

@[expose] public section

namespace P0067

open B0187 B0187.Statements

universe u v w

theorem cor_cinel_unital (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A]
    (hA : HasCountableDimension k A) (hs : IsLinearSoficAlgebra k A) :
    ∃ (D : Type u) (_ : Ring D) (_ : Algebra k D) (f : A →ₐ[k] D),
      Function.Injective f ∧ IsGeneratedAsAlgebra k 2 D ∧ IsLinearSoficAlgebra k D := by
  obtain ⟨D, _, _, f, hf, -, hg, -, -, -, -, -, -, -, hls, -⟩ :=
    (B0187.R0491.1 : AlgebraEnvelope.{u, v}) k A hA
  exact ⟨D, inferInstance, inferInstance, f, hf, hg, hls.2 hs⟩

theorem cor_cinel_nonunital (k : Type v) [Field k] (A : Type u) [NonUnitalRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (hA : HasCountableDimension k A)
    (hs : IsLinearSoficNonUnital k A) :
    ∃ (D : Type (max u v)) (_ : Ring D) (_ : Algebra k D) (f : A →ₙₐ[k] D),
      Function.Injective f ∧ IsGeneratedAsAlgebra k 2 D ∧ IsLinearSoficAlgebra k D := by
  obtain ⟨D, _, _, f, hf, -, hg, hls, -⟩ := (B0187.R0492 : NonUnitalAlgebras.{u, v}) k A hA
  exact ⟨D, inferInstance, inferInstance, f, hf, hg, hls.2 hs⟩

theorem rank_families {A : Type u} {D : Type v} [Ring A] [Ring D] {f : A →+* D}
    (h : IsRankHomeomorphism f) {ι : Type w} (s : ι → SylvesterRankSpace A) :
    ∃ t : ι → SylvesterRankSpace D, (∀ i, RankFunction.comap f (t i).1 = (s i).1) ∧
      (∀ i j, t i = t j ↔ s i = s j) ∧
      ∀ t' : ι → SylvesterRankSpace D, (∀ i, RankFunction.comap f (t' i).1 = (s i).1) →
        t' = t := by
  obtain ⟨e, he, -⟩ := h
  refine ⟨fun i => e.symm (s i), fun i => ?_, fun i j => e.symm.injective.eq_iff,
    fun t' ht' => funext fun i => ?_⟩
  · rw [← he, Homeomorph.apply_symm_apply]
  · rw [Homeomorph.eq_symm_apply]
    exact Subtype.ext ((he _).trans (ht' i))

theorem rank_extension {A : Type u} {D : Type v} [Ring A] [Ring D] {f : A →+* D}
    (h : IsRankHomeomorphism f) (s : RankFunction A) (hs : IsSylvesterRank s) :
    ∃ t : RankFunction D, IsSylvesterRank t ∧ RankFunction.comap f t = s := by
  obtain ⟨e, he, -⟩ := h
  exact ⟨(e.symm ⟨s, hs⟩).1, (e.symm ⟨s, hs⟩).2,
    (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))⟩

theorem cor_several_ranks (A : Type u) [Ring A] (hA : Countable A) :
    ∃ (D : Type u) (_ : Ring D) (f : A →+* D), Function.Injective f ∧ IsGeneratedAsRing 2 D ∧
      (∀ (ι : Type w) (s : ι → SylvesterRankSpace A), ∃ t : ι → SylvesterRankSpace D,
        (∀ i, RankFunction.comap f (t i).1 = (s i).1) ∧ (∀ i j, t i = t j ↔ s i = s j) ∧
        ∀ t' : ι → SylvesterRankSpace D, (∀ i, RankFunction.comap f (t' i).1 = (s i).1) →
          t' = t) ∧
      (IsEmpty (SylvesterRankSpace D) ↔ IsEmpty (SylvesterRankSpace A)) ∧
      (Subsingleton (SylvesterRankSpace D) ↔ Subsingleton (SylvesterRankSpace A)) ∧
      ∀ (k : Type v) [Field k] (s : RankFunction A), IsSylvesterRank s → s.IsFaithful →
        ¬ IsMatrixRealizable k s → ∃ t : RankFunction D, IsSylvesterRank t ∧ t.IsFaithful ∧
          ¬ IsMatrixRealizable k t ∧ RankFunction.comap f t = s := by
  obtain ⟨D, _, f, hf, -, hg, hh, hrk, -⟩ := (B0187.R0491.2.1 : RingEnvelope.{u, v}) A hA
  obtain ⟨e, -, -⟩ := id hh
  refine ⟨D, inferInstance, f, hf, hg, fun ι s => rank_families hh s,
    e.toEquiv.isEmpty_congr, e.toEquiv.subsingleton_congr, fun k _ s hs hsf hsr => ?_⟩
  obtain ⟨t, ht, hc⟩ := rank_extension hh s hs
  obtain ⟨h1, h2⟩ := hrk t ht
  refine ⟨t, ht, h1.2 (by rw [hc]; exact hsf), fun h => hsr ?_, hc⟩
  rw [← hc]
  exact (h2 k).1 h

theorem cor_several_ranks_algebra (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A]
    (hA : HasCountableDimension k A) :
    ∃ (D : Type u) (_ : Ring D) (_ : Algebra k D) (f : A →ₐ[k] D),
      Function.Injective f ∧ IsGeneratedAsAlgebra k 2 D ∧
      (IsEmpty (SylvesterRankSpace D) ↔ IsEmpty (SylvesterRankSpace A)) ∧
      (Subsingleton (SylvesterRankSpace D) ↔ Subsingleton (SylvesterRankSpace A)) ∧
      ∀ s : RankFunction A, IsSylvesterRank s → s.IsFaithful → ¬ IsAlgebraRealizable k s →
        ∃ t : RankFunction D, IsSylvesterRank t ∧ t.IsFaithful ∧ ¬ IsAlgebraRealizable k t ∧
          RankFunction.comap (f : A →+* D) t = s := by
  obtain ⟨D, _, _, f, hf, -, hg, -, hh, hrk, -⟩ :=
    (B0187.R0491.1 : AlgebraEnvelope.{u, v}) k A hA
  obtain ⟨e, -, -⟩ := id hh
  refine ⟨D, inferInstance, inferInstance, f, hf, hg, e.toEquiv.isEmpty_congr,
    e.toEquiv.subsingleton_congr, fun s hs hsf hsr => ?_⟩
  obtain ⟨t, ht, hc⟩ := rank_extension hh s hs
  obtain ⟨h1, h2⟩ := hrk t ht
  refine ⟨t, ht, h1.2 (by rw [hc]; exact hsf), fun h => hsr ?_, hc⟩
  rw [← hc]
  exact h2.1 h

noncomputable def coordinateRank (k : Type v) [Field k] (f : k × k →+* k) :
    SylvesterRankSpace (k × k) :=
  ⟨RankFunction.comap f (matrixRank k), isSylvesterRank_comap f isSylvesterRank_matrixRank⟩

theorem cor_two_ranks_product (k : Type v) [Field k] :
    coordinateRank k (RingHom.fst k k) ≠ coordinateRank k (RingHom.snd k k) := by
  intro h
  have h1 := congrArg
    (fun t : SylvesterRankSpace (k × k) => t.1 1 1 (Matrix.of fun _ _ => ((1 : k), (0 : k)))) h
  have e1 : (Matrix.of fun _ _ => ((1 : k), (0 : k)) : Matrix (Fin 1) (Fin 1) (k × k)).map
      (RingHom.fst k k) = 1 := by
    ext i j
    rw [Subsingleton.elim i j]
    simp
  have e2 : (Matrix.of fun _ _ => ((1 : k), (0 : k)) : Matrix (Fin 1) (Fin 1) (k × k)).map
      (RingHom.snd k k) = 0 := by
    ext i j
    simp
  simp only [coordinateRank, RankFunction.comap, matrixRank, e1, e2, Matrix.rank_one,
    Matrix.rank_zero, Fintype.card_fin] at h1
  norm_num at h1

theorem hasCountableDimension_product (k : Type v) [Field k] :
    HasCountableDimension k (k × k) := by
  refine ⟨fun n => if n = 0 then ((1 : k), (0 : k)) else (0, 1), eq_top_iff.2 fun x _ => ?_⟩
  have h0 : ((1 : k), (0 : k)) ∈ Submodule.span k
      (Set.range fun n : ℕ => if n = 0 then ((1 : k), (0 : k)) else (0, 1)) :=
    Submodule.subset_span ⟨0, by simp⟩
  have h1 : ((0 : k), (1 : k)) ∈ Submodule.span k
      (Set.range fun n : ℕ => if n = 0 then ((1 : k), (0 : k)) else (0, 1)) :=
    Submodule.subset_span ⟨1, by simp⟩
  have hx : x = x.1 • ((1 : k), (0 : k)) + x.2 • ((0 : k), (1 : k)) := by
    ext <;> simp
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

theorem cor_two_ranks_envelope (k : Type v) [Field k] :
    ∃ (D : Type v) (_ : Ring D) (_ : Algebra k D) (f : k × k →ₐ[k] D),
      Function.Injective f ∧ IsGeneratedAsAlgebra k 2 D ∧
      ∃ r s : SylvesterRankSpace D, r ≠ s ∧
        RankFunction.comap (f : k × k →+* D) r.1 = RankFunction.comap
          (RingHom.fst k k) (matrixRank k) ∧
        RankFunction.comap (f : k × k →+* D) s.1 = RankFunction.comap
          (RingHom.snd k k) (matrixRank k) := by
  obtain ⟨D, _, _, f, hf, -, hg, -, hh, -⟩ :=
    (B0187.R0491.1 : AlgebraEnvelope.{v, v}) k (k × k) (hasCountableDimension_product k)
  obtain ⟨t, ht, hu, -⟩ := rank_families hh (ι := ULift.{0} Bool)
    fun b => if b.down then coordinateRank k (RingHom.fst k k)
      else coordinateRank k (RingHom.snd k k)
  refine ⟨D, inferInstance, inferInstance, f, hf, hg, t ⟨true⟩, t ⟨false⟩, fun h => ?_,
    ht ⟨true⟩, ht ⟨false⟩⟩
  exact cor_two_ranks_product k (by simpa using (hu ⟨true⟩ ⟨false⟩).1 h)

theorem cor_directly_finite_linear_sofic (k : Type v) [Field k] (A : Type u) [Ring A]
    [Algebra k A] (h : IsLinearSoficAlgebra k A) (a b : A) (hab : a * b = 1) : b * a = 1 := by
  obtain ⟨r, hr, hf, -⟩ := exists_rank_of_isLinearSoficAlgebra h
  exact mul_eq_one_reverse hr hf hab

theorem cor_directly_finite_unique_rank (k : Type v) [Field k] (A : Type u) [Ring A]
    (r : RankFunction A) (hA : Countable A) (hf : r.IsFaithful) (hr : IsMatrixRealizable k r) :
    ∃ (B : Type v) (_ : Ring B) (D : Type v) (_ : Ring D) (i : A →+* B) (j : B →+* D)
      (t : RankFunction D), Function.Injective i ∧ Function.Injective j ∧
      IsSimpleRing B ∧ IsSimpleRing D ∧ IsGeneratedAsRing 2 D ∧ t.IsUnique ∧
      RankFunction.comap (j.comp i) t = r ∧
      (∀ a b : B, a * b = 1 → b * a = 1) ∧ ∀ a b : D, a * b = 1 → b * a = 1 := by
  obtain ⟨B, _, D, _, i, j, t, hi, hj, -, -, hsB, huB, -, hfB, -, -, -, -, -, hsD, hgD, huD,
    hfD, -, hc⟩ := (B0187.R0493.1 : UniqueRankRing.{u, v}) k A r hA hf hr
  exact ⟨B, inferInstance, D, inferInstance, i, j, t, hi, hj, hsB, hsD, hgD, huD, hc,
    fun _ _ => mul_eq_one_reverse huB.1 hfB, fun _ _ => mul_eq_one_reverse huD.1 hfD⟩

theorem cor_directly_finite_commutators (k : Type v) [Field k] (G : ℕ → Type u)
    [∀ j, Group (G j)] (hG : ∀ j, Countable (G j)) (d : ∀ j, G j → G j → ℝ)
    (hd : ∀ j, IsRankMetric k (G j) (d j)) :
    ∃ (D : Type v) (_ : Ring D) (B : Type v) (_ : Ring B) (i : B →+* D) (f : ∀ j, G j →* Dˣ),
      Function.Injective i ∧ IsSimpleRing D ∧ IsSimpleRing B ∧
      (∀ j, Function.Injective (f j)) ∧
      (∀ a b : D, a * b = 1 → b * a = 1) ∧ ∀ a b : B, a * b = 1 → b * a = 1 := by
  obtain ⟨D, _, _, f, -, -, hsD, -, hu, hfa, -, B, _, i, _, hreg, hf⟩ :=
    (B0187.R0495 k G hG).1 d hd
  exact ⟨D, inferInstance, B, inferInstance, i, f, hreg.1, hsD, hreg.2.2.1,
    fun j => (hf j).1, fun _ _ => mul_eq_one_reverse hu.1 hfa,
    fun _ _ => mul_eq_one_reverse hreg.2.2.2.2.1.1 (faithful_comap_of_injective hfa i hreg.1)⟩

theorem vanishing_of_restriction {A : Type u} {D : Type u} [Ring A] [Ring D] (f : A →+* D)
    (P : ∀ T : Type w, Ring T → Prop)
    (hv : ∀ (T : Type w) [inst : Ring T], P T inst → ∀ (φ : A →ₙ+* T) (x : A), φ x = 0) :
    ∀ (T : Type w) [inst : Ring T], P T inst → ∀ (ψ : D →ₙ+* T) (x : D), ψ x = 0 := by
  intro T _ hT ψ x
  have h1 : ψ 1 = 0 := by
    have h := hv T hT (ψ.comp f.toNonUnitalRingHom) 1
    change ψ (f 1) = 0 at h
    rwa [map_one] at h
  rw [← mul_one x, map_mul, h1, mul_zero]

theorem cor_no_maps_envelope (P : ∀ T : Type w, Ring T → Prop) (A : Type u) [Ring A]
    [IsSimpleRing A] (hA : Countable A)
    (hv : ∀ (T : Type w) [inst : Ring T], P T inst → ∀ (φ : A →ₙ+* T) (x : A), φ x = 0) :
    ∃ (D : Type u) (_ : Ring D) (f : A →+* D), Function.Injective f ∧ Countable D ∧
      Infinite D ∧ IsGeneratedAsRing 2 D ∧ IsSimpleRing D ∧
      (∀ (T : Type w) [inst : Ring T], P T inst → ∀ (ψ : D →ₙ+* T) (x : D), ψ x = 0) ∧
      ∀ r : RankFunction A, r.IsUnique → r.IsFaithful →
        ∃ t : RankFunction D, t.IsUnique ∧ t.IsFaithful ∧ RankFunction.comap f t = r := by
  obtain ⟨D, _, f, hf, hinf, hg, hh, hrk, -, -, -, hs⟩ :=
    (B0187.R0491.2.1 : RingEnvelope.{u, 0}) A hA
  refine ⟨D, inferInstance, f, hf, countable_of_isGeneratedAsRing hg, hinf inferInstance, hg,
    hs.2 inferInstance, vanishing_of_restriction f P hv, fun r hr hfr => ?_⟩
  obtain ⟨t, ht, hc⟩ := unique_extension_of_homeomorphism hr f hh
  exact ⟨t, ht, ((hrk t ht.1).1).2 (by rw [hc]; exact hfr), hc⟩

theorem cor_no_maps_envelope_algebra (P : ∀ T : Type w, Ring T → Prop) (k : Type v) [Field k]
    (A : Type u) [Ring A] [Algebra k A] [IsSimpleRing A] (hA : Countable A)
    (hv : ∀ (T : Type w) [inst : Ring T], P T inst → ∀ (φ : A →ₙ+* T) (x : A), φ x = 0) :
    ∃ (D : Type u) (_ : Ring D) (_ : Algebra k D) (f : A →ₐ[k] D), Function.Injective f ∧
      Infinite D ∧ IsGeneratedAsAlgebra k 2 D ∧ IsGeneratedAsRing 2 D ∧ IsSimpleRing D ∧
      ∀ (T : Type w) [inst : Ring T], P T inst → ∀ (ψ : D →ₙ+* T) (x : D), ψ x = 0 := by
  obtain ⟨D, _, _, f, hf, hinf, hg, hcg, -, -, -, -, -, hs, -⟩ :=
    (B0187.R0491.1 : AlgebraEnvelope.{u, v}) k A (exists_countable_dimension k hA)
  exact ⟨D, inferInstance, inferInstance, f, hf, hinf inferInstance, hg, hcg hA,
    hs.2 inferInstance, vanishing_of_restriction (f : A →+* D) P hv⟩

end P0067
