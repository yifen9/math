module

public import P0073.Theorems

@[expose] public noncomputable section

namespace P0073

open B0194 B0194.Statements Filter Topology

universe u v

theorem cor_cofinal (G E I : Type u) [Group G] [DivisionRing E] (hl : LocallyIndicable G)
    (hs : ∀ K : Subgroup G, K.FG → IsSeparableSubgroup K) (P : FiniteQuotientFamily G I)
    (l : Filter I) [l.NeBot]
    (hc : ∀ N : Subgroup G, N.Normal → N.FiniteIndex → ∀ᶠ i in l, (P.π i).ker ≤ N) :
    P.Growing l ∧ UniqueHughesFree E G ∧
      ∀ (D : Type u) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
        ∀ (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n),
          Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) l
            (𝓝 (rowRank (A.map φ) : ℝ)) := by
  have hg := cofinal_abelian_images G I hl hs P l hc
  exact ⟨hg, (thm_A G E I l P hg).2⟩

theorem cor_common_limit {G E I J : Type u} [Group G] [DivisionRing E]
    (P : FiniteQuotientFamily G I) (P' : FiniteQuotientFamily G J) (l : Filter I)
    (l' : Filter J) [l.NeBot] [l'.NeBot] (h : P.Growing l) (h' : P'.Growing l') {m n : ℕ}
    (A : Mat (MonoidAlgebra E G) m n) :
    ∃ r : ℕ, Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) l
        (𝓝 (r : ℝ)) ∧
      Tendsto (fun j => regularRank (A.map (MonoidAlgebra.mapDomain (P'.π j)))) l'
        (𝓝 (r : ℝ)) := by
  obtain ⟨_, ⟨⟨D, _, φ, hφ⟩, _⟩, hc⟩ := thm_A G E I l P h
  exact ⟨rowRank (A.map φ), hc D φ hφ m n A, (thm_A G E J l' P' h').2.2 D φ hφ m n A⟩

def chainFamily {G : Type u} [Group G] (N : ℕ → Subgroup G) [∀ j, (N j).Normal]
    [∀ j, Fintype (G ⧸ N j)] : FiniteQuotientFamily G (ULift.{u} ℕ) where
  Q j := G ⧸ N j.down
  group _ := inferInstance
  fintype _ := inferInstance
  π j := QuotientGroup.mk' (N j.down)

theorem chainFamily_growing {G : Type u} [Group G] (N : ℕ → Subgroup G) [∀ j, (N j).Normal]
    [∀ j, Fintype (G ⧸ N j)]
    (h : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      Tendsto (fun j => Nat.card (Group.Abelianization (H.map (QuotientGroup.mk' (N j)))))
        atTop atTop) :
    (chainFamily N).Growing (map ULift.up atTop) :=
  fun H hn hg => tendsto_map'_iff.mpr (h H hn hg)

theorem chainFamily_iInf {G : Type u} [Group G] (N : ℕ → Subgroup G) [∀ j, (N j).Normal]
    [∀ j, Fintype (G ⧸ N j)] (h : (chainFamily N).Growing (map ULift.up atTop)) :
    (⨅ j, N j) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hne
  obtain ⟨i, hi⟩ := ((chainFamily N).markedConvergence h g).exists
  have hm : g ∈ N i.down := Subgroup.mem_iInf.mp hg i.down
  exact hne (hi.mp ((QuotientGroup.eq_one_iff g).mpr hm))

theorem cor_chains {G E : Type u} [Group G] [DivisionRing E] (N N' : ℕ → Subgroup G)
    [∀ j, (N j).Normal] [∀ j, Fintype (G ⧸ N j)] [∀ j, (N' j).Normal]
    [∀ j, Fintype (G ⧸ N' j)]
    (h : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      Tendsto (fun j => Nat.card (Group.Abelianization (H.map (QuotientGroup.mk' (N j)))))
        atTop atTop)
    (h' : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      Tendsto (fun j => Nat.card (Group.Abelianization (H.map (QuotientGroup.mk' (N' j)))))
        atTop atTop)
    {m n : ℕ} (A : Mat (MonoidAlgebra E G) m n) :
    B0194.IsTorsionFree G ∧ (⨅ j, N j) = ⊥ ∧ (⨅ j, N' j) = ⊥ ∧
      ∃ r : ℕ,
        Tendsto (fun j => regularRank (A.map (MonoidAlgebra.mapDomain (QuotientGroup.mk' (N j)))))
          atTop (𝓝 (r : ℝ)) ∧
        Tendsto (fun j =>
          regularRank (A.map (MonoidAlgebra.mapDomain (QuotientGroup.mk' (N' j)))))
          atTop (𝓝 (r : ℝ)) := by
  have hP := chainFamily_growing N h
  have hP' := chainFamily_growing N' h'
  obtain ⟨r, h1, h2⟩ := cor_common_limit (chainFamily N) (chainFamily N') _ _ hP hP' A
  exact ⟨isTorsionFree_of_locallyIndicable (thm_A G E _ _ _ hP).1, chainFamily_iInf N hP,
    chainFamily_iInf N' hP', r, tendsto_map'_iff.mp h1, tendsto_map'_iff.mp h2⟩

abbrev FiniteIndexNormal (G : Type u) [Group G] : Type u :=
  {N : Subgroup G // N.Normal ∧ N.FiniteIndex}

def finiteIndexFamily (G : Type u) [Group G] : FiniteQuotientFamily G (FiniteIndexNormal G) where
  Q N := G ⧸ N.1
  group N := haveI := N.2.1; inferInstance
  fintype N := haveI := N.2.2; Fintype.ofFinite _
  π N := haveI := N.2.1; QuotientGroup.mk' N.1

def finiteIndexFilter (G : Type u) [Group G] : Filter (FiniteIndexNormal G) :=
  ⨅ N : FiniteIndexNormal G, 𝓟 {M : FiniteIndexNormal G | M.1 ≤ N.1}

theorem finiteIndexFilter_neBot (G : Type u) [Group G] : (finiteIndexFilter G).NeBot := by
  have : Nonempty (FiniteIndexNormal G) := ⟨⟨⊤, inferInstance, inferInstance⟩⟩
  refine Filter.iInf_neBot_of_directed' (f := fun N : FiniteIndexNormal G =>
    𝓟 {M : FiniteIndexNormal G | M.1 ≤ N.1}) ?_
    fun N => principal_neBot_iff.mpr ⟨N, show N.1 ≤ N.1 from le_rfl⟩
  intro N M
  have := N.2.1
  have := M.2.1
  have := N.2.2
  have := M.2.2
  refine ⟨⟨N.1 ⊓ M.1, inferInstance, inferInstance⟩, ?_, ?_⟩
  · exact principal_mono.mpr fun X (hX : X.1 ≤ N.1 ⊓ M.1) => (le_trans hX inf_le_left : X.1 ≤ N.1)
  · exact principal_mono.mpr fun X (hX : X.1 ≤ N.1 ⊓ M.1) =>
      (le_trans hX inf_le_right : X.1 ≤ M.1)

theorem cor_all_finite_index (G E : Type u) [Group G] [DivisionRing E] (hl : LocallyIndicable G)
    (hs : ∀ K : Subgroup G, K.FG → IsSeparableSubgroup K) :
    (finiteIndexFamily G).Growing (finiteIndexFilter G) ∧ UniqueHughesFree E G ∧
      ∀ (D : Type u) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
        ∀ (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n),
          Tendsto (fun N =>
            regularRank (A.map (MonoidAlgebra.mapDomain ((finiteIndexFamily G).π N))))
            (finiteIndexFilter G) (𝓝 (rowRank (A.map φ) : ℝ)) := by
  have := finiteIndexFilter_neBot G
  refine cor_cofinal G E _ hl hs _ _ fun N hN hF => ?_
  have hm : {M : FiniteIndexNormal G | M.1 ≤ N} ∈ finiteIndexFilter G :=
    Filter.mem_iInf_of_mem (f := fun N : FiniteIndexNormal G =>
      𝓟 {M : FiniteIndexNormal G | M.1 ≤ N.1}) ⟨N, hN, hF⟩ (Filter.mem_principal_self _)
  filter_upwards [hm] with M hM
  have := M.2.1
  exact (QuotientGroup.ker_mk' M.1).le.trans hM

theorem card_abelianization_le {G : Type u} [Group G] (H K K' : Subgroup G) [K.Normal]
    [K'.Normal] [Finite (G ⧸ K)] (hle : K ≤ K') :
    Nat.card (Group.Abelianization (H.map (QuotientGroup.mk' K'))) ≤
      Nat.card (Group.Abelianization (H.map (QuotientGroup.mk' K))) := by
  let f : G ⧸ K →* G ⧸ K' := QuotientGroup.map K K' (MonoidHom.id G) hle
  have hc : f.comp (QuotientGroup.mk' K) = QuotientGroup.mk' K' := MonoidHom.ext fun _ => rfl
  have he : H.map (QuotientGroup.mk' K') = (H.map (QuotientGroup.mk' K)).map f := by
    rw [Subgroup.map_map, hc]
  rw [he]
  have : Finite (Group.Abelianization (H.map (QuotientGroup.mk' K))) :=
    Finite.of_surjective _ (Group.Abelianization.surjective_of _)
  exact Nat.card_le_card_of_surjective _ (abelianization_map_surjective _
    (MonoidHom.subgroupMap_surjective f (H.map (QuotientGroup.mk' K))))

theorem cor_nested {G E : Type u} [Group G] [DivisionRing E] (U V : ℕ → Subgroup G)
    [∀ j, (U j).Normal] [∀ j, Fintype (G ⧸ U j)] [∀ j, (V j).Normal]
    [∀ j, Fintype (G ⧸ V j)] (hU : Antitone U) (hVU : ∀ j, V j ≤ U j) {m n : ℕ}
    (A : Mat (MonoidAlgebra E G) m n) {a b : ℝ}
    (ha : Tendsto (fun j =>
      regularRank (A.map (MonoidAlgebra.mapDomain (QuotientGroup.mk' (U j))))) atTop (𝓝 a))
    (hb : Tendsto (fun j =>
      regularRank (A.map (MonoidAlgebra.mapDomain (QuotientGroup.mk' (V j))))) atTop (𝓝 b))
    (hab : a ≠ b) :
    ∃ H : Subgroup G, H ≠ ⊥ ∧ H.FG ∧ ∃ C : ℕ, ∀ j,
      Nat.card (Group.Abelianization (H.map (QuotientGroup.mk' (U j)))) ≤ C := by
  by_contra hne
  push Not at hne
  have hgU : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      Tendsto (fun j => Nat.card (Group.Abelianization (H.map (QuotientGroup.mk' (U j)))))
        atTop atTop := by
    intro H hn hg
    refine tendsto_atTop_atTop_of_monotone (fun i j hij => ?_)
      fun C => (hne H hn hg C).imp fun _ hj => hj.le
    exact card_abelianization_le H (U j) (U i) (hU hij)
  have hgV : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      Tendsto (fun j => Nat.card (Group.Abelianization (H.map (QuotientGroup.mk' (V j)))))
        atTop atTop := fun H hn hg =>
    tendsto_atTop_mono (fun j => card_abelianization_le H (V j) (U j) (hVU j)) (hgU H hn hg)
  obtain ⟨-, -, -, r, h1, h2⟩ := cor_chains U V hgU hgV A
  exact hab ((tendsto_nhds_unique ha h1).trans (tendsto_nhds_unique hb h2).symm)

theorem cor_completion_growing {G I : Type u} [Group G] (P : FiniteQuotientFamily G I)
    (l : Filter I) [l.NeBot] (hr : ∀ j, ∀ᶠ i in l, (P.π i).ker ≤ (P.π j).ker) :
    P.Growing l ↔ ∀ H : Subgroup G, H ≠ ⊥ → H.FG → Infinite (P.completionAbelianization H) :=
  ⟨fun h H hn hg => (completionAbelianization G I P l hr H).mp (h H hn hg),
    fun h H hn hg => (completionAbelianization G I P l hr H).mpr (h H hn hg)⟩

theorem cor_completion (G E I : Type u) [Group G] [DivisionRing E] (P : FiniteQuotientFamily G I)
    (l : Filter I) [l.NeBot] (hr : ∀ j, ∀ᶠ i in l, (P.π i).ker ≤ (P.π j).ker)
    (hi : ∀ H : Subgroup G, H ≠ ⊥ → H.FG → Infinite (P.completionAbelianization H)) :
    LocallyIndicable G ∧ UniqueHughesFree E G ∧
      ∀ (D : Type u) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
        ∀ (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n),
          Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) l
            (𝓝 (rowRank (A.map φ) : ℝ)) :=
  thm_A G E I l P ((cor_completion_growing P l hr).mpr hi)

theorem cor_compact (K E I : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [DivisionRing E] (P : FiniteQuotientFamily K I) (l : Filter I) [l.NeBot]
    (ho : ∀ i, IsOpen ((P.π i).ker : Set K)) (ht : (⨅ i, (P.π i).ker) = ⊥)
    (hr : ∀ j, ∀ᶠ i in l, (P.π i).ker ≤ (P.π j).ker)
    (hi : ∀ H : Subgroup K, H ≠ ⊥ → H.FG →
      Infinite (H.topologicalClosure ⧸ (commutator H.topologicalClosure).topologicalClosure)) :
    LocallyIndicable K ∧ UniqueHughesFree E K ∧
      ∀ (D : Type u) [DivisionRing D] (φ : MonoidAlgebra E K →+* D), IsHughesFree E K D φ →
        ∀ (m n : ℕ) (A : Mat (MonoidAlgebra E K) m n),
          Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) l
            (𝓝 (rowRank (A.map φ) : ℝ)) :=
  thm_A K E I l P fun H hn hg => (compactAbelianization K I P l ho ht hr H).mpr (hi H hn hg)

def restrictFamily {G K I : Type u} [Group G] [Group K] (P : FiniteQuotientFamily K I)
    (f : G →* K) : FiniteQuotientFamily G I where
  Q := P.Q
  group _ := inferInstance
  fintype _ := inferInstance
  π i := (P.π i).comp f

theorem cor_compact_images (K I G E : Type u) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [Group G] [DivisionRing E]
    (P : FiniteQuotientFamily K I) (l : Filter I) [l.NeBot]
    (ho : ∀ i, IsOpen ((P.π i).ker : Set K)) (ht : (⨅ i, (P.π i).ker) = ⊥)
    (hr : ∀ j, ∀ᶠ i in l, (P.π i).ker ≤ (P.π j).ker)
    (hs : ∀ S : Subgroup K, S ≠ ⊥ → S.FG →
      ∃ (A : Type v) (_ : CommGroup A) (_ : TopologicalSpace A) (_ : IsTopologicalGroup A)
        (_ : T2Space A) (_ : Infinite A) (q : S.topologicalClosure →* A),
        Continuous q ∧ Function.Surjective q)
    (f : G →* K) (hf : Function.Injective f) :
    (restrictFamily P f).Growing l ∧ LocallyIndicable G ∧ UniqueHughesFree E G ∧
      ∀ (D : Type u) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
        ∀ (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n),
          Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain ((P.π i).comp f)))) l
            (𝓝 (rowRank (A.map φ) : ℝ)) := by
  have hg := compactAbelianImages.{u, v} K I P l ho ht hr hs G f hf
  exact ⟨fun H hn hfg => hg H hn hfg,
    thm_A G E I l (restrictFamily P f) fun H hn hfg => hg H hn hfg⟩

theorem cor_free_pro_p (p : ℕ) [Fact p.Prime] (K I G E : Type u) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [Group G] [DivisionRing E] (A : Type v)
    [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A] (q : K →* A)
    (hq : Continuous q) (hA : B0194.IsTorsionFree A) (hF : IsFreeProP p q.ker)
    (P : FiniteQuotientFamily K I) (l : Filter I) [l.NeBot]
    (ho : ∀ i, IsOpen ((P.π i).ker : Set K)) (ht : (⨅ i, (P.π i).ker) = ⊥)
    (hr : ∀ j, ∀ᶠ i in l, (P.π i).ker ≤ (P.π j).ker) (f : G →* K)
    (hf : Function.Injective f) :
    (∀ H : Subgroup G, H ≠ ⊥ →
      Tendsto (fun i => Nat.card (Group.Abelianization (H.map ((P.π i).comp f)))) l atTop) ∧
    LocallyIndicable G ∧ UniqueHughesFree E G ∧
      ∀ (D : Type u) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
        ∀ (m n : ℕ) (B : Mat (MonoidAlgebra E G) m n),
          Tendsto (fun i => regularRank (B.map (MonoidAlgebra.mapDomain ((P.π i).comp f)))) l
            (𝓝 (rowRank (B.map φ) : ℝ)) := by
  have hg := freeProPAbelianImages.{u, v} p K I A q hq hA hF P l ho ht hr G f hf
  exact ⟨hg, thm_A G E I l (restrictFamily P f) fun H hn _ => hg H hn⟩

theorem growing_of_subsingleton {G I : Type u} [Group G] [Subsingleton G]
    (P : FiniteQuotientFamily G I) (l : Filter I) : P.Growing l :=
  fun H hH _ => absurd (Subgroup.eq_bot_of_subsingleton H) hH

end P0073
