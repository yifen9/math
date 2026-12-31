module

public import P0072.Theorems

public section

namespace P0072

open B0194 B0194.Statements Filter Topology
open scoped InnerProductSpace InnerProduct Classical

universe u v w

def subgroupOfSwap {G : Type*} [Group G] (H K : Subgroup G) :
    K.subgroupOf H ≃* H.subgroupOf K where
  toFun x := ⟨⟨x.1.1, Subgroup.mem_subgroupOf.mp x.2⟩, Subgroup.mem_subgroupOf.mpr x.1.2⟩
  invFun x := ⟨⟨x.1.1, Subgroup.mem_subgroupOf.mp x.2⟩, Subgroup.mem_subgroupOf.mpr x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem classT_subgroupClosed : SubgroupClosed ClassT.{u} := by
  intro G _ K hG
  refine hG (fun G _ => ∀ L : Subgroup G, ClassT L) ?_ ?_ ?_ ?_ K
  · intro G₁ G₂ _ _ e h L
    exact classT_isoClosed _ _ (e.symm.subgroupMap L).symm (h _)
  · intro H _ hH L Q _ hQ _ _
    exact hQ L inferInstance
  · intro G₁ _ S hS hc hp L
    refine classT_unionClosed L ((fun M : Subgroup G₁ => M.subgroupOf L) '' S) ?_ ?_ ?_
    · rw [directedOn_image]
      intro a ha b hb
      obtain ⟨c, hc', hac, hbc⟩ := hS a ha b hb
      exact ⟨c, hc', Subgroup.comap_mono hac, Subgroup.comap_mono hbc⟩
    · intro g
      obtain ⟨M, hM, hg⟩ := hc g
      exact ⟨M.subgroupOf L, ⟨M, hM, rfl⟩, Subgroup.mem_subgroupOf.mpr hg⟩
    · rintro _ ⟨M, hM, rfl⟩
      exact classT_isoClosed _ _ (subgroupOfSwap L M).symm (hp M hM _)
  · intro G₁ _ T hT L
    refine classT_treeClosed L (T.comap L.subtype) fun x => ?_
    exact classT_isoClosed _ _ ((subgroupOfSwap L (T.stab x)).symm.trans
      (MulEquiv.subgroupCongr (TreeAction.comap_stab L.subtype T x).symm)) (hT x _)

theorem lem_realization_corner : RectangularInverseRealization.{u} :=
  rectangular_inverse_realization

theorem cor_least_pair_equality {G : Type*} [Group G] {T : TreeAction G} {ρ κ ε : Type*}
    [Fintype κ] [Fintype ε] [Fintype ρ] {row : ρ → T.V} {loc : κ → T.V}
    {edge : ε → T.V × T.V} {M : L2 ((κ ⊕ ε) × G) →L[ℂ] L2 (ρ × G)}
    {D : Submodule ℂ (L2 ((κ ⊕ ε) × G))} {Y : Submodule ℂ (L2 (ρ × G))}
    (hM : T.IsIncidenceOperator row loc edge M) (h : T.IsAdmissiblePair row edge M D Y)
    (heq : vnDim M.range = (Fintype.card (κ ⊕ ε) : ℝ) - vnDim D + vnDim Y) :
    M.ker ≤ D ∧
      Y = (D.map (M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G))).topologicalClosure := by
  have hk : M.ker ≤ D := (le_cutDomain edge M.ker).trans ((hM.rank_le_and_eq h).2 heq).1
  have hd := (TreeAction.isInvariantSpace_iff D).mp h.1
  have hy := (TreeAction.isInvariantSpace_iff Y).mp h.2.1
  have ha := vnDim_range_add_vnDim_ker M hM.commutes
  have hb := vnDim_map_add_vnDim_ker_inf M hM.commutes D hd.1 hd.2
  rw [inf_eq_left.mpr hk] at hb
  have hmap : D.map (M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G)) ≤ Y := by
    rintro _ ⟨x, hx, rfl⟩
    exact h.2.2.2.2.2 x hx
  have hi : IsRightInvariant (D.map (M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G))) := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨rightTranslate g x, hd.2 g x hx, hM.commutes g x⟩
  let A : InvariantSubspace ρ G :=
    ⟨(D.map (M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G))).topologicalClosure,
      Submodule.isClosed_topologicalClosure _, hi.closure⟩
  let B : InvariantSubspace ρ G := ⟨Y, hy⟩
  have hab : A = B := by
    refine InvariantSubspace.eq_of_le_of_dim_le A B
      (show A.1 ≤ B.1 from Submodule.topologicalClosure_minimal _ hmap hy.1) ?_
    rw [InvariantSubspace.dim, InvariantSubspace.dim]
    change vnDim Y ≤
      vnDim (D.map (M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G))).topologicalClosure
    rw [vnDim_closure]
    linarith
  exact ⟨hk, (congrArg Subtype.val hab).symm⟩

theorem cor_selection_difference {ι G : Type*} [Group G] [Fintype ι] (k : Subfield ℂ)
    (W : InvariantSubspace ι G) (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ Finset.range n,
        InvariantSubspace.dim (PPSubspaceOver.selection k W ((j : ℝ) / n))) / n -
      (∑ j ∈ Finset.range n,
        InvariantSubspace.dim (PPSubspaceOver.selection k W (((j + 1 : ℕ) : ℝ) / n))) / n =
      (InvariantSubspace.dim (PPSubspaceOver.selection k W 0) -
        InvariantSubspace.dim (PPSubspaceOver.selection k W 1)) / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he := Finset.sum_range_sub'
    (fun j : ℕ => InvariantSubspace.dim (PPSubspaceOver.selection k W ((j : ℝ) / n))) n
  rw [Finset.sum_sub_distrib] at he
  simp only [Nat.cast_zero, zero_div, div_self hn'] at he
  rw [← sub_div, he]

section Cyclic

open MonoidAlgebra SylvesterRank

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U)
  {H : Subgroup G} (χ : H →* Multiplicative ℤ)

theorem cyclicPosition_shift (N : ℕ) (lo d : ℤ) (t : ℕ) (h0 : lo ≤ d)
    (h1 : d - lo + t ≤ N) :
    (((cyclicIndex N).symm (cyclicExponent N (Multiplicative.ofAdd d) *
      cyclicExponent N (Multiplicative.ofAdd (-lo + (t : ℤ))))).val : ℤ) = d - lo + t := by
  let i : Fin (N + 1) := ⟨(d - lo + t).toNat, by omega⟩
  have he : cyclicExponent N (Multiplicative.ofAdd d) *
      cyclicExponent N (Multiplicative.ofAdd (-lo + (t : ℤ))) = cyclicIndex N i := by
    rw [← map_mul, ← ofAdd_add, cyclicIndex_eq,
      show (i.val : ℤ) = d + (-lo + t) by dsimp [i]; omega]
  rw [he, Equiv.symm_apply_apply]
  dsimp [i]
  omega

theorem rank_cyclicHom_lower_shift (T : Finset H) {m n : ℕ} (A : H → Mat E m n)
    (N D k : ℕ) (lo : ℤ) (hT : ∀ g ∈ T, lo ≤ (χ g).toAdd ∧ (χ g).toAdd ≤ lo + D)
    (hk : k + D ≤ N + 1) :
    k * p.rank ((subgroupSum T A).map φ) ≤
      p.rankOf (flatten ((groupMatrix A T).map (cyclicHom φ χ (cyclicExponent N)))) := by
  let Z := Multiplicative (ZMod (N + 1))
  let M := flatten ((groupMatrix A T).map (cyclicHom φ χ (cyclicExponent N)))
  let v (z : Z) : ℤ := ((cyclicIndex N).symm z).val
  let y (t : ℕ) := cyclicExponent N (Multiplicative.ofAdd (-lo + (t : ℤ)))
  let B : Matrix (Fin m × Z) (Fin m × Z) U :=
    fun i j => if i.1 = j.1 ∧ v j.2 ≤ v i.2 then 1 else 0
  let D' : Matrix (Fin m) (Fin m × Z) U := fun i j => if i = j.1 then 1 else 0
  rw [← p.rankOf_fin]
  refine (p.rankOf_columnDifference M B D' _ k (fun j t => (j, y t)) ?_ ?_).trans
    (p.rankOf_columns_le M _)
  · intro i j t _
    unfold M
    rw [mul_flatten_cyclicHom]
    simp [D', ite_mul, subgroupSum]
  · rintro ⟨i, z⟩ j t ht
    unfold M
    rw [mul_flatten_cyclicHom, mul_flatten_cyclicHom]
    simp only [flatten, Matrix.map_apply, groupMatrix, map_sum, Matrix.sum_apply,
      cyclicHom_single, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hv (s : ℕ) (hs : s < k) :
        v (cyclicExponent N (χ g) * y s) = (χ g).toAdd - lo + s :=
      cyclicPosition_shift N lo (χ g).toAdd s (hT g hg).1 (by have := (hT g hg).2; omega)
    have hi : Function.Injective v := fun _ _ he =>
      (cyclicIndex N).symm.injective (Fin.ext (Int.ofNat_injective he))
    rw [← hi.eq_iff]
    simp only [B, hv _ (show t < k by omega), hv _ ht, ite_mul, zero_mul, one_mul]
    by_cases h : (χ g).toAdd - lo + t = v z
    · simp [h, show ¬ (χ g).toAdd - lo + ((t : ℤ) + 1) ≤ v z by omega]
    rcases lt_or_gt_of_ne h with h' | h'
    · simp [h, h'.le, show (χ g).toAdd - lo + ((t : ℤ) + 1) ≤ v z by omega]
    · simp [h, h'.not_ge, show ¬ (χ g).toAdd - lo + ((t : ℤ) + 1) ≤ v z by omega]

theorem cor_cyclic_spread (T : Finset H) {m n : ℕ} (A : H → Mat E m n) (N D : ℕ) (lo : ℤ)
    (hT : ∀ g ∈ T, lo ≤ (χ g).toAdd ∧ (χ g).toAdd ≤ lo + D) (hD : D ≤ N + 1) :
    let a := p.rank ((subgroupSum T A).map φ)
    a - D * a / (↑(N + 1 : ℕ) : ℝ) ≤
      (cyclicRank φ p χ (cyclicExponent N)).rank (groupMatrix A T) := by
  let a := p.rank ((subgroupSum T A).map φ)
  have he : Fintype.card (Multiplicative (ZMod (N + 1))) = N + 1 :=
    (Fintype.card_congr (cyclicIndex N).symm).trans (Fintype.card_fin _)
  have hl := rank_cyclicHom_lower_shift φ p χ T A N D (N + 1 - D) lo hT (by omega)
  rw [Nat.cast_sub hD] at hl
  change a - _ ≤ p.rankOf (flatten ((groupMatrix A T).map (cyclicHom φ χ (cyclicExponent N)))) /
    Fintype.card (Multiplicative (ZMod (N + 1)))
  rw [he, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  dsimp only [a]
  linarith

end Cyclic

section Compression

variable {G : Type*} [Group G] {H : Subgroup G} (c : G ⧸ H → G)
  (hc : ∀ x, ((c x : G) : G ⧸ H) = x)

theorem cosetExtend_convolve_compress {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n)
    (S : Finset G) (hS : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S) (P : Finset (G ⧸ H))
    (u : L2 ((P × Fin n) × H)) :
    cosetExtend c hc (cosetProducts H S P) (Fin m) (convolveCLM (compress c hc A S P) u) =
      convolveCLM A (cosetExtend c hc P (Fin n) u) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, g⟩ := p
  by_cases hg : (g : G ⧸ H) ∈ cosetProducts H S P
  · rw [cosetExtend_apply_of_mem c hc (cosetProducts H S P) (Fin m) _ i g hg rfl,
      convolveCLM_apply, convolveCLM_apply, convolve_compress]
    show convolve A _ (i, c (g : G ⧸ H) * ((c (g : G ⧸ H))⁻¹ * g)) = convolve A _ (i, g)
    rw [mul_inv_cancel_left]
  · rw [cosetExtend_apply_of_not_mem c hc (cosetProducts H S P) (Fin m) _ i g hg,
      convolveCLM_apply, convolve_eq_sum_lmul]
    refine (Finset.sum_eq_zero fun j _ => lmul_eq_zero_of _ _ _ fun s hs => ?_).symm
    refine cosetExtend_apply_of_not_mem c hc P (Fin n) u j _ fun hP => hg ?_
    have h1 : s • ((s⁻¹ * g : G) : G ⧸ H) = (g : G ⧸ H) := by
      rw [← mk_smul, mul_inv_cancel_left]
    rw [← h1]
    exact mem_cosetProducts (hS i j s hs) hP

theorem compress_adjoint_restrict {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G)
    (hS : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S) (P : Finset (G ⧸ H))
    (w : L2 (Fin m × G)) (hw : ContinuousLinearMap.adjoint (convolveCLM A) w = 0) :
    ContinuousLinearMap.adjoint (convolveCLM (compress c hc A S P))
      (cosetRestrict c hc (cosetProducts H S P) (Fin m) w) = 0 := by
  refine ext_inner_right ℂ fun u => ?_
  rw [ContinuousLinearMap.adjoint_inner_left,
    ← adjoint_cosetExtend c hc (cosetProducts H S P) (Fin m),
    ContinuousLinearMap.adjoint_inner_left, cosetExtend_convolve_compress c hc A S hS P u,
    ← ContinuousLinearMap.adjoint_inner_left (convolveCLM A), hw, inner_zero_left,
    inner_zero_left]

theorem vnDim_ker_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ (MonoidAlgebra ℂ G)) :
    vnDim (ContinuousLinearMap.adjoint (convolveCLM M)).ker = Fintype.card ι - vnRank M := by
  have h1 := vnDim_orthogonal (ContinuousLinearMap.adjoint (convolveCLM M)).ker
  have hK : ((convolveCLM M).range).topologicalClosure =
      ((ContinuousLinearMap.adjoint (convolveCLM M)).ker)ᗮ := by
    rw [ContinuousLinearMap.orthogonal_ker, ContinuousLinearMap.adjoint_adjoint]
  rw [← hK, vnDim_closure, ← opRange_eq_range, ← vnRank_eq_vnDim] at h1
  linarith

theorem compress_rank_le {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G)
    (hS : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S) (P : Finset (G ⧸ H)) :
    vnRank (compress c hc A S P) ≤ (cosetProducts H S P).card * vnRank A := by
  have hWc := (ContinuousLinearMap.adjoint (convolveCLM A)).isClosed_ker
  have hZc := (ContinuousLinearMap.adjoint (convolveCLM (compress c hc A S P))).isClosed_ker
  have : CompleteSpace (ContinuousLinearMap.adjoint (convolveCLM A)).ker :=
    hWc.completeSpace_coe
  have hZ (v : L2 ((cosetProducts H S P × Fin m) × H)) :
      cosetRestrict c hc (cosetProducts H S P) (Fin m)
        ((ContinuousLinearMap.adjoint (convolveCLM A)).ker.starProjection
          (cosetExtend c hc (cosetProducts H S P) (Fin m) v)) ∈
        (ContinuousLinearMap.adjoint (convolveCLM (compress c hc A S P))).ker := by
    have hw := (ContinuousLinearMap.adjoint (convolveCLM A)).ker.starProjection_apply_mem
      (cosetExtend c hc (cosetProducts H S P) (Fin m) v)
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw ⊢
    exact compress_adjoint_restrict c hc A S hS P _ hw
  have hle := card_mul_vnDim_le_vnDim c hc (cosetProducts H S P) (Fin m)
    (ContinuousLinearMap.adjoint (convolveCLM A)).ker hWc
    (fun h v hv => mem_ker_rightTranslate (convolveCLM_commutes A).adjoint h hv)
    (ContinuousLinearMap.adjoint (convolveCLM (compress c hc A S P))).ker hZc hZ
  rw [vnDim_ker_adjoint, vnDim_ker_adjoint, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_fin, Nat.cast_mul, mul_sub] at hle
  linarith

theorem cor_compress_bounds {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G)
    (hS : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S) (P : Finset (G ⧸ H)) :
    (P.card : ℝ) * vnRank A ≤ vnRank (compress c hc A S P) ∧
      vnRank (compress c hc A S P) ≤
        min ((cosetProducts H S P).card * vnRank A) (n * P.card) := by
  have hC : vnRank (compress c hc A S P) +
      vnDim (convolveCLM (compress c hc A S P)).ker = P.card * n := by
    rw [vnRank_eq_vnDim, opRange_eq_range,
      vnDim_range_add_vnDim_ker _ (convolveCLM_commutes _), Fintype.card_prod,
      Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
  have h0 := vnDim_nonneg (convolveCLM (compress c hc A S P)).ker
  refine ⟨(compress_vnRank_bounds c hc A S hS P).1,
    le_min (compress_rank_le c hc A S hS P) ?_⟩
  linarith

end Compression

section LocalDenominators

open InvariantSubspace PPSubspaceOver

theorem centerRank_incidence_local {G : Type u} [Group G] {T : TreeAction G} {k : Subfield ℂ}
    {ρ ε : Type u} {κ : Type} [Fintype ρ] [Fintype ε] [Fintype κ] {row : ρ → T.V}
    {loc : κ → T.V} {edge : ε → T.V × T.V} {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)}
    (hm : IsIncidence T row loc edge M) (hk : ∀ i j g, (M i j).coeff g ∈ k)
    (hs : ∀ x y, T.graph.Adj x y → SelectionPreservedOver k ((T.stab y).subgroupOf (T.stab x)))
    (hd : ∀ v, ∃ e, 0 < e ∧ RankDenominator (T.stab v) e)
    (hv : ∀ v, CenterValuedAtiyah k (T.stab v)) : centerRank M ∈ centerTraceGroup k G := by
  choose e he hr using hd
  let d := (∏ j : κ, e (loc j)) * (∏ j : ε, e (edge j).1) * ∏ i : ρ, e (row i)
  have hp : 0 < d := Nat.mul_pos (Nat.mul_pos (Finset.prod_pos fun j _ => he _)
    (Finset.prod_pos fun j _ => he _)) (Finset.prod_pos fun i _ => he _)
  have hl (j : κ) : RankDenominator (T.stab (loc j)) d :=
    (hr _).of_dvd (Dvd.dvd.mul_right (Dvd.dvd.mul_right
      (Finset.dvd_prod_of_mem (fun j : κ => e (loc j)) (Finset.mem_univ j)) _) _)
  have hl' (j : ε) : RankDenominator (T.stab (edge j).1) d :=
    (hr _).of_dvd (Dvd.dvd.mul_right (Dvd.dvd.mul_left
      (Finset.dvd_prod_of_mem (fun j : ε => e (edge j).1) (Finset.mem_univ j)) _) _)
  have hl'' (i : ρ) : RankDenominator (T.stab (row i)) d :=
    (hr _).of_dvd (Dvd.dvd.mul_left
      (Finset.dvd_prod_of_mem (fun i : ρ => e (row i)) (Finset.mem_univ i)) _)
  let C := OrbitCoordinates.ofLabel G (T.position loc edge)
  let R := OrbitCoordinates.ofLabel G row
  have ho := hm.isIncidenceOperator
  refine C.centerRank_mem_of_selection R hk ?_ hp ?_ ?_ ?_ (fun b => hv (R.r b))
    ho.respectsStabilizers (ho.attainsMinimum C R)
  · intro a b u hu hn X t
    have he := ho.incidentPosition_of_block C R a b u hn
    rcases TreeAction.inclusion_range_of_incidentPosition C R a b u hu he with ht | ⟨w, hw, ht⟩
    · exact selection_surjective (C.inclusion_injective a u hu) (MonoidHom.range_eq_top.mp ht)
        k X t
    exact hs _ w hw _ _ (C.inclusion_injective a u hu) ht _ X t
  · intro a
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
    unfold OrbitCoordinates.H
    rw [show C.r a = _ from hi]
    rcases i with j | j
    · have hx : MulAction.stabilizer G (T.position loc edge (Sum.inl j)) ≤ T.stab (loc j) :=
        fun _ hg => TreeAction.Position.vertex.inj (T := T) hg
      exact (hl j).comap _ (Subgroup.inclusion_injective hx)
    · have hx : MulAction.stabilizer G (T.position loc edge (Sum.inr j)) ≤ T.stab (edge j).1 :=
        fun g hg => (TreeAction.fixes_endpoints (T := T) (hm.1 j) (g := g) hg).1
      exact (hl' j).comap _ (Subgroup.inclusion_injective hx)
  · intro b
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) row b
    unfold OrbitCoordinates.H
    rw [show R.r b = _ from hi]
    exact hl'' i
  · intro a
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
    unfold OrbitCoordinates.H
    rw [show C.r a = _ from hi]
    rcases i with j | j
    · exact ⟨T.stab (loc j), fun _ hg => TreeAction.Position.vertex.inj (T := T) hg, hv (loc j)⟩
    exact ⟨T.stab (edge j).1, fun g hg =>
      (TreeAction.fixes_endpoints (T := T) (hm.1 j) (g := g) hg).1, hv (edge j).1⟩

theorem cor_tree_center_local {G : Type u} [Group G] {k : Subfield ℂ} {T : TreeAction G}
    (hs : ∀ x y, T.graph.Adj x y → SelectionPreservedOver k ((T.stab y).subgroupOf (T.stab x)))
    (hd : ∀ v, ∃ e, 0 < e ∧ RankDenominator (T.stab v) e)
    (hv : ∀ v, CenterValuedAtiyah k (T.stab v)) : CenterValuedAtiyah k G := by
  rw [centerValuedAtiyah_iff]
  intro m n A
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  let M := A.map (toComplexHom k G)
  obtain ⟨L, he, _⟩ := linearMatrix_over T o A
  have hk (i j g) : (linearMatrix T o M i j).coeff g ∈ k := by
    rw [← show L.map (toComplexHom k G) = linearMatrix T o M from he]
    change (toComplex k (L i j)).coeff g ∈ k
    rw [coeff_toComplex]
    exact Subtype.property _
  have h := centerRank_incidence_local (isIncidence_linearMatrix T o M) hk hs hd hv
  rw [centerRank_linearMatrix] at h
  change centerRank M ∈ centerTraceGroup k G
  simpa only [add_sub_cancel_right] using (centerTraceGroup k G).sub_mem h
    ((centerTraceGroup k G).nsmul_mem (centerTrace_one_mem k) (Fintype.card (LinearAux T o M)))

end LocalDenominators

section Models

open MonoidAlgebra

universe z

theorem biset_converges_iff_classQ {F : Type v} {G H : Type w} [Group F] [Group G] [Group H]
    {I : Type*} {q : F →* G} {X : I → Biset.{z} F} {l : Filter I}
    (h : Biset.Approximates q X l) (hh : ClassQ H) (f : G →* H) (hi : IntegralRanks f.ker) :
    Biset.Converges q X l ↔ Biset.Converges (q.comp (f.ker.comap q).subtype)
      (fun j => (X j).restrict (f.ker.comap q).subtype) l := by
  refine ⟨fun hc => hc.restrict _, fun hc m n A => ?_⟩
  let g := f.comp q.range.subtype
  have hg : IntegralRanks g.ker := hi.comap_subtype q.range
  have ht := (hh.integralTransfersOver _ _ _ (IntegralExtension.ker g hg)).2
  have he : Biset.Converges q.rangeRestrict X l := by
    apply (h.rangeRestrict.converges_iff q.rangeRestrict_surjective ht).mpr
    intro m n B
    rw [mapDomain_comp_subtype, vnRank_rangeRestrict, ← mapDomain_comp_subtype]
    exact hc m n B
  rw [← vnRank_rangeRestrict]
  exact he m n A

theorem cor_actions_restriction_classQ {F I : Type*} [Group F]
    {X : I → CommutingActions.{z} F} {l : Filter I} {G H : Type w} [Group G] [Group H]
    {q : F →* G} (h : CommutingActions.Approximates q X l) (hh : ClassQ H) (f : G →* H)
    (hi : IntegralRanks f.ker) :
    CommutingActions.Converges q X l ↔ CommutingActions.Converges
      (q.comp (f.ker.comap q).subtype) (fun j => (X j).restrict (f.ker.comap q).subtype) l := by
  rw [CommutingActions.converges_iff, CommutingActions.converges_iff]
  exact biset_converges_iff_classQ h.biset hh f hi

theorem cor_tracial_restriction_classQ {F : Type*} [Group F] {G H : Type u} [Group G] [Group H]
    {I : Type*} {q : F →* G} {Y : I → TracialRepresentation.{z} F} {l : Filter I}
    (h : TracialRepresentation.Approximates q Y l) (hh : ClassQ H) (f : G →* H)
    (hi : IntegralRanks f.ker) :
    TracialRepresentation.Converges q Y l ↔ TracialRepresentation.Converges
      (q.comp (f.ker.comap q).subtype) (fun j => (Y j).restrict (f.ker.comap q).subtype) l := by
  refine ⟨fun hc => hc.restrict _, fun hc m n A => ?_⟩
  let g := f.comp q.range.subtype
  have hg : IntegralRanks g.ker := hi.comap_subtype q.range
  have ht := (hh.integralTransfersOver _ _ _ (IntegralExtension.ker g hg)).2
  rw [← vnRank_rangeRestrict, Filter.tendsto_iff_ultrafilter]
  intro ω hw
  obtain ⟨r, hd, hr⟩ := h.rangeRestrict.limit_rank q.rangeRestrict_surjective hw
  suffices AgreesOnSubgroup r g.ker by
    rw [← ht.rank_eq r hd this]
    exact hr m n A
  intro a b B
  let i := comapInclusion q.rangeRestrict g.ker
  obtain ⟨D, rfl⟩ := SylvesterRank.lift_matrix (mapDomainRingHom ℂ i)
    (mapDomainRingHom_surjective (comapInclusion_surjective q.rangeRestrict_surjective g.ker)) B
  have hd' (Z : Mat (MonoidAlgebra ℂ (f.ker.comap q)) a b) :
      Tendsto (fun j => (Y j).rank (Z.map (mapDomain (f.ker.comap q).subtype))) ω
        (𝓝 (vnRank (Z.map (mapDomain (q.rangeRestrict.comp (f.ker.comap q).subtype))))) := by
    have hc' := (hc a b Z).mono_left hw
    simp only [TracialRepresentation.restrict_rank] at hc'
    rw [mapDomain_comp_subtype, vnRank_rangeRestrict, ← mapDomain_comp_subtype]
    exact hc'
  have he := hr a b (D.map (mapDomain (g.ker.comap q.rangeRestrict).subtype))
  change r.rank ((D.map (mapDomain i)).map (mapDomain g.ker.subtype)) = vnRank _
  rw [← vnRank_map_hom g.ker.subtype_injective (D.map _)]
  change _ = vnRank ((D.map (mapDomain i)).map (mapDomain g.ker.subtype))
  rw [mapDomain_comp_matrix]
  rw [mapDomain_comp_matrix] at he
  exact tendsto_nhds_unique he (hd' D)

end Models

end P0072
