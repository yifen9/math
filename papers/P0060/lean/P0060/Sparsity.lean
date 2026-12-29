module

public import P0060.Basic

public section

namespace P0060

open B0174 Matrix Module B0038 Polynomial B0174.Statements

universe u

open Finset in
theorem xStep_count (t' : Monomial) :
    (univ.filter fun t : Monomial => (xStep t).map Prod.fst = some t').card ≤ 4 := by
  cases t' <;> decide

open Finset in
theorem yStep_count (t' : Monomial) :
    (univ.filter fun t : Monomial => (yStep t).map Prod.fst = some t').card ≤ 4 := by
  cases t' <;> decide

section Generic

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem card_col_one_add_pmat_le (f : ι → Option ι) (j : ι) :
    (univ.filter fun i => (1 + pmat ℤ f) i j ≠ 0).card ≤ 2 := by
  have hsub : (univ.filter fun i => (1 + pmat ℤ f) i j ≠ 0) ⊆
      insert j (univ.filter fun i => f j = some i) := by
    intro i hi
    rw [mem_filter] at hi
    rcases one_add_pmat_ne_zero f i j hi.2 with rfl | h'
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h'⟩)
  have hone : (univ.filter fun i => f j = some i).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    exact Option.some.inj (ha.2.symm.trans hb.2)
  calc _ ≤ (insert j (univ.filter fun i => f j = some i)).card := card_le_card hsub
    _ ≤ (univ.filter fun i => f j = some i).card + 1 := card_insert_le _ _
    _ ≤ 2 := by omega

theorem card_col_pmatInverse_le (f : ι → Option ι) (deg : ι → ℕ)
    (hdeg : ∀ j i, f j = some i → deg i = deg j + 1) (D : ℕ) (hD : ∀ j, deg j ≤ D) (j : ι) :
    (univ.filter fun i => pmatInverse f D i j ≠ 0).card ≤ D + 1 := by
  refine le_trans (card_le_card_of_injOn deg (t := range (D + 1)) (fun i _ => ?_)
    (fun i hi i' hi' hl => ?_)) (by rw [card_range])
  · rw [mem_coe, mem_range]
    exact Nat.lt_succ_of_le (hD i)
  · rw [mem_coe, mem_filter] at hi hi'
    obtain ⟨k, hk⟩ := pmatInverse_ne_zero f deg hdeg D hD i j hi.2
    obtain ⟨k', hk'⟩ := pmatInverse_ne_zero f deg hdeg D hD i' j hi'.2
    have e1 := iteratePartial_deg f deg hdeg k j i hk
    have e2 := iteratePartial_deg f deg hdeg k' j i' hk'
    have hkk : k = k' := by
      have hl' : deg i = deg i' := hl
      omega
    subst hkk
    rw [hk] at hk'
    exact Option.some.inj hk'

end Generic

section Graded

open Finset

variable {p : ℕ} [Fact p.Prime] {s h e : ℕ} [NeZero s]

omit [NeZero s] in
theorem gradedMap_label {step : Monomial → Option (Monomial × Fin 5)}
    {β : Fin 5 → (Fin s × Fin (planeCard p)) → Option (Fin s × Fin (planeCard p))}
    (j i : gradedIndexType p s e) (hj : gradedMap step β j = some i) :
    (step (gradedLabel j)).map Prod.fst = some (gradedLabel i) := by
  rcases j with ⟨t, v⟩ | k
  · simp only [gradedMap] at hj
    simp only [gradedLabel]
    cases hs : step t with
    | none => simp [hs] at hj
    | some c =>
      cases hb : β c.2 v with
      | none => simp [hs, hb] at hj
      | some w =>
        simp [hs, hb] at hj
        subst hj
        simp
  · simp [gradedMap] at hj

theorem card_row_one_add_pmat_le (step : Monomial → Option (Monomial × Fin 5))
    (hstep : ∀ t t' b, step t = some (t', b) → t'.deg = t.deg + 1)
    (hcount : ∀ t' : Monomial,
      (univ.filter fun t : Monomial => (step t).map Prod.fst = some t').card ≤ 4)
    (i : gradedIndexType p s e) :
    (univ.filter fun j => (1 + pmat ℤ (gradedMap step (baseMap p s h))) i j ≠ 0).card ≤ 5 := by
  have hβ := baseMap_injective (p := p) (s := s) (h := h)
  have hsub : (univ.filter fun j => (1 + pmat ℤ (gradedMap step (baseMap p s h))) i j ≠ 0) ⊆
      insert i (univ.filter fun j => gradedMap step (baseMap p s h) j = some i) := by
    intro j hj
    rw [mem_filter] at hj
    rcases one_add_pmat_ne_zero _ i j hj.2 with rfl | h'
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h'⟩)
  have hpre : (univ.filter fun j => gradedMap step (baseMap p s h) j = some i).card ≤ 4 := by
    refine le_trans (card_le_card_of_injOn gradedLabel (fun j hj => ?_)
      (fun j hj j' hj' hl => ?_)) (hcount (gradedLabel i))
    · rw [mem_coe, mem_filter] at hj ⊢
      exact ⟨mem_univ _, gradedMap_label j i hj.2⟩
    · rw [mem_coe, mem_filter] at hj hj'
      exact gradedLabel_injOn_descendants step (baseMap p s h) hstep hβ i j j' 1 1
        (by rw [iteratePartial_one]; exact hj.2) (by rw [iteratePartial_one]; exact hj'.2) hl
  calc _ ≤ (insert i (univ.filter fun j => gradedMap step (baseMap p s h) j = some i)).card :=
        card_le_card hsub
    _ ≤ (univ.filter fun j => gradedMap step (baseMap p s h) j = some i).card + 1 :=
        card_insert_le _ _
    _ ≤ 5 := by omega

end Graded

theorem cor_integerSparse (δ : ℝ) (hδ : 0 < δ) (K : ℕ)
    (hK : 44 * (2 * (⌈1 / δ⌉₊ + 4)) * (129600 * (2 * (⌈1 / δ⌉₊ + 4))) ≤ K) :
    ∃ T X Y : Matrix (Fin K) (Fin K) ℤ,
    (∃ σ : Equiv.Perm (Fin K), T = σ.permMatrix ℤ) ∧
    (∀ i j, X i j = 0 ∨ X i j = 1) ∧ (∀ i j, Y i j = 0 ∨ Y i j = 1) ∧
    (X - 1) ^ 5 = 0 ∧ (Y - 1) ^ 5 = 0 ∧
    (∀ Z ∈ ({T, X, Y, T⁻¹, X⁻¹, Y⁻¹} : Set (Matrix (Fin K) (Fin K) ℤ)),
      Z.IsTotallyUnimodular ∧
      (∀ i, (Finset.univ.filter fun j => Z i j ≠ 0).card ≤ 11) ∧
      (∀ j, (Finset.univ.filter fun i => Z i j ≠ 0).card ≤ 11)) ∧
    X * Y = Y * X ∧ T * Y = Y * T ∧ ((T * X - X * T).rank : ℝ) ≤ δ * K ∧
    (∀ i, (Finset.univ.filter fun j => X i j ≠ 0).card ≤ 5) ∧
    (∀ j, (Finset.univ.filter fun i => X i j ≠ 0).card ≤ 2) ∧
    (∀ i, (Finset.univ.filter fun j => Y i j ≠ 0).card ≤ 5) ∧
    (∀ j, (Finset.univ.filter fun i => Y i j ≠ 0).card ≤ 2) ∧
    (∀ i, (Finset.univ.filter fun j => X⁻¹ i j ≠ 0).card ≤ 11) ∧
    (∀ j, (Finset.univ.filter fun i => X⁻¹ i j ≠ 0).card ≤ 5) ∧
    (∀ i, (Finset.univ.filter fun j => Y⁻¹ i j ≠ 0).card ≤ 11) ∧
    (∀ j, (Finset.univ.filter fun i => Y⁻¹ i j ≠ 0).card ≤ 5) ∧
    ∀ (F : Type u) [Field F] [CharZero F] (N' : ℕ) (T' X' Y' : Matrix (Fin N') (Fin N') F),
      T' * X' = X' * T' → T' * Y' = Y' * T' →
        (K : ℝ) / (31 * 10 ^ 16) ≤ max (padDist (T.map (Int.castRingHom F)) T')
          (max (padDist (X.map (Int.castRingHom F)) X')
            (padDist (Y.map (Int.castRingHom F)) Y')) := by
  set c := ⌈1 / δ⌉₊ with hc
  set h := c + 4 with hhdef
  set s := 2 * h with hsdef
  have hs8 : 8 ≤ s := by omega
  have : NeZero s := ⟨by omega⟩
  have hsδ : (2 : ℝ) ≤ s * δ := by
    have hc1 : 1 / δ ≤ (c : ℝ) := Nat.le_ceil _
    have hsR : (s : ℝ) = 2 * ((c : ℝ) + 4) := by rw [hsdef, hhdef]; push_cast; ring
    rw [hsR]
    have : (1 : ℝ) ≤ c * δ := by
      rw [div_le_iff₀ hδ] at hc1
      linarith
    nlinarith
  obtain ⟨p, hp, hK1, hK2, hm32⟩ := exists_prime_parameters s K hs8 hK
  have := Fact.mk hp
  have hmdef : planeCard p = p ^ 2 + p + 1 := card_projPlane p
  rw [← hmdef] at hK1 hK2 hm32
  set e := K - 11 * s * planeCard p with he
  have hcard : Fintype.card (gradedIndexType p s e) = K := by
    rw [card_gradedIndexType, he]
    exact Nat.add_sub_cancel' (by nlinarith)
  set ω : Fin K ≃ gradedIndexType p s e := (Fintype.equivFinOfCardEq hcard).symm with hω
  have hR : ∀ A : Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ,
      A.submatrix ω ω = Matrix.reindexAlgEquiv ℤ ℤ ω.symm A := fun A => rfl
  have hinv : ∀ A : Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ,
      (A.submatrix ω ω)⁻¹ = A⁻¹.submatrix ω ω := fun A => inv_submatrix_equiv A ω ω
  have hgen : ∀ W ∈ ({intT p s e, intX p s h e, intY p s h e, (intT p s e)⁻¹, (intX p s h e)⁻¹,
      (intY p s h e)⁻¹} : Set (Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ)),
      (W.submatrix ω ω).IsTotallyUnimodular ∧
      (∀ i, (Finset.univ.filter fun j => W.submatrix ω ω i j ≠ 0).card ≤ 11) ∧
      (∀ j, (Finset.univ.filter fun i => W.submatrix ω ω i j ≠ 0).card ≤ 11) := by
    intro W hW
    obtain ⟨htu, hr, hcol⟩ := intTriple_unimodular_counts W hW
    exact ⟨htu.submatrix ω ω, fun i => (card_filter_submatrix_row ω W i).trans_le (hr _),
      fun j => (card_filter_submatrix_col ω W j).trans_le (hcol _)⟩
  refine ⟨(intT p s e).submatrix ω ω, (intX p s h e).submatrix ω ω,
    (intY p s h e).submatrix ω ω, ?_, fun i j => intX_entries (ω i) (ω j),
    fun i j => intY_entries (ω i) (ω j), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · refine ⟨ω.trans ((cyclicShift p s e).symm.trans ω.symm), ?_⟩
    ext i j
    simp only [submatrix_apply, intT, pmat_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Equiv.trans_apply, Option.some.injEq]
    refine if_congr ⟨fun hij => ?_, fun hij => ?_⟩ rfl rfl
    · rw [← hij]
      simp
    · rw [← hij]
      simp
  · rw [hR, ← map_one (Matrix.reindexAlgEquiv ℤ ℤ ω.symm), ← map_sub, ← map_pow,
      intX_sub_one_pow, map_zero]
  · rw [hR, ← map_one (Matrix.reindexAlgEquiv ℤ ℤ ω.symm), ← map_sub, ← map_pow,
      intY_sub_one_pow, map_zero]
  · intro Z hZ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hgen _ (by simp)
    · exact hgen _ (by simp)
    · exact hgen _ (by simp)
    · rw [hinv]
      exact hgen _ (by simp)
    · rw [hinv]
      exact hgen _ (by simp)
    · rw [hinv]
      exact hgen _ (by simp)
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, intX_mul_intY]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, intT_mul_intY]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv]
    have hsub : ((intT p s e * intX p s h e).submatrix ω ω -
        (intX p s h e * intT p s e).submatrix ω ω) =
        (intT p s e * intX p s h e - intX p s h e * intT p s e).submatrix ω ω := rfl
    rw [hsub, rank_submatrix]
    have hrk := rank_intT_commutator_le (p := p) (s := s) (e := e) (h := h) rfl (by omega)
    have hrkR : ((intT p s e * intX p s h e - intX p s h e * intT p s e).rank : ℝ) ≤
        2 * planeCard p := by exact_mod_cast hrk
    have hK1R : (22 * s * planeCard p : ℝ) ≤ K := by exact_mod_cast hK1
    have hm0 : (0 : ℝ) ≤ planeCard p := Nat.cast_nonneg _
    nlinarith
  · intro i
    exact (card_filter_submatrix_row ω _ i).trans_le
      (card_row_one_add_pmat_le xStep (fun t t' b hs => xStep_deg hs) xStep_count (ω i))
  · intro j
    exact (card_filter_submatrix_col ω _ j).trans_le (card_col_one_add_pmat_le _ (ω j))
  · intro i
    exact (card_filter_submatrix_row ω _ i).trans_le
      (card_row_one_add_pmat_le yStep (fun t t' b hs => yStep_deg hs) yStep_count (ω i))
  · intro j
    exact (card_filter_submatrix_col ω _ j).trans_le (card_col_one_add_pmat_le _ (ω j))
  · intro i
    rw [hinv]
    exact (hgen _ (by simp)).2.1 i
  · intro j
    rw [hinv, inv_intX]
    exact (card_filter_submatrix_col ω _ j).trans_le
      (card_col_pmatInverse_le _ totalDeg xMap_deg 4 totalDeg_le (ω j))
  · intro i
    rw [hinv]
    exact (hgen _ (by simp)).2.1 i
  · intro j
    rw [hinv, inv_intY]
    exact (card_filter_submatrix_col ω _ j).trans_le
      (card_col_pmatInverse_le _ totalDeg yMap_deg 4 totalDeg_le (ω j))
  · intro F _ _ N' T' X' Y' hTX hTY
    have hNM : K ≤ max K N' := le_max_left _ _
    have hN'M : N' ≤ max K N' := le_max_right _ _
    unfold padDist
    generalize max K N' = M at hNM hN'M ⊢
    generalize hrT : (pad M (((intT p s e).submatrix ω ω).map (Int.castRingHom F)) -
      pad M T').rank = rT
    generalize hrX : (pad M (((intX p s h e).submatrix ω ω).map (Int.castRingHom F)) -
      pad M X').rank = rX
    generalize hrY : (pad M (((intY p s h e).submatrix ω ω).map (Int.castRingHom F)) -
      pad M Y').rank = rY
    have hTr : rT ≤ max rT (max rX rY) := le_max_left _ _
    have hXr : rX ≤ max rT (max rX rY) := (le_max_left _ _).trans (le_max_right _ _)
    have hYr : rY ≤ max rT (max rX rY) := (le_max_right _ _).trans (le_max_right _ _)
    generalize max rT (max rX rY) = r at hTr hXr hYr ⊢
    set Z' : Fin 3 → Matrix (Fin M) (Fin M) F := ![pad M T', pad M X', pad M Y'] with hZ'
    have hcomm' : ∀ x ∈ ({(0, 1), (0, 2)} : Set (Fin 3 × Fin 3)),
        Z' x.1 * Z' x.2 = Z' x.2 * Z' x.1 := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [hZ', ← pad_mul hN'M, hTX, hTY]
    obtain ⟨Z'', hZc, hZr⟩ := exists_complex_commuting
      (![pad M (((intT p s e).submatrix ω ω).map (Int.castRingHom ℚ)),
        pad M (((intX p s h e).submatrix ω ω).map (Int.castRingHom ℚ)),
        pad M (((intY p s h e).submatrix ω ω).map (Int.castRingHom ℚ))] :
          Fin 3 → Matrix (Fin M) (Fin M) ℚ) Z' _ hcomm'
    have h0 : ((pad M (((intT p s e).submatrix ω ω).map (Int.castRingHom ℚ))).map
        (algebraMap ℚ ℂ) - Z'' 0).rank ≤
        ((pad M (((intT p s e).submatrix ω ω).map (Int.castRingHom ℚ))).map (algebraMap ℚ F) -
          pad M T').rank := hZr 0
    have h1 : ((pad M (((intX p s h e).submatrix ω ω).map (Int.castRingHom ℚ))).map
        (algebraMap ℚ ℂ) - Z'' 1).rank ≤
        ((pad M (((intX p s h e).submatrix ω ω).map (Int.castRingHom ℚ))).map (algebraMap ℚ F) -
          pad M X').rank := hZr 1
    have h2 : ((pad M (((intY p s h e).submatrix ω ω).map (Int.castRingHom ℚ))).map
        (algebraMap ℚ ℂ) - Z'' 2).rank ≤
        ((pad M (((intY p s h e).submatrix ω ω).map (Int.castRingHom ℚ))).map (algebraMap ℚ F) -
          pad M Y').rank := hZr 2
    rw [← pad_map, ← pad_map, map_intCast_rat_map, map_intCast_rat_map, hrT] at h0
    rw [← pad_map, ← pad_map, map_intCast_rat_map, map_intCast_rat_map, hrX] at h1
    rw [← pad_map, ← pad_map, map_intCast_rat_map, map_intCast_rat_map, hrY] at h2
    have key := integer_graded_bound (p := p) (s := s) (h := h) (e := e) rfl (by omega) ω hNM
      (Z'' 0) (Z'' 1) (Z'' 2) (hZc (0, 1) (by simp)) (hZc (0, 2) (by simp)) r (h0.trans hTr)
      (h1.trans hXr) (h2.trans hYr)
    push_cast at key
    by_contra hlt
    push Not at hlt
    have hsR : (8 : ℝ) ≤ s := by exact_mod_cast hs8
    have hmR : (32400 : ℝ) * s ≤ planeCard p := by exact_mod_cast hm32
    have hKR : (K : ℝ) < 176 * s * planeCard p := by exact_mod_cast hK2
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hsm : (s : ℝ) * planeCard p / 8 ≤
        6 * r * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) := by
      have e1 : (planeCard p : ℝ) / 2 ≤ (s : ℝ) * planeCard p / 16 := by
        have := mul_le_mul_of_nonneg_right hsR (Nat.cast_nonneg (planeCard p))
        linarith
      have e2 : 2025 * (s : ℝ) ^ 2 ≤ (s : ℝ) * planeCard p / 16 := by
        have := mul_le_mul_of_nonneg_left hmR (Nat.cast_nonneg s)
        nlinarith
      linarith
    have hK' : (K : ℝ) < 8448 * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) * r := by
      nlinarith
    have hΓ : (8448 : ℝ) * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) ≤ 31 * 10 ^ 16 := by norm_num
    have hlt' : (r : ℝ) * (31 * 10 ^ 16) < K := by
      rw [lt_div_iff₀ (by norm_num)] at hlt
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hΓ hr0]

end P0060
