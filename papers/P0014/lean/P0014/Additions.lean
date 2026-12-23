module

public import P0014.Corollaries

@[expose] public section

namespace P0014

open B0047 B0047.Statements

section MinCut

variable {L : Type} [Fintype L] [DecidableEq L]

theorem lem_cutWeight_compl {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (hw : ∀ u v, w u v = w v u) (W : Finset V) : cutWeight w Wᶜ = cutWeight w W := by
  simp only [cutWeight, compl_compl]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hw v u)

theorem lem_mincut_compl_le {t : Finset L → ℝ} (ht : IsMinCutTable t) (S : Finset L) :
    t Sᶜ ≤ t S := by
  obtain ⟨G, hG⟩ := ht
  obtain ⟨⟨W, hW, hWc⟩, -⟩ := hG S
  refine (hG Sᶜ).2 ⟨Wᶜ, fun a => ?_, ?_⟩
  · rw [Finset.mem_compl, Finset.mem_compl, hW]
  · rw [lem_cutWeight_compl G.w G.symm, hWc]

theorem cor_mincut_basic {t : Finset L → ℝ} (ht : IsMinCutTable t) :
    t ∅ = 0 ∧ t Finset.univ = 0 ∧ ∀ S : Finset L, t Sᶜ = t S := by
  have hc : ∀ S : Finset L, t Sᶜ = t S := by
    intro S
    have h := lem_mincut_compl_le ht Sᶜ
    rw [compl_compl] at h
    exact le_antisymm (lem_mincut_compl_le ht S) h
  have he : t ∅ = 0 := by
    obtain ⟨G, hG⟩ := ht
    obtain ⟨⟨W, -, hWc⟩, hlow⟩ := hG ∅
    refine le_antisymm (hlow ⟨∅, fun a => by simp, by simp [cutWeight]⟩) ?_
    rw [← hWc]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => G.nonneg _ _
  refine ⟨he, ?_, hc⟩
  rw [← Finset.compl_empty, hc, he]

end MinCut

def ineq7LeftSets : Fin 7 → Finset Site5 :=
  ![{.a, .b, .c}, {.a, .b, .d}, {.a, .b, .e}, {.a, .c, .d}, {.a, .d, .e, .g}, {.b, .c, .e},
    {.b, .d, .e, .g}]

def ineq7RightSets : Fin 9 → Finset Site5 :=
  ![{.a, .b}, {.a, .c}, {.a, .d}, {.b, .c}, {.b, .e}, {.d, .e, .g}, {.a, .b, .c, .d},
    {.a, .b, .c, .e}, {.a, .b, .d, .e, .g}]

def ineq7Left (t : Finset Site5 → ℝ) : ℝ :=
  2 * t {.a, .b, .c} + t {.a, .b, .d} + t {.a, .b, .e} + t {.a, .c, .d} + t {.a, .d, .e, .g} +
    t {.b, .c, .e} + t {.b, .d, .e, .g}

def ineq7Right (t : Finset Site5 → ℝ) : ℝ :=
  t {.a, .b} + t {.a, .c} + t {.a, .d} + t {.b, .c} + t {.b, .e} + t {.d, .e, .g} +
    t {.a, .b, .c, .d} + t {.a, .b, .c, .e} + t {.a, .b, .d, .e, .g}

theorem lem_ineq7_boundary : ∀ p : Site5, ∀ j : Fin 9,
    (ineq5Contraction.getD (enc fun i => decide (p ∈ ineq7LeftSets i)) 0).testBit j =
      decide (p ∈ ineq7RightSets j) := by
  decide +kernel

theorem cor_isHEI_ineq7 : IsHolographicEntropyInequality fun t => ineq7Left t - ineq7Right t := by
  refine ⟨⟨fun s t => ?_, fun c t => ?_⟩, fun t ht => ?_⟩
  · simp only [ineq7Left, ineq7Right, Pi.add_apply]
    ring
  · simp only [ineq7Left, ineq7Right, Pi.smul_apply, smul_eq_mul]
    ring
  · have h := le_of_contraction_bits ineq7LeftSets ineq7RightSets ineq5LeftCoeff (fun _ => 1)
      (fun m => ineq5Contraction.getD m 0) lem_ineq7_boundary ineq5Contraction_contracts ht
    simp [Fin.sum_univ_succ, ineq7LeftSets, ineq7RightSets, ineq5LeftCoeff] at h
    simp only [ineq7Left, ineq7Right]
    linarith

theorem lem_h5_ineq7 :
    2 * h5Nat {.a, .b, .c} + h5Nat {.a, .b, .d} + h5Nat {.a, .b, .e} + h5Nat {.a, .c, .d} +
        h5Nat {.a, .d, .e, .g} + h5Nat {.b, .c, .e} + h5Nat {.b, .d, .e, .g} = 194 ∧
      h5Nat {.a, .b} + h5Nat {.a, .c} + h5Nat {.a, .d} + h5Nat {.b, .c} + h5Nat {.b, .e} +
        h5Nat {.d, .e, .g} + h5Nat {.a, .b, .c, .d} + h5Nat {.a, .b, .c, .e} +
        h5Nat {.a, .b, .d, .e, .g} = 195 := by
  decide +kernel

theorem cor_ineq7Left_bulk5 : ineq7Left bulk5 = 194 := by
  simp only [ineq7Left, bulk5_eq]
  exact_mod_cast lem_h5_ineq7.1

theorem cor_ineq7Right_bulk5 : ineq7Right bulk5 = 195 := by
  simp only [ineq7Right, bulk5_eq]
  exact_mod_cast lem_h5_ineq7.2

theorem cor_seven_site :
    IsHolographicEntropyInequality (fun t => ineq7Left t - ineq7Right t) ∧
      ineq7Left bulk5 = 194 ∧ ineq7Right bulk5 = 195 ∧
      ¬ SatisfiesHolographicEntropyInequalities bulk5 := by
  refine ⟨cor_isHEI_ineq7, cor_ineq7Left_bulk5, cor_ineq7Right_bulk5, fun h => ?_⟩
  have h' : 0 ≤ ineq7Left bulk5 - ineq7Right bulk5 := h _ cor_isHEI_ineq7
  rw [cor_ineq7Left_bulk5, cor_ineq7Right_bulk5] at h'
  norm_num at h'

theorem lem_b5_two_choice : ∀ S : Finset Party5, S.card ≤ 6 ∧
    b5 S = min (10 * h5Nat (S.image Party5.site) + S.card)
      (10 * h5Nat (insert Site5.g (S.image Party5.site)) + (6 - S.card)) := by
  decide +kernel

theorem cor_boundary5_two_choice (S : Finset Party5) :
    boundary5 S = min (bulk5 (S.image Party5.site) + S.card / 10)
      (bulk5 (insert Site5.g (S.image Party5.site)) + (6 - S.card) / 10) := by
  have hn := lem_b5_two_choice S
  rw [boundary5_eq, hn.2, Nat.cast_min, ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 10),
    bulk5_eq, bulk5_eq]
  push_cast [Nat.cast_sub hn.1]
  congr 1 <;> ring

section Gen

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

theorem lem_disjSum_compl (W : Finset V) (S : Finset L) :
    (W.disjSum S)ᶜ = Wᶜ.disjSum Sᶜ := by
  ext x
  cases x <;> simp

theorem lem_gen_compl_le (w : V ⊕ L → V ⊕ L → ℝ) (hw : ∀ u v, w u v = w v u)
    (h : Finset V → ℝ) (hc : ∀ W, h Wᶜ = h W) (S : Finset L) :
    minGeneralizedEntropy w h Sᶜ ≤ minGeneralizedEntropy w h S := by
  unfold minGeneralizedEntropy
  refine Finset.le_inf' _ _ fun W _ => (Finset.inf'_le _ (Finset.mem_univ Wᶜ)).trans_eq ?_
  rw [← lem_disjSum_compl, lem_cutWeight_compl w hw, hc]

theorem cor_gen_basic_a (w : V ⊕ L → V ⊕ L → ℝ) (hw : ∀ u v, w u v = w v u)
    (hn : ∀ u v, 0 ≤ w u v) (h : Finset V → ℝ) (h0 : h ∅ = 0) (hp : ∀ W, 0 ≤ h W)
    (hc : ∀ W, h Wᶜ = h W) :
    minGeneralizedEntropy w h ∅ = 0 ∧ minGeneralizedEntropy w h Finset.univ = 0 ∧
      ∀ S, minGeneralizedEntropy w h Sᶜ = minGeneralizedEntropy w h S := by
  have hcomp : ∀ S, minGeneralizedEntropy w h Sᶜ = minGeneralizedEntropy w h S := fun S =>
    le_antisymm (lem_gen_compl_le w hw h hc S) (by simpa using lem_gen_compl_le w hw h hc Sᶜ)
  have he : minGeneralizedEntropy w h ∅ = 0 := by
    have e : (∅ : Finset V).disjSum (∅ : Finset L) = ∅ := by
      ext x
      cases x <;> simp
    unfold minGeneralizedEntropy
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ ∅)).trans_eq ?_)
      (Finset.le_inf' _ _ fun W _ => add_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _) (hp W))
    rw [e, h0, add_zero]
    simp [cutWeight]
  refine ⟨he, ?_, hcomp⟩
  rw [← Finset.compl_empty, hcomp, he]

theorem cor_gen_basic_b (w : V ⊕ L → V ⊕ L → ℝ) (hw : ∀ u v, w u v = w v u)
    (hn : ∀ u v, 0 ≤ w u v) :
    IsMinCutTable (minGeneralizedEntropy w fun _ : Finset V => (0 : ℝ)) := by
  have e : ∀ S : Finset L, minGeneralizedEntropy w (fun _ : Finset V => (0 : ℝ)) S =
      Finset.univ.inf' Finset.univ_nonempty fun W : Finset V => cutWeight w (W.disjSum S) := by
    intro S
    simp only [minGeneralizedEntropy, add_zero]
  refine ⟨BoundaryGraph.mk (V ⊕ L) w hw hn ⟨Sum.inr, Sum.inr_injective⟩, fun S => ⟨?_, ?_⟩⟩
  · obtain ⟨W, -, hW⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Finset V))
      fun W : Finset V => cutWeight w (W.disjSum S)
    exact ⟨W.disjSum S, fun a => by simp, by rw [e, hW]⟩
  · rintro c ⟨X, hX, rfl⟩
    have hXW : X = (Finset.univ.filter fun v => Sum.inl v ∈ X).disjSum S := by
      ext x
      cases x with
      | inl v => simp
      | inr a => simpa using hX a
    rw [e]
    exact (Finset.inf'_le _ (Finset.mem_univ _)).trans_eq (by rw [← hXW])

def copyWeight (M : ℝ) : L ⊕ L → L ⊕ L → ℝ
  | .inl x, .inr y => if x = y then M else 0
  | .inr x, .inl y => if x = y then M else 0
  | _, _ => 0

theorem cor_gen_basic_c (h : Finset L → ℝ) :
    (∀ u v : L ⊕ L, copyWeight (1 + 2 * ∑ W, |h W|) u v = copyWeight (1 + 2 * ∑ W, |h W|) v u) ∧
      (∀ u v : L ⊕ L, 0 ≤ copyWeight (1 + 2 * ∑ W, |h W|) u v) ∧
      ∀ S, minGeneralizedEntropy (copyWeight (1 + 2 * ∑ W, |h W|)) h S = h S := by
  set M := 1 + 2 * ∑ W, |h W| with hMdef
  have hB : ∀ W, |h W| ≤ ∑ W, |h W| := fun W =>
    Finset.single_le_sum (fun W _ => abs_nonneg (h W)) (Finset.mem_univ W)
  have hM : 0 ≤ M := by positivity
  have hsymm : ∀ u v : L ⊕ L, copyWeight M u v = copyWeight M v u := by
    rintro (x | x) (y | y) <;> simp only [copyWeight] <;> by_cases hxy : x = y <;>
      simp [hxy, eq_comm]
  have hnn : ∀ u v : L ⊕ L, 0 ≤ copyWeight M u v := by
    rintro (x | x) (y | y) <;> simp only [copyWeight] <;> (try split_ifs) <;>
      first | exact hM | exact le_refl _
  refine ⟨hsymm, hnn, fun S => ?_⟩
  have hsingle : ∀ X : Finset (L ⊕ L), ∀ u ∈ X, ∀ v ∉ X,
      copyWeight M u v ≤ cutWeight (copyWeight M) X := by
    intro X u hu v hv
    unfold cutWeight
    calc copyWeight M u v ≤ ∑ v' ∈ Xᶜ, copyWeight M u v' :=
          Finset.single_le_sum (f := fun v' => copyWeight M u v') (fun v' _ => hnn u v')
            (Finset.mem_compl.mpr hv)
      _ ≤ ∑ u' ∈ X, ∑ v' ∈ Xᶜ, copyWeight M u' v' :=
          Finset.single_le_sum (f := fun u' => ∑ v' ∈ Xᶜ, copyWeight M u' v')
            (fun u' _ => Finset.sum_nonneg fun v' _ => hnn u' v') hu
  have hzero : cutWeight (copyWeight M) (S.disjSum S) = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
    rw [Finset.mem_compl] at hv
    rcases u with x | x <;> rcases v with y | y
    · rfl
    · show (if x = y then M else 0) = 0
      rw [ite_eq_right_iff]
      rintro rfl
      exact absurd (Finset.inl_mem_disjSum.1 hu) fun h' => hv (Finset.inr_mem_disjSum.2 h')
    · show (if x = y then M else 0) = 0
      rw [ite_eq_right_iff]
      rintro rfl
      exact absurd (Finset.inr_mem_disjSum.1 hu) fun h' => hv (Finset.inl_mem_disjSum.2 h')
    · rfl
  have hlow : ∀ W : Finset L, W ≠ S → M ≤ cutWeight (copyWeight M) (W.disjSum S) := by
    intro W hWS
    obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ W ↔ x ∈ S) := by
      by_contra hc
      exact hWS (Finset.ext fun x => not_not.1 fun h' => hc ⟨x, h'⟩)
    by_cases hxW : x ∈ W
    · have hxS : x ∉ S := fun h' => hx ⟨fun _ => h', fun _ => hxW⟩
      have := hsingle (W.disjSum S) (.inl x) (by simpa using hxW) (.inr x) (by simpa using hxS)
      simpa [copyWeight] using this
    · have hxS : x ∈ S := by
        by_contra h'
        exact hx ⟨fun h'' => absurd h'' hxW, fun h'' => absurd h'' h'⟩
      have := hsingle (W.disjSum S) (.inr x) (by simpa using hxS) (.inl x) (by simpa using hxW)
      simpa [copyWeight] using this
  unfold minGeneralizedEntropy
  refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ S)).trans_eq (by rw [hzero, zero_add]))
    (Finset.le_inf' _ _ fun W _ => ?_)
  by_cases hWS : W = S
  · rw [hWS, hzero, zero_add]
  · have h1 := hlow W hWS
    have h2 := hB W
    have h3 := hB S
    have h4 := neg_abs_le (h W)
    have h5 := le_abs_self (h S)
    linarith

end Gen

theorem lem_h5Nat_compl : h5Nat ∅ = 0 ∧ ∀ W : Finset Site5, h5Nat Wᶜ = h5Nat W := by
  decide +kernel

theorem lem_g4_compl : g4 ∅ = 0 ∧ ∀ W : Finset Site4, g4 Wᶜ = g4 W := by
  decide +kernel

theorem cor_gen_basic_d :
    (bulk5 ∅ = 0 ∧ (∀ W, 0 ≤ bulk5 W) ∧ ∀ W, bulk5 Wᶜ = bulk5 W) ∧
      (bulk4 ∅ = 0 ∧ (∀ W, 0 ≤ bulk4 W) ∧ ∀ W, bulk4 Wᶜ = bulk4 W) ∧
      (boundary5 ∅ = 0 ∧ boundary5 Finset.univ = 0 ∧ ∀ S, boundary5 Sᶜ = boundary5 S) ∧
      (boundary4 ∅ = 0 ∧ boundary4 Finset.univ = 0 ∧ ∀ S, boundary4 Sᶜ = boundary4 S) := by
  have h5 : bulk5 ∅ = 0 ∧ (∀ W, 0 ≤ bulk5 W) ∧ ∀ W, bulk5 Wᶜ = bulk5 W :=
    ⟨by rw [bulk5_eq, lem_h5Nat_compl.1, Nat.cast_zero], fun W => by rw [bulk5_eq]; positivity,
      fun W => by rw [bulk5_eq, bulk5_eq, lem_h5Nat_compl.2]⟩
  have h4 : bulk4 ∅ = 0 ∧ (∀ W, 0 ≤ bulk4 W) ∧ ∀ W, bulk4 Wᶜ = bulk4 W :=
    ⟨by rw [bulk4_eq, lem_g4_compl.1, Nat.cast_zero], fun W => by rw [bulk4_eq]; positivity,
      fun W => by rw [bulk4_eq, bulk4_eq, lem_g4_compl.2]⟩
  exact ⟨h5, h4, cor_gen_basic_a weight5 weight5_symm weight5_nonneg bulk5 h5.1 h5.2.1 h5.2.2,
    cor_gen_basic_a weight4 weight4_symm weight4_nonneg bulk4 h4.1 h4.2.1 h4.2.2⟩

def fiveMin (S : Finset Party5) : Finset Site5 :=
  if cutList E5 ((S.image Party5.site).disjSum S) + 10 * h5Nat (S.image Party5.site) ≤
      cutList E5 ((insert Site5.g (S.image Party5.site)).disjSum S) +
        10 * h5Nat (insert Site5.g (S.image Party5.site))
  then S.image Party5.site else insert Site5.g (S.image Party5.site)

theorem lem_fiveMin_strict : ∀ S : Finset Party5, ∀ W : Finset Site5, W ≠ fiveMin S →
    cutList E5 ((fiveMin S).disjSum S) + 10 * h5Nat (fiveMin S) <
      cutList E5 (W.disjSum S) + 10 * h5Nat W := by
  decide +kernel

theorem lem_cut_bulk5 (S : Finset Party5) (W : Finset Site5) :
    cutWeight weight5 (W.disjSum S) + bulk5 W =
      ((cutList E5 (W.disjSum S) + 10 * h5Nat W : ℕ) : ℝ) / 10 := by
  rw [weight5_eq, cutWeight_edgeSum, bulk5_eq]
  push_cast
  ring

theorem lem_b5_fiveMin (S : Finset Party5) :
    b5 S = cutList E5 ((fiveMin S).disjSum S) + 10 * h5Nat (fiveMin S) := by
  unfold b5
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ _)) (Finset.le_inf' _ _ fun W _ => ?_)
  by_cases h : W = fiveMin S
  · rw [h]
  · exact (lem_fiveMin_strict S W h).le

theorem lem_fiveMin_iff (S : Finset Party5) (W : Finset Site5) :
    cutWeight weight5 (W.disjSum S) + bulk5 W = boundary5 S ↔ W = fiveMin S := by
  rw [lem_cut_bulk5, boundary5_eq, lem_b5_fiveMin, div_left_inj₀ (by norm_num : (10 : ℝ) ≠ 0),
    Nat.cast_inj]
  constructor
  · intro h
    by_contra hne
    exact (lem_fiveMin_strict S W hne).ne' h
  · intro h
    rw [h]

theorem cor_five_minimiser_a (S : Finset Party5) :
    (∃! W : Finset Site5, cutWeight weight5 (W.disjSum S) + bulk5 W = boundary5 S) ∧
      ∀ W : Finset Site5, cutWeight weight5 (W.disjSum S) + bulk5 W = boundary5 S →
        W = S.image Party5.site ∨ W = insert Site5.g (S.image Party5.site) := by
  refine ⟨⟨fiveMin S, (lem_fiveMin_iff S _).2 rfl, fun W hW => (lem_fiveMin_iff S W).1 hW⟩,
    fun W hW => ?_⟩
  rw [(lem_fiveMin_iff S W).1 hW, fiveMin]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem lem_min_split : ∀ S : Finset Party5,
    min (10 * h5Nat (S.image Party5.site) + S.card)
        (10 * h5Nat (insert Site5.g (S.image Party5.site)) + (6 - S.card)) =
      min (10 * h5Nat (S.image Party5.site)) (10 * h5Nat (insert Site5.g (S.image Party5.site))) +
        min S.card (6 - S.card) := by
  decide +kernel

theorem cor_five_minimiser_b (S : Finset Party5) :
    boundary5 S = min (bulk5 (S.image Party5.site)) (bulk5 (insert Site5.g (S.image Party5.site))) +
      min (S.card : ℝ) (6 - S.card) / 10 := by
  have hn := lem_b5_two_choice S
  rw [boundary5_eq, hn.2, lem_min_split S, bulk5_eq, bulk5_eq]
  push_cast [Nat.cast_sub hn.1]
  rw [← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 10)]
  ring

theorem lem_gBdy_g4 : (∀ S : Finset Party4, S ≠ {.A} → S ≠ {.B, .C, .D, .E} →
      gBdy S = 4 * g4 (S.image Party4.site)) ∧ gBdy {.A} = 13 ∧ gBdy {.B, .C, .D, .E} = 13 ∧
    g4 {.a} = 8 ∧ g4 {.b, .c, .d, .e} = 8 := by
  decide +kernel

theorem cor_four_tables_a : (∀ S : Finset Party4, S ≠ {.A} → S ≠ {.B, .C, .D, .E} →
      4 * boundary4 S = 4 * bulk4 (S.image Party4.site)) ∧
    boundary4 {.A} = 13 / 4 ∧ boundary4 {.B, .C, .D, .E} = 13 / 4 ∧
    bulk4 {.a} = 8 ∧ bulk4 {.b, .c, .d, .e} = 8 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lem_gBdy_g4
  refine ⟨fun S hA hB => ?_, ?_, ?_, ?_, ?_⟩
  · rw [boundary4_eq, b4_eq_gBdy, h1 S hA hB, bulk4_eq]
    push_cast
    ring
  · rw [boundary4_eq, b4_eq_gBdy, h2]
    norm_num
  · rw [boundary4_eq, b4_eq_gBdy, h3]
    norm_num
  · rw [bulk4_eq, h4]
    norm_num
  · rw [bulk4_eq, h5]
    norm_num

noncomputable def siteTable4 (S : Finset Party4) : ℝ := bulk4 (S.image Party4.site)

theorem lem_siteTable4 : siteTable4 = fun S => (((g4 (S.image Party4.site) : ℕ) : ℤ) : ℝ) := by
  funext S
  rw [siteTable4, bulk4_eq]
  exact (Int.cast_natCast _).symm

theorem lem_siteTable4_values : ineq4Z (fun S => ((g4 (S.image Party4.site) : ℕ) : ℤ)) = 18 ∧
    tripartiteInfoZ (fun S => ((g4 (S.image Party4.site) : ℕ) : ℤ)) {.B} {.C} {.D} = 5 := by
  decide +kernel

theorem lem_tripartite_cast (t : Finset Party4 → ℤ) (X Y Z : Finset Party4) :
    tripartiteInfo (fun S => (t S : ℝ)) X Y Z = (tripartiteInfoZ t X Y Z : ℝ) := by
  simp only [tripartiteInfo, tripartiteInfoZ]
  push_cast
  ring

theorem lem_isHEI_mmi {L : Type} [Fintype L] [DecidableEq L] {X Y Z : Finset L}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    IsHolographicEntropyInequality fun t => -tripartiteInfo t X Y Z := by
  refine ⟨⟨fun s t => ?_, fun c t => ?_⟩, fun t ht => ?_⟩
  · simp only [tripartiteInfo, Pi.add_apply]
    ring
  · simp only [tripartiteInfo, Pi.smul_apply, smul_eq_mul]
    ring
  · have h := mmi ht hXY hXZ hYZ
    simp only [tripartiteInfo]
    linarith

theorem cor_four_tables_b : ineq4 siteTable4 = 18 ∧ ineq4 boundary4 = -1 ∧
    tripartiteInfo siteTable4 {.B} {.C} {.D} = 5 ∧
    ¬ SatisfiesHolographicEntropyInequalities siteTable4 := by
  have ht : tripartiteInfo siteTable4 {.B} {.C} {.D} = 5 := by
    rw [lem_siteTable4, lem_tripartite_cast, lem_siteTable4_values.2]
    norm_num
  have hH : IsHolographicEntropyInequality (fun t : Finset Party4 → ℝ =>
      -tripartiteInfo t {.B} {.C} {.D}) :=
    lem_isHEI_mmi (Finset.disjoint_singleton.mpr (by decide))
      (Finset.disjoint_singleton.mpr (by decide)) (Finset.disjoint_singleton.mpr (by decide))
  refine ⟨?_, ineq4_boundary4, ht, fun h => ?_⟩
  · rw [lem_siteTable4, ineq4_cast, lem_siteTable4_values.1]
    norm_num
  · have : 0 ≤ -tripartiteInfo siteTable4 {.B} {.C} {.D} :=
      h (fun t => -tripartiteInfo t {.B} {.C} {.D}) hH
    rw [ht] at this
    norm_num at this

theorem lem_four_grouping_eq (φ : Site4 → Party4) :
    ineq4 (fun S => bulk4 (Finset.univ.filter fun v => φ v ∈ S)) =
      ((5 * ghzValue (Finset.univ.image ![φ .a, φ .b, φ .c, φ .d, φ .e]) +
        3 * ghzValue (Finset.univ.image ![φ .a, φ .b, φ .c]) : ℤ) : ℝ) := by
  have h : (fun S => bulk4 (Finset.univ.filter fun v => φ v ∈ S)) = fun S =>
      (((5 * ghzTable (Finset.univ.image ![φ .a, φ .b, φ .c, φ .d, φ .e]) S +
        3 * ghzTable (Finset.univ.image ![φ .a, φ .b, φ .c]) S : ℕ) : ℤ) : ℝ) := by
    funext S
    have e1 : regs4a (Finset.univ.filter fun v => φ v ∈ S) =
        Finset.univ.filter fun s => ![φ .a, φ .b, φ .c, φ .d, φ .e] s ∈ S := by
      ext s
      rw [regs4a, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      fin_cases s <;> simp
    have e2 : regs4b (Finset.univ.filter fun v => φ v ∈ S) =
        Finset.univ.filter fun s => ![φ .a, φ .b, φ .c] s ∈ S := by
      ext s
      rw [regs4b, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      fin_cases s <;> simp
    rw [bulk4_eq, g4, e1, e2, ghzI_filter, ghzI_filter]
    exact (Int.cast_natCast _).symm
  rw [h, ineq4_cast, ineq4Z_comb, ineq4Z_ghzTable, ineq4Z_ghzTable]

theorem lem_ghzValue_comb : ∀ p₁ p₂ p₃ p₄ p₅ : Party4,
    ((p₁ = p₂ ∧ p₁ = p₃ ∧ p₁ = p₄ ∧ p₁ = p₅) →
      5 * ghzValue (Finset.univ.image ![p₁, p₂, p₃, p₄, p₅]) +
        3 * ghzValue (Finset.univ.image ![p₁, p₂, p₃]) = 0) ∧
    (¬ (p₁ = p₂ ∧ p₁ = p₃ ∧ p₁ = p₄ ∧ p₁ = p₅) →
      4 ≤ 5 * ghzValue (Finset.univ.image ![p₁, p₂, p₃, p₄, p₅]) +
        3 * ghzValue (Finset.univ.image ![p₁, p₂, p₃])) := by
  decide +kernel

theorem cor_four_tables_c (φ : Site4 → Party4) :
    ((∀ u v, φ u = φ v) → ineq4 (fun S => bulk4 (Finset.univ.filter fun v => φ v ∈ S)) = 0) ∧
      ((∃ u v, φ u ≠ φ v) →
        4 ≤ ineq4 (fun S => bulk4 (Finset.univ.filter fun v => φ v ∈ S))) := by
  have hc := lem_ghzValue_comb (φ .a) (φ .b) (φ .c) (φ .d) (φ .e)
  rw [lem_four_grouping_eq]
  refine ⟨fun h => ?_, fun ⟨u, v, huv⟩ => ?_⟩
  · rw [hc.1 ⟨h _ _, h _ _, h _ _, h _ _⟩]
    norm_num
  · have hne : ¬ (φ .a = φ .b ∧ φ .a = φ .c ∧ φ .a = φ .d ∧ φ .a = φ .e) := by
      rintro ⟨h1, h2, h3, h4⟩
      apply huv
      have key : ∀ w, φ w = φ .a := by
        intro w
        cases w <;> first | rfl | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm
      rw [key u, key v]
    exact_mod_cast hc.2 hne

def quditMap (r : Fin 19 × Fin 4) : Party5 := if r.1 = 0 then ![.A, .B, .C, .D] r.2 else .E

noncomputable def quditTable (S : Finset Party5) : ℝ :=
  entropy (Finset.univ.filter fun r => quditMap r ∈ S) state5 / Real.log 3

def quditNat (S : Finset Party5) : ℕ :=
  ∑ j : Fin 19, localEnt5 j (Finset.univ.filter fun s => quditMap (j, s) ∈ S).card

theorem lem_quditTable (S : Finset Party5) : quditTable S = quditNat S := by
  have hα : α5 ^ 2 * ((Finset.univ.filter P5).card : ℝ) = 1 := by
    rw [N5_card, Nat.cast_pow, Nat.cast_ofNat]
    exact α5_sq
  have hr : ∀ j, (Finset.univ.filter fun s =>
      (j, s) ∈ Finset.univ.filter fun r : Fin 19 × Fin 4 => quditMap r ∈ S) =
      Finset.univ.filter fun s => quditMap (j, s) ∈ S :=
    fun j => filter_mem_filter _ _
  have hrc : ∀ j, (Finset.univ.filter fun s =>
      (j, s) ∉ Finset.univ.filter fun r : Fin 19 × Fin 4 => quditMap r ∈ S) =
      (Finset.univ.filter fun s => quditMap (j, s) ∈ S)ᶜ :=
    fun j => filter_not_mem_filter _ _
  have h := entropy_div_log P5_zero P5_sub α5 hα
    (Finset.univ.filter fun r : Fin 19 × Fin 4 => quditMap r ∈ S) (by norm_num) N5_card
    (count5 _ _ fun _ => Iff.rfl) (count5 _ _ fun _ => Iff.rfl)
  simp only [hr, hrc, Nat.cast_ofNat] at h
  rw [quditTable, state5_eq, h]
  have h37 : (37 : ℝ) = ∑ j : Fin 19, (expo5 j ∅ : ℝ) := by
    rw [← Nat.cast_sum, expo5_sum_empty]
    norm_num
  rw [h37, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    quditNat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact_mod_cast expo5_ent j _

theorem lem_quditNat_values : quditNat {.A} = 1 ∧ quditNat {.B} = 1 ∧ quditNat {.C} = 1 ∧
    quditNat {.A, .B} = 1 ∧ quditNat {.A, .C} = 1 ∧ quditNat {.B, .C} = 1 ∧
    quditNat {.A, .B, .C} = 1 ∧
    quditNat {.A} + quditNat {.B} + quditNat {.C} + quditNat ({.A} ∪ {.B} ∪ {.C}) = 4 ∧
    quditNat ({.A} ∪ {.B}) + quditNat ({.A} ∪ {.C}) + quditNat ({.B} ∪ {.C}) = 3 := by
  decide +kernel

theorem cor_qudit_grouping : quditTable {.A} = 1 ∧ quditTable {.B} = 1 ∧ quditTable {.C} = 1 ∧
    quditTable {.A, .B} = 1 ∧ quditTable {.A, .C} = 1 ∧ quditTable {.B, .C} = 1 ∧
    quditTable {.A, .B, .C} = 1 ∧ tripartiteInfo quditTable {.A} {.B} {.C} = 1 ∧
    IsHolographicEntropyInequality (fun t : Finset Party5 → ℝ => -tripartiteInfo t {.A} {.B} {.C}) ∧
    ¬ SatisfiesHolographicEntropyInequalities quditTable := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := lem_quditNat_values
  have hI : tripartiteInfo quditTable {.A} {.B} {.C} = 1 := by
    have e8 : ((quditNat {.A} + quditNat {.B} + quditNat {.C} +
        quditNat ({.A} ∪ {.B} ∪ {.C}) : ℕ) : ℝ) = 4 := by
      rw [h8]
      norm_num
    have e9 : ((quditNat ({.A} ∪ {.B}) + quditNat ({.A} ∪ {.C}) +
        quditNat ({.B} ∪ {.C}) : ℕ) : ℝ) = 3 := by
      rw [h9]
      norm_num
    push_cast at e8 e9
    simp only [tripartiteInfo, lem_quditTable]
    linarith
  have hH : IsHolographicEntropyInequality (fun t : Finset Party5 → ℝ =>
      -tripartiteInfo t {.A} {.B} {.C}) :=
    lem_isHEI_mmi (Finset.disjoint_singleton.mpr (by decide))
      (Finset.disjoint_singleton.mpr (by decide)) (Finset.disjoint_singleton.mpr (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hI, hH, fun h => ?_⟩
  · rw [lem_quditTable, h1, Nat.cast_one]
  · rw [lem_quditTable, h2, Nat.cast_one]
  · rw [lem_quditTable, h3, Nat.cast_one]
  · rw [lem_quditTable, h4, Nat.cast_one]
  · rw [lem_quditTable, h5, Nat.cast_one]
  · rw [lem_quditTable, h6, Nat.cast_one]
  · rw [lem_quditTable, h7, Nat.cast_one]
  · have : 0 ≤ -tripartiteInfo quditTable {.A} {.B} {.C} :=
      h (fun t => -tripartiteInfo t {.A} {.B} {.C}) hH
    rw [hI] at this
    norm_num at this

def ineq5LeftN (u : Finset Party5 → ℕ) : ℕ :=
  2 * u {.A, .B, .C} + u {.A, .B, .D} + u {.A, .B, .E} + u {.A, .C, .D} + u {.A, .D, .E} +
    u {.B, .C, .E} + u {.B, .D, .E}

def ineq5RightN (u : Finset Party5 → ℕ) : ℕ :=
  u {.A, .B} + u {.A, .C} + u {.A, .D} + u {.B, .C} + u {.B, .E} + u {.D, .E} +
    u {.A, .B, .C, .D} + u {.A, .B, .C, .E} + u {.A, .B, .D, .E}

theorem lem_ineq5_cast (u : Finset Party5 → ℕ) :
    ineq5Left (fun S => (u S : ℝ)) = ineq5LeftN u ∧
      ineq5Right (fun S => (u S : ℝ)) = ineq5RightN u := by
  constructor
  · simp only [ineq5Left, ineq5LeftN]
    push_cast
    ring
  · simp only [ineq5Right, ineq5RightN]
    push_cast
    ring

def ghzPlace6 : Fin 6 → Party5 := ![.A, .B, .C, .D, .E, .F]

noncomputable def ghzSix (S : Finset Party5) : ℝ :=
  entropy (Finset.univ.filter fun i => ghzPlace6 i ∈ S) (ghzAmp (n := 6) (q := 2)) / Real.log 2

def ghzSixNat (S : Finset Party5) : ℕ := ghzI (Finset.univ.filter fun i => ghzPlace6 i ∈ S)

theorem ghz62_vanish : ∀ K' : Finset (Fin 6),
    (Finset.univ.filter fun y : Fin 6 → Fin 2 => ghzCode y ∧ ∀ s ∈ K', y s = 0).card =
      2 ^ expoG K' := by
  decide +kernel

theorem lem_ghz6_entropy (K : Finset (Fin 6)) :
    entropy K (ghzAmp (n := 6) (q := 2)) / Real.log 2 = ghzI K := by
  have hcode : (ghzAmp : (Fin 6 → Fin 2) → ℂ) = codeState ghzCode (Real.sqrt 2)⁻¹ := by
    funext y
    rw [ghzAmp_eq]
    simp only [codeState, Complex.ofReal_inv, Nat.cast_ofNat]
  have hN : (Finset.univ.filter (ghzCode : (Fin 6 → Fin 2) → Prop)).card = 2 ^ 1 := by
    decide +kernel
  have hα : (Real.sqrt 2)⁻¹ ^ 2 *
      ((Finset.univ.filter (ghzCode : (Fin 6 → Fin 2) → Prop)).card : ℝ) = 1 := by
    rw [hN, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h := entropy_div_log (κ := Fin 6) (q := 2) (P := ghzCode) ghzCode_zero
    (fun _ _ hx hy => ghzCode_sub hx hy) _ hα K (by norm_num) hN
    ((card_filter_iff fun x => by simp).trans (ghz62_vanish Kᶜ))
    ((card_filter_iff fun _ => Iff.rfl).trans (ghz62_vanish K))
  simp only [Nat.cast_ofNat] at h
  rw [hcode, h]
  push_cast
  exact expoG_ghzI K

theorem lem_ghzSixNat_values : ghzSixNat ∅ = 0 ∧ ghzSixNat Finset.univ = 0 ∧
    (∀ S : Finset Party5, S ≠ ∅ → S ≠ Finset.univ → ghzSixNat S = 1) ∧
    ineq5LeftN ghzSixNat = 8 ∧ ineq5RightN ghzSixNat = 9 := by
  decide +kernel

theorem cor_ghz_six : ghzSix ∅ = 0 ∧ ghzSix Finset.univ = 0 ∧
    (∀ S : Finset Party5, S ≠ ∅ → S ≠ Finset.univ → ghzSix S = 1) ∧
    ineq5Left ghzSix = 8 ∧ ineq5Right ghzSix = 9 := by
  have e : ∀ S, ghzSix S = (ghzSixNat S : ℝ) := fun S => lem_ghz6_entropy _
  have e' : ghzSix = fun S => (ghzSixNat S : ℝ) := funext e
  obtain ⟨h1, h2, h3, h4, h5⟩ := lem_ghzSixNat_values
  refine ⟨by rw [e, h1, Nat.cast_zero], by rw [e, h2, Nat.cast_zero],
    fun S hS hS' => by rw [e, h3 S hS hS', Nat.cast_one], ?_, ?_⟩
  · rw [e', (lem_ineq5_cast _).1, h4]
    norm_num
  · rw [e', (lem_ineq5_cast _).2, h5]
    norm_num

noncomputable def cglEncoding (s : Fin 3) (y : Fin 3 × Fin 3 × Fin 3) : ℂ :=
  if ∃ u : Fin 3, y = (u, u + s, u + 2 * s) then ((Real.sqrt 3 : ℂ))⁻¹ else 0

theorem lem_cgl_iff : ∀ y : Fin 4 → Fin 3, (y 2 = y 0 + y 1 ∧ y 3 = y 0 + 2 * y 1) ↔
    ∃ u : Fin 3, (y 0, y 2, y 3) = (u, u + y 1, u + 2 * y 1) := by
  decide +kernel

theorem cor_cgl (y : Fin 4 → Fin 3) :
    mdsAmp y = ((Real.sqrt 3 : ℂ))⁻¹ * cglEncoding (y 1) (y 0, y 2, y 3) := by
  unfold mdsAmp cglEncoding
  by_cases h : y 2 = y 0 + y 1 ∧ y 3 = y 0 + 2 * y 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true ((lem_cgl_iff y).1 h)), ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((lem_cgl_iff y).2 h')), mul_zero]

def cglWords : Fin 3 → List (Fin 3 × Fin 3 × Fin 3) :=
  ![[(0, 0, 0), (1, 1, 1), (2, 2, 2)], [(0, 1, 2), (1, 2, 0), (2, 0, 1)],
    [(0, 2, 1), (1, 0, 2), (2, 1, 0)]]

theorem cor_cgl_words : ∀ s : Fin 3, (cglWords s).Nodup ∧
    ∀ y : Fin 3 × Fin 3 × Fin 3, y ∈ cglWords s ↔ ∃ u : Fin 3, y = (u, u + s, u + 2 * s) := by
  decide +kernel

def sIdx : Site5 → ℕ
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3
  | .e => 4
  | .f => 5
  | .g => 6

def pIdx : Party5 → ℕ
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3
  | .E => 4
  | .F => 5

def sMask (U : Finset Site5) : ℕ := ∑ v ∈ U, 2 ^ sIdx v

def pMask (S : Finset Party5) : ℕ := ∑ p ∈ S, 2 ^ pIdx p

def pack (b : ℕ) (l : List ℕ) : ℕ := l.foldr (fun x acc => x + b * acc) 0

def look (b n i : ℕ) : ℕ := n / b ^ i % b

def h5List : List ℕ :=
  [0, 9, 9, 18, 10, 18, 19, 21, 12, 21, 21, 26, 22, 24, 29, 25, 14, 22, 23, 25, 23, 29, 26, 24,
    26, 30, 31, 29, 33, 29, 30, 22, 12, 20, 21, 27, 21, 25, 26, 26, 24, 28, 33, 31, 27, 25, 30,
    24, 25, 31, 30, 28, 30, 29, 29, 22, 25, 27, 26, 20, 26, 19, 19, 10, 10, 19, 19, 26, 20, 26,
    27, 25, 22, 29, 29, 30, 28, 30, 31, 25, 24, 30, 25, 27, 31, 33, 28, 24, 26, 26, 25, 21, 27,
    21, 20, 12, 22, 30, 29, 33, 29, 31, 30, 26, 24, 26, 29, 23, 25, 23, 22, 14, 25, 29, 24, 22,
    26, 21, 21, 12, 21, 19, 18, 10, 18, 9, 9, 0]

theorem lem_h5_look : ∀ U : Finset Site5, h5Nat U = look 64 (pack 64 h5List) (sMask U) := by
  decide +kernel

def gMask (φ : Site5 → Party5) (m : ℕ) : ℕ :=
  ∑ v : Site5, if m / 2 ^ pIdx (φ v) % 2 = 1 then 2 ^ sIdx v else 0

theorem lem_pMask_bit : ∀ (S : Finset Party5) (X : Party5),
    X ∈ S ↔ pMask S / 2 ^ pIdx X % 2 = 1 := by
  decide +kernel

theorem lem_sMask_filter (φ : Site5 → Party5) (S : Finset Party5) :
    sMask (Finset.univ.filter fun v => φ v ∈ S) = gMask φ (pMask S) := by
  rw [sMask, Finset.sum_filter]
  exact Finset.sum_congr rfl fun v _ => if_congr (lem_pMask_bit S (φ v)) rfl rfl

def gLook (φ : Site5 → Party5) (S : Finset Party5) : ℕ :=
  look 64 (pack 64 h5List) (gMask φ (pMask S))

def marginZ (φ : Site5 → Party5) : ℤ :=
  2 * (gLook φ {.A, .B, .C} : ℤ) + gLook φ {.A, .B, .D} + gLook φ {.A, .B, .E} +
      gLook φ {.A, .C, .D} + gLook φ {.A, .D, .E} + gLook φ {.B, .C, .E} + gLook φ {.B, .D, .E} -
    ((gLook φ {.A, .B} : ℤ) + gLook φ {.A, .C} + gLook φ {.A, .D} + gLook φ {.B, .C} +
      gLook φ {.B, .E} + gLook φ {.D, .E} + gLook φ {.A, .B, .C, .D} +
      gLook φ {.A, .B, .C, .E} + gLook φ {.A, .B, .D, .E})

def tup6 (p₁ p₂ p₃ p₄ p₅ p₆ : Party5) : Party5 → Party5
  | .A => p₁
  | .B => p₂
  | .C => p₃
  | .D => p₄
  | .E => p₅
  | .F => p₆

def PermForall (Q : (Party5 → Party5) → Prop) : Prop :=
  ∀ p₁ p₂ : Party5, p₂ ∉ [p₁] → ∀ p₃ : Party5, p₃ ∉ [p₁, p₂] → ∀ p₄ : Party5, p₄ ∉ [p₁, p₂, p₃] →
    ∀ p₅ : Party5, p₅ ∉ [p₁, p₂, p₃, p₄] → ∀ p₆ : Party5, p₆ ∉ [p₁, p₂, p₃, p₄, p₅] →
      Q (tup6 p₁ p₂ p₃ p₄ p₅ p₆)

instance decPermForall (Q : (Party5 → Party5) → Prop) [DecidablePred Q] :
    Decidable (PermForall Q) :=
  inferInstanceAs (Decidable (∀ p₁ p₂ : Party5, p₂ ∉ [p₁] → ∀ p₃ : Party5, p₃ ∉ [p₁, p₂] →
    ∀ p₄ : Party5, p₄ ∉ [p₁, p₂, p₃] → ∀ p₅ : Party5, p₅ ∉ [p₁, p₂, p₃, p₄] →
      ∀ p₆ : Party5, p₆ ∉ [p₁, p₂, p₃, p₄, p₅] → Q (tup6 p₁ p₂ p₃ p₄ p₅ p₆)))

theorem lem_inj_not_mem {f : Party5 → Party5} (hf : Function.Injective f) (X : Party5)
    (l : List Party5) (h : X ∉ l) : f X ∉ l.map f := fun h' => by
  obtain ⟨Y, hY, hfY⟩ := List.mem_map.1 h'
  rw [hf hfY] at hY
  exact h hY

theorem lem_perm_forall {Q : (Party5 → Party5) → Prop} (h : PermForall Q) (f : Party5 → Party5)
    (hf : Function.Injective f) : Q f := by
  have hft : f = tup6 (f .A) (f .B) (f .C) (f .D) (f .E) (f .F) := by
    funext X
    cases X <;> rfl
  rw [hft]
  exact h _ _ (lem_inj_not_mem hf .B [.A] (by decide)) _
    (lem_inj_not_mem hf .C [.A, .B] (by decide)) _ (lem_inj_not_mem hf .D [.A, .B, .C] (by decide))
    _ (lem_inj_not_mem hf .E [.A, .B, .C, .D] (by decide)) _
    (lem_inj_not_mem hf .F [.A, .B, .C, .D, .E] (by decide))

def pOf : Fin 6 → Party5 := ![.A, .B, .C, .D, .E, .F]

def pFin (X : Party5) : Fin 6 := ⟨pIdx X, by cases X <;> decide⟩

theorem lem_pFin_pOf : (∀ k, pFin (pOf k) = k) ∧ Function.Injective pFin := by
  refine ⟨by decide, fun X Y h => ?_⟩
  cases X <;> cases Y <;> first | rfl | exact absurd h (by decide)

set_option maxHeartbeats 0 in
theorem lem_margin_pairs (x y : Site5) (hxy : x.idx < y.idx) :
    PermForall fun f => 1 ≤ marginZ fun v => f (pOf (mergeMap x y v)) := by
  cases x <;> cases y <;> first | exact absurd hxy (by decide) | decide +kernel

theorem lem_margin_merge (φ : Site5 → Party5) (hφ : Function.Surjective φ) (x y : Site5)
    (hlt : x.idx < y.idx) (he : φ x = φ y) : 1 ≤ marginZ φ := by
  set q : Fin 6 → Party5 := fun k => φ (mergeRep y k) with hq
  have hφq : φ = fun v => q (mergeMap x y v) := by
    funext v
    simp only [hq, mergeRep_mergeMap x y v hlt]
    by_cases hv : v = y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hv), hv, he]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
  have hs : Function.Surjective q := fun X => by
    obtain ⟨v, rfl⟩ := hφ X
    exact ⟨mergeMap x y v, (congrFun hφq v).symm⟩
  have hinj : Function.Injective q :=
    ((Fintype.bijective_iff_surjective_and_card q).2 ⟨hs, by decide⟩).1
  have hm : 1 ≤ marginZ fun v => q (pFin (pOf (mergeMap x y v))) :=
    lem_perm_forall (lem_margin_pairs x y hlt) (fun X => q (pFin X)) (hinj.comp lem_pFin_pOf.2)
  have e : (fun v => q (pFin (pOf (mergeMap x y v)))) = φ := by
    rw [hφq]
    funext v
    rw [lem_pFin_pOf.1]
  rw [e] at hm
  exact hm

theorem cor_five_bulk_margin (φ : Site5 → Party5) (hφ : Function.Surjective φ) :
    1 ≤ ineq5Left (fun S => bulk5 (Finset.univ.filter fun v => φ v ∈ S)) -
      ineq5Right (fun S => bulk5 (Finset.univ.filter fun v => φ v ∈ S)) := by
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by decide)
  have hm : 1 ≤ marginZ φ := by
    rcases lt_trichotomy x.idx y.idx with h | h | h
    · exact lem_margin_merge φ hφ x y h he
    · exact absurd (Site5.idx_injective h) hxy
    · exact lem_margin_merge φ hφ y x h he.symm
  have ht : (fun S => bulk5 (Finset.univ.filter fun v => φ v ∈ S)) =
      fun S => ((gLook φ S : ℕ) : ℝ) := by
    funext S
    rw [bulk5_eq, lem_h5_look, lem_sMask_filter]
    rfl
  rw [ht]
  have h1 : (1 : ℝ) ≤ (marginZ φ : ℝ) := by exact_mod_cast hm
  simp only [marginZ] at h1
  push_cast at h1
  simp only [ineq5Left, ineq5Right]
  linarith
def b5List : List ℕ :=
  [0, 91, 91, 182, 101, 182, 192, 213, 121, 212, 212, 263, 222, 243, 293, 252, 141, 222, 232,
    253, 232, 293, 263, 242, 262, 263, 253, 212, 273, 212, 202, 121, 121, 202, 212, 273, 212,
    253, 263, 262, 242, 263, 293, 232, 253, 232, 222, 141, 252, 293, 243, 222, 263, 212, 212,
    121, 213, 192, 182, 101, 182, 91, 91, 0]

def b5Look (S : Finset Party5) : ℕ := look 512 (pack 512 b5List) (pMask S)

theorem lem_b5_look : ∀ S : Finset Party5, b5 S = b5Look S := by
  decide +kernel

def hc1 : List (ℤ × Finset Party5) :=
  [(1, {.A}), (1, {.B}), (-1, {.A, .B})]

def hc2 : List (ℤ × Finset Party5) :=
  [(1, {.A, .B}), (1, {.A, .C}), (1, {.B, .C}), (-1, {.A}), (-1, {.B}), (-1, {.C}),
    (-1, {.A, .B, .C})]

def hc3 : List (ℤ × Finset Party5) :=
  [(1, {.A, .B, .C}), (1, {.A, .D, .E}), (1, {.B, .C, .D, .E}), (-1, {.A}), (-1, {.B, .C}),
    (-1, {.D, .E}), (-1, {.A, .B, .C, .D, .E})]

def hc4 : List (ℤ × Finset Party5) :=
  [(1, {.A, .B, .C}), (1, {.A, .B, .D}), (1, {.A, .C, .E}), (1, {.B, .D, .E}), (1, {.C, .D, .E}),
    (-1, {.A, .B}), (-1, {.A, .C}), (-1, {.B, .D}), (-1, {.C, .E}), (-1, {.D, .E}),
    (-1, {.A, .B, .C, .D, .E})]

def hc5 : List (ℤ × Finset Party5) :=
  [(1, {.A, .B, .C}), (1, {.A, .B, .D}), (1, {.A, .B, .E}), (1, {.A, .C, .D}), (1, {.A, .C, .E}),
    (1, {.A, .D, .E}), (1, {.B, .C, .E}), (1, {.B, .D, .E}), (1, {.C, .D, .E}), (-1, {.A, .B}),
    (-1, {.A, .C}), (-1, {.A, .D}), (-1, {.B, .E}), (-1, {.C, .E}), (-1, {.D, .E}),
    (-1, {.B, .C, .D}), (-1, {.A, .B, .C, .E}), (-1, {.A, .B, .D, .E}), (-1, {.A, .C, .D, .E})]

def hc6 : List (ℤ × Finset Party5) :=
  [(3, {.A, .B, .C}), (3, {.A, .B, .D}), (1, {.A, .B, .E}), (1, {.A, .C, .D}), (3, {.A, .C, .E}),
    (1, {.A, .D, .E}), (1, {.B, .C, .D}), (1, {.B, .C, .E}), (1, {.B, .D, .E}),
    (1, {.C, .D, .E}), (-2, {.A, .B}), (-2, {.A, .C}), (-1, {.A, .D}), (-1, {.A, .E}),
    (-1, {.B, .C}), (-2, {.B, .D}), (-2, {.C, .E}), (-1, {.D, .E}), (-2, {.A, .B, .C, .D}),
    (-2, {.A, .B, .C, .E}), (-1, {.A, .B, .D, .E}), (-1, {.A, .C, .D, .E})]

def hc7 : List (ℤ × Finset Party5) :=
  [(2, {.A, .B, .C}), (1, {.A, .B, .D}), (1, {.A, .B, .E}), (1, {.A, .C, .D}), (1, {.A, .D, .E}),
    (1, {.B, .C, .E}), (1, {.B, .D, .E}), (-1, {.A, .B}), (-1, {.A, .C}), (-1, {.A, .D}),
    (-1, {.B, .C}), (-1, {.B, .E}), (-1, {.D, .E}), (-1, {.A, .B, .C, .D}),
    (-1, {.A, .B, .C, .E}), (-1, {.A, .B, .D, .E})]

def hc8 : List (ℤ × Finset Party5) :=
  [(1, {.A, .D}), (1, {.B, .C}), (1, {.A, .B, .E}), (1, {.A, .C, .E}), (1, {.A, .D, .E}),
    (1, {.B, .D, .E}), (1, {.C, .D, .E}), (-1, {.A}), (-1, {.B}), (-1, {.C}), (-1, {.D}),
    (-1, {.A, .E}), (-1, {.D, .E}), (-1, {.B, .C, .E}), (-1, {.A, .B, .D, .E}),
    (-1, {.A, .C, .D, .E})]

def hcData : List (List (ℤ × Finset Party5)) := [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]

noncomputable def evalD (D : List (ℤ × Finset Party5)) (t : Finset Party5 → ℝ) : ℝ :=
  (D.map fun e => (e.1 : ℝ) * t e.2).sum

noncomputable def hcIneq (i : ℕ) (t : Finset Party5 → ℝ) : ℝ := evalD (hcData.getD i []) t

def permD (π : Party5 → Party5) (D : List (ℤ × Finset Party5)) : List (ℤ × Finset Party5) :=
  D.map fun e => (e.1, e.2.image π)

noncomputable def foldCoeff (G : (Finset Party5 → ℝ) → ℝ) (S : Finset Party5) : ℝ :=
  G (fun T => if T = S then 1 else 0) + G (fun T => if T = Sᶜ then 1 else 0)

def NZd (D : List (ℤ × Finset Party5)) (x : ℕ) : ℤ :=
  (D.map fun e =>
    e.1 * ((if pMask e.2 = x then 1 else 0) + (if pMask e.2 = 63 - x then 1 else 0))).sum

def valD (D : List (ℤ × Finset Party5)) : ℤ := (D.map fun e => e.1 * (b5Look e.2 : ℤ)).sum

theorem lem_pMask_eq : ∀ T S : Finset Party5,
    (T = S ↔ pMask T = pMask S) ∧ (T = Sᶜ ↔ pMask T = 63 - pMask S) := by
  decide +kernel

theorem lem_foldCoeff_evalD (D : List (ℤ × Finset Party5)) (S : Finset Party5) :
    foldCoeff (evalD D) S = (NZd D (pMask S) : ℝ) := by
  induction D with
  | nil => simp [foldCoeff, evalD, NZd]
  | cons e D ih =>
    have h1 : (if e.2 = S then (1 : ℝ) else 0) =
        ((if pMask e.2 = pMask S then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      by_cases h : e.2 = S
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
          ite_eq_left_of_eq_true _ _ (eq_true ((lem_pMask_eq e.2 S).1.1 h)), Int.cast_one]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false (mt (lem_pMask_eq e.2 S).1.2 h)), Int.cast_zero]
    have h2 : (if e.2 = Sᶜ then (1 : ℝ) else 0) =
        ((if pMask e.2 = 63 - pMask S then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      by_cases h : e.2 = Sᶜ
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
          ite_eq_left_of_eq_true _ _ (eq_true ((lem_pMask_eq e.2 S).2.1 h)), Int.cast_one]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false (mt (lem_pMask_eq e.2 S).2.2 h)), Int.cast_zero]
    have e1 : foldCoeff (evalD (e :: D)) S = (e.1 : ℝ) * (if e.2 = S then 1 else 0) +
        (e.1 : ℝ) * (if e.2 = Sᶜ then 1 else 0) + foldCoeff (evalD D) S := by
      simp only [foldCoeff, evalD, List.map_cons, List.sum_cons]
      ring
    have e2 : NZd (e :: D) (pMask S) = e.1 * ((if pMask e.2 = pMask S then 1 else 0) +
        (if pMask e.2 = 63 - pMask S then 1 else 0)) + NZd D (pMask S) := by
      simp only [NZd, List.map_cons, List.sum_cons]
    rw [e1, ih, h1, h2, e2]
    push_cast
    ring

theorem lem_evalD_b5 (D : List (ℤ × Finset Party5)) :
    evalD D (fun S => ((b5 S : ℕ) : ℝ)) = (valD D : ℝ) := by
  induction D with
  | nil => simp only [evalD, valD, List.map_nil, List.sum_nil, Int.cast_zero]
  | cons e D ih =>
    simp only [evalD, valD, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, lem_b5_look e.2]
    push_cast
    ring

theorem lem_evalD_perm (D : List (ℤ × Finset Party5)) (π : Party5 → Party5)
    (t : Finset Party5 → ℝ) : evalD D (fun S => t (S.image π)) = evalD (permD π D) t := by
  simp [evalD, permD, Function.comp_def]

theorem lem_hc7 (t : Finset Party5 → ℝ) :
    ineq5Left t - ineq5Right t = evalD (hcData.getD 6 []) t := by
  show _ = evalD hc7 t
  simp only [ineq5Left, ineq5Right, evalD, hc7, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  push_cast
  ring

abbrev hcCond (f : Party5 → Party5) (i : ℕ) : Prop :=
  ∀ S : Finset Party5, .F ∉ S →
    NZd (permD f (hcData.getD i [])) (pMask S) = NZd (hcData.getD 6 []) (pMask S)

set_option maxHeartbeats 0 in
theorem lem_hc_perms : ∀ i : Fin 8, PermForall fun f =>
    ((hcCond f i ∧ valD (permD f (hcData.getD i [])) = -4) ∨
      (¬ hcCond f i ∧ 0 ≤ valD (permD f (hcData.getD i [])))) ∧
    ((i = 1 ∨ i = 2) → 0 < valD (permD f (hcData.getD i []))) := by
  intro i
  fin_cases i <;> decide +kernel

theorem lem_hc_perm (i : Fin 8) (π : Equiv.Perm Party5) :
    ((hcCond π i ∧ valD (permD π (hcData.getD i [])) = -4) ∨
      (¬ hcCond π i ∧ 0 ≤ valD (permD π (hcData.getD i [])))) ∧
    ((i = 1 ∨ i = 2) → 0 < valD (permD π (hcData.getD i []))) :=
  lem_perm_forall (lem_hc_perms i) π π.injective

theorem lem_hc_value (i : ℕ) (π : Equiv.Perm Party5) :
    hcIneq i (fun S => 10 * boundary5 (S.image π)) = (valD (permD π (hcData.getD i [])) : ℝ) := by
  have e : (fun S : Finset Party5 => 10 * boundary5 (S.image π)) =
      fun S => ((b5 (S.image π) : ℕ) : ℝ) := by
    funext S
    rw [boundary5_eq]
    ring
  rw [e]
  exact (lem_evalD_perm (hcData.getD i []) π fun T => ((b5 T : ℕ) : ℝ)).trans (lem_evalD_b5 _)

theorem lem_hc_cond (i : ℕ) (π : Equiv.Perm Party5) :
    (∀ S : Finset Party5, .F ∉ S → foldCoeff (fun t => hcIneq i fun S => t (S.image π)) S =
      foldCoeff (fun t => ineq5Left t - ineq5Right t) S) ↔ hcCond π i := by
  have hG : (fun t : Finset Party5 → ℝ => hcIneq i fun S => t (S.image π)) =
      evalD (permD π (hcData.getD i [])) := funext fun t => lem_evalD_perm _ _ _
  have h7 : (fun t : Finset Party5 → ℝ => ineq5Left t - ineq5Right t) =
      evalD (hcData.getD 6 []) := funext lem_hc7
  rw [hG, h7]
  simp only [hcCond, lem_foldCoeff_evalD, Int.cast_inj]

theorem cor_five_facets_a (i : Fin 8) (π : Equiv.Perm Party5) :
    ((∀ S : Finset Party5, .F ∉ S → foldCoeff (fun t => hcIneq i fun S => t (S.image π)) S =
        foldCoeff (fun t => ineq5Left t - ineq5Right t) S) →
      hcIneq i (fun S => 10 * boundary5 (S.image π)) = -4) ∧
    (¬ (∀ S : Finset Party5, .F ∉ S → foldCoeff (fun t => hcIneq i fun S => t (S.image π)) S =
        foldCoeff (fun t => ineq5Left t - ineq5Right t) S) →
      0 ≤ hcIneq i (fun S => 10 * boundary5 (S.image π))) := by
  rw [lem_hc_cond, lem_hc_value]
  rcases (lem_hc_perm i π).1 with ⟨hc, hv⟩ | ⟨hc, hv⟩
  · exact ⟨fun _ => by exact_mod_cast hv, fun h => absurd hc h⟩
  · exact ⟨fun h => absurd h hc, fun _ => by exact_mod_cast hv⟩

theorem cor_five_facets_b (i : Fin 8) (hi : i = 1 ∨ i = 2) (π : Equiv.Perm Party5) :
    0 < hcIneq i (fun S => 10 * boundary5 (S.image π)) := by
  rw [lem_hc_value]
  exact_mod_cast (lem_hc_perm i π).2 hi

def zeroPairs : List (Finset Party5) :=
  [{.A, .B}, {.A, .D}, {.B, .C}, {.B, .D}, {.B, .E}, {.B, .F}, {.C, .D}, {.D, .E}, {.D, .F}]

theorem lem_mutual_look : ∀ X Y : Party5, X ≠ Y →
    (({X, Y} : Finset Party5) ∈ zeroPairs → b5Look {X} + b5Look {Y} = b5Look ({X} ∪ {Y})) ∧
    (({X, Y} : Finset Party5) ∉ zeroPairs → b5Look ({X} ∪ {Y}) < b5Look {X} + b5Look {Y}) := by
  decide +kernel

theorem cor_five_facets_c (X Y : Party5) (hXY : X ≠ Y) :
    (({X, Y} : Finset Party5) ∈ zeroPairs → mutualInfo (fun S => 10 * boundary5 S) {X} {Y} = 0) ∧
    (({X, Y} : Finset Party5) ∉ zeroPairs →
      0 < mutualInfo (fun S => 10 * boundary5 S) {X} {Y}) := by
  have e : ∀ S, 10 * boundary5 S = (b5Look S : ℝ) := fun S => by
    rw [boundary5_eq, lem_b5_look]
    ring
  have h := lem_mutual_look X Y hXY
  simp only [mutualInfo, e]
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have h' : ((b5Look {X} + b5Look {Y} : ℕ) : ℝ) = (b5Look ({X} ∪ {Y}) : ℝ) := by
      exact_mod_cast h.1 hm
    push_cast at h'
    linarith
  · have h' : ((b5Look ({X} ∪ {Y}) : ℕ) : ℝ) < ((b5Look {X} + b5Look {Y} : ℕ) : ℝ) := by
      exact_mod_cast h.2 hm
    push_cast at h'
    linarith

end P0014
