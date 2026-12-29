module

public import P0024.Theorems

@[expose] public section

namespace P0024

open Finset Matrix B0034.Statements B0061.Statements B0061
open scoped Kronecker

section Submod

variable {α : Type*} [DecidableEq α]

theorem bern_ge_mul_of_submod {g : Finset α → ℝ} (hg : Submodular g) (hg0 : g ∅ = 0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (U : Finset α) : s * g U ≤ bern s U g := by
  induction U using Finset.induction_on with
  | empty => rw [bern_empty, hg0, mul_zero]
  | insert u U hu ih =>
    have e : ∀ V : Finset α, V ∪ {u} = insert u V := fun V => by
      rw [Finset.union_comm, ← Finset.insert_eq]
    have h1 : ∀ Y ⊆ U, g Y + (g (insert u U) - g U) ≤ g (insert u Y) := fun Y hY => by
      have h := hg.diff_le hY (Finset.disjoint_singleton_left.mpr hu)
      rw [e, e] at h
      linarith
    have h2 : bern s U g + (g (insert u U) - g U) ≤ bern s U (fun Y => g (insert u Y)) := by
      rw [← bern_const s U (g (insert u U) - g U), ← bern_add]
      exact bern_mono hs0 hs1 h1
    rw [bern_insert hu]
    nlinarith [mul_le_mul_of_nonneg_left h2 hs0, ih]

theorem bern_ge_mul_one_sub_of_submod {q : Finset α → ℝ} (hq : Submodular q) {Ω : Finset α}
    (hq0 : ∀ S ⊆ Ω, 0 ≤ q S) (hqe : q ∅ = 0) (hqΩ : q Ω = 0) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {i : α} (hi : i ∈ Ω) : s * (1 - s) * q {i} ≤ bern s Ω q := by
  obtain ⟨R, hiR, rfl⟩ : ∃ R, i ∉ R ∧ insert i R = Ω :=
    ⟨Ω.erase i, Finset.notMem_erase i Ω, Finset.insert_erase hi⟩
  have hg1 : Submodular (fun Y => q (insert i Y) - q {i}) := fun S T => by
    have h := hq (insert i S) (insert i T)
    rw [← Finset.insert_inter_distrib, ← Finset.insert_union_distrib] at h
    show q (insert i (S ∩ T)) - q {i} + (q (insert i (S ∪ T)) - q {i}) ≤
      q (insert i S) - q {i} + (q (insert i T) - q {i})
    linarith
  have h1 := bern_ge_mul_of_submod hg1 (by simp) hs0 hs1 R
  rw [bern_sub, bern_const, hqΩ] at h1
  have h2 := bern_ge_mul_of_submod hq hqe hs0 hs1 R
  have h3 : 0 ≤ q R := hq0 R (Finset.subset_insert i R)
  have h4 : 0 ≤ bern s R q := by nlinarith
  rw [bern_insert hiR]
  nlinarith [mul_le_mul_of_nonneg_left (show (1 - s) * q {i} ≤
    bern s R (fun Y => q (insert i Y)) by linarith) hs0, mul_nonneg (sub_nonneg.mpr hs1) h4]

end Submod

section Cols

variable {G : Type*} [Fintype G] [DecidableEq G] {K : Type*} [Field K] {d : ℕ}

omit [Fintype G] [DecidableEq G] [Field K] in
theorem range_submatrix_col (M : Matrix G (Fin d) K) (Y : Finset (Fin d)) :
    Set.range (M.submatrix id ((↑) : ↥Y → Fin d)).col = M.col '' ↑Y := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j.1, j.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

omit [DecidableEq G] in
theorem rank_cols_mono_of_subset (M : Matrix G (Fin d) K) {Y Y' : Finset (Fin d)} (h : Y ⊆ Y') :
    (M.submatrix id ((↑) : ↥Y → Fin d)).rank ≤ (M.submatrix id ((↑) : ↥Y' → Fin d)).rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, range_submatrix_col,
    range_submatrix_col]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h)))

omit [DecidableEq G] in
theorem rank_cols_submodular (M : Matrix G (Fin d) K) :
    Submodular (fun Y : Finset (Fin d) => ((M.submatrix id ((↑) : ↥Y → Fin d)).rank : ℝ)) := by
  intro S T
  show ((M.submatrix id ((↑) : ↥(S ∩ T) → Fin d)).rank : ℝ) +
      ((M.submatrix id ((↑) : ↥(S ∪ T) → Fin d)).rank : ℝ) ≤
    ((M.submatrix id ((↑) : ↥S → Fin d)).rank : ℝ) +
      ((M.submatrix id ((↑) : ↥T → Fin d)).rank : ℝ)
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, range_submatrix_col,
    range_submatrix_col, range_submatrix_col, range_submatrix_col]
  have h1 : Submodule.span K (M.col '' ↑(S ∩ T)) ≤
      Submodule.span K (M.col '' ↑S) ⊓ Submodule.span K (M.col '' ↑T) :=
    le_inf (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
      (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
  have h2 : Submodule.span K (M.col '' ↑(S ∪ T)) =
      Submodule.span K (M.col '' ↑S) ⊔ Submodule.span K (M.col '' ↑T) := by
    rw [Finset.coe_union, Set.image_union, Submodule.span_union]
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K (M.col '' ↑S))
    (Submodule.span K (M.col '' ↑T))
  have h4 := Submodule.finrank_mono h1
  rw [h2]
  have h5 : Module.finrank K (Submodule.span K (M.col '' ↑(S ∩ T))) +
      Module.finrank K ↥(Submodule.span K (M.col '' ↑S) ⊔ Submodule.span K (M.col '' ↑T)) ≤
      Module.finrank K (Submodule.span K (M.col '' ↑S)) +
        Module.finrank K (Submodule.span K (M.col '' ↑T)) := by
    omega
  exact_mod_cast h5

omit [DecidableEq G] in
theorem bern_rank_cols_ge_ind [DecidableEq K] (M : Matrix G (Fin d) K)
    (hM : M.rank = Fintype.card G) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s * Fintype.card G + s * (1 - s) *
        (if Fintype.card G < (univ.filter fun i => M.col i ≠ 0).card then 1 else 0) ≤
      bern s univ (fun Y : Finset (Fin d) => ((M.submatrix id ((↑) : ↥Y → Fin d)).rank : ℝ)) := by
  obtain ⟨β, -, hβ1, hβ2⟩ := B0034.exists_cols_indep M univ
  have hrank_univ : (M.submatrix id ((↑) : ↥(univ : Finset (Fin d)) → Fin d)).rank = M.rank := by
    have e : M.submatrix id ((↑) : ↥(univ : Finset (Fin d)) → Fin d) =
        M.submatrix (Equiv.refl G) (Equiv.subtypeUnivEquiv Finset.mem_univ) := rfl
    rw [e, Matrix.rank_submatrix]
  rw [hrank_univ, hM] at hβ1
  have hli : LinearIndependent K (M.submatrix id ((↑) : ↥β → Fin d)).col := by
    refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
    rw [Fintype.card_coe, ← hβ2]
    exact Matrix.rank_eq_finrank_span_cols _
  have hsub : ∀ Y : Finset (Fin d),
      (M.submatrix id ((↑) : ↥(Y ∩ β) → Fin d)).rank = (Y ∩ β).card := by
    intro Y
    have hli' : LinearIndependent K (M.submatrix id ((↑) : ↥(Y ∩ β) → Fin d)).col :=
      hli.comp (fun j : ↥(Y ∩ β) => (⟨j.1, (Finset.mem_inter.mp j.2).2⟩ : ↥β))
        fun a b h => Subtype.ext (congrArg (Subtype.val : ↥β → Fin d) h)
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli', Fintype.card_coe]
  have hβF : β ⊆ univ.filter fun i => M.col i ≠ 0 := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hli.ne_zero (⟨j, hj⟩ : ↥β)⟩
  obtain ⟨q, hq⟩ : ∃ q : Finset (Fin d) → ℝ, ∀ Y, q Y =
      ((M.submatrix id ((↑) : ↥Y → Fin d)).rank : ℝ) - (Y ∩ β).card := ⟨_, fun _ => rfl⟩
  have hqs : Submodular q := by
    intro S T
    have h : ((M.submatrix id ((↑) : ↥(S ∩ T) → Fin d)).rank : ℝ) +
        ((M.submatrix id ((↑) : ↥(S ∪ T) → Fin d)).rank : ℝ) ≤
      ((M.submatrix id ((↑) : ↥S → Fin d)).rank : ℝ) +
        ((M.submatrix id ((↑) : ↥T → Fin d)).rank : ℝ) := rank_cols_submodular M S T
    have hc : (((S ∩ T) ∩ β).card : ℝ) + ((S ∪ T) ∩ β).card = (S ∩ β).card + (T ∩ β).card := by
      have e1 : (S ∩ T) ∩ β = (S ∩ β) ∩ (T ∩ β) := by
        ext a
        simp only [Finset.mem_inter]
        tauto
      have e2 : (S ∪ T) ∩ β = (S ∩ β) ∪ (T ∩ β) := Finset.union_inter_distrib_right S T β
      rw [e1, e2, add_comm]
      exact_mod_cast Finset.card_union_add_card_inter (S ∩ β) (T ∩ β)
    rw [hq, hq, hq, hq]
    linarith
  have hq0 : ∀ Y ⊆ (univ : Finset (Fin d)), 0 ≤ q Y := fun Y _ => by
    rw [hq, sub_nonneg, ← hsub Y]
    exact_mod_cast rank_cols_mono_of_subset M Finset.inter_subset_left
  have hqe : q ∅ = 0 := by
    rw [hq, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, sub_zero, Nat.cast_eq_zero,
      ← Nat.le_zero]
    exact (Matrix.rank_le_card_width _).trans_eq (by simp)
  have hqu : q univ = 0 := by
    rw [hq, hrank_univ, hM, Finset.univ_inter, hβ1, sub_self]
  have hE : bern s univ (fun Y : Finset (Fin d) =>
      ((M.submatrix id ((↑) : ↥Y → Fin d)).rank : ℝ)) =
      s * Fintype.card G + bern s univ q := by
    have e : ∀ Y : Finset (Fin d), ((M.submatrix id ((↑) : ↥Y → Fin d)).rank : ℝ) =
        ((Y ∩ β).card : ℝ) + q Y := fun Y => by
      rw [hq]
      ring
    rw [bern_congr fun Y _ => e Y, bern_add,
      bern_inter (Finset.subset_univ β) s (fun Y => (Y.card : ℝ)), bern_card, hβ1]
  rw [hE]
  by_cases hc : Fintype.card G < (univ.filter fun i => M.col i ≠ 0).card
  · rw [ite_eq_left hc, mul_one]
    have hlt : β.card < (univ.filter fun i => M.col i ≠ 0).card := by
      rw [hβ1]
      exact hc
    obtain ⟨i₀, hi₀F, hi₀β⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hcol : M.col i₀ ≠ 0 := (Finset.mem_filter.mp hi₀F).2
    have hq1 : 1 ≤ q {i₀} := by
      have hint : ({i₀} ∩ β : Finset (Fin d)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun a ha => by
          rw [Finset.mem_inter, Finset.mem_singleton] at ha
          exact hi₀β (ha.1 ▸ ha.2))
      rw [hq, hint, Nat.cast_zero, sub_zero, Nat.one_le_cast, Nat.one_le_iff_ne_zero, ne_eq,
        Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero]
      intro h0
      have hmem : M.col i₀ ∈ Submodule.span K
          (Set.range (M.submatrix id ((↑) : ↥({i₀} : Finset (Fin d)) → Fin d)).col) :=
        Submodule.subset_span ⟨⟨i₀, Finset.mem_singleton_self i₀⟩, rfl⟩
      rw [h0, Submodule.mem_bot] at hmem
      exact hcol hmem
    have h := bern_ge_mul_one_sub_of_submod hqs hq0 hqe hqu hs0 hs1 (Finset.mem_univ i₀)
    have hss : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.mpr hs1)
    nlinarith [mul_le_mul_of_nonneg_left hq1 hss]
  · rw [ite_eq_right hc, mul_zero, add_zero]
    have h := bern_nonneg hs0 hs1 (Ω := univ) hq0
    linarith

end Cols

section Kron

variable {κ K : Type*} [Fintype κ] [DecidableEq κ] [Field K] {d : ℕ}

theorem exists_perm_inv_ne_zero {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) :
    ∃ σ : Equiv.Perm (Fin d), ∀ i, A⁻¹ (σ i) i ≠ 0 := by
  have hAinv : IsUnit A⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hA
  have hdet : A⁻¹.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hAinv).ne_zero
  by_contra h
  push Not at h
  apply hdet
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨i, hi⟩ := h σ
  rw [Finset.prod_eq_zero (f := fun j => A⁻¹ (σ j) j) (Finset.mem_univ i) hi, smul_zero]

theorem defect_kron_ge_sharp {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A) (Q : Matrix κ κ K) {x : κ} {S' : Finset κ} (hx : x ∉ S') {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    s * (1 - s) * (marginalGain Q t x S' * (1 - marginalGain Q t x S')) ≤
      defect (expRank (A ⊗ₖ Q) t) s x ((univ : Finset (Fin d)) ×ˢ S') := by
  have : DecidableEq K := Classical.decEq K
  have hAinv : IsUnit A⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hA
  obtain ⟨χ, hχ⟩ : ∃ χ : Finset κ → ℝ, ∀ T',
      χ T' = (cfgRank Q (insert x S') T' : ℝ) - cfgRank Q S' T' := ⟨_, fun _ => rfl⟩
  have hχz : bern t univ χ = marginalGain Q t x S' := by
    rw [marginalGain_eq, Finset.erase_eq_of_notMem hx]
    exact bern_congr fun T' _ => hχ T'
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin d × κ) → Finset (Fin d), ∀ T, G T = univ.filter fun j =>
      cfgRank Q (insert x S') (rowSlice T j) = cfgRank Q S' (rowSlice T j) + 1 :=
    ⟨_, fun _ => rfl⟩
  have hχG : ∀ T j, χ (rowSlice T j) = if j ∈ G T then 1 else 0 := fun T j => by
    have hmem : j ∈ G T ↔ cfgRank Q (insert x S') (rowSlice T j) =
        cfgRank Q S' (rowSlice T j) + 1 := by
      rw [hG, Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ j)
    rw [hχ]
    rcases cfgRank_insert_left Q x S' (rowSlice T j) with h | h
    · have hn : j ∉ G T := fun h' => by
        have h'' := hmem.mp h'
        omega
      rw [ite_eq_right hn, h, sub_self]
    · rw [ite_eq_left (hmem.mpr h), h, Nat.cast_succ]
      ring
  have hcardG : ∀ T, ((G T).card : ℝ) = ∑ j, χ (rowSlice T j) := fun T => by
    simp only [hχG]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hX : ∀ T, (cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪
        (univ : Finset (Fin d)) ×ˢ {x}) T : ℝ) -
      cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T = (G T).card := fun T => by
    have e : (univ : Finset (Fin d)) ×ˢ S' ∪ (univ : Finset (Fin d)) ×ˢ {x} =
        (univ : Finset (Fin d)) ×ˢ insert x S' := by
      rw [← Finset.product_union, Finset.union_comm, ← Finset.insert_eq]
    rw [e, cfgRank_kron_univ_left hA, cfgRank_kron_univ_left hA, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib, hcardG]
    exact Finset.sum_congr rfl fun j _ => (hχ _).symm
  obtain ⟨σ, hσ⟩ := exists_perm_inv_ne_zero hA
  obtain ⟨-, i₀, j, j', hjj', hj, hj'⟩ := not_monomial_inv hA hA'
  obtain ⟨jn, hjn, hjnm⟩ : ∃ jn, A⁻¹ jn i₀ ≠ 0 ∧ jn ≠ σ i₀ := by
    by_cases h : j = σ i₀
    · exact ⟨j', hj', fun h' => hjj' (h.trans h'.symm)⟩
    · exact ⟨j, hj, h⟩
  have hT : ∀ T : Finset (Fin d × κ),
      s * (1 - s) * (χ (rowSlice T jn) * (1 - χ (rowSlice T (σ i₀)))) ≤
        bern s univ (fun Y : Finset (Fin d) =>
          (cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪ Y ×ˢ {x}) T : ℝ) -
            cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T) -
          s * ((cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪
            (univ : Finset (Fin d)) ×ˢ {x}) T : ℝ) -
            cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T) := by
    intro T
    have hrank : ((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).rank = Fintype.card ↥(G T) := by
      rw [B0034.rank_rows_of_isUnit _ hAinv, Fintype.card_coe]
    have hcols := bern_rank_cols_ge_ind ((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id) hrank
      hs0 hs1
    have hblock : ∀ Y : Finset (Fin d),
        ((((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).submatrix id
          ((↑) : ↥Y → Fin d)).rank : ℝ) ≤
        (cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪ Y ×ˢ {x}) T : ℝ) -
          cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T := fun Y => by
      have h := cfgRank_kron_block hA Q x S' T Y
      rw [← hG T] at h
      have h' : (((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).submatrix id
          ((↑) : ↥Y → Fin d)).rank + cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T ≤
          cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪ Y ×ˢ {x}) T := h
      have h'' : ((((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).submatrix id
          ((↑) : ↥Y → Fin d)).rank : ℝ) +
          cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T ≤
          cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪ Y ×ˢ {x}) T := by
        exact_mod_cast h'
      linarith
    have hind : χ (rowSlice T jn) * (1 - χ (rowSlice T (σ i₀))) ≤
        if Fintype.card ↥(G T) < (univ.filter fun i =>
          ((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).col i ≠ 0).card then 1 else 0 := by
      rw [hχG, hχG]
      by_cases hn : jn ∈ G T
      · by_cases hm : σ i₀ ∈ G T
        · rw [ite_eq_left hn, ite_eq_left hm]
          split_ifs <;> norm_num
        · have hsub : insert i₀ ((G T).image σ.symm) ⊆ univ.filter fun i =>
              ((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).col i ≠ 0 := by
            intro i hi
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ i, ?_⟩
            rcases Finset.mem_insert.mp hi with hi | hi
            · intro h0
              have h1 := congrFun h0 ⟨jn, hn⟩
              rw [hi] at h1
              exact hjn h1
            · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hi
              intro h0
              have h1 := congrFun h0 ⟨g, hg⟩
              apply hσ (σ.symm g)
              rw [Equiv.apply_symm_apply]
              exact h1
          have hnot : i₀ ∉ (G T).image σ.symm := by
            intro h
            obtain ⟨g, hg, hgi⟩ := Finset.mem_image.mp h
            apply hm
            rw [← hgi, Equiv.apply_symm_apply]
            exact hg
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective _ σ.symm.injective] at hcard
          have hlt : Fintype.card ↥(G T) < (univ.filter fun i =>
              ((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).col i ≠ 0).card := by
            rw [Fintype.card_coe]
            omega
          rw [ite_eq_left hn, ite_eq_right hm, ite_eq_left hlt]
          norm_num
      · rw [ite_eq_right hn]
        split_ifs <;> norm_num
    have hmono := bern_mono hs0 hs1 (Ω := univ) fun Y _ => hblock Y
    have hss : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.mpr hs1)
    rw [Fintype.card_coe] at hcols hind
    rw [hX T]
    nlinarith [mul_le_mul_of_nonneg_left hind hss]
  have hdefect : defect (expRank (A ⊗ₖ Q) t) s x ((univ : Finset (Fin d)) ×ˢ S') =
      bern t univ (fun T => bern s univ (fun Y : Finset (Fin d) =>
          (cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪ Y ×ˢ {x}) T : ℝ) -
            cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T) -
          s * ((cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪
            (univ : Finset (Fin d)) ×ˢ {x}) T : ℝ) -
            cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T)) := by
    unfold defect expRank
    rw [bern_comm]
    simp only [bern_sub, bern_const, bern_const_mul]
    ring
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ : ∃ ψ : Fin d → Finset κ → ℝ, ψ jn = χ ∧
      ψ (σ i₀) = (fun T' => 1 - χ T') ∧ ∀ j, j ≠ jn ∧ j ≠ σ i₀ → ψ j = fun _ => 1 :=
    ⟨fun j => if j = jn then χ else if j = σ i₀ then (fun T' => 1 - χ T') else (fun _ => 1),
      by simp, by simp [hjnm.symm], fun j hj => by simp [hj.1, hj.2]⟩
  have e : ∀ T : Finset (Fin d × κ), χ (rowSlice T jn) * (1 - χ (rowSlice T (σ i₀))) =
      ∏ j, ψ j (rowSlice T j) := fun T => by
    have h2 : ∀ j, j ≠ jn ∧ j ≠ σ i₀ → ψ j (rowSlice T j) = 1 := fun j hj => by
      rw [hψ3 j hj]
    rw [Fintype.prod_eq_mul jn (σ i₀) hjnm h2, hψ1, hψ2]
  have h3 : ∀ j, j ≠ jn ∧ j ≠ σ i₀ → bern t univ (ψ j) = 1 := fun j hj => by
    rw [hψ3 j hj, bern_const]
  have hb1 : bern t univ (ψ jn) = marginalGain Q t x S' := by
    rw [hψ1, hχz]
  have hb2 : bern t univ (ψ (σ i₀)) = 1 - marginalGain Q t x S' := by
    rw [hψ2, bern_sub, bern_const, ← hχz]
  have hprod : bern t univ (fun T => χ (rowSlice T jn) * (1 - χ (rowSlice T (σ i₀)))) =
      marginalGain Q t x S' * (1 - marginalGain Q t x S') := by
    rw [bern_congr fun T _ => e T, bern_prod_rowSlice t ψ,
      Fintype.prod_eq_mul jn (σ i₀) hjnm h3, hb1, hb2]
  rw [hdefect]
  calc s * (1 - s) * (marginalGain Q t x S' * (1 - marginalGain Q t x S'))
      = bern t univ (fun T => s * (1 - s) *
          (χ (rowSlice T jn) * (1 - χ (rowSlice T (σ i₀))))) := by
        rw [bern_const_mul, hprod]
    _ ≤ _ := bern_mono ht0 ht1 fun T _ => hT T

end Kron

end P0024
