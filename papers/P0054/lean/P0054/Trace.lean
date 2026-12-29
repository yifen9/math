module

public import P0054.Uniform
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

namespace P0054

open B0165 Finset Module LinearMap InnerProductSpace Real Classical

noncomputable section

variable {L R : Type} [Fintype L] [Fintype R] {E : L → R → Prop} {d₁ d₂ : ℕ}

theorem norm_sq_gramMap_basisFun (hb : IsBiregular E d₁ d₂) (x : L) :
    ‖gramMap E (EuclideanSpace.basisFun L ℝ x)‖ ^ 2 = d₁ := by
  rw [norm_sq_euclidean]
  have h : ∀ y, gramMap E (EuclideanSpace.basisFun L ℝ x) y = biadjacency E x y := by
    intro y
    rw [gramMap_apply]
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  simp only [h, sq, biadjacency_mul_self]
  rw [sum_biadjacency_right, hb.1 x]

theorem sum_sq_singularValue (hb : IsBiregular E d₁ d₂) :
    ∑ i : Fin (Fintype.card L), singularValue E i ^ 2 = Fintype.card L * d₁ := by
  have h1 := (gramMap E).isSymmetric_adjoint_comp_self.trace_eq_sum_eigenvalues
    (finrank_euclidean (L := L))
  rw [trace_eq_sum_inner _ (EuclideanSpace.basisFun L ℝ)] at h1
  have hterm : ∀ x : L, inner ℝ (EuclideanSpace.basisFun L ℝ x)
      ((adjoint (gramMap E) ∘ₗ gramMap E) (EuclideanSpace.basisFun L ℝ x)) = (d₁ : ℝ) := by
    intro x
    rw [real_inner_comm, inner_adjoint_comp_self, real_inner_self_eq_norm_sq,
      norm_sq_gramMap_basisFun hb]
  simp only [hterm, sum_const, card_univ, nsmul_eq_mul, RCLike.ofReal_real_eq_id,
    id_eq] at h1
  rw [h1]
  exact sum_congr rfl fun i _ => (gramMap E).sq_singularValues_fin finrank_euclidean i

theorem singularValue_eq_zero_of_card_le {i : ℕ} (hi : Fintype.card R ≤ i) :
    singularValue E i = 0 := by
  rw [singularValue_eq, singularValues_eq_zero_iff_le_finrank_range]
  refine le_trans (Submodule.finrank_le _) ?_
  rw [finrank_euclideanSpace]
  exact hi

theorem trace_lower_aux (hb : IsBiregular E d₁ d₂) [Nonempty L] {w : ℕ}
    (hw : min (Fintype.card L) (Fintype.card R) = w + 1) :
    (Fintype.card L : ℝ) * d₁ - d₁ * d₂ ≤ w * singularValue E 1 ^ 2 := by
  have hsum := sum_sq_singularValue hb
  rw [Fin.sum_univ_eq_sum_range (fun i => singularValue E i ^ 2)] at hsum
  have hsub : ∑ i ∈ range (w + 1), singularValue E i ^ 2 =
      ∑ i ∈ range (Fintype.card L), singularValue E i ^ 2 := by
    refine sum_subset (range_subset_range.2 (by omega)) fun i hi hni => ?_
    rw [mem_range] at hi hni
    rw [singularValue_eq_zero_of_card_le (by omega)]
    ring
  rw [← hsub, sum_range_succ', singularValue_zero_sq hb] at hsum
  have hle : ∑ i ∈ range w, singularValue E (i + 1) ^ 2 ≤
      ∑ _i ∈ range w, singularValue E 1 ^ 2 :=
    sum_le_sum fun i _ => pow_le_pow_left₀ ((gramMap E).singularValues_nonneg _)
      ((gramMap E).singularValues_antitone (by omega)) 2
  rw [sum_const, card_range, nsmul_eq_mul] at hle
  linarith

theorem cor_trace_lower {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R}
    (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y)
    (hv : 1 < min (Fintype.card L) (Fintype.card R)) :
    ((edgeCount E : ℝ) - d₁ * d₂) / ((min (Fintype.card L) (Fintype.card R) : ℕ) - 1) ≤
        singularValue E 1 ^ 2 ∧
      (1 - exp (-mutualInfo μ X Y)) * max (d₁ : ℝ) d₂ ≤
        ((edgeCount E : ℝ) - d₁ * d₂) / ((min (Fintype.card L) (Fintype.card R) : ℕ) - 1) := by
  obtain ⟨hm, hn, hd1, hd2, -⟩ := hE.pos_facts hb hμ
  have : Nonempty L := Fintype.card_pos_iff.1 (by exact_mod_cast hm)
  have : Nonempty R := Fintype.card_pos_iff.1 (by exact_mod_cast hn)
  obtain ⟨w, hw⟩ : ∃ w, min (Fintype.card L) (Fintype.card R) = w + 1 :=
    ⟨min (Fintype.card L) (Fintype.card R) - 1, by omega⟩
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
  have hvw : ((min (Fintype.card L) (Fintype.card R) : ℕ) : ℝ) - 1 = w := by
    rw [hw]
    push_cast
    ring
  have hN1 := edgeCount_of_isBiregular hb
  have hN2 := edgeCount_of_isBiregular' hb
  have hmain := trace_lower_aux hb hw
  rw [hvw]
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by linarith), hN1]
    linarith
  · rw [exp_neg_mutualInfo hb hμ hE, le_div_iff₀ (by linarith)]
    have hdm : (d₂ : ℝ) ≤ Fintype.card L := degree_le_card hb (Classical.arbitrary R)
    have hdn : (d₁ : ℝ) ≤ Fintype.card R := by
      have h := card_le_univ (univ.filter (E (Classical.arbitrary L)))
      rw [hb.1] at h
      exact_mod_cast h
    rcases le_total (Fintype.card L) (Fintype.card R) with hLR | hLR
    · have hwm : (w : ℝ) = Fintype.card L - 1 := by
        rw [← hvw, min_eq_left hLR]
      have hLR' : (Fintype.card L : ℝ) ≤ Fintype.card R := by exact_mod_cast hLR
      have h21 : (d₂ : ℝ) ≤ d₁ := by nlinarith [mul_nonneg (sub_nonneg.2 hLR') hd2.le]
      rw [max_eq_left h21]
      set t := (d₂ : ℝ) / Fintype.card L with ht
      have hd2t : (d₂ : ℝ) = t * Fintype.card L := by
        rw [ht, div_mul_cancel₀ _ hm.ne']
      have ht1 : t ≤ 1 := by
        rw [ht, div_le_one hm]
        exact hdm
      have key : (edgeCount E : ℝ) - d₁ * d₂ - (1 - t) * d₁ * w = d₁ * (1 - t) := by
        rw [hN1, hwm, hd2t]
        ring
      nlinarith [mul_nonneg hd1.le (sub_nonneg.2 ht1)]
    · have hwn : (w : ℝ) = Fintype.card R - 1 := by
        rw [← hvw, min_eq_right hLR]
      have hLR' : (Fintype.card R : ℝ) ≤ Fintype.card L := by exact_mod_cast hLR
      have h12 : (d₁ : ℝ) ≤ d₂ := by nlinarith [mul_nonneg (sub_nonneg.2 hLR') hd1.le]
      rw [max_eq_right h12]
      set s := (d₁ : ℝ) / Fintype.card R with hs
      have hd1s : (d₁ : ℝ) = s * Fintype.card R := by
        rw [hs, div_mul_cancel₀ _ hn.ne']
      have hts : (d₂ : ℝ) / Fintype.card L = s := by
        rw [hs, div_eq_div_iff hm.ne' hn.ne']
        linarith
      have hs1 : s ≤ 1 := by
        rw [hs, div_le_one hn]
        exact hdn
      rw [hts]
      have key : (edgeCount E : ℝ) - d₁ * d₂ - (1 - s) * d₂ * w = d₂ * (1 - s) := by
        rw [hN2, hwn, hd1s]
        ring
      nlinarith [mul_nonneg hd2.le (sub_nonneg.2 hs1)]

end

end P0054
