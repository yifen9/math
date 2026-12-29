module

public import P0053.Theorems

@[expose] public section

namespace P0053

open Finset Real B0167 B0167.Statements

noncomputable section

variable {n s : ℕ}

theorem fieldLaw_pos {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a)
    {σ : Fin n → Fin s} (hσ : σ ∈ colourings k) : 0 < fieldLaw k A σ := by
  unfold fieldLaw
  rw [ite_eq_left hσ]
  exact div_pos (prod_field_pos hA σ) (Finset.sum_pos (fun τ _ => prod_field_pos hA τ) ⟨σ, hσ⟩)

theorem sum_fieldLaw_ne_zero {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a)
    {E : Finset (Fin n → Fin s)} (hEk : E ⊆ colourings k) (hE : E.Nonempty) :
    ∑ σ ∈ E, fieldLaw k A σ ≠ 0 :=
  (Finset.sum_pos (fun _ hσ => fieldLaw_pos hA (hEk hσ)) hE).ne'

theorem condLaw_eq_zero_of_notMem {Ω : Type} [Fintype Ω] [DecidableEq Ω] (μ : Ω → ℝ)
    {E : Finset Ω} {ω : Ω} (hω : ω ∉ E) : condLaw μ E ω = 0 := by
  unfold condLaw
  rw [ite_eq_right hω]

theorem siteMarginal_eq_indicator {ν : (Fin n → Fin s) → ℝ} (hν : IsLaw ν)
    {E : Finset (Fin n → Fin s)} (hνE : ∀ σ ∉ E, ν σ = 0) {x : Fin n} {c : Fin s}
    (hc : ∀ σ ∈ E, σ x = c) (a : Fin s) :
    siteMarginal ν x a = if c = a then 1 else 0 := by
  unfold siteMarginal
  have h : ∀ σ, (if σ x = a then ν σ else 0) = if c = a then ν σ else 0 := fun σ => by
    by_cases hσ : σ ∈ E
    · rw [hc σ hσ]
    · simp only [hνE σ hσ, ite_self]
  rw [Finset.sum_congr rfl fun σ _ => h σ]
  by_cases hca : c = a
  · simp only [ite_eq_left hca]
    exact hν.2
  · simp only [ite_eq_right hca, Finset.sum_const_zero]

theorem relEntropy_indicator_self (c : Fin s) :
    relEntropy (fun a => if c = a then (1 : ℝ) else 0) (fun a => if c = a then 1 else 0) = 0 := by
  unfold relEntropy
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h : c = a <;> simp [h]

theorem cor_all_sites : ∀ (K : ℝ), 1 ≤ K → ∀ (n s : ℕ) (k : Fin s → ℕ)
    (A : Fin n → Fin s → ℝ), (∀ x a, 1 ≤ A x a ∧ A x a ≤ K) →
    ∀ (Q : Finset (Fin n)) (τ : Fin n → Fin s),
      let E := (colourings k).filter fun σ => ∀ x ∈ Q, σ x = τ x
      E.Nonempty → ∀ ν : (Fin n → Fin s) → ℝ, IsLaw ν → (∀ σ ∉ E, ν σ = 0) →
        ∑ x, relEntropy (siteMarginal ν x) (siteMarginal (condLaw (fieldLaw k A) E) x) ≤
          (2 * K ^ 2 + 16 * log K + 4) * relEntropy ν (condLaw (fieldLaw k A) E) := by
  intro K hK n s k A hA Q τ E hE ν hν hνE
  have h := thm_marginal_colouring K hK n s k A hA Q τ hE ν hν hνE
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have hZ : ∑ σ ∈ E, fieldLaw k A σ ≠ 0 :=
    sum_fieldLaw_ne_zero hA0 (Finset.filter_subset _ _) hE
  have hμ : IsLaw (condLaw (fieldLaw k A) E) := isLaw_condLaw (fieldLaw_nonneg hA0) hZ
  have hQ : ∑ x ∈ Q,
      relEntropy (siteMarginal ν x) (siteMarginal (condLaw (fieldLaw k A) E) x) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have hc : ∀ σ ∈ E, σ x = τ x := fun σ hσ => (Finset.mem_filter.1 hσ).2 x hx
      have e1 : siteMarginal ν x = fun a => if τ x = a then 1 else 0 :=
        funext (siteMarginal_eq_indicator hν hνE hc)
      have e2 : siteMarginal (condLaw (fieldLaw k A) E) x = fun a => if τ x = a then 1 else 0 :=
        funext (siteMarginal_eq_indicator hμ
          (fun σ hσ => condLaw_eq_zero_of_notMem _ hσ) hc)
      rw [e1, e2]
      exact relEntropy_indicator_self _
  rw [← Finset.sum_sdiff (Finset.subset_univ Q), hQ, add_zero]
  exact h

theorem sum_colourings_fieldLaw {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a)
    (hk : ∑ a, k a = n) : ∑ σ ∈ colourings k, fieldLaw k A σ = 1 := by
  rw [Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ => fieldLaw_eq_zero hσ]
  exact sum_fieldLaw hA hk

theorem condLaw_fieldLaw_colourings {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ}
    (hA : ∀ x a, 0 < A x a) (hk : ∑ a, k a = n) :
    condLaw (fieldLaw k A) (colourings k) = fieldLaw k A := by
  funext σ
  unfold condLaw
  split_ifs with hσ
  · rw [sum_colourings_fieldLaw hA hk, div_one]
  · exact (fieldLaw_eq_zero hσ).symm

theorem cor_unpinned (K : ℝ) (hK : 1 ≤ K) (n s : ℕ) (k : Fin s → ℕ) (A : Fin n → Fin s → ℝ)
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hk : ∑ a, k a = n) (ν : (Fin n → Fin s) → ℝ)
    (hν : IsLaw ν) (hνk : ∀ σ ∉ colourings k, ν σ = 0) :
    ∑ x, relEntropy (siteMarginal ν x) (siteMarginal (fieldLaw k A) x) ≤
      (2 * K ^ 2 + 16 * log K + 4) * relEntropy ν (fieldLaw k A) := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  obtain ⟨σ₀, hσ₀⟩ := colourings_nonempty hk
  have hE : ((colourings k).filter fun σ => ∀ x ∈ (∅ : Finset (Fin n)), σ x = σ₀ x) =
      colourings k :=
    Finset.filter_true_of_mem fun σ _ x hx => absurd hx (Finset.notMem_empty x)
  have h := thm_marginal_colouring K hK n s k A hA ∅ σ₀ (by rw [hE]; exact ⟨σ₀, hσ₀⟩) ν hν
    (by rw [hE]; exact hνk)
  rw [hE, condLaw_fieldLaw_colourings hA0 hk, Finset.sdiff_empty] at h
  exact h

theorem cor_product_form (K : ℝ) (hK : 1 ≤ K) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 1 ≤ A i j ∧ A i j ≤ K) (X : Matrix (Fin n) (Fin n) ℝ) (hX0 : ∀ i j, 0 ≤ X i j)
    (hX : ∀ i, ∑ j, rowMarginal (permanentLaw A) i j * X i j = 1) :
    ∑ σ, permanentLaw A σ * ∏ i, X i (σ i) ^ (1 / (2 * K ^ 2 + 16 * log K + 4)) ≤ 1 := by
  have hR : IsRatioBounded A K := by
    refine ⟨fun i j => lt_of_lt_of_le one_pos (hA i j).1, fun i j k l => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hA k l).1 (zero_le_one.trans hK)
    linarith [(hA i j).2]
  obtain ⟨h1, h2⟩ := row_entropy_constant hK
  exact extremalValue_le_one hR h1 h2 X ⟨hX0, hX⟩

theorem relEntropy_reveal (Q : Finset (Fin n)) (hb : ((univ \ Q).card : ℝ) ≠ 0)
    (ρ μ : (Fin n → Fin s) → ℝ) :
    relEntropy
        (fun p : Fin n × Fin s => if p.1 ∈ Q then 0 else siteMarginal ρ p.1 p.2 / (univ \ Q).card)
        (fun p => if p.1 ∈ Q then 0 else siteMarginal μ p.1 p.2 / (univ \ Q).card) =
      (∑ x ∈ univ \ Q, relEntropy (siteMarginal ρ x) (siteMarginal μ x)) / (univ \ Q).card := by
  unfold relEntropy
  rw [Fintype.sum_prod_type, Finset.sum_div, ← Finset.sum_sdiff (Finset.subset_univ Q),
    Finset.sum_eq_zero (s := Q), add_zero]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hxQ : x ∉ Q := (Finset.mem_sdiff.1 hx).2
    simp only [hxQ, ↓reduceIte]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [div_div_div_cancel_right₀ hb]
    ring
  · intro x hx
    simp only [hx, ↓reduceIte, zero_mul, Finset.sum_const_zero]

theorem cor_random_reveal : ∀ (K : ℝ), 1 ≤ K → ∀ (n s : ℕ) (k : Fin s → ℕ)
    (A : Fin n → Fin s → ℝ), (∀ x a, 1 ≤ A x a ∧ A x a ≤ K) →
    ∀ (Q : Finset (Fin n)) (τ : Fin n → Fin s),
      let E := (colourings k).filter fun σ => ∀ x ∈ Q, σ x = τ x
      E.Nonempty → 0 < (univ \ Q).card → ∀ ν : (Fin n → Fin s) → ℝ, IsLaw ν →
        (∀ σ ∉ E, ν σ = 0) →
        relEntropy
            (fun p : Fin n × Fin s =>
              if p.1 ∈ Q then 0 else siteMarginal ν p.1 p.2 / (univ \ Q).card)
            (fun p => if p.1 ∈ Q then 0 else
              siteMarginal (condLaw (fieldLaw k A) E) p.1 p.2 / (univ \ Q).card) ≤
          (2 * K ^ 2 + 16 * log K + 4) * relEntropy ν (condLaw (fieldLaw k A) E) /
            (univ \ Q).card := by
  intro K hK n s k A hA Q τ E hE hb ν hν hνE
  have h := thm_marginal_colouring K hK n s k A hA Q τ hE ν hν hνE
  have hb' : ((univ \ Q).card : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [relEntropy_reveal Q hb']
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem cor_feasible_iff (n s : ℕ) (k : Fin s → ℕ) :
    (colourings (n := n) k).Nonempty ↔ ∑ a, k a = n :=
  ⟨fun ⟨_, hσ⟩ => sum_counts_eq hσ, colourings_nonempty⟩

theorem cor_pinned_support (K : ℝ) (n s : ℕ) (k : Fin s → ℕ) (A : Fin n → Fin s → ℝ)
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (Q : Finset (Fin n)) (τ : Fin n → Fin s)
    (hE : ((colourings k).filter fun σ => ∀ x ∈ Q, σ x = τ x).Nonempty) :
    ∑ a, k a = n ∧
      IsLaw (condLaw (fieldLaw k A) ((colourings k).filter fun σ => ∀ x ∈ Q, σ x = τ x)) ∧
      ∀ σ, 0 < condLaw (fieldLaw k A) ((colourings k).filter fun σ => ∀ x ∈ Q, σ x = τ x) σ ↔
        σ ∈ (colourings k).filter fun σ => ∀ x ∈ Q, σ x = τ x := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  obtain ⟨σ₀, hσ₀⟩ := hE
  have hZ := sum_fieldLaw_ne_zero (k := k) hA0 (Finset.filter_subset _ _) ⟨σ₀, hσ₀⟩
  have hZpos : 0 < ∑ σ ∈ (colourings k).filter (fun σ => ∀ x ∈ Q, σ x = τ x), fieldLaw k A σ :=
    lt_of_le_of_ne (Finset.sum_nonneg fun σ _ => fieldLaw_nonneg hA0 σ) hZ.symm
  refine ⟨sum_counts_eq (Finset.mem_filter.1 hσ₀).1, isLaw_condLaw (fieldLaw_nonneg hA0) hZ,
    fun σ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hσ
    rw [condLaw_eq_zero_of_notMem _ hσ] at h
    exact lt_irrefl _ h
  · unfold condLaw
    rw [ite_eq_left h]
    exact div_pos (fieldLaw_pos hA0 (Finset.mem_filter.1 h).1) hZpos

theorem cor_singleton_support (K : ℝ) (n s : ℕ) (k : Fin s → ℕ) (A : Fin n → Fin s → ℝ)
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (Q : Finset (Fin n)) (τ : Fin n → Fin s)
    (σ₀ : Fin n → Fin s) (hE : ((colourings k).filter fun σ => ∀ x ∈ Q, σ x = τ x) = {σ₀})
    (ν : (Fin n → Fin s) → ℝ) (hν : IsLaw ν) (hνE : ∀ σ, σ ≠ σ₀ → ν σ = 0) :
    ν = condLaw (fieldLaw k A) ((colourings k).filter fun σ => ∀ x ∈ Q, σ x = τ x) ∧
      relEntropy ν
        (condLaw (fieldLaw k A) ((colourings k).filter fun σ => ∀ x ∈ Q, σ x = τ x)) = 0 := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have hm : σ₀ ∈ (colourings k).filter fun σ => ∀ x ∈ Q, σ x = τ x := by
    rw [hE]
    exact Finset.mem_singleton_self σ₀
  have hσ₀ : σ₀ ∈ colourings k := (Finset.mem_filter.1 hm).1
  have h1 : ν σ₀ = 1 := by
    rw [← hν.2, Finset.sum_eq_single σ₀ (fun σ _ h => hνE σ h)
      (fun h => absurd (Finset.mem_univ σ₀) h)]
  have hμ : condLaw (fieldLaw k A) ((colourings k).filter fun σ => ∀ x ∈ Q, σ x = τ x) = ν := by
    rw [hE]
    funext σ
    unfold condLaw
    rw [Finset.sum_singleton]
    split_ifs with h
    · rw [Finset.mem_singleton.1 h, h1]
      exact div_self (fieldLaw_pos hA0 hσ₀).ne'
    · rw [hνE σ fun e => h (Finset.mem_singleton.2 e)]
  refine ⟨hμ.symm, ?_⟩
  rw [hμ]
  unfold relEntropy
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases h : ν σ = 0
  · rw [h, zero_mul]
  · rw [div_self h, Real.log_one, mul_zero]

theorem cor_empty_permutation (A : Matrix (Fin 0) (Fin 0) ℝ) (ν : Equiv.Perm (Fin 0) → ℝ)
    (hν : IsLaw ν) :
    ∑ i, relEntropy (rowMarginal ν i) (rowMarginal (permanentLaw A) i) = 0 ∧
      relEntropy ν (permanentLaw A) = 0 := by
  have hall : ∀ σ τ : Equiv.Perm (Fin 0), σ = τ := fun σ τ => Equiv.ext fun x => x.elim0
  refine ⟨Fin.sum_univ_zero _, ?_⟩
  unfold relEntropy
  refine Finset.sum_eq_zero fun σ _ => ?_
  have h1 : ν σ = 1 := by
    rw [← hν.2, Finset.sum_eq_single σ (fun τ _ h => absurd (hall τ σ) h)
      (fun h => absurd (Finset.mem_univ σ) h)]
  have h2 : permanentLaw A σ = 1 := by
    unfold permanentLaw
    rw [Finset.sum_eq_single σ (fun τ _ h => absurd (hall τ σ) h)
      (fun h => absurd (Finset.mem_univ σ) h)]
    exact div_self (by simp)
  rw [h1, h2, div_one, Real.log_one, mul_zero]

theorem log_one_div_div_self (P : ℝ) : log (1 / (P / P)) = 0 := by
  rcases eq_or_ne P 0 with h | h
  · rw [h, div_zero, div_zero, Real.log_zero]
  · rw [div_self h, div_one, Real.log_one]

theorem cor_small_permutation (n : ℕ) (hn : n ≤ 1) (A : Matrix (Fin n) (Fin n) ℝ)
    (ν : Equiv.Perm (Fin n) → ℝ) (hν : IsLaw ν) :
    ∑ i, relEntropy (rowMarginal ν i) (rowMarginal (permanentLaw A) i) = 0 ∧
      relEntropy ν (permanentLaw A) = 0 := by
  have hfin : ∀ a b : Fin n, a = b := fun a b => by
    have ha := a.isLt
    have hb := b.isLt
    exact Fin.ext (by omega)
  have hall : ∀ σ τ : Equiv.Perm (Fin n), σ = τ := fun σ τ => Equiv.ext fun x => hfin _ _
  have hsum : ∀ f : Equiv.Perm (Fin n) → ℝ, ∑ σ, f σ = f 1 := fun f =>
    Finset.sum_eq_single 1 (fun τ _ h => absurd (hall τ 1) h)
      (fun h => absurd (Finset.mem_univ _) h)
  have hν1 : ∀ σ, ν σ = 1 := fun σ => by
    rw [← hν.2, hsum, hall σ 1]
  have hμ : ∀ σ, permanentLaw A σ =
      (∏ i, A i ((1 : Equiv.Perm (Fin n)) i)) / ∏ i, A i ((1 : Equiv.Perm (Fin n)) i) :=
    fun σ => by
      obtain rfl := hall σ 1
      unfold permanentLaw
      rw [hsum]
  have hrow : ∀ (μ : Equiv.Perm (Fin n) → ℝ) (i j : Fin n), rowMarginal μ i j = μ 1 :=
    fun μ i j => by
      unfold rowMarginal
      calc ∑ σ : Equiv.Perm (Fin n), (if σ i = j then μ σ else 0) = ∑ σ, μ σ :=
            Finset.sum_congr rfl fun σ _ => ite_eq_left (hfin _ _)
        _ = μ 1 := hsum μ
  refine ⟨Finset.sum_eq_zero fun i _ => ?_, ?_⟩
  · unfold relEntropy
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hrow, hrow, hν1, hμ, log_one_div_div_self, mul_zero]
  · unfold relEntropy
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [hν1, hμ, log_one_div_div_self, mul_zero]

theorem cor_marginal_constant (K C : ℝ) (hK : 1 ≤ K) (hC : 4 < C)
    (hΛ : 2 * (1 + (K * exp (8 * log K / (C - 4))) ^ 2) < C) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 1 ≤ A i j ∧ A i j ≤ K)
    (ν : Equiv.Perm (Fin n) → ℝ) (hν : IsLaw ν) :
    ∑ i, relEntropy (rowMarginal ν i) (rowMarginal (permanentLaw A) i) ≤
      C * relEntropy ν (permanentLaw A) := by
  have hApos : ∀ i j, 0 < A i j := fun i j => lt_of_lt_of_le one_pos (hA i j).1
  have hK0 : 0 ≤ K := by linarith
  have hAK : IsRatioBounded A K := ⟨hApos, fun i j k l =>
    (hA i j).2.trans (le_mul_of_one_le_right hK0 (hA k l).1)⟩
  exact sum_rowMarginal_relEntropy_le hApos (by linarith)
    (fun X hX => extremalValue_le_one hAK hC hΛ X hX) hν

theorem lt_of_root_le (K C C' : ℝ) (hK : 1 ≤ K) (hC4 : 4 ≤ C)
    (hC : 16 * log K ≤ (C - 4) * log ((C - 2) / (2 * K ^ 2))) (hCC' : C < C') :
    16 * log K < (C' - 4) * log ((C' - 2) / (2 * K ^ 2)) := by
  have hK0 : 0 < K := by linarith
  have hlK : 0 ≤ log K := Real.log_nonneg hK
  have hK2 : 0 < 2 * K ^ 2 := by positivity
  have hpos : 0 < (C - 2) / (2 * K ^ 2) := div_pos (by linarith) hK2
  have hLL : log ((C - 2) / (2 * K ^ 2)) < log ((C' - 2) / (2 * K ^ 2)) :=
    Real.log_lt_log hpos (div_lt_div_of_pos_right (by linarith) hK2)
  rcases le_or_gt (log ((C - 2) / (2 * K ^ 2))) 0 with hL | hL
  · have hm := mul_nonneg (sub_nonneg.2 hC4) (neg_nonneg.2 hL)
    have hl0 : log K = 0 := le_antisymm (by nlinarith) hlK
    have hK1 : K = 1 := by rw [← Real.exp_log hK0, hl0, Real.exp_zero]
    subst hK1
    rw [Real.log_one, mul_zero]
    refine mul_pos (by linarith) (Real.log_pos ?_)
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  · have h1 : (C - 4) * log ((C - 2) / (2 * K ^ 2)) ≤
        (C - 4) * log ((C' - 2) / (2 * K ^ 2)) :=
      mul_le_mul_of_nonneg_left hLL.le (by linarith)
    have h2 : (C - 4) * log ((C' - 2) / (2 * K ^ 2)) <
        (C' - 4) * log ((C' - 2) / (2 * K ^ 2)) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    linarith

theorem condition_of_lt (K C C' : ℝ) (hK : 1 ≤ K) (hC4 : 4 ≤ C)
    (hC : 16 * log K ≤ (C - 4) * log ((C - 2) / (2 * K ^ 2))) (hCC' : C < C') :
    2 * (1 + (K * exp (8 * log K / (C' - 4))) ^ 2) < C' := by
  have hK0 : 0 < K := by linarith
  have hC'4 : 0 < C' - 4 := by linarith
  have key := lt_of_root_le K C C' hK hC4 hC hCC'
  have ha : 2 * (8 * log K / (C' - 4)) < log ((C' - 2) / (2 * K ^ 2)) := by
    rw [show 2 * (8 * log K / (C' - 4)) = 16 * log K / (C' - 4) by ring, div_lt_iff₀ hC'4]
    exact key.trans_eq (mul_comm _ _)
  have hsplit : log ((C' - 2) / (2 * K ^ 2)) = log ((C' - 2) / 2) - 2 * log K := by
    rw [← div_div, Real.log_div (div_pos (by linarith) two_pos).ne' (pow_pos hK0 2).ne',
      Real.log_pow, Nat.cast_ofNat]
  have hexp : exp (2 * log K + 2 * (8 * log K / (C' - 4))) =
      (K * exp (8 * log K / (C' - 4))) ^ 2 := by
    rw [show 2 * log K + 2 * (8 * log K / (C' - 4)) =
        (log K + 8 * log K / (C' - 4)) + (log K + 8 * log K / (C' - 4)) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hK0]
    ring
  have hlt : exp (2 * log K + 2 * (8 * log K / (C' - 4))) < (C' - 2) / 2 := by
    calc exp (2 * log K + 2 * (8 * log K / (C' - 4))) < exp (log ((C' - 2) / 2)) :=
          Real.exp_lt_exp.2 (by linarith)
      _ = (C' - 2) / 2 := Real.exp_log (by linarith)
  rw [← hexp]
  linarith

theorem cor_marginal_root_constant (K C : ℝ) (hK : 1 ≤ K) (hC4 : 4 ≤ C)
    (hC : 16 * log K ≤ (C - 4) * log ((C - 2) / (2 * K ^ 2))) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 1 ≤ A i j ∧ A i j ≤ K)
    (ν : Equiv.Perm (Fin n) → ℝ) (hν : IsLaw ν) :
    ∑ i, relEntropy (rowMarginal ν i) (rowMarginal (permanentLaw A) i) ≤
      C * relEntropy ν (permanentLaw A) := by
  set S := ∑ i, relEntropy (rowMarginal ν i) (rowMarginal (permanentLaw A) i)
  set D := relEntropy ν (permanentLaw A)
  have h : ∀ C', C < C' → S ≤ C' * D := fun C' hC' =>
    cor_marginal_constant K C' hK (by linarith) (condition_of_lt K C C' hK hC4 hC hC') n A hA ν hν
  by_contra hlt
  have hlt' : C * D < S := not_le.1 hlt
  rcases le_or_gt D 0 with hD0 | hD0
  · have h1 := h (C + 1) (by linarith)
    nlinarith
  · have ht : 0 < (S - C * D) / (2 * D) := div_pos (by linarith) (by linarith)
    have h2 := h (C + (S - C * D) / (2 * D)) (lt_add_of_pos_right C ht)
    have e : (C + (S - C * D) / (2 * D)) * D = C * D + (S - C * D) / 2 := by
      rw [add_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hD0.ne']
    linarith

theorem cor_constant_root (K : ℝ) (hK : 1 < K) :
    ∃! C : ℝ, 4 < C ∧ (C - 4) * log ((C - 2) / (2 * K ^ 2)) = 16 * log K := by
  have hK2 : 0 < 2 * K ^ 2 := by positivity
  have hK1 : 1 < K ^ 2 := by nlinarith
  have hlK : 0 < log K := Real.log_pos hK
  have he : 1 ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hKe := mul_le_mul_of_nonneg_left he hK2.le
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * K ^ 2 + 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * K ^ 2 * exp 1 + 2 + 16 * log K := ⟨_, rfl⟩
  have hab : a ≤ b := by linarith
  have hcont : ContinuousOn (fun C : ℝ => (C - 4) * log ((C - 2) / (2 * K ^ 2)))
      (Set.Icc a b) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun x hx => ?_)
    exact (div_pos (by linarith [hx.1]) hK2).ne'
  have hfa : (a - 4) * log ((a - 2) / (2 * K ^ 2)) ≤ 16 * log K := by
    rw [ha, add_sub_cancel_right, div_self hK2.ne', Real.log_one, mul_zero]
    exact (mul_pos (by norm_num) hlK).le
  have hle : exp 1 ≤ (b - 2) / (2 * K ^ 2) := by
    rw [le_div_iff₀ hK2, hb]
    linarith
  have hl1 : 1 ≤ log ((b - 2) / (2 * K ^ 2)) :=
    calc (1 : ℝ) = log (exp 1) := (Real.log_exp 1).symm
      _ ≤ log ((b - 2) / (2 * K ^ 2)) := Real.log_le_log (exp_pos 1) hle
  have hb4 : 16 * log K ≤ b - 4 := by linarith
  have hfb : 16 * log K ≤ (b - 4) * log ((b - 2) / (2 * K ^ 2)) :=
    hb4.trans (le_mul_of_one_le_right (by linarith) hl1)
  obtain ⟨C, hCmem, hCeq⟩ := intermediate_value_Icc hab hcont ⟨hfa, hfb⟩
  have hC4 : 4 < C := by linarith [hCmem.1]
  refine ⟨C, ⟨hC4, hCeq⟩, ?_⟩
  rintro y ⟨hy4, hy⟩
  rcases lt_trichotomy y C with hyC | hyC | hyC
  · exact absurd hCeq (ne_of_gt (lt_of_root_le K y C hK.le hy4.le hy.ge hyC))
  · exact hyC
  · exact absurd hy (ne_of_gt (lt_of_root_le K C y hK.le hC4.le (le_of_eq hCeq.symm) hyC))

end

end P0053
