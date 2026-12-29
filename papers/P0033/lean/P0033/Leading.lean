module

public import P0033.Basic

public section

namespace P0033

open B0103 Finset

variable {n p : ℕ} {e r : Fin n → ℕ} {R : ℕ}

theorem exists_leastCoordOfDigit_all (hr : r ∈ binomialIndices p e) {ℓ : ℕ}
    (hh : 0 < rootLiftCount p e r R ℓ) :
    ∃ i0, (IsDigitMatched p e r R i0 ∧ rootDigit p e r R i0 = ℓ) ∧
      ∀ j, IsDigitMatched p e r R j → rootDigit p e r R j = ℓ → i0 ≤ j := by
  obtain ⟨i1, hri1, hlev1, hlog1, -⟩ := exists_digitMatched hr hh
  have hne : (univ.filter fun j => IsDigitMatched p e r R j ∧ rootDigit p e r R j = ℓ).Nonempty :=
    ⟨i1, Finset.mem_filter.2 ⟨mem_univ _, ⟨hri1, hlog1.trans hlev1.symm⟩, hlev1⟩⟩
  obtain ⟨i0, hi0, hmin⟩ : ∃ i0 ∈ univ.filter (fun j => IsDigitMatched p e r R j ∧
      rootDigit p e r R j = ℓ), ∀ j ∈ univ.filter (fun j => IsDigitMatched p e r R j ∧
      rootDigit p e r R j = ℓ), i0 ≤ j :=
    ⟨_, Finset.min'_mem _ hne, fun j h => Finset.min'_le _ j h⟩
  exact ⟨i0, (Finset.mem_filter.1 hi0).2,
    fun j hj hl => hmin j (Finset.mem_filter.2 ⟨mem_univ _, hj, hl⟩)⟩

theorem sum_coordsAtDigit_leadingExponent_all (hr : r ∈ binomialIndices p e) (ℓ : ℕ) :
    ∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, leadingExponent p e r R i =
      ∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, r i +
        rootLiftCount p e r R ℓ * liftWeight p ℓ := by
  have hmem : ∀ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, rootDigit p e r R i = ℓ :=
    fun i hi => ((LiftData.mem_coordsAtDigit _).1 hi).2
  simp only [leadingExponent]
  rw [Finset.sum_add_distrib]
  congr 1
  rcases Nat.eq_zero_or_pos (rootLiftCount p e r R ℓ) with h0 | hpos
  · rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hmem i hi, h0, zero_mul, ite_self]
  · obtain ⟨i0, h0, hmin⟩ := exists_leastCoordOfDigit_all (R := R) hr hpos
    have hterm : ∀ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ,
        (if IsLeastCoordOfDigit p e r R i then
          rootLiftCount p e r R (rootDigit p e r R i) * liftWeight p (rootDigit p e r R i)
          else 0) = if i = i0 then rootLiftCount p e r R ℓ * liftWeight p ℓ else 0 := by
      intro i hi
      rw [hmem i hi]
      exact if_congr (isLeastCoordOfDigit_iff h0 hmin (hmem i hi)) rfl rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left]
    exact (LiftData.mem_coordsAtDigit _).2 ⟨h0.1.1, h0.2⟩

theorem leadingExponent_inIndexSet_all (hp : p.Prime) (hr : r ∈ binomialIndices p e)
    (hR : 1 ≤ R) : (rootLiftData p e r R).InIndexSet p r (leadingExponent p e r R) :=
  ⟨fun _ hi => leadingExponent_eq_zero hi,
    fun _ hi => reducedExponent_leadingExponent hp hr hR hi,
    fun ℓ _ => sum_coordsAtDigit_leadingExponent_all hr ℓ⟩

theorem weighted_coordsAtDigit_le_all (hp : p.Prime) (hr : r ∈ binomialIndices p e)
    (hR : 1 ≤ R) {α : Fin n → ℕ} (hα : (rootLiftData p e r R).InIndexSet p r α) {ℓ : ℕ}
    (hℓ : ℓ < univ.sup e) :
    ∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, (n - (i : ℕ)) * α i ≤
      ∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, (n - (i : ℕ)) * leadingExponent p e r R i ∧
    (∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, (n - (i : ℕ)) * α i =
      ∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, (n - (i : ℕ)) * leadingExponent p e r R i →
      ∀ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, α i = leadingExponent p e r R i) := by
  set M := (rootLiftData p e r R).coordsAtDigit r ℓ with hM
  have hsum : ∑ i ∈ M, α i = ∑ i ∈ M, r i + rootLiftCount p e r R ℓ * liftWeight p ℓ :=
    hα.2.2 ℓ hℓ
  have hmem : ∀ i ∈ M, 0 < r i ∧ rootDigit p e r R i = ℓ := fun i hi =>
    (LiftData.mem_coordsAtDigit _).1 hi
  have hge : ∀ i ∈ M, r i ≤ α i := fun i hi =>
    le_of_reducedExponent_eq (hα.2.1 i (hmem i hi).1)
      (lt_mul_pow_rootDigit hp hr hR (hmem i hi).1)
  have hfix : ∀ i ∈ M, ¬ IsDigitMatched p e r R i → α i = r i := by
    intro i hi hne
    have h1 := log_le_rootDigit (R := R) hr (hmem i hi).1
    have h2 : Nat.log p (r i) < rootDigit p e r R i :=
      lt_of_le_of_ne h1 fun h => hne ⟨(hmem i hi).1, h⟩
    exact eq_of_reducedExponent_eq (hα.2.1 i (hmem i hi).1) (Nat.lt_pow_of_log_lt hp.one_lt h2)
  rcases Nat.eq_zero_or_pos (rootLiftCount p e r R ℓ) with h0 | hpos
  · rw [h0, zero_mul, add_zero] at hsum
    have hαr : ∀ i ∈ M, α i = r i := fun i hi =>
      ((Finset.sum_eq_sum_iff_of_le hge).1 hsum.symm i hi).symm
    have hlm : ∀ i ∈ M, leadingExponent p e r R i = r i := by
      intro i hi
      rw [leadingExponent, (hmem i hi).2, h0, zero_mul, ite_self, add_zero]
    have heq : ∀ i ∈ M, α i = leadingExponent p e r R i := fun i hi => by
      rw [hαr i hi, hlm i hi]
    exact ⟨le_of_eq (Finset.sum_congr rfl fun i hi => by rw [heq i hi]), fun _ => heq⟩
  · obtain ⟨i0, h0, hmin⟩ := exists_leastCoordOfDigit_all (R := R) hr hpos
    have hi0 : i0 ∈ M := (LiftData.mem_coordsAtDigit _).2 ⟨h0.1.1, h0.2⟩
    have hlm : ∀ i ∈ M, leadingExponent p e r R i =
        r i + if i = i0 then rootLiftCount p e r R ℓ * liftWeight p ℓ else 0 := by
      intro i hi
      rw [leadingExponent, (hmem i hi).2]
      congr 1
      exact if_congr (isLeastCoordOfDigit_iff h0 hmin (hmem i hi).2) rfl rfl
    have hsplit : ∀ i ∈ M, α i = r i + (α i - r i) := fun i hi =>
      (Nat.add_sub_of_le (hge i hi)).symm
    have hδ : ∑ i ∈ M, (α i - r i) = rootLiftCount p e r R ℓ * liftWeight p ℓ := by
      have : ∑ i ∈ M, α i = ∑ i ∈ M, r i + ∑ i ∈ M, (α i - r i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hsplit
      omega
    have hwα : ∑ i ∈ M, (n - (i : ℕ)) * α i =
        ∑ i ∈ M, (n - (i : ℕ)) * r i + ∑ i ∈ M, (n - (i : ℕ)) * (α i - r i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => by rw [← mul_add, ← hsplit i hi]
    have hwlm : ∑ i ∈ M, (n - (i : ℕ)) * leadingExponent p e r R i =
        ∑ i ∈ M, (n - (i : ℕ)) * r i +
          (n - (i0 : ℕ)) * (rootLiftCount p e r R ℓ * liftWeight p ℓ) := by
      have h : ∀ i ∈ M, (n - (i : ℕ)) * leadingExponent p e r R i = (n - (i : ℕ)) * r i +
          if i = i0 then (n - (i0 : ℕ)) * (rootLiftCount p e r R ℓ * liftWeight p ℓ) else 0 := by
        intro i hi
        rw [hlm i hi, mul_add]
        congr 1
        split_ifs with h
        · rw [h]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hi0]
    have hterm : ∀ i ∈ M, (n - (i : ℕ)) * (α i - r i) ≤ (n - (i0 : ℕ)) * (α i - r i) := by
      intro i hi
      by_cases hel : IsDigitMatched p e r R i
      · have hle : (i0 : ℕ) ≤ i := hmin i hel (hmem i hi).2
        exact Nat.mul_le_mul_right _ (by omega)
      · rw [hfix i hi hel, Nat.sub_self, mul_zero, mul_zero]
    have hU : ∑ i ∈ M, (n - (i0 : ℕ)) * (α i - r i) =
        (n - (i0 : ℕ)) * (rootLiftCount p e r R ℓ * liftWeight p ℓ) := by
      rw [← Finset.mul_sum, hδ]
    have hle := Finset.sum_le_sum hterm
    refine ⟨by rw [hwα, hwlm]; omega, fun heq => ?_⟩
    have hTU := (Finset.sum_eq_sum_iff_of_le hterm).1 (by rw [hwα, hwlm] at heq; omega)
    have hoff : ∀ i ∈ M, i ≠ i0 → α i = leadingExponent p e r R i := by
      intro i hi hne
      rw [hlm i hi, ite_eq_right hne, add_zero]
      by_cases hel : IsDigitMatched p e r R i
      · have hle : (i0 : ℕ) ≤ i := hmin i hel (hmem i hi).2
        have hne' : (i0 : ℕ) ≠ i := fun h => hne (Fin.ext h).symm
        have hlt := i.isLt
        by_contra hne2
        have hpos' : 0 < α i - r i := by
          have := hge i hi
          omega
        have := Nat.eq_of_mul_eq_mul_right hpos' (hTU i hi)
        omega
      · exact hfix i hi hel
    have hlmsum : ∑ i ∈ M, leadingExponent p e r R i =
        ∑ i ∈ M, r i + rootLiftCount p e r R ℓ * liftWeight p ℓ := by
      rw [Finset.sum_congr rfl hlm, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hi0]
    have herase : ∑ i ∈ M.erase i0, α i = ∑ i ∈ M.erase i0, leadingExponent p e r R i :=
      Finset.sum_congr rfl fun i hi =>
        hoff i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    have h1 := Finset.add_sum_erase M α hi0
    have h2 := Finset.add_sum_erase M (leadingExponent p e r R) hi0
    intro i hi
    by_cases hii : i = i0
    · rw [hii]
      omega
    · exact hoff i hi hii


theorem weightedSum_le_all (hp : p.Prime) (hr : r ∈ binomialIndices p e)
    (hR : 1 ≤ R) {α : Fin n → ℕ} (hα : (rootLiftData p e r R).InIndexSet p r α) :
    weightedSum α ≤ weightedSum (leadingExponent p e r R) ∧
      (weightedSum α = weightedSum (leadingExponent p e r R) → α = leadingExponent p e r R) := by
  have hD := rootLiftData_admissible hp hr hR
  have hA : weightedSum α = ∑ ℓ ∈ range (rootLiftData p e r R).digitBound,
      ∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, (n - (i : ℕ)) * α i := by
    rw [weightedSum, sum_eq_sum_coordSupport (r := r) (fun i => (n - (i : ℕ)) * α i)
      (fun i hi => by simp [hα.1 i hi]), LiftData.sum_fiberwise_coordsAtDigit hD]
  have hB : weightedSum (leadingExponent p e r R) = ∑ ℓ ∈ range (rootLiftData p e r R).digitBound,
      ∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ,
        (n - (i : ℕ)) * leadingExponent p e r R i := by
    rw [weightedSum, sum_eq_sum_coordSupport (r := r)
      (fun i => (n - (i : ℕ)) * leadingExponent p e r R i)
      (fun i hi => by simp [leadingExponent_eq_zero (p := p) (e := e) (R := R) hi]),
      LiftData.sum_fiberwise_coordsAtDigit hD]
  have hlev : ∀ ℓ ∈ range (rootLiftData p e r R).digitBound, _ := fun ℓ hℓ =>
    weighted_coordsAtDigit_le_all hp hr hR hα (Finset.mem_range.1 hℓ)
  refine ⟨by rw [hA, hB]; exact Finset.sum_le_sum fun ℓ hℓ => (hlev ℓ hℓ).1, fun heq => ?_⟩
  rw [hA, hB] at heq
  have hper := (Finset.sum_eq_sum_iff_of_le fun ℓ hℓ => (hlev ℓ hℓ).1).1 heq
  funext i
  by_cases hi : r i = 0
  · rw [hα.1 i hi, leadingExponent_eq_zero hi]
  · have hri : 0 < r i := Nat.pos_of_ne_zero hi
    have hℓ : rootDigit p e r R i ∈ range (rootLiftData p e r R).digitBound :=
      Finset.mem_range.2 (hD.digit_lt_digitBound i hri)
    exact (hlev _ hℓ).2 (hper _ hℓ) i ((LiftData.mem_coordsAtDigit _).2 ⟨hri, rfl⟩)


end P0033
