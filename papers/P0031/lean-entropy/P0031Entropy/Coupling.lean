module

public import P0031Entropy.Theorems

@[expose] public section

namespace P0031

open Finset Real B0139 B0139.Statements

noncomputable def alignmentLoss {n q : ℕ} (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ)
    (σ : Equiv.Perm (Fin n)) (Q : (Fin n → Equiv.Perm (Fin q)) → ℝ) : ℝ :=
  ∑ x, ∑ y, P (x, y) * -Real.logb 2 (matchMass σ Q x y)

theorem cor_alignment_bounds (n q : ℕ) (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ) (hq : 2 ≤ q)
    (hU : IsUniformCoupling q n P) (σ : Equiv.Perm (Fin n)) :
    (∀ Q, IsProbability Q → (∀ x y, 0 < P (x, y) → 0 < matchMass σ Q x y) →
      ∀ S : Finset (Fin n), condEntropy 2 P (fun ω => fun i : S => ω.2 (σ i))
        (fun ω => fun i : S => ω.1 i) ≤ alignmentLoss P σ Q) ∧
    ∃ Q, IsProbability Q ∧ (∀ x y, 0 < P (x, y) → 0 < matchMass σ Q x y) ∧
      alignmentLoss P σ Q ≤ 12 * ((∑ S : Finset (Fin n), condEntropy 2 P
        (fun ω => fun i : S => ω.2 (σ i)) (fun ω => fun i : S => ω.1 i)) / 2 ^ n) := by
  have hq1 : 1 ≤ q := le_trans one_le_two hq
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hsum : (∑ S : Finset (Fin n), condEntropy 2 P (fun ω => fun i : S => ω.2 (σ i))
      (fun ω => fun i : S => ω.1 i)) = (∑ S, condEntropyExcess P σ S) / log 2 := by
    rw [sum_div]
    exact sum_congr rfl fun S _ => condEntropy_eq_condEntropyExcess hU hq1 σ S
  refine ⟨fun Q hQ hpos S => ?_, ?_⟩
  · rw [condEntropy_eq_condEntropyExcess hU hq1 σ S]
    unfold alignmentLoss
    rw [sum_neg_logb_eq]
    exact div_le_div_of_nonneg_right
      (condEntropyExcess_le_neg_log_matchMass hU hq1 σ Q hQ hpos S) hl2.le
  · obtain ⟨Q, hQ, hpos, hb⟩ := exists_table_law P σ hU hq1
    refine ⟨Q, hQ, hpos, ?_⟩
    unfold alignmentLoss
    rw [sum_neg_logb_eq, hsum]
    have e : 12 * ((∑ S, condEntropyExcess P σ S) / log 2 / 2 ^ n) =
        12 * ((∑ S, condEntropyExcess P σ S) / 2 ^ n) / log 2 := by ring
    rw [e]
    exact div_le_div_of_nonneg_right hb hl2.le

theorem cor_alignment_joint (n q : ℕ) (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ) (hq : 2 ≤ q)
    (hU : IsUniformCoupling q n P) :
    ∃ (ρ : Equiv.Perm (Fin n)) (Q : (Fin n → Equiv.Perm (Fin q)) → ℝ), IsProbability Q ∧
      (∀ x y, 0 < P (x, y) → 0 < matchMass ρ Q x y) ∧
      (∀ I, variationOfInformation P I (I.map ρ.toEmbedding) ≤
        312 * meanMinVariationOfInformation P) ∧
      alignmentLoss P ρ Q ≤ 1872 * meanMinVariationOfInformation P := by
  have hq1 : 1 ≤ q := le_trans one_le_two hq
  have hl2 : 0 < log 2 := log_pos one_lt_two
  obtain ⟨ρ, hρ⟩ := exists_perm_variationOfInformation_le hU hq1 hq
  obtain ⟨Q, hQ, hpos, hb⟩ := exists_table_law P ρ hU hq1
  refine ⟨ρ, Q, hQ, hpos, hρ, ?_⟩
  unfold alignmentLoss
  rw [sum_neg_logb_eq, div_le_iff₀ hl2]
  have h := sum_condEntropyExcess_le_of_perm hU hq1 ρ hρ
  nlinarith

theorem nonneg_meanMinVariationOfInformation {n q : ℕ}
    {P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ} (hU : IsUniformCoupling q n P) (hq : 1 ≤ q) :
    0 ≤ meanMinVariationOfInformation P := by
  have hP := isLaw_of_isUniformCoupling hU hq
  have hc : ∀ {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
      (f : (Fin n → Fin q) × (Fin n → Fin q) → β) (g : (Fin n → Fin q) × (Fin n → Fin q) → γ),
      0 ≤ condEntropy 2 P f g := by
    intro β γ _ _ _ _ f g
    rw [condEntropy_eq]
    refine div_nonneg (sub_nonneg.mpr (entropyNats_le_of_determines hP.1 fun ω ω' h => ?_))
      (log_pos one_lt_two).le
    simp only [Prod.mk.injEq] at h
    exact h.2
  unfold meanMinVariationOfInformation
  refine div_nonneg (sum_nonneg fun I _ => le_inf' _ _ fun J _ => ?_) (by positivity)
  unfold variationOfInformation
  exact add_nonneg (hc _ _) (hc _ _)

theorem matchMass_le_one {n q : ℕ} (σ : Equiv.Perm (Fin n))
    {Q : (Fin n → Equiv.Perm (Fin q)) → ℝ} (hQ : IsProbability Q) (x y : Fin n → Fin q) :
    matchMass σ Q x y ≤ 1 := by
  rw [← hQ.2]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun τ _ _ => hQ.1 τ

theorem cor_zero_defect (n q : ℕ) (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ) (hq : 2 ≤ q)
    (hU : IsUniformCoupling q n P) :
    meanMinVariationOfInformation P = 0 ↔
      ∃ (ρ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin q)),
        ∀ x y, 0 < P (x, y) → ∀ i, y (ρ i) = τ i (x i) := by
  have hq1 : 1 ≤ q := le_trans one_le_two hq
  constructor
  · intro he
    obtain ⟨ρ, Q, hQ, hpos, -, hL⟩ := cor_alignment_joint n q P hq hU
    rw [he, mul_zero] at hL
    have hterm : ∀ x y, 0 ≤ P (x, y) * -Real.logb 2 (matchMass ρ Q x y) := by
      intro x y
      rcases (hU.1 (x, y)).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · exact mul_nonneg h0.le (neg_nonneg.mpr (Real.logb_nonpos one_lt_two
          (hpos x y h0).le (matchMass_le_one ρ hQ x y)))
    have hrow : ∀ x, 0 ≤ ∑ y, P (x, y) * -Real.logb 2 (matchMass ρ Q x y) :=
      fun x => sum_nonneg fun y _ => hterm x y
    have h0 : alignmentLoss P ρ Q = 0 := le_antisymm hL (sum_nonneg fun x _ => hrow x)
    unfold alignmentLoss at h0
    have hz : ∀ x y, P (x, y) * -Real.logb 2 (matchMass ρ Q x y) = 0 := by
      intro x y
      have h1 := (sum_eq_zero_iff_of_nonneg fun x _ => hrow x).mp h0 x (mem_univ x)
      exact (sum_eq_zero_iff_of_nonneg fun y _ => hterm x y).mp h1 y (mem_univ y)
    have hone : ∀ x y, 0 < P (x, y) → matchMass ρ Q x y = 1 := by
      intro x y hxy
      have h1 := hz x y
      rw [mul_eq_zero, neg_eq_zero, Real.logb, div_eq_zero_iff] at h1
      rcases h1 with h1 | h1 | h1
      · exact absurd h1 hxy.ne'
      · exact Real.eq_one_of_pos_of_log_eq_zero (hpos x y hxy) h1
      · exact absurd h1 (log_pos one_lt_two).ne'
    obtain ⟨τ, hτ⟩ : ∃ τ, 0 < Q τ := by
      by_contra h
      simp only [not_exists, not_lt] at h
      have := sum_nonpos (s := univ) fun τ _ => h τ
      linarith [hQ.2]
    refine ⟨ρ, τ, fun x y hxy => ?_⟩
    have hsplit := sum_filter_add_sum_filter_not univ
      (fun t : Fin n → Equiv.Perm (Fin q) => ∀ i, t i (x i) = y (ρ i)) Q
    have hm := hone x y hxy
    unfold matchMass at hm
    rw [hm, hQ.2] at hsplit
    have hrest : ∑ t ∈ univ.filter (fun t : Fin n → Equiv.Perm (Fin q) =>
        ¬ ∀ i, t i (x i) = y (ρ i)), Q t = 0 := by linarith
    by_contra hne
    have hmem : τ ∈ univ.filter (fun t : Fin n → Equiv.Perm (Fin q) =>
        ¬ ∀ i, t i (x i) = y (ρ i)) := by
      refine mem_filter.mpr ⟨mem_univ τ, fun h => hne fun i => (h i).symm⟩
    have := (sum_eq_zero_iff_of_nonneg fun t _ => hQ.1 t).mp hrest τ hmem
    linarith
  · rintro ⟨ρ, τ, h⟩
    let Q : (Fin n → Equiv.Perm (Fin q)) → ℝ := fun t => if t = τ then 1 else 0
    have hQ : IsProbability Q := by
      refine ⟨fun t => ?_, ?_⟩
      · simp only [Q]
        split_ifs <;> norm_num
      · simp [Q]
    have hmm : ∀ x y, 0 < P (x, y) → matchMass ρ Q x y = 1 := by
      intro x y hxy
      unfold matchMass
      simp only [Q]
      rw [sum_ite_eq', ite_eq_left (mem_filter.mpr ⟨mem_univ τ, fun i => (h x y hxy i).symm⟩)]
    have hpos : ∀ x y, 0 < P (x, y) → 0 < matchMass ρ Q x y := fun x y hxy => by
      rw [hmm x y hxy]
      exact one_pos
    have hc : ∑ ω, P ω * -log (matchMass ρ Q ω.1 ω.2) = 0 := by
      refine sum_eq_zero fun ω _ => ?_
      rcases (hU.1 ω).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · rw [hmm ω.1 ω.2 h0, log_one, neg_zero, mul_zero]
    have hle := meanMin_le_of_condEntropyExcess_le hU hq1 ρ 0 fun I => by
      have := condEntropyExcess_le_neg_log_matchMass hU hq1 ρ Q hQ hpos I
      rwa [hc] at this
    rw [mul_zero, zero_div] at hle
    exact le_antisymm hle (nonneg_meanMinVariationOfInformation hU hq1)

end P0031
