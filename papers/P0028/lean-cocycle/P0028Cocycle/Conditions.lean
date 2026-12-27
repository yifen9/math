module

public import P0028Cocycle.Theorems
public import B0039.Main
public import B0039.Embedding.Gibbs

@[expose] public section

namespace P0028Cocycle

open B0039 B0108 Filter

noncomputable section

def KraftRealization (K : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (c : V → V → ℝ),
    (∀ x y, c x y = c y x) → (∀ x y, x ≠ y → 1 ≤ c x y) → (∀ x, 0 ≤ c x x) →
    (∀ x, ∑ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-c x y) ≤ 1) →
    ∃ (X : HadamardSpace) (f : V → X), (∀ x y, x ≠ y → dist (f x) (f y) ^ 2 ≤ c x y) ∧
      ∀ x, ∑ y, (2 : ℝ) ^ (-K * dist (f x) (f y) ^ 2) ≤ (2 : ℝ) ^ K

theorem card_le_rpow_of_sum_le {V : Type} [Fintype V] [Nonempty V] (D : V → V → ℝ) (K : ℝ)
    (h : ∑ x, ∑ y, (2 : ℝ) ^ (-K * D x y) ≤ Fintype.card V * (2 : ℝ) ^ K) :
    (Fintype.card V : ℝ) ≤
      (2 : ℝ) ^ (K + K * ((∑ x, ∑ y, D x y) / (Fintype.card V : ℝ) ^ 2)) := by
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ x, ∑ y, D x y) / (Fintype.card V : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hM]
  have hDM : ∑ x, ∑ y, D x y = M * (Fintype.card V : ℝ) ^ 2 := by
    rw [hM, div_mul_cancel₀ _ (pow_ne_zero 2 hn0.ne')]
  have hterm : ∀ x y, Real.exp (Real.log 2 * (-K * M)) * (1 + Real.log 2 * (-K) * (D x y - M)) ≤
      (2 : ℝ) ^ (-K * D x y) := by
    intro x y
    rw [Real.rpow_def_of_pos two_pos]
    have h1 := Real.add_one_le_exp (Real.log 2 * (-K * D x y) - Real.log 2 * (-K * M))
    have h2 : Real.exp (Real.log 2 * (-K * D x y)) = Real.exp (Real.log 2 * (-K * M)) *
        Real.exp (Real.log 2 * (-K * D x y) - Real.log 2 * (-K * M)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 : 1 + Real.log 2 * (-K) * (D x y - M) =
        Real.log 2 * (-K * D x y) - Real.log 2 * (-K * M) + 1 := by ring
    rw [h2, h4]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hsum : ∑ x, ∑ y, Real.exp (Real.log 2 * (-K * M)) * (1 + Real.log 2 * (-K) * (D x y - M)) =
      Real.exp (Real.log 2 * (-K * M)) * (Fintype.card V : ℝ) ^ 2 := by
    have e : ∀ x y, Real.exp (Real.log 2 * (-K * M)) * (1 + Real.log 2 * (-K) * (D x y - M)) =
        Real.exp (Real.log 2 * (-K * M)) * (1 + Real.log 2 * K * M) +
          Real.exp (Real.log 2 * (-K * M)) * (Real.log 2 * (-K)) * D x y := by
      intro x y
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hDM]
    ring
  have h1 : Real.exp (Real.log 2 * (-K * M)) * (Fintype.card V : ℝ) ^ 2 ≤
      Fintype.card V * (2 : ℝ) ^ K := by
    rw [← hsum]
    exact (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y).trans h
  have h2 : Real.exp (Real.log 2 * (-K * M)) * Fintype.card V ≤ (2 : ℝ) ^ K := by
    have e : Real.exp (Real.log 2 * (-K * M)) * (Fintype.card V : ℝ) ^ 2 =
        (Real.exp (Real.log 2 * (-K * M)) * Fintype.card V) * Fintype.card V := by ring
    rw [e, mul_comm (Fintype.card V : ℝ) ((2 : ℝ) ^ K)] at h1
    exact le_of_mul_le_mul_right h1 hn0
  have h3 : Real.exp (Real.log 2 * (-K * M)) * Real.exp (Real.log 2 * (K * M)) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  rw [Real.rpow_add two_pos, Real.rpow_def_of_pos two_pos (K * M)]
  calc (Fintype.card V : ℝ) = (Real.exp (Real.log 2 * (-K * M)) * Fintype.card V) *
        Real.exp (Real.log 2 * (K * M)) := by
        rw [mul_comm (Real.exp _) (Fintype.card V : ℝ), mul_assoc, h3, mul_one]
    _ ≤ (2 : ℝ) ^ K * Real.exp (Real.log 2 * (K * M)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

def graphCost {d : ℕ} (G : RegMultigraph d) (x y : G.V) : ℝ :=
  if x = y then 0 else
    if G.adj x y = 0 then Real.logb 2 (2 * Fintype.card G.V) else Real.logb 2 (2 * d)

theorem one_le_logb_two_mul {t : ℝ} (ht : 1 ≤ t) : 1 ≤ Real.logb 2 (2 * t) :=
  (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2 (by rw [Real.rpow_one]; linarith)

theorem rpow_neg_logb {t : ℝ} (ht : 0 < t) : (2 : ℝ) ^ (-Real.logb 2 t) = t⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) ht]

theorem mul_inv_two_mul {t : ℝ} (ht : t ≠ 0) : t * (2 * t)⁻¹ = 2⁻¹ := by
  rw [mul_inv, mul_left_comm, mul_inv_cancel₀ ht, mul_one]

theorem graphCost_symm {d : ℕ} (G : RegMultigraph d) (x y : G.V) :
    graphCost G x y = graphCost G y x := by
  unfold graphCost
  rw [G.symm x y]
  by_cases h : x = y
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem one_le_graphCost {d : ℕ} (hd : 0 < d) (G : RegMultigraph d) (x y : G.V) (h : x ≠ y) :
    1 ≤ graphCost G x y := by
  unfold graphCost
  rw [ite_eq_right h]
  split_ifs
  · exact one_le_logb_two_mul (by exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero)
  · exact one_le_logb_two_mul (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd.ne')

theorem graphCost_self {d : ℕ} (G : RegMultigraph d) (x : G.V) : 0 ≤ graphCost G x x := by
  simp [graphCost]

theorem kraft_graphCost {d : ℕ} (hd : 0 < d) (G : RegMultigraph d) (x : G.V) :
    ∑ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-graphCost G x y) ≤ 1 := by
  have hn : (0 : ℝ) < Fintype.card G.V := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb : ∀ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-graphCost G x y) ≤
      (2 * Fintype.card G.V : ℝ)⁻¹ + (G.adj x y : ℝ) * (2 * d : ℝ)⁻¹ := by
    intro y hy
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    unfold graphCost
    rw [ite_eq_right hxy]
    by_cases ha : G.adj x y = 0
    · rw [ite_eq_left ha, rpow_neg_logb (by linarith), ha, Nat.cast_zero, zero_mul, add_zero]
    · rw [ite_eq_right ha, rpow_neg_logb (by linarith)]
      have h1 : (1 : ℝ) ≤ G.adj x y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
      have h2 : 0 ≤ (2 * Fintype.card G.V : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
      have h3 : 0 ≤ (2 * d : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
      nlinarith
  have hs : ∑ y, ((2 * Fintype.card G.V : ℝ)⁻¹ + (G.adj x y : ℝ) * (2 * d : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_mul, ← Nat.cast_sum, G.row_sum x, mul_inv_two_mul hn.ne',
      mul_inv_two_mul hd'.ne']
    norm_num
  calc ∑ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-graphCost G x y)
      ≤ ∑ y ∈ Finset.univ.erase x,
          ((2 * Fintype.card G.V : ℝ)⁻¹ + (G.adj x y : ℝ) * (2 * d : ℝ)⁻¹) :=
        Finset.sum_le_sum hb
    _ ≤ ∑ y, ((2 * Fintype.card G.V : ℝ)⁻¹ + (G.adj x y : ℝ) * (2 * d : ℝ)⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x _) fun y _ _ =>
          add_nonneg (inv_nonneg.2 (by linarith))
            (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 (by linarith)))
    _ = 1 := hs

theorem exists_map_of_kraftRealization {K : ℝ} (hR : KraftRealization K) {d : ℕ} (hd : 0 < d)
    (G : RegMultigraph d) : ∃ (X : HadamardSpace) (f : G.V → X),
      (∀ u v, (G.adj u v : ℝ) * dist (f u) (f v) ^ 2 ≤ G.adj u v * Real.logb 2 (2 * d)) ∧
      ∑ u, ∑ v, (2 : ℝ) ^ (-K * dist (f u) (f v) ^ 2) ≤ Fintype.card G.V * (2 : ℝ) ^ K := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd.ne'
  obtain ⟨X, f, hf, hrow⟩ := hR G.V (graphCost G) (graphCost_symm G) (one_le_graphCost hd G)
    (graphCost_self G) (kraft_graphCost hd G)
  refine ⟨X, f, fun u v => ?_, ?_⟩
  · by_cases huv : u = v
    · rw [huv, dist_self, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (one_le_logb_two_mul hd1))
    · by_cases ha : G.adj u v = 0
      · rw [ha, Nat.cast_zero, zero_mul, zero_mul]
      · have h1 := hf u v huv
        unfold graphCost at h1
        rw [ite_eq_right huv, ite_eq_right ha] at h1
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  · calc ∑ u, ∑ v, (2 : ℝ) ^ (-K * dist (f u) (f v) ^ 2) ≤ ∑ _u : G.V, (2 : ℝ) ^ K :=
          Finset.sum_le_sum fun u _ => hrow u
      _ = Fintype.card G.V * (2 : ℝ) ^ K := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem not_poincareBound {d : ℕ} (hd : 0 < d) (G : RegMultigraph d) {Y : Type*}
    [PseudoMetricSpace Y] (f : G.V → Y) {K γ : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ u v, (G.adj u v : ℝ) * dist (f u) (f v) ^ 2 ≤ G.adj u v * Real.logb 2 (2 * d))
    (h2 : ∑ u, ∑ v, (2 : ℝ) ^ (-K * dist (f u) (f v) ^ 2) ≤ Fintype.card G.V * (2 : ℝ) ^ K)
    (hn : (2 : ℝ) ^ (K + K * (max γ 0 * Real.logb 2 (2 * d))) < Fintype.card G.V) :
    ¬ PoincareBound G Y γ := by
  intro hP
  have hP' := hP f
  have hc := card_le_rpow_of_sum_le (fun u v => dist (f u) (f v) ^ 2) K h2
  have hn0 : (0 : ℝ) < Fintype.card G.V := by exact_mod_cast Fintype.card_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hE : ∑ u, ∑ v, (G.adj u v : ℝ) * dist (f u) (f v) ^ 2 ≤
      Real.logb 2 (2 * d) * (Fintype.card G.V * d) := by
    calc ∑ u, ∑ v, (G.adj u v : ℝ) * dist (f u) (f v) ^ 2 ≤
        ∑ u, ∑ v, (G.adj u v : ℝ) * Real.logb 2 (2 * d) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h1 u v
      _ = Real.logb 2 (2 * d) * (Fintype.card G.V * d) := by
          have e : ∀ u, ∑ v, (G.adj u v : ℝ) * Real.logb 2 (2 * d) =
              d * Real.logb 2 (2 * d) := fun u => by
            rw [← Finset.sum_mul, ← Nat.cast_sum, G.row_sum u]
          rw [Finset.sum_congr rfl fun u _ => e u, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
  have hE0 : 0 ≤ ∑ u, ∑ v, (G.adj u v : ℝ) * dist (f u) (f v) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hq0 : 0 ≤ (∑ u, ∑ v, (G.adj u v : ℝ) * dist (f u) (f v) ^ 2) /
      ((Fintype.card G.V : ℝ) * d) := div_nonneg hE0 (mul_pos hn0 hd0).le
  have hq1 : (∑ u, ∑ v, (G.adj u v : ℝ) * dist (f u) (f v) ^ 2) /
      ((Fintype.card G.V : ℝ) * d) ≤ Real.logb 2 (2 * d) := by
    rw [div_le_iff₀ (mul_pos hn0 hd0)]
    exact hE
  have hM : (∑ u, ∑ v, dist (f u) (f v) ^ 2) / (Fintype.card G.V : ℝ) ^ 2 ≤
      max γ 0 * Real.logb 2 (2 * d) :=
    calc (∑ u, ∑ v, dist (f u) (f v) ^ 2) / (Fintype.card G.V : ℝ) ^ 2
        ≤ γ * (∑ u, ∑ v, (G.adj u v : ℝ) * dist (f u) (f v) ^ 2) /
          ((Fintype.card G.V : ℝ) * d) := hP'
      _ = γ * ((∑ u, ∑ v, (G.adj u v : ℝ) * dist (f u) (f v) ^ 2) /
          ((Fintype.card G.V : ℝ) * d)) := mul_div_assoc _ _ _
      _ ≤ max γ 0 * ((∑ u, ∑ v, (G.adj u v : ℝ) * dist (f u) (f v) ^ 2) /
          ((Fintype.card G.V : ℝ) * d)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hq0
      _ ≤ max γ 0 * Real.logb 2 (2 * d) := mul_le_mul_of_nonneg_left hq1 (le_max_right _ _)
  have h3 : (2 : ℝ) ^ (K + K * ((∑ u, ∑ v, dist (f u) (f v) ^ 2) / (Fintype.card G.V : ℝ) ^ 2)) ≤
      (2 : ℝ) ^ (K + K * (max γ 0 * Real.logb 2 (2 * d))) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_left hM hK])
  exact absurd (hc.trans h3) (not_le.2 hn)

theorem noHadamardExpanders_of_kraftRealization {K : ℝ} (hK : 0 ≤ K)
    (hR : KraftRealization K) : NoHadamardExpanders := by
  intro d hd G hG
  choose X f h1 h2 using fun k => exists_map_of_kraftRealization hR hd (G k)
  let o : ∀ k, X k := fun k => f k (Classical.arbitrary _)
  refine ⟨pl2Space o, fun γ => ?_⟩
  obtain ⟨k, hk⟩ := (hG.eventually_ge_atTop
    (⌊(2 : ℝ) ^ (K + K * (max γ 0 * Real.logb 2 (2 * d)))⌋₊ + 1)).exists
  refine ⟨k, ?_⟩
  have hn : (2 : ℝ) ^ (K + K * (max γ 0 * Real.logb 2 (2 * d))) < Fintype.card (G k).V := by
    have h0 := Nat.lt_floor_add_one ((2 : ℝ) ^ (K + K * (max γ 0 * Real.logb 2 (2 * d))))
    have h' : ((⌊(2 : ℝ) ^ (K + K * (max γ 0 * Real.logb 2 (2 * d)))⌋₊ + 1 : ℕ) : ℝ) ≤
        Fintype.card (G k).V := by exact_mod_cast hk
    push_cast at h'
    linarith
  exact not_poincareBound hd (G k) (Y := PL2 o) (fun v => PL2.embed o k (f k v)) hK
    (fun u v => by rw [(PL2.isometry_embed (o := o) k).dist_eq]; exact h1 k u v)
    (by simp only [(PL2.isometry_embed (o := o) k).dist_eq]; exact h2 k) hn

theorem kraftRealization_of_comparison {C : ℝ} (hC0 : 0 < C) (hC : EntropyEnergyComparison C) :
    KraftRealization (4 * max C (1 / 4)) := by
  intro V _ _ _ c hs ho hd hk
  exact exists_hadamard_map_of_kraft (lt_of_lt_of_le hC0 (le_max_left _ _))
    (entropyEnergyComparison_mono hC (le_max_left _ _)) c hs ho hd hk

theorem cor_conditions :
    (NoHadamardExpanders ↔ ∃ C : ℝ, 0 < C ∧ EntropyEnergyComparison C) ∧
      (NoHadamardExpanders ↔ ∃ K : ℝ, 1 ≤ K ∧ KraftRealization K) := by
  have h12 : NoHadamardExpanders → ∃ C : ℝ, 0 < C ∧ EntropyEnergyComparison C :=
    exists_entropyEnergyComparison
  have h23 : (∃ C : ℝ, 0 < C ∧ EntropyEnergyComparison C) →
      ∃ K : ℝ, 1 ≤ K ∧ KraftRealization K := by
    rintro ⟨C, hC0, hC⟩
    exact ⟨4 * max C (1 / 4), by linarith [le_max_right C (1 / 4)],
      kraftRealization_of_comparison hC0 hC⟩
  have h31 : (∃ K : ℝ, 1 ≤ K ∧ KraftRealization K) → NoHadamardExpanders := by
    rintro ⟨K, hK, hR⟩
    exact noHadamardExpanders_of_kraftRealization (by linarith) hR
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨fun h => h23 (h12 h), h31⟩⟩

end

end P0028Cocycle
