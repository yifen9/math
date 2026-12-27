module

public import P0042.Theorems

public section

namespace P0042

open B0124 MeasureTheory ProbabilityTheory Real Set Filter Topology
open B0070 (noiseStability halfSpace halfSpaceNoiseStability)
open scoped RealInnerProductSpace

theorem isPartition_simplexCell {d k : ℕ} (hk : 0 < k) (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsPartition (simplexCell v) := by
  refine ⟨measurableSet_simplexCell v, fun i j hij ↦ ?_, ?_⟩
  · refine Set.disjoint_left.2 fun x hi hj ↦ ?_
    simp only [simplexCell, Set.mem_ofPred_eq] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact absurd (hi j).1 (not_le.2 ((hj i).2 h))
    · exact absurd (hj i).1 (not_le.2 ((hi j).2 h))
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ?_
    set S := Finset.univ.filter fun j : Fin k ↦ ∀ l, ⟪v l, x⟫ ≤ ⟪v j, x⟫
    have hne : S.Nonempty := by
      obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ⟪v j, x⟫)
        ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun l ↦ hj l (Finset.mem_univ _)⟩⟩
    have hi := (Finset.mem_filter.1 (Finset.min'_mem S hne)).2
    refine ⟨S.min' hne, ?_⟩
    simp only [simplexCell, Set.mem_ofPred_eq]
    refine fun j ↦ ⟨hi j, fun hji ↦ lt_of_le_of_ne (hi j) fun heq ↦ ?_⟩
    have hjm : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun l ↦ (hi l).trans heq.ge⟩
    exact absurd (Finset.min'_le S j hjm) (not_le.2 hji)

theorem cor_simplex_value {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, k ≤ d + 1 →
      (∃ v : Fin k → EuclideanSpace ℝ (Fin d), IsRegularSimplex v) ∧
      ∀ v : Fin k → EuclideanSpace ℝ (Fin d), IsRegularSimplex v →
        (1 - ε) * simplexConstant ρ k ≤ ∑ i, noiseStability ρ (simplexCell v i) ∧
        ∑ i, noiseStability ρ (simplexCell v i) ≤ (1 + ε) * simplexConstant ρ k := by
  obtain ⟨k₀, hk₀⟩ := abs_sum_noiseStability_simplexCell_sub_le ρ hρ1 hρ2 ε hε
  filter_upwards [eventually_ge_atTop k₀] with k hk d hkd
  obtain ⟨hex, hv⟩ := hk₀ k d hk hkd
  refine ⟨hex, fun v hreg ↦ ?_⟩
  have h := abs_le.1 (hv v hreg)
  constructor <;> linarith [h.1, h.2]

theorem cor_partition_ratio {ρ : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, k ≤ d + 1 →
      sInf {s | ∃ A : Fin k → Set (EuclideanSpace ℝ (Fin d)), IsPartition A ∧
          s = ∑ i, noiseStability ρ (A i)} ∈
        Icc ((1 - ε) * simplexConstant ρ k) ((1 + ε) * simplexConstant ρ k) ∧
      ∀ v : Fin k → EuclideanSpace ℝ (Fin d), IsRegularSimplex v →
        ∀ A : Fin k → Set (EuclideanSpace ℝ (Fin d)), IsPartition A →
          ∑ i, noiseStability ρ (simplexCell v i) ≤
            (1 + ε) / (1 - ε) * ∑ i, noiseStability ρ (A i) := by
  obtain ⟨k₀, hk₀⟩ := thm_simplex ρ hρ1 hρ0 ε hε
  filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop 1] with k hk hk1 d hkd
  obtain ⟨hlow, hsim⟩ := hk₀ k d hk
  obtain ⟨⟨v₀, hv₀⟩, hv⟩ := hsim hkd
  have hup : ∀ v : Fin k → EuclideanSpace ℝ (Fin d), IsRegularSimplex v →
      ∑ i, noiseStability ρ (simplexCell v i) ≤ (1 + ε) * simplexConstant ρ k := fun v hreg ↦ by
    have h := abs_le.1 (hv v hreg)
    linarith [h.2]
  have hkpos : 0 < k := by omega
  have hmem : ∑ i, noiseStability ρ (simplexCell v₀ i) ∈
      {s | ∃ A : Fin k → Set (EuclideanSpace ℝ (Fin d)), IsPartition A ∧
        s = ∑ i, noiseStability ρ (A i)} := ⟨simplexCell v₀, isPartition_simplexCell hkpos v₀, rfl⟩
  have hlb : ∀ s ∈ {s | ∃ A : Fin k → Set (EuclideanSpace ℝ (Fin d)), IsPartition A ∧
      s = ∑ i, noiseStability ρ (A i)}, (1 - ε) * simplexConstant ρ k ≤ s := by
    rintro s ⟨A, hA, rfl⟩
    exact hlow A hA
  refine ⟨⟨le_csInf ⟨_, hmem⟩ hlb, (csInf_le ⟨_, hlb⟩ hmem).trans (hup v₀ hv₀)⟩,
    fun v hreg A hA ↦ ?_⟩
  have hne : (1 - ε) ≠ 0 := (sub_pos.2 hε1).ne'
  calc ∑ i, noiseStability ρ (simplexCell v i) ≤ (1 + ε) * simplexConstant ρ k := hup v hreg
    _ = (1 + ε) / (1 - ε) * ((1 - ε) * simplexConstant ρ k) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hne]
    _ ≤ (1 + ε) / (1 - ε) * ∑ i, noiseStability ρ (A i) :=
        mul_le_mul_of_nonneg_left (hlow A hA) (div_nonneg (by linarith) (by linarith))

theorem mul_halfSpaceNoiseStability_le_sum {ρ : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ ≤ 0) {d k : ℕ}
    (hk : 0 < k) {A : Fin k → Set (EuclideanSpace ℝ (Fin d))} (hA : IsPartition A) :
    k * halfSpaceNoiseStability ρ (1 / k) ≤ ∑ i, noiseStability ρ (A i) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hρ : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨hρ1, by linarith⟩
  have hsum : ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i) = 1 := by
    rw [← measureReal_iUnion_fintype hA.2.1 hA.1, hA.2.2, probReal_univ]
  have hJ := (convexOn_halfSpaceNoiseStability hρ).map_sum_le (t := Finset.univ)
    (w := fun _ ↦ 1 / (k : ℝ)) (p := fun i ↦ (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i))
    (fun i _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
    (fun i _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at hJ
  have hS : ∀ i, halfSpaceNoiseStability ρ
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i)) ≤
      noiseStability ρ (A i) := fun i ↦
        halfSpaceNoiseStability_le_noiseStability (hA.1 i) ⟨hρ1, hρ0⟩
  calc (k : ℝ) * halfSpaceNoiseStability ρ (1 / k) ≤
      k * (1 / k * ∑ i, halfSpaceNoiseStability ρ
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i))) :=
        mul_le_mul_of_nonneg_left hJ hkR.le
    _ = ∑ i, halfSpaceNoiseStability ρ ((stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i)) := by
        field_simp
    _ ≤ ∑ i, noiseStability ρ (A i) := Finset.sum_le_sum fun i _ ↦ hS i

theorem exists_threshold :
    ∃ b : ℕ → ℝ, ∀ k : ℕ, 2 ≤ k → gaussianTail (b k) = 1 / k := by
  have hex : ∀ k : ℕ, ∃ x : ℝ, 2 ≤ k → gaussianTail x = 1 / k := fun k ↦ by
    by_cases hk : 2 ≤ k
    · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨x, -, hx⟩ := exists_gaussianTail_eq (q := 1 / k) (by positivity) (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith)
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose b hb using hex
  exact ⟨b, hb⟩

theorem cor_constant_factor {ρ : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ (d : ℕ) (A : Fin k → Set (EuclideanSpace ℝ (Fin d))),
      IsPartition A → c * simplexConstant ρ k ≤ ∑ i, noiseStability ρ (A i) := by
  obtain ⟨c, hc, hcb⟩ := exists_mul_sq_mul_exp_le_halfSpaceNoiseStability hρ1 hρ0
  obtain ⟨b, hb⟩ := exists_threshold
  have hρ2 : ρ < 1 := by linarith
  have hR := tendsto_simplexConstant_ratio hρ1 hρ2 hb
  have hσ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have h1ρ : 0 < 1 + ρ := by linarith
  have hG : 0 < Gamma (1 / (1 + ρ)) := Gamma_pos_of_pos (by positivity)
  refine ⟨c * √(1 - ρ ^ 2) / Gamma (1 / (1 + ρ)) ^ 2 / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, (tendsto_threshold hb).eventually_ge_atTop 1,
    hR.eventually (eventually_gt_nhds (show (1 : ℝ) / 2 < 1 by norm_num))]
    with k hk hb1 hr d A hA
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hck := simplexConstant_pos hρ1 hρ2 hk
  have h1 : simplexConstant ρ k / 2 <
      Gamma (1 / (1 + ρ)) ^ 2 * exp (ρ / (1 + ρ) * b k ^ 2) / (√(1 - ρ ^ 2) * k) := by
    rw [lt_div_iff₀ hck] at hr
    linarith
  have h2 := hcb (b k) hb1
  rw [hb k hk] at h2
  calc c * √(1 - ρ ^ 2) / Gamma (1 / (1 + ρ)) ^ 2 / 2 * simplexConstant ρ k =
      c * √(1 - ρ ^ 2) / Gamma (1 / (1 + ρ)) ^ 2 * (simplexConstant ρ k / 2) := by ring
    _ ≤ c * √(1 - ρ ^ 2) / Gamma (1 / (1 + ρ)) ^ 2 *
        (Gamma (1 / (1 + ρ)) ^ 2 * exp (ρ / (1 + ρ) * b k ^ 2) / (√(1 - ρ ^ 2) * k)) :=
        mul_le_mul_of_nonneg_left h1.le (by positivity)
    _ = k * (c * (1 / k) ^ 2 * exp (ρ / (1 + ρ) * b k ^ 2)) := by
        field_simp
    _ ≤ k * halfSpaceNoiseStability ρ (1 / k) := mul_le_mul_of_nonneg_left h2 hk0.le
    _ ≤ ∑ i, noiseStability ρ (A i) :=
        mul_halfSpaceNoiseStability_le_sum hρ1 hρ0.le (by omega) hA

end P0042
