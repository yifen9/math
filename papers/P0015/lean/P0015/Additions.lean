module

public import P0015.Theorems
import Mathlib.Tactic.FinCases

public section

namespace P0015

open B0049 Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

theorem cor_sector_cone (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    (∀ x : EuclideanSpace ℝ (Fin d), x ∈ planarSector d hd θ ↔ ∃ r ψ : ℝ, 0 ≤ r ∧ |ψ| ≤ θ ∧
      x ⟨0, by omega⟩ = r * cos ψ ∧ x ⟨1, by omega⟩ = r * sin ψ) ∧
    (∃ u : Fin 2 → EuclideanSpace ℝ (Fin d),
      u 0 = sin θ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) -
        cos θ • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) ∧
      u 1 = sin θ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        cos θ • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) ∧
      (∀ j, ‖u j‖ = 1) ∧ planarSector d hd θ = polyCone u) ∧
    IsClosedConvexCone (planarSector d hd θ) := by
  obtain ⟨i0, hi0⟩ : ∃ i : Fin d, i = ⟨0, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i : Fin d, i = ⟨1, by omega⟩ := ⟨_, rfl⟩
  rw [← hi0, ← hi1]
  have hne : i0 ≠ i1 := by simp [hi0, hi1]
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ1⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have hmem : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ planarSector d hd θ ↔
      -(x i0 * sin θ) ≤ x i1 * cos θ ∧ x i1 * cos θ ≤ x i0 * sin θ := by
    intro x
    rw [← abs_le, abs_mul, abs_of_nonneg hc, hi0, hi1]
    rfl
  obtain ⟨u, hu⟩ : ∃ u : Fin 2 → EuclideanSpace ℝ (Fin d), u =
      ![sin θ • EuclideanSpace.single i0 (1 : ℝ) - cos θ • EuclideanSpace.single i1 (1 : ℝ),
        sin θ • EuclideanSpace.single i0 (1 : ℝ) + cos θ • EuclideanSpace.single i1 (1 : ℝ)] :=
    ⟨_, rfl⟩
  have hin0 : ∀ y : EuclideanSpace ℝ (Fin d), ⟪u 0, y⟫ = sin θ * y i0 - cos θ * y i1 := by
    intro y
    simp [hu, inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
  have hin1 : ∀ y : EuclideanSpace ℝ (Fin d), ⟪u 1, y⟫ = sin θ * y i0 + cos θ * y i1 := by
    intro y
    simp [hu, inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
  have hS : planarSector d hd θ = polyCone u := by
    ext x
    rw [hmem]
    change _ ↔ ∀ j, 0 ≤ ⟪u j, x⟫
    rw [Fin.forall_fin_two, hin0, hin1]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
  have hsc := sin_sq_add_cos_sq θ
  have hnorm : ∀ j, ‖u j‖ = 1 := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      have e0 : u 0 i0 = sin θ := by simp [hu, hne]
      have e1 : u 0 i1 = -cos θ := by simp [hu, hne.symm]
      rw [← real_inner_self_eq_norm_sq, hin0, e0, e1]
      linear_combination hsc
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      have e0 : u 1 i0 = sin θ := by simp [hu, hne]
      have e1 : u 1 i1 = cos θ := by simp [hu, hne.symm]
      rw [← real_inner_self_eq_norm_sq, hin1, e0, e1]
      linear_combination hsc
  have hK : IsClosedConvexCone (planarSector d hd θ) := by
    rw [hS]
    exact ⟨isClosed_polyCone u, convex_polyCone u, fun x hx t ht ↦ smul_mem_polyCone hx ht⟩
  refine ⟨fun x ↦ ?_, ⟨u, by rw [hu]; rfl, by rw [hu]; rfl, hnorm, hS⟩, hK⟩
  rw [hmem]
  constructor
  · rintro ⟨h1, h2⟩
    set z : ℂ := ⟨x i0, x i1⟩
    have hre : ‖z‖ * cos (Complex.arg z) = x i0 := Complex.norm_mul_cos_arg z
    have him : ‖z‖ * sin (Complex.arg z) = x i1 := Complex.norm_mul_sin_arg z
    have hx0 : 0 ≤ x i0 := by nlinarith
    have harg : |Complex.arg z| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 hx0
    rcases (norm_nonneg z).eq_or_lt with h0 | h0
    · refine ⟨0, 0, le_rfl, by simpa using hθ0.le, ?_, ?_⟩
      · rw [← hre, ← h0, zero_mul, zero_mul]
      · rw [← him, ← h0, zero_mul, zero_mul]
    · refine ⟨‖z‖, Complex.arg z, h0.le, ?_, hre.symm, him.symm⟩
      rw [← hre, ← him] at h1 h2
      by_contra hlt
      push Not at hlt
      rcases le_total 0 (Complex.arg z) with hψ | hψ
      · rw [abs_of_nonneg hψ] at hlt harg
        have h3 : sin (θ - Complex.arg z) < 0 :=
          sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [pi_pos])
        rw [sin_sub] at h3
        nlinarith [mul_pos h0 (neg_pos.2 h3)]
      · rw [abs_of_nonpos hψ] at hlt harg
        have h3 : sin (θ + Complex.arg z) < 0 :=
          sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [pi_pos])
        rw [sin_add] at h3
        nlinarith [mul_pos h0 (neg_pos.2 h3)]
  · rintro ⟨r, ψ, hr, hψ, e0, e1⟩
    rw [e0, e1]
    rcases le_total 0 ψ with h | h
    · rw [abs_of_nonneg h] at hψ
      have h3 : 0 ≤ sin (θ - ψ) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
      have h4 : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi h (by linarith [pi_pos])
      rw [sin_sub] at h3
      constructor <;> nlinarith [mul_nonneg hr h3, mul_nonneg (mul_nonneg hr h4) hc]
    · rw [abs_of_nonpos h] at hψ
      have h3 : 0 ≤ sin (θ + ψ) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
      have h4 : 0 ≤ -sin ψ := by
        rw [← sin_neg]
        exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
      rw [sin_add] at h3
      constructor <;> nlinarith [mul_nonneg hr h3, mul_nonneg (mul_nonneg hr h4) hc]

theorem cor_sector_least (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    IsLeast {m | ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsClosedConvexCone K ∧
      gaussianMass K = p ∧ m = ‖gaussianFirstMoment K‖} (sin (π * p) / √(2 * π)) ∧
    IsClosedConvexCone (planarSector d hd (π * p)) ∧
    gaussianMass (planarSector d hd (π * p)) = p ∧
    ‖gaussianFirstMoment (planarSector d hd (π * p))‖ = sin (π * p) / √(2 * π) := by
  obtain ⟨hm, hb⟩ := thm_cone_sector d hd p hp0 hp1
  have hK := (cor_sector_cone d hd (π * p) (mul_pos pi_pos hp0) (by nlinarith [pi_pos])).2.2
  refine ⟨⟨⟨_, hK, hm, hb.symm⟩, ?_⟩, hK, hm, hb⟩
  rintro _ ⟨K, hK', hKp, rfl⟩
  have h := thm_cone_bound d (by omega) K hK'
  rwa [hKp] at h

theorem cor_whole_space (d : ℕ) :
    IsClosedConvexCone (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∧
      gaussianMass (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 1 ∧
      gaussianFirstMoment (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 0 ∧
      1 / 2 < gaussianMass (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∧
      arcsin (√(2 * π) * ‖gaussianFirstMoment (Set.univ : Set (EuclideanSpace ℝ (Fin d)))‖) <
        π * gaussianMass (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∧
      sin (π * gaussianMass (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) / √(2 * π) = 0 ∧
      ‖gaussianFirstMoment (Set.univ : Set (EuclideanSpace ℝ (Fin d)))‖ = 0 := by
  have hm : gaussianMass (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
    simp [gaussianMass]
  have hb : gaussianFirstMoment (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    rw [gaussianFirstMoment, Measure.restrict_univ, integral_id_stdGaussian]
  refine ⟨⟨isClosed_univ, convex_univ, fun _ _ _ _ ↦ Set.mem_univ _⟩, hm, hb,
    by rw [hm]; norm_num, ?_, ?_, by rw [hb, norm_zero]⟩
  · rw [hb, hm, norm_zero, mul_zero, arcsin_zero, mul_one]
    exact pi_pos
  · rw [hm, mul_one, sin_pi, zero_div]

theorem cor_dim_one :
    (∀ K : Set (EuclideanSpace ℝ (Fin 1)), IsClosedConvexCone K →
      ((K = ∅ ∧ gaussianMass K = 0) ∨ (K = {0} ∧ gaussianMass K = 0) ∨
        (K = {x | 0 ≤ x 0} ∧ gaussianMass K = 1 / 2) ∨
        (K = {x | x 0 ≤ 0} ∧ gaussianMass K = 1 / 2) ∨ (K = Set.univ ∧ gaussianMass K = 1)) ∧
      ¬(0 < gaussianMass K ∧ gaussianMass K < 1 / 2)) ∧
    ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))), IsClosedConvexCone K →
      gaussianMass K = 1 / 2 →
      ‖gaussianFirstMoment K‖ = 1 / √(2 * π) ∧
        ‖gaussianFirstMoment K‖ = sin (π * gaussianMass K) / √(2 * π) := by
  have he : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp at this
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪EuclideanSpace.single 0 1, x⟫ = x 0 := by
    intro x
    simp [EuclideanSpace.inner_single_left]
  have hext : ∀ x y : EuclideanSpace ℝ (Fin 1), x 0 = y 0 → x = y := by
    intro x y h
    ext i
    rw [Subsingleton.elim i 0]
    exact h
  have mempty : gaussianMass (∅ : Set (EuclideanSpace ℝ (Fin 1))) = 0 := by simp [gaussianMass]
  have muniv : gaussianMass (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
    simp [gaussianMass]
  have m0 : gaussianMass ({0} : Set (EuclideanSpace ℝ (Fin 1))) = 0 := by
    have e : ({0} : Set (EuclideanSpace ℝ (Fin 1))) =
        {x | ⟪EuclideanSpace.single 0 1, x⟫ = 0} := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, hinner]
      exact ⟨fun h ↦ by simp [h], fun h ↦ hext x 0 (by simp [h])⟩
    rw [gaussianMass, e, stdGaussian_inner_eq_zero he, ENNReal.toReal_zero]
  have mpos : gaussianMass {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} = 1 / 2 := by
    have e : {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} =
        {x | 0 ≤ ⟪EuclideanSpace.single 0 1, x⟫} := by
      simp only [hinner]
    rw [gaussianMass, e, stdGaussian_halfSpace he]
    simp
  have mneg : gaussianMass {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ 0} = 1 / 2 := by
    have e : {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ 0} =
        {x | 0 ≤ ⟪-EuclideanSpace.single 0 1, x⟫} := by
      ext x
      simp only [Set.mem_ofPred_eq, inner_neg_left, hinner, neg_nonneg]
    rw [gaussianMass, e, stdGaussian_halfSpace (neg_ne_zero.2 he)]
    simp
  refine ⟨fun K hK ↦ ?_, fun d K hK hK2 ↦ ?_⟩
  · have hcl : K = ∅ ∨ K = {0} ∨ K = {x | 0 ≤ x 0} ∨ K = {x | x 0 ≤ 0} ∨ K = Set.univ := by
      rcases K.eq_empty_or_nonempty with h | ⟨k, hk⟩
      · exact Or.inl h
      have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ K := by simpa using hK.2.2 k hk 0 le_rfl
      have hray : ∀ x ∈ K, ∀ y : EuclideanSpace ℝ (Fin 1), x 0 ≠ 0 → 0 ≤ y 0 / x 0 → y ∈ K := by
        intro x hx y hx0 hy
        have e : y = (y 0 / x 0) • x := by
          refine hext _ _ ?_
          simp only [PiLp.smul_apply, smul_eq_mul]
          field_simp
        rw [e]
        exact hK.2.2 x hx _ hy
      by_cases hp : ∃ x ∈ K, 0 < x 0
      · obtain ⟨xp, hxp, hxp0⟩ := hp
        by_cases hn : ∃ x ∈ K, x 0 < 0
        · obtain ⟨xn, hxn, hxn0⟩ := hn
          refine Or.inr (Or.inr (Or.inr (Or.inr (Set.eq_univ_of_forall fun y ↦ ?_))))
          rcases le_total 0 (y 0) with hy | hy
          · exact hray xp hxp y hxp0.ne' (div_nonneg hy hxp0.le)
          · exact hray xn hxn y hxn0.ne (div_nonneg_of_nonpos hy hxn0.le)
        · push Not at hn
          refine Or.inr (Or.inr (Or.inl (Set.ext fun y ↦ ⟨fun hy ↦ hn y hy, fun hy ↦ ?_⟩)))
          exact hray xp hxp y hxp0.ne' (div_nonneg hy hxp0.le)
      · push Not at hp
        by_cases hn : ∃ x ∈ K, x 0 < 0
        · obtain ⟨xn, hxn, hxn0⟩ := hn
          refine Or.inr (Or.inr (Or.inr (Or.inl (Set.ext fun y ↦ ⟨fun hy ↦ hp y hy, fun hy ↦ ?_⟩))))
          exact hray xn hxn y hxn0.ne (div_nonneg_of_nonpos hy hxn0.le)
        · push Not at hn
          refine Or.inr (Or.inl (Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩))
          · exact hext y 0 (by simpa using le_antisymm (hp y hy) (hn y hy))
          · rw [Set.mem_singleton_iff.1 hy]
            exact h0
    have hall : (K = ∅ ∧ gaussianMass K = 0) ∨ (K = {0} ∧ gaussianMass K = 0) ∨
        (K = {x | 0 ≤ x 0} ∧ gaussianMass K = 1 / 2) ∨
        (K = {x | x 0 ≤ 0} ∧ gaussianMass K = 1 / 2) ∨ (K = Set.univ ∧ gaussianMass K = 1) := by
      rcases hcl with h | h | h | h | h <;> subst h
      · exact Or.inl ⟨rfl, mempty⟩
      · exact Or.inr (Or.inl ⟨rfl, m0⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, mpos⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, mneg⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, muniv⟩)))
    refine ⟨hall, ?_⟩
    rintro ⟨h1, h2⟩
    rcases hall with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at h1 h2 <;>
      linarith
  · have h1 := gaussianFirstMoment_bound d K hK
    rw [hK2, show π * (1 / 2) = π / 2 by ring, sin_pi_div_two] at h1
    have h2 := norm_scaledFirstMoment_le_one hK.1.measurableSet
    rw [scaledFirstMoment, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h2
    have hpos : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    have h3 : ‖gaussianFirstMoment K‖ = 1 / √(2 * π) := by
      refine le_antisymm ?_ h1
      rw [le_div_iff₀ hpos]
      linarith [mul_comm (√(2 * π)) ‖gaussianFirstMoment K‖]
    refine ⟨h3, ?_⟩
    rw [hK2, show π * (1 / 2) = π / 2 by ring, sin_pi_div_two, h3]

theorem cor_mills_nonzero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] {F : Set H} (hFc : IsClosed F)
    (hFconv : Convex ℝ F) (hFcone : ∀ y ∈ F, ∀ t : ℝ, 0 ≤ t → t • y ∈ F)
    (ha : 0 < stdGaussian H F) (v : H) {c : ℝ} (hc0 : 0 < c) (hc1 : c < √(π / 2)) :
    (stdGaussian H {y ∈ F | ⟪v, y⟫ = 0} = 0 ↔ v ≠ 0) ∧
    ((∀ y ∈ F, 0 ≤ ⟪v, y⟫) → v ≠ 0 →
      (∀ z : H, ∫ y in F, (⟪v, y⟫ - c) * ⟪z, y⟫ ∂stdGaussian H = 0) →
      ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian H ≤
        (stdGaussian H F).toReal * ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1) := by
  have key : stdGaussian H {y ∈ F | ⟪v, y⟫ = 0} = 0 ↔ v ≠ 0 := by
    constructor
    · rintro h rfl
      have e : {y ∈ F | ⟪(0 : H), y⟫ = 0} = F := by
        ext y
        simp
      rw [e] at h
      exact ha.ne' h
    · intro hv
      exact measure_mono_null (fun y hy ↦ hy.2) (stdGaussian_inner_eq_zero hv)
  exact ⟨key, fun hb hv hfoc ↦ mills_comparison hFc hFconv hFcone hc0 hc1 ha hb (key.2 hv) hfoc⟩

theorem lem_W_threshold {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (ha : 0 < a)
    (habc : a ≤ b + c) :
    a ≤ orderedBlockValue a b c ∧
    arcsin (a / orderedBlockValue a b c) + arcsin (b / orderedBlockValue a b c) +
      arcsin (c / orderedBlockValue a b c) ≤ π ∧
    (∀ D, a ≤ D → D < orderedBlockValue a b c →
      π < arcsin (a / D) + arcsin (b / D) + arcsin (c / D)) ∧
    IsLeast {D | a ≤ D ∧ arcsin (a / D) + arcsin (b / D) + arcsin (c / D) ≤ π}
      (orderedBlockValue a b c) := by
  by_cases h : b ^ 2 + c ^ 2 ≤ a ^ 2
  · have hW : orderedBlockValue a b c = a := by
      rw [orderedBlockValue, ite_eq_left h, min_eq_left habc]
    have hsum : arcsin (a / a) + arcsin (b / a) + arcsin (c / a) ≤ π := by
      rw [div_self ha.ne', arcsin_one]
      have := arcsin_add_le_pi_div_two (div_nonneg (hc.trans hcb) ha.le) (div_nonneg hc ha.le)
        (by rw [div_pow, div_pow, ← add_div, div_le_one (pow_pos ha 2)]; exact h)
      linarith
    rw [hW]
    exact ⟨le_rfl, hsum, fun D h1 h2 ↦ absurd h2 (not_lt.2 h1), ⟨le_rfl, hsum⟩, fun D hD ↦ hD.1⟩
  · push Not at h
    have hc0 : 0 < c := lt_of_le_of_ne hc fun h0 ↦ by rw [← h0] at h; nlinarith
    have hb0 : 0 < b := hc0.trans_le hcb
    obtain ⟨hla, hlb, hlc, hsum⟩ := acute_arcsin ha hb0 hc0 h (by nlinarith) (by nlinarith)
    rw [orderedBlockValue, ite_eq_right (not_le.2 h)]
    set W := 2 * a * b * c / √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c))
    have hgt : ∀ D, a ≤ D → D < W → π < arcsin (a / D) + arcsin (b / D) + arcsin (c / D) := by
      intro D hD1 hD2
      have hD0 : 0 < D := ha.trans_le hD1
      have hW0 : 0 < W := hD0.trans hD2
      have key : ∀ x, 0 < x → x ≤ a → arcsin (x / W) < arcsin (x / D) := fun x hx hxa ↦
        arcsin_lt_arcsin (by have := div_pos hx hW0; linarith)
          ((div_lt_div_iff₀ hW0 hD0).2 (by nlinarith))
          ((div_le_one hD0).2 (hxa.trans hD1))
      linarith [key a ha le_rfl, key b hb0 hba, key c hc0 (hcb.trans hba)]
    refine ⟨hla.le, hsum.le, hgt, ⟨hla.le, hsum.le⟩, fun D hD ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    linarith [hgt D hD.1 hlt, hD.2]

theorem min_le_orderedBlockValue {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    min a (b + c) ≤ orderedBlockValue a b c := by
  unfold orderedBlockValue
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hc0 : 0 < c := lt_of_le_of_ne hc fun h0 ↦ by rw [← h0] at h; nlinarith
    have hb0 : 0 < b := hc0.trans_le hcb
    obtain ⟨hla, -⟩ := acute_arcsin (hb0.trans_le hba) hb0 hc0 h (by nlinarith) (by nlinarith)
    exact (min_le_left _ _).trans hla.le

theorem lem_three_weights (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (σ : Equiv.Perm (Fin 3))
    (h10 : w (σ 1) ≤ w (σ 0)) (h21 : w (σ 2) ≤ w (σ 1)) :
    bestBlockValue w = orderedBlockValue (w (σ 0)) (w (σ 1)) (w (σ 2)) ∧
    blockValue w id = orderedBlockValue (w (σ 0)) (w (σ 1)) (w (σ 2)) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (x : Fin 3 → E),
      medianValue w x ≤
        orderedBlockValue (w (σ 0)) (w (σ 1)) (w (σ 2)) * firstIntrinsicVolume x := by
  have hbd : ∀ t, w (σ 2) ≤ w t ∧ w t ≤ w (σ 0) := by
    intro t
    obtain ⟨i, rfl⟩ := σ.surjective t
    rcases fin_three_cases i with rfl | rfl | rfl <;> constructor <;> linarith
  have hsw := sum_perm_three σ w
  have huniq : ∀ ρ : Equiv.Perm (Fin 3), w (ρ 0) ≤ w (ρ 1) → w (ρ 1) ≤ w (ρ 2) →
      orderedBlockValue (w (ρ 2)) (w (ρ 1)) (w (ρ 0)) =
        orderedBlockValue (w (σ 0)) (w (σ 1)) (w (σ 2)) := by
    intro ρ h01 h12
    have hρ : ∀ t, w (ρ 0) ≤ w t ∧ w t ≤ w (ρ 2) := by
      intro t
      obtain ⟨i, rfl⟩ := ρ.surjective t
      rcases fin_three_cases i with rfl | rfl | rfl <;> constructor <;> linarith
    have e2 : w (ρ 2) = w (σ 0) := le_antisymm (hbd _).2 (hρ _).2
    have e0 : w (ρ 0) = w (σ 2) := le_antisymm (hρ _).1 (hbd _).1
    have e1 : w (ρ 1) = w (σ 1) := by linarith [sum_perm_three ρ w]
    rw [e2, e1, e0]
  have hval : ∀ (β : Fin 3 → Fin 3) (ρ : Equiv.Perm (Fin 3)), (∀ j, blockSum w β j = w (ρ j)) →
      blockValue w β = orderedBlockValue (w (σ 0)) (w (σ 1)) (w (σ 2)) := by
    intro β ρ hρ
    obtain ⟨τ, hv, h01, h12⟩ := blockValue_eq w β
    rw [hv, hρ, hρ, hρ]
    rw [hρ, hρ] at h01 h12
    have := huniq (τ.trans ρ)
    simp only [Equiv.trans_apply] at this
    exact this h01 h12
  have hid : blockValue w id = orderedBlockValue (w (σ 0)) (w (σ 1)) (w (σ 2)) := by
    refine hval id (Equiv.refl _) fun j ↦ ?_
    simp [blockSum, Finset.filter_eq']
  have hs0 : ∀ (β : Fin 3 → Fin 3) j, 0 ≤ blockSum w β j :=
    fun β j ↦ Finset.sum_nonneg fun i _ ↦ hw i
  have hle : ∀ β : Fin 3 → Fin 3,
      blockValue w β ≤ orderedBlockValue (w (σ 0)) (w (σ 1)) (w (σ 2)) := by
    intro β
    by_cases hinj : Function.Injective β
    · set τb := Equiv.ofBijective β (Finite.injective_iff_bijective.1 hinj)
      refine (hval β τb.symm fun j ↦ ?_).le
      have hiff : ∀ i, β i = j ↔ i = τb.symm j := fun i ↦ (Equiv.eq_symm_apply τb).symm
      unfold blockSum
      rw [Finset.sum_filter, Finset.sum_eq_single (τb.symm j)]
      · rw [ite_eq_left ((hiff _).2 rfl)]
      · intro i _ hi
        rw [ite_eq_right fun h ↦ hi ((hiff i).1 h)]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hns : ¬ Function.Surjective β := fun h ↦ hinj (Finite.injective_iff_surjective.2 h)
      unfold Function.Surjective at hns
      push Not at hns
      obtain ⟨j0, hj0⟩ := hns
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨i, i', heq, hne⟩ := hinj
      have hz : blockSum w β j0 = 0 :=
        Finset.sum_eq_zero fun l hl ↦ absurd (Finset.mem_filter.1 hl).2 (hj0 l)
      have hpair : w i + w i' ≤ blockSum w β (β i) := by
        rw [← Finset.sum_pair (f := w) hne]
        unfold blockSum
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l _ _ ↦ hw l
        rcases Finset.mem_insert.1 hl with rfl | hl
        · simp
        · rw [Finset.mem_singleton.1 hl]
          simp [heq]
      have hbc : w (σ 1) + w (σ 2) ≤ w i + w i' := by
        rcases fin_three_cases i with rfl | rfl | rfl <;>
          rcases fin_three_cases i' with rfl | rfl | rfl <;>
          first | exact absurd rfl hne | linarith [(hbd 0).2, (hbd 1).2, (hbd 2).2]
      have ha : w (σ 0) ≤ blockSum w β (β (σ 0)) :=
        Finset.single_le_sum (f := w) (fun l _ ↦ hw l) (by simp)
      obtain ⟨τ, hv, h01, h12⟩ := blockValue_eq w β
      have hτ : ∀ t, blockSum w β (τ 0) ≤ blockSum w β t ∧ blockSum w β t ≤ blockSum w β (τ 2) := by
        intro t
        obtain ⟨l, rfl⟩ := τ.surjective t
        rcases fin_three_cases l with rfl | rfl | rfl <;> constructor <;> linarith
      have e0 : blockSum w β (τ 0) = 0 := le_antisymm ((hτ j0).1.trans hz.le) (hs0 _ _)
      have htot : blockSum w β (τ 0) + blockSum w β (τ 1) + blockSum w β (τ 2) =
          w (σ 0) + w (σ 1) + w (σ 2) := by
        rw [sum_perm_three τ (blockSum w β), sum_blockSum, Fin.sum_univ_three, hsw]
      rw [hv, e0, orderedBlockValue_zero h12 (hs0 _ _)]
      refine le_trans ?_ (min_le_orderedBlockValue (hw _) h21 h10)
      refine le_min ?_ ?_
      · linarith [(hτ (β i)).2]
      · linarith [(hτ (β (σ 0))).2]
  have hbest : bestBlockValue w = orderedBlockValue (w (σ 0)) (w (σ 1)) (w (σ 2)) :=
    le_antisymm (Finset.sup'_le _ _ fun β _ ↦ hle β) (by rw [← hid]; exact blockValue_le_best w id)
  refine ⟨hbest, hid, fun E _ _ _ _ _ x ↦ ?_⟩
  classical
  rw [← hbest]
  exact medianValue_le_firstIntrinsicVolume w hw x

theorem cor_three_weights_example :
    bestBlockValue (![2, 1, 0] : Fin 3 → ℝ) = 1 ∧ bestBlockValue (![3, 1, 0] : Fin 3 → ℝ) = 1 := by
  constructor
  · rw [(lem_three_weights ![2, 1, 0] (fun i ↦ by fin_cases i <;> norm_num) (Equiv.refl _)
      (by norm_num) (by norm_num)).1]
    norm_num [orderedBlockValue]
  · rw [(lem_three_weights ![3, 1, 0] (fun i ↦ by fin_cases i <;> norm_num) (Equiv.refl _)
      (by norm_num) (by norm_num)).1]
    norm_num [orderedBlockValue]

theorem arcsin_lt_mul {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : arcsin t < π / 2 * t := by
  have h0 : 0 < arcsin t := arcsin_pos.2 ht0
  have h1 : arcsin t < π / 2 := arcsin_lt_pi_div_two.2 ht1
  have h := mul_lt_sin h0 h1
  rw [sin_arcsin (by linarith) ht1.le] at h
  have hπ0 := pi_pos.ne'
  have hπ : π / 2 * (2 / π) = 1 := by field_simp
  calc arcsin t = π / 2 * (2 / π * arcsin t) := by rw [← mul_assoc, hπ, one_mul]
    _ < π / 2 * t := mul_lt_mul_of_pos_left h (by positivity)

theorem orderedBlockValue_lt_half {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : a ^ 2 < b ^ 2 + c ^ 2) : orderedBlockValue a b c < (a + b + c) / 2 := by
  rw [orderedBlockValue, ite_eq_right (not_le.2 h)]
  have hc0 : 0 < c := lt_of_le_of_ne hc fun h0 ↦ by rw [← h0] at h; nlinarith
  have hb0 : 0 < b := hc0.trans_le hcb
  have ha0 : 0 < a := hb0.trans_le hba
  obtain ⟨hla, hlb, hlc, hsum⟩ := acute_arcsin ha0 hb0 hc0 h (by nlinarith) (by nlinarith)
  set D := 2 * a * b * c / √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c))
  have hD0 : 0 < D := ha0.trans hla
  have hx : ∀ x : ℝ, 0 < x → x < D → arcsin (x / D) < π / 2 * (x / D) := fun x hx0 hxD ↦
    arcsin_lt_mul (div_pos hx0 hD0) ((div_lt_one hD0).2 hxD)
  have h4 : π * D < π / 2 * (a + b + c) := by
    calc π * D = (arcsin (a / D) + arcsin (b / D) + arcsin (c / D)) * D := by rw [hsum]
      _ < (π / 2 * (a / D) + π / 2 * (b / D) + π / 2 * (c / D)) * D :=
          mul_lt_mul_of_pos_right (by linarith [hx a ha0 hla, hx b hb0 hlb, hx c hc0 hlc]) hD0
      _ = π / 2 * (a + b + c) * (D⁻¹ * D) := by ring
      _ = π / 2 * (a + b + c) := by rw [inv_mul_cancel₀ hD0.ne', mul_one]
  nlinarith [pi_pos]

theorem cor_half_sharp (k : ℕ) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (bestBlockValue w = (∑ i, w i) / 2 ↔ ∃ T : Finset (Fin k), ∑ i ∈ T, w i = ∑ i ∈ Tᶜ, w i) ∧
    (2 ≤ k → ((∃ x : Fin k → EuclideanSpace ℝ (Fin 2), 0 < firstIntrinsicVolume x ∧
        medianValue w x = (∑ i, w i) / 2 * firstIntrinsicVolume x) ↔
      ∃ T : Finset (Fin k), ∑ i ∈ T, w i = ∑ i ∈ Tᶜ, w i)) := by
  have ha : bestBlockValue w = (∑ i, w i) / 2 ↔
      ∃ T : Finset (Fin k), ∑ i ∈ T, w i = ∑ i ∈ Tᶜ, w i := by
    constructor
    · intro h
      obtain ⟨β, -, hβ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (blockValue w)
      have hβ' : bestBlockValue w = blockValue w β := hβ
      obtain ⟨τ, hv, h01, h12⟩ := blockValue_eq w β
      have hs0 : ∀ j, 0 ≤ blockSum w β j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hw i
      have htot : blockSum w β (τ 0) + blockSum w β (τ 1) + blockSum w β (τ 2) = ∑ i, w i := by
        rw [sum_perm_three]
        exact sum_blockSum w β
      have heq : orderedBlockValue (blockSum w β (τ 2)) (blockSum w β (τ 1)) (blockSum w β (τ 0)) =
          (blockSum w β (τ 2) + blockSum w β (τ 1) + blockSum w β (τ 0)) / 2 := by
        rw [← hv, ← hβ', h]
        linarith
      have hA : blockSum w β (τ 2) = blockSum w β (τ 1) + blockSum w β (τ 0) := by
        by_cases hac : blockSum w β (τ 1) ^ 2 + blockSum w β (τ 0) ^ 2 ≤ blockSum w β (τ 2) ^ 2
        · rw [orderedBlockValue, ite_eq_left hac] at heq
          have := min_le_left (blockSum w β (τ 2)) (blockSum w β (τ 1) + blockSum w β (τ 0))
          have := min_le_right (blockSum w β (τ 2)) (blockSum w β (τ 1) + blockSum w β (τ 0))
          linarith
        · exact absurd heq (orderedBlockValue_lt_half (hs0 _) h01 h12 (not_le.1 hac)).ne
      refine ⟨Finset.univ.filter fun i ↦ β i = τ 2, ?_⟩
      have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ β i = τ 2), w i = blockSum w β (τ 2) := rfl
      have h2 := Finset.sum_add_sum_compl (Finset.univ.filter fun i ↦ β i = τ 2) w
      rw [h1] at h2 ⊢
      linarith
    · rintro ⟨T, hT⟩
      refine le_antisymm (bestBlockValue_le_half w hw) ?_
      have hsum := Finset.sum_add_sum_compl T w
      obtain ⟨β, hβ⟩ : ∃ β : Fin k → Fin 3, ∀ i, β i = if i ∈ T then 0 else 1 := ⟨_, fun _ ↦ rfl⟩
      have hb0 : blockSum w β 0 = ∑ i ∈ T, w i := by
        unfold blockSum
        congr 1
        ext i
        by_cases hi : i ∈ T <;> simp [hβ, hi]
      have hb1 : blockSum w β 1 = ∑ i ∈ Tᶜ, w i := by
        unfold blockSum
        congr 1
        ext i
        by_cases hi : i ∈ T <;> simp [hβ, hi]
      have hb2 : blockSum w β 2 = 0 := by
        unfold blockSum
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        by_cases h : i ∈ T <;> simp [hβ, h] at hi
      have hv := blockValue_of_two w β (by rw [hb0]; exact Finset.sum_nonneg fun i _ ↦ hw i)
        (by rw [hb1]; exact Finset.sum_nonneg fun i _ ↦ hw i) hb2
      rw [hb0, hb1, hT, min_self] at hv
      have := blockValue_le_best w β
      linarith
  refine ⟨ha, fun hk ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x, hμ, hM⟩
    refine ha.1 (le_antisymm (bestBlockValue_le_half w hw) ?_)
    have h := thm_median_upper 2 k (by norm_num) (by omega) w x hw
    rw [hM] at h
    exact le_of_mul_le_mul_right h hμ
  · intro hT
    obtain ⟨β, -, y, hμ, hM⟩ := thm_median_attained k hk w hw
    rw [ha.2 hT] at hM
    exact ⟨_, hμ, hM⟩

end P0015
