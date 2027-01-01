module

public import P0059.Gap

@[expose] public section

namespace P0059

open MeasureTheory ProbabilityTheory B0172 B0172.Statements Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

noncomputable def triF (s₁ s₂ s₃ : ℝ) : ℝ :=
  (2 * (s₁ * s₂ + s₂ * s₃ + s₃ * s₁) - s₁ ^ 2 - s₂ ^ 2 - s₃ ^ 2) / (16 * Real.pi) *
    (1 / (s₁ + s₂ + s₃ - 2 * s₁) + 1 / (s₁ + s₂ + s₃ - 2 * s₂) + 1 / (s₁ + s₂ + s₃ - 2 * s₃))

noncomputable def tripleValue (B : Matrix (Fin k) (Fin k) ℝ) (i j l : Fin k) : ℝ :=
  triF (B i i + B j j - 2 * B i j) (B j j + B l l - 2 * B j l) (B l l + B i i - 2 * B l i)

noncomputable def tripleMax (B : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ⨆ p : {t : Fin k × Fin k × Fin k // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1},
    tripleValue B p.1.1 p.1.2.1 p.1.2.2

theorem triF_cycle (s₁ s₂ s₃ : ℝ) : triF s₂ s₃ s₁ = triF s₁ s₂ s₃ := by
  unfold triF
  rw [show s₂ + s₃ + s₁ - 2 * s₂ = s₁ + s₂ + s₃ - 2 * s₂ by ring,
    show s₂ + s₃ + s₁ - 2 * s₃ = s₁ + s₂ + s₃ - 2 * s₃ by ring,
    show s₂ + s₃ + s₁ - 2 * s₁ = s₁ + s₂ + s₃ - 2 * s₁ by ring]
  ring

theorem triF_swap (s₁ s₂ s₃ : ℝ) : triF s₁ s₃ s₂ = triF s₁ s₂ s₃ := by
  unfold triF
  rw [show s₁ + s₃ + s₂ - 2 * s₁ = s₁ + s₂ + s₃ - 2 * s₁ by ring,
    show s₁ + s₃ + s₂ - 2 * s₃ = s₁ + s₂ + s₃ - 2 * s₃ by ring,
    show s₁ + s₃ + s₂ - 2 * s₂ = s₁ + s₂ + s₃ - 2 * s₂ by ring]
  ring

theorem tripleValue_cycle (B : Matrix (Fin k) (Fin k) ℝ) (i j l : Fin k) :
    tripleValue B j l i = tripleValue B i j l := by
  unfold tripleValue
  exact triF_cycle _ _ _

theorem tripleValue_swap {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosSemidef) (i j l : Fin k) :
    tripleValue B j i l = tripleValue B i j l := by
  have hs : ∀ a b, B a b = B b a := fun a b ↦ by simpa using hB.1.apply b a
  unfold tripleValue
  rw [hs j i, hs i l, hs l j,
    show B j j + B i i - 2 * B i j = B i i + B j j - 2 * B i j by ring,
    show B i i + B l l - 2 * B l i = B l l + B i i - 2 * B l i by ring,
    show B l l + B j j - 2 * B j l = B j j + B l l - 2 * B j l by ring]
  exact triF_swap _ _ _

theorem gram_nonneg (a b : EuclideanSpace ℝ (Fin n)) : 0 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  have h := abs_real_inner_le_norm a b
  have h2 : ⟪a, b⟫ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith

theorem gram_pos_of_affineIndependent {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin n)}
    (h : AffineIndependent ℝ ![p₁, p₂, p₃]) :
    0 < ‖p₂ - p₁‖ ^ 2 * ‖p₃ - p₁‖ ^ 2 - ⟪p₂ - p₁, p₃ - p₁⟫ ^ 2 := by
  rcases (gram_nonneg (p₂ - p₁) (p₃ - p₁)).lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  have hinj := h.injective
  have h12 : p₁ ≠ p₂ := fun e ↦ by
    have := @hinj 0 1 (by simp [e])
    exact absurd this (by decide)
  have ha : p₂ - p₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  have hna : 0 < ‖p₂ - p₁‖ ^ 2 := by positivity
  set a := p₂ - p₁ with ha_def
  set b := p₃ - p₁ with hb_def
  set t := ⟪a, b⟫ / ‖a‖ ^ 2
  have hb : b = t • a := by
    have ht : t * ‖a‖ ^ 2 = ⟪a, b⟫ := div_mul_cancel₀ _ hna.ne'
    have hq : ‖a‖ ^ 2 * (‖b‖ ^ 2 - t * ⟪a, b⟫) = 0 := by
      linear_combination (-1 : ℝ) * heq - ⟪a, b⟫ * ht
    have h1 : ‖b‖ ^ 2 - t * ⟪a, b⟫ = 0 := (mul_eq_zero.1 hq).resolve_left hna.ne'
    have h0 : ‖b - t • a‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        real_inner_comm a b]
      linear_combination h1 + t * ht
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    rw [norm_eq_zero, sub_eq_zero] at this
    exact this
  have hcol : Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [collinear_iff_of_mem (p₀ := p₁) (by simp)]
    refine ⟨a, fun p hp ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with h | h | h <;> rw [h]
    · exact ⟨0, by simp⟩
    · exact ⟨1, by rw [one_smul, vadd_eq_add, ha_def, sub_add_cancel]⟩
    · exact ⟨t, by rw [← hb, vadd_eq_add, hb_def, sub_add_cancel]⟩
  exact (affineIndependent_iff_not_collinear_set.1 h) hcol

theorem exists_inner_neg {a b : EuclideanSpace ℝ (Fin n)}
    (h : 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) : ∃ v, ⟪a, v⟫ < 0 ∧ ⟪b, v⟫ < 0 := by
  refine ⟨-((‖b‖ ^ 2 • a - ⟪a, b⟫ • b) + (‖a‖ ^ 2 • b - ⟪a, b⟫ • a)), ?_, ?_⟩
  · simp only [inner_neg_right, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    nlinarith
  · simp only [inner_neg_right, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm a b]
    nlinarith

theorem gram_pos_of_subtype {w : Fin k → EuclideanSpace ℝ (Fin n)} {J : Finset (Fin k)}
    (haff : AffineIndependent ℝ (fun j : J ↦ w j)) {m p q : Fin k} (hm : m ∈ J) (hp : p ∈ J)
    (hq : q ∈ J) (hmp : m ≠ p) (hmq : m ≠ q) (hpq : p ≠ q) :
    0 < ‖w p - w m‖ ^ 2 * ‖w q - w m‖ ^ 2 - ⟪w p - w m, w q - w m⟫ ^ 2 := by
  have hf : Function.Injective (![⟨m, hm⟩, ⟨p, hp⟩, ⟨q, hq⟩] : Fin 3 → J) :=
    injective_three (fun h ↦ hmp (congrArg Subtype.val h)) (fun h ↦ hpq (congrArg Subtype.val h))
      (fun h ↦ hmq (congrArg Subtype.val h).symm)
  have h := haff.comp_embedding ⟨_, hf⟩
  have e : ((fun j : J ↦ w j) ∘ (⟨_, hf⟩ : Fin 3 ↪ J)) = ![w m, w p, w q] := by
    funext a
    fin_cases a <;> rfl
  rw [e] at h
  exact gram_pos_of_affineIndependent h

theorem pos_scoreCell {w : Fin k → EuclideanSpace ℝ (Fin n)} {J : Finset (Fin k)} {m p q : Fin k}
    (hJ : ∀ j ∈ J, j = m ∨ j = p ∨ j = q)
    (hG : 0 < ‖w p - w m‖ ^ 2 * ‖w q - w m‖ ^ 2 - ⟪w p - w m, w q - w m⟫ ^ 2) :
    0 < γ (scoreCell w J m) := by
  obtain ⟨v, hv1, hv2⟩ := exists_inner_neg hG
  rw [inner_sub_left] at hv1 hv2
  have hU : IsOpen {x : EuclideanSpace ℝ (Fin n) | ⟪w p, x⟫ < ⟪w m, x⟫ ∧ ⟪w q, x⟫ < ⟪w m, x⟫} :=
    (isOpen_lt (f := fun x ↦ ⟪w p, x⟫) (g := fun x ↦ ⟪w m, x⟫) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun x ↦ ⟪w q, x⟫) (g := fun x ↦ ⟪w m, x⟫) (by fun_prop) (by fun_prop))
  have hUne :
      ({x : EuclideanSpace ℝ (Fin n) | ⟪w p, x⟫ < ⟪w m, x⟫ ∧ ⟪w q, x⟫ < ⟪w m, x⟫}).Nonempty :=
    ⟨v, show ⟪w p, v⟫ < ⟪w m, v⟫ ∧ ⟪w q, v⟫ < ⟪w m, v⟫ from ⟨by linarith, by linarith⟩⟩
  have hsub : {x : EuclideanSpace ℝ (Fin n) | ⟪w p, x⟫ < ⟪w m, x⟫ ∧ ⟪w q, x⟫ < ⟪w m, x⟫} ⊆
      scoreCell w J m := by
    intro x hx
    rw [mem_scoreCell]
    intro j hj
    rcases hJ j hj with h | h | h
    · rw [h]
    · rw [h]
      exact hx.1.le
    · rw [h]
      exact hx.2.le
  exact pos_iff_ne_zero.2 fun h0 ↦ stdGaussian_ne_zero_of_isOpen hU hUne (measure_mono_null hsub h0)

theorem cylinder_of_structure {w : Fin k → EuclideanSpace ℝ (Fin n)} {J : Finset (Fin k)}
    (hcard : J.card = 3) (haff : AffineIndependent ℝ (fun j : J ↦ w j))
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hcell : ∀ m ∈ J, A m =ᵐ[γ] scoreCell w J m)
    (hnull : ∀ m ∉ J, γ (A m) = 0) :
    ∃ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
      ∀ m, ∃ T : Set (ℝ × ℝ), MeasurableSet T ∧
        A m =ᵐ[γ] (fun x ↦ (⟪u, x⟫, ⟪v, x⟫)) ⁻¹' T := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hcard
  have hG := gram_pos_of_subtype haff (m := x) (p := y) (q := z) (by simp) (by simp) (by simp)
    hxy hxz hyz
  obtain ⟨d₁, hd₁_def⟩ : ∃ d, d = w y - w x := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂_def⟩ : ∃ d, d = w z - w x := ⟨_, rfl⟩
  rw [← hd₁_def, ← hd₂_def] at hG
  have h1 : 0 < ‖d₁‖ ^ 2 * ‖d₂‖ ^ 2 := by nlinarith [sq_nonneg ⟪d₁, d₂⟫]
  have hd₁ : ‖d₁‖ ≠ 0 := fun h ↦ by
    rw [h] at h1
    simp at h1
  obtain ⟨u, hu_def⟩ : ∃ u, u = ‖d₁‖⁻¹ • d₁ := ⟨_, rfl⟩
  have hu : ‖u‖ = 1 := by rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd₁]
  obtain ⟨r, hr_def⟩ : ∃ r, r = d₂ - ⟪d₂, u⟫ • u := ⟨_, rfl⟩
  have hr : ‖r‖ ≠ 0 := by
    intro h0
    have e2 : d₂ = (⟪d₂, u⟫ * ‖d₁‖⁻¹) • d₁ := by
      rw [mul_smul, ← hu_def]
      have h00 := norm_eq_zero.1 h0
      rw [hr_def, sub_eq_zero] at h00
      exact h00
    have := gram_det_smul d₁ 1 (⟪d₂, u⟫ * ‖d₁‖⁻¹)
    rw [one_smul, ← e2] at this
    linarith
  obtain ⟨v, hv_def⟩ : ∃ v, v = ‖r‖⁻¹ • r := ⟨_, rfl⟩
  have hv : ‖v‖ = 1 := by rw [hv_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr]
  have huv : ⟪u, v⟫ = 0 := by
    rw [hv_def, real_inner_smul_right, hr_def, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, real_inner_comm u d₂]
    ring
  have rep1 : ∀ x', ⟪d₁, x'⟫ = ‖d₁‖ * ⟪u, x'⟫ := fun x' ↦ by
    rw [hu_def, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hd₁, one_mul]
  have rep2 : ∀ x', ⟪d₂, x'⟫ = ⟪d₂, u⟫ * ⟪u, x'⟫ + ‖r‖ * ⟪v, x'⟫ := fun x' ↦ by
    rw [hv_def, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hr, one_mul, hr_def,
      inner_sub_left, real_inner_smul_left]
    ring
  obtain ⟨c, hc_def⟩ : ∃ c : Fin k → ℝ,
      c = fun j ↦ if j = y then ‖d₁‖ else if j = z then ⟪d₂, u⟫ else 0 := ⟨_, rfl⟩
  obtain ⟨e, he_def⟩ : ∃ e : Fin k → ℝ, e = fun j ↦ if j = z then ‖r‖ else 0 := ⟨_, rfl⟩
  have hrep : ∀ j ∈ ({x, y, z} : Finset (Fin k)), ∀ x',
      ⟪w j, x'⟫ = ⟪w x, x'⟫ + c j * ⟪u, x'⟫ + e j * ⟪v, x'⟫ := by
    intro j hj x'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h | h <;> rw [h]
    · simp [hc_def, he_def, hxy, hxz]
    · have : ⟪w y, x'⟫ - ⟪w x, x'⟫ = ‖d₁‖ * ⟪u, x'⟫ := by
        rw [← inner_sub_left, ← hd₁_def]
        exact rep1 x'
      simp [hc_def, he_def, hyz]
      linarith
    · have : ⟪w z, x'⟫ - ⟪w x, x'⟫ = ⟪d₂, u⟫ * ⟪u, x'⟫ + ‖r‖ * ⟪v, x'⟫ := by
        rw [← inner_sub_left, ← hd₂_def]
        exact rep2 x'
      simp [hc_def, he_def, Ne.symm hyz]
      linarith
  refine ⟨u, v, hu, hv, huv, fun m ↦ ?_⟩
  by_cases hm : m ∈ ({x, y, z} : Finset (Fin k))
  · refine ⟨{p : ℝ × ℝ | ∀ j ∈ ({x, y, z} : Finset (Fin k)),
        c j * p.1 + e j * p.2 ≤ c m * p.1 + e m * p.2}, ?_, ?_⟩
    · have hT : {p : ℝ × ℝ | ∀ j ∈ ({x, y, z} : Finset (Fin k)),
          c j * p.1 + e j * p.2 ≤ c m * p.1 + e m * p.2} =
          ⋂ j ∈ ({x, y, z} : Finset (Fin k)),
            {p : ℝ × ℝ | c j * p.1 + e j * p.2 ≤ c m * p.1 + e m * p.2} := by
        ext p
        simp
      rw [hT]
      exact MeasurableSet.biInter (Set.toFinite _).countable fun j _ ↦
        measurableSet_le (by fun_prop) (by fun_prop)
    · have hset : scoreCell w {x, y, z} m = (fun x' ↦ (⟪u, x'⟫, ⟪v, x'⟫)) ⁻¹'
          {p : ℝ × ℝ | ∀ j ∈ ({x, y, z} : Finset (Fin k)),
            c j * p.1 + e j * p.2 ≤ c m * p.1 + e m * p.2} := by
        ext x'
        simp only [mem_scoreCell, Set.mem_preimage, Set.mem_ofPred_eq]
        refine forall₂_congr fun j hj ↦ ?_
        rw [hrep j hj x', hrep m hm x']
        constructor <;> intro h <;> linarith
      rw [← hset]
      exact hcell m hm
  · refine ⟨∅, MeasurableSet.empty, ?_⟩
    rw [Set.preimage_empty]
    exact ae_eq_empty.2 (hnull m hm)

theorem pos_scoreCell_of_card {w : Fin k → EuclideanSpace ℝ (Fin n)} {J : Finset (Fin k)}
    (hcard : J.card = 3) (haff : AffineIndependent ℝ (fun j : J ↦ w j)) {m : Fin k}
    (hm : m ∈ J) : 0 < γ (scoreCell w J m) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · refine pos_scoreCell (p := y) (q := z) (fun j hj ↦ by simpa using hj) ?_
    exact gram_pos_of_subtype haff (by simp) (by simp) (by simp) hxy hxz hyz
  · refine pos_scoreCell (p := x) (q := z) (fun j hj ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      tauto
    · exact gram_pos_of_subtype haff (by simp) (by simp) (by simp) (Ne.symm hxy) hyz hxz
  · refine pos_scoreCell (p := x) (q := y) (fun j hj ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      tauto
    · exact gram_pos_of_subtype haff (by simp) (by simp) (by simp) (Ne.symm hxz) (Ne.symm hyz)
        hxy

theorem triple_formula (hn : 2 ≤ n) {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosSemidef)
    (hε : ∀ i j, |B i j - if i = j then 1 else 0| ≤ 1 / 10) {i j l : Fin k} (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) :
    (∀ A3 : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A3 →
      kernelValue (B.submatrix ![i, j, l] ![i, j, l]) A3 ≤ tripleValue B i j l) ∧
    ∃ A3 : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A3 ∧
      kernelValue (B.submatrix ![i, j, l] ![i, j, l]) A3 = tripleValue B i j l := by
  have hτ := injective_vecCons_three hij hjl hil
  have hε3 : ∀ p q, |B.submatrix ![i, j, l] ![i, j, l] p q - if p = q then 1 else 0| ≤
      1 / 10 := by
    intro p q
    have h := hε (![i, j, l] p) (![i, j, l] q)
    simp only [hτ.eq_iff] at h
    simpa only [Matrix.submatrix_apply] using h
  have h := formula_of_chamber hn (hB.submatrix ![i, j, l]) (chamber_of_entry_le hε3)
  have e : sixteenAreaSq (B.submatrix ![i, j, l] ![i, j, l]) / (16 * π) *
      (1 / (sqDist (B.submatrix ![i, j, l] ![i, j, l]) 0 1 +
          sqDist (B.submatrix ![i, j, l] ![i, j, l]) 1 2 +
          sqDist (B.submatrix ![i, j, l] ![i, j, l]) 2 0 -
          2 * sqDist (B.submatrix ![i, j, l] ![i, j, l]) 0 1) +
        1 / (sqDist (B.submatrix ![i, j, l] ![i, j, l]) 0 1 +
          sqDist (B.submatrix ![i, j, l] ![i, j, l]) 1 2 +
          sqDist (B.submatrix ![i, j, l] ![i, j, l]) 2 0 -
          2 * sqDist (B.submatrix ![i, j, l] ![i, j, l]) 1 2) +
        1 / (sqDist (B.submatrix ![i, j, l] ![i, j, l]) 0 1 +
          sqDist (B.submatrix ![i, j, l] ![i, j, l]) 1 2 +
          sqDist (B.submatrix ![i, j, l] ![i, j, l]) 2 0 -
          2 * sqDist (B.submatrix ![i, j, l] ![i, j, l]) 2 0)) = tripleValue B i j l := by
    simp only [sixteenAreaSq, sqDist, tripleValue, triF, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  rw [e] at h
  exact h

theorem support_iff {B : Matrix (Fin k) (Fin k) ℝ} {M : ℝ} {i j l : Fin k} (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) (hle : tripleValue B i j l ≤ M)
    (htri : (∀ A3 : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A3 →
        kernelValue (B.submatrix ![i, j, l] ![i, j, l]) A3 ≤ tripleValue B i j l) ∧
      ∃ A3 : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A3 ∧
        kernelValue (B.submatrix ![i, j, l] ![i, j, l]) A3 = tripleValue B i j l)
    (hstr : ∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
      kernelValue B A = M → ∃ J : Finset (Fin k), J.card = 3 ∧
        AffineIndependent ℝ (fun j : J ↦ ∑ l, B j l • moment (A l)) ∧
        (∀ m ∈ J, A m =ᵐ[γ] scoreCell (fun m ↦ ∑ l, B m l • moment (A l)) J m) ∧
        ∀ m ∉ J, γ (A m) = 0) :
    (∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧ kernelValue B A = M ∧
      ∀ m, 0 < γ (A m) ↔ m = i ∨ m = j ∨ m = l) ↔ tripleValue B i j l = M := by
  have hτ := injective_vecCons_three hij hjl hil
  have hmem : ∀ m, m ∈ Set.range ![i, j, l] ↔ m = i ∨ m = j ∨ m = l := by
    intro m
    constructor
    · rintro ⟨p, rfl⟩
      fin_cases p <;> simp
    · rintro (h | h | h) <;> rw [h]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  constructor
  · rintro ⟨A, hA, hval, hsupp⟩
    have hnull : ∀ m, (∀ p, (⟨![i, j, l], hτ⟩ : Fin 3 ↪ Fin k) p ≠ m) → γ (A m) = 0 := by
      intro m hm
      have hn' : ¬ (m = i ∨ m = j ∨ m = l) := fun h ↦ by
        obtain ⟨p, hp⟩ := (hmem m).2 h
        exact hm p hp
      exact le_antisymm (not_lt.1 (mt (hsupp m).1 hn')) zero_le
    have h0 : ∀ m, m ∉ Set.range ![i, j, l] → moment (A m) = 0 :=
      fun m hm ↦ moment_eq_zero_of_null (hnull m fun p hp ↦ hm ⟨p, hp⟩)
    have hpart := isPartition_comp hA ⟨![i, j, l], hτ⟩ hnull
    refine le_antisymm hle ?_
    rw [← hval, kernelValue_eq_submatrix B hτ A h0]
    exact htri.1 _ hpart
  · intro heq
    obtain ⟨A3, hA3, hval3⟩ := htri.2
    obtain ⟨A, hA_def⟩ : ∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)),
        A = Function.extend ![i, j, l] A3 (fun _ ↦ ∅) := ⟨_, rfl⟩
    have hext : IsPartition A := by
      rw [hA_def]
      exact isPartition_extend hA3 ⟨![i, j, l], hτ⟩
    have hA0m : ∀ m, m ∉ Set.range ![i, j, l] → A m = ∅ := fun m hm ↦ by
      rw [hA_def]
      exact Function.extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ hm ⟨p, hp⟩
    have h0 : ∀ m, m ∉ Set.range ![i, j, l] → moment (A m) = 0 := fun m hm ↦ by
      rw [hA0m m hm]
      simp [B0172.moment]
    have hcomp : A ∘ ![i, j, l] = A3 := funext fun p ↦ by
      rw [Function.comp_apply, hA_def]
      exact hτ.extend_apply A3 (fun _ ↦ ∅) p
    have hvalA : kernelValue B A = M := by
      rw [kernelValue_eq_submatrix B hτ A h0, hcomp, hval3, heq]
    refine ⟨A, hext, hvalA, fun m ↦ ?_⟩
    obtain ⟨J, hJcard, haff, hcell, -⟩ := hstr A hext hvalA
    have hposJ : ∀ m ∈ J, 0 < γ (A m) := fun m hm ↦ by
      rw [measure_congr (hcell m hm)]
      exact pos_scoreCell_of_card (w := fun m ↦ ∑ l, B m l • moment (A l)) hJcard haff hm
    have hJsub : J ⊆ {i, j, l} := by
      intro m hm
      by_contra hn
      have hr : m ∉ Set.range ![i, j, l] := fun h ↦ hn (by
        rcases (hmem m).1 h with h' | h' | h' <;> simp [h'])
      have := hposJ m hm
      rw [hA0m m hr] at this
      simp at this
    have hJeq : J = {i, j, l} :=
      Finset.eq_of_subset_of_card_le hJsub (by rw [hJcard]; exact Finset.card_le_three)
    constructor
    · intro hpos
      by_contra hn
      rw [hA0m m fun h ↦ hn ((hmem m).1 h)] at hpos
      simp at hpos
    · intro h
      apply hposJ
      rw [hJeq]
      rcases h with h | h | h <;> simp [h]

theorem reduction_restated : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 14 ∧
    ∀ (k n : ℕ) (B : Matrix (Fin k) (Fin k) ℝ), 3 ≤ k → 2 ≤ n → B.PosSemidef →
    (∀ i j, |B i j - if i = j then 1 else 0| ≤ ε₀) →
    (∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
      kernelValue B A ≤ tripleMax B) ∧
    (∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧
      kernelValue B A = tripleMax B) ∧
    ∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
      kernelValue B A = tripleMax B → ∃ J : Finset (Fin k), J.card = 3 ∧
        AffineIndependent ℝ (fun j : J ↦ ∑ l, B j l • moment (A l)) ∧
        (∀ m ∈ J, A m =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))]
          scoreCell (fun m ↦ ∑ l, B m l • moment (A l)) J m) ∧
        ∀ m ∉ J, stdGaussian (EuclideanSpace ℝ (Fin n)) (A m) = 0 := by
  obtain ⟨ε₀, h0, h14, -, hA2⟩ := thm_reduction
  refine ⟨ε₀, h0, h14, fun k n B hk hn hB hε ↦ ?_⟩
  have H := hA2 k n B hk hn hB hε
  dsimp only at H
  simp only [tripleMax, tripleValue, triF]
  exact H

theorem cor_triples : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 14 ∧ ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ),
    3 ≤ k → B.PosSemidef → (∀ i j, |B i j - if i = j then 1 else 0| ≤ ε₀) →
    (∀ i j l : Fin k, tripleValue B j i l = tripleValue B i j l ∧
      tripleValue B j l i = tripleValue B i j l) ∧
    (∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l → tripleValue B i j l ≤ tripleMax B) ∧
    (∃ i j l : Fin k, i ≠ j ∧ j ≠ l ∧ i ≠ l ∧ tripleValue B i j l = tripleMax B) ∧
    ∀ n : ℕ, 2 ≤ n →
      (∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
        kernelValue B A ≤ tripleMax B) ∧
      (∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧
        kernelValue B A = tripleMax B) ∧
      (∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l →
        ((∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧
          kernelValue B A = tripleMax B ∧
          ∀ m, 0 < stdGaussian (EuclideanSpace ℝ (Fin n)) (A m) ↔ m = i ∨ m = j ∨ m = l) ↔
        tripleValue B i j l = tripleMax B)) ∧
      ∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
        kernelValue B A = tripleMax B →
        ∃ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
          ∀ m, ∃ T : Set (ℝ × ℝ), MeasurableSet T ∧
            A m =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))]
              (fun x ↦ (⟪u, x⟫, ⟪v, x⟫)) ⁻¹' T := by
  obtain ⟨ε₀, h0, h14, hA2⟩ := reduction_restated
  refine ⟨ε₀, h0, h14, fun k B hk hB hε ↦ ?_⟩
  have hε' : ∀ i j, |B i j - if i = j then 1 else 0| ≤ 1 / 10 :=
    fun i j ↦ (hε i j).trans (h14.trans (by norm_num))
  have hne : Nonempty {t : Fin k × Fin k × Fin k // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1} :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  have hbdd : BddAbove (Set.range fun p : {t : Fin k × Fin k × Fin k //
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1} ↦ tripleValue B p.1.1 p.1.2.1 p.1.2.2) :=
    (Set.finite_range _).bddAbove
  have hle : ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l → tripleValue B i j l ≤ tripleMax B :=
    fun i j l hij hjl hil ↦ le_ciSup hbdd ⟨(i, j, l), hij, hjl, Ne.symm hil⟩
  refine ⟨fun i j l ↦ ⟨tripleValue_swap hB i j l, tripleValue_cycle B i j l⟩, hle, ?_,
    fun n hn ↦ ?_⟩
  · obtain ⟨⟨⟨i, j, l⟩, hij, hjl, hli⟩, hp⟩ := exists_eq_ciSup_of_finite
      (f := fun p : {t : Fin k × Fin k × Fin k // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1} ↦
        tripleValue B p.1.1 p.1.2.1 p.1.2.2)
    exact ⟨i, j, l, hij, hjl, Ne.symm hli, hp⟩
  obtain ⟨hup, ⟨A0, hA0, hval0⟩, hstruct⟩ := hA2 k n B hk hn hB hε
  refine ⟨hup, ⟨A0, hA0, hval0⟩, fun i j l hij hjl hil ↦
    support_iff hij hjl hil (hle i j l hij hjl hil) (triple_formula hn hB hε' hij hjl hil)
      hstruct, fun A hA hval ↦ ?_⟩
  obtain ⟨J, hJcard, haff, hcell, hnullJ⟩ := hstruct A hA hval
  exact cylinder_of_structure (w := fun m ↦ ∑ l, B m l • moment (A l)) hJcard haff hcell hnullJ

theorem card_support_of_maximal : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 14 ∧
    ∀ (k n : ℕ) (B : Matrix (Fin k) (Fin k) ℝ), 3 ≤ k → 2 ≤ n → B.PosSemidef →
    (∀ i j, |B i j - if i = j then 1 else 0| ≤ ε₀) →
    ∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
      kernelValue B A = tripleMax B →
      (Finset.univ.filter fun m ↦ 0 < stdGaussian (EuclideanSpace ℝ (Fin n)) (A m)).card = 3 := by
  obtain ⟨ε₀, h0, h14, hR⟩ := reduction_restated
  refine ⟨ε₀, h0, h14, fun k n B hk hn hB hε A hA hval ↦ ?_⟩
  obtain ⟨J, hJ, haff, hcell, hnull⟩ := (hR k n B hk hn hB hε).2.2 A hA hval
  have e : (Finset.univ.filter fun m ↦ 0 < stdGaussian (EuclideanSpace ℝ (Fin n)) (A m)) = J := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hpos
      by_contra hm
      rw [hnull m hm] at hpos
      exact lt_irrefl _ hpos
    · intro hm
      rw [measure_congr (hcell m hm)]
      exact pos_scoreCell_of_card (w := fun m ↦ ∑ l, B m l • moment (A l)) hJ haff hm
  rw [e, hJ]

theorem thm_A : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 14 ∧
    (∀ (k n : ℕ) (B : Matrix (Fin k) (Fin k) ℝ), 0 < k → 0 < n → B.PosSemidef →
      ∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧
        ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
          kernelValue B A' ≤ kernelValue B A) ∧
    ∀ (k n : ℕ) (B : Matrix (Fin k) (Fin k) ℝ), 3 ≤ k → 2 ≤ n → B.PosSemidef →
    (∀ i j, |B i j - if i = j then 1 else 0| ≤ ε₀) →
    (∀ i j l : Fin k, tripleValue B j i l = tripleValue B i j l ∧
      tripleValue B j l i = tripleValue B i j l) ∧
    (∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l → tripleValue B i j l ≤ tripleMax B) ∧
    (∃ i j l : Fin k, i ≠ j ∧ j ≠ l ∧ i ≠ l ∧ tripleValue B i j l = tripleMax B) ∧
    (∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
      kernelValue B A ≤ tripleMax B) ∧
    (∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧
      kernelValue B A = tripleMax B) ∧
    (∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
      kernelValue B A = tripleMax B → ∃ J : Finset (Fin k), J.card = 3 ∧
        AffineIndependent ℝ (fun j : J ↦ ∑ l, B j l • moment (A l)) ∧
        (∀ m ∈ J, A m =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))]
          scoreCell (fun m ↦ ∑ l, B m l • moment (A l)) J m) ∧
        ∀ m ∉ J, stdGaussian (EuclideanSpace ℝ (Fin n)) (A m) = 0) ∧
    ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l →
      ((∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧
        kernelValue B A = tripleMax B ∧
        ∀ m, 0 < stdGaussian (EuclideanSpace ℝ (Fin n)) (A m) ↔ m = i ∨ m = j ∨ m = l) ↔
      tripleValue B i j l = tripleMax B) := by
  obtain ⟨ε₀, h0, h14, h1, hA2⟩ := thm_reduction
  refine ⟨ε₀, h0, h14, fun k n B hk hn hB ↦ (h1 k n B hk hn hB).1,
    fun k n B hk hn hB hε ↦ ?_⟩
  have H' : (∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
        kernelValue B A ≤ tripleMax B) ∧
      (∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧
        kernelValue B A = tripleMax B) ∧
      ∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
        kernelValue B A = tripleMax B → ∃ J : Finset (Fin k), J.card = 3 ∧
          AffineIndependent ℝ (fun j : J ↦ ∑ l, B j l • moment (A l)) ∧
          (∀ m ∈ J, A m =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))]
            scoreCell (fun m ↦ ∑ l, B m l • moment (A l)) J m) ∧
          ∀ m ∉ J, stdGaussian (EuclideanSpace ℝ (Fin n)) (A m) = 0 := by
    have H := hA2 k n B hk hn hB hε
    dsimp only at H
    simp only [tripleMax, tripleValue, triF]
    exact H
  obtain ⟨hup, hex, hstruct⟩ := H'
  have hε' : ∀ i j, |B i j - if i = j then 1 else 0| ≤ 1 / 10 :=
    fun i j ↦ (hε i j).trans (h14.trans (by norm_num))
  have hbdd : BddAbove (Set.range fun p : {t : Fin k × Fin k × Fin k //
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1} ↦ tripleValue B p.1.1 p.1.2.1 p.1.2.2) :=
    (Set.finite_range _).bddAbove
  have hle : ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l → tripleValue B i j l ≤ tripleMax B :=
    fun i j l hij hjl hil ↦ le_ciSup hbdd ⟨(i, j, l), hij, hjl, Ne.symm hil⟩
  have hne : Nonempty {t : Fin k × Fin k × Fin k // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1} :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  obtain ⟨⟨⟨i₀, j₀, l₀⟩, hij₀, hjl₀, hli₀⟩, hp⟩ := exists_eq_ciSup_of_finite
    (f := fun p : {t : Fin k × Fin k × Fin k // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1} ↦
      tripleValue B p.1.1 p.1.2.1 p.1.2.2)
  exact ⟨fun i j l ↦ ⟨tripleValue_swap hB i j l, tripleValue_cycle B i j l⟩, hle,
    ⟨i₀, j₀, l₀, hij₀, hjl₀, Ne.symm hli₀, hp⟩, hup, hex, hstruct,
    fun i j l hij hjl hil ↦ support_iff hij hjl hil (hle i j l hij hjl hil)
      (triple_formula hn hB hε' hij hjl hil) hstruct⟩

theorem thm_B : ∃ c ρ₀ : ℝ, 0 < c ∧ 0 < ρ₀ ∧ ∀ (d k : ℕ)
    (A : Fin k → Set (EuclideanSpace ℝ (Fin d))), 2 ≤ d → 3 ≤ k → IsPartition A →
    ∀ (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) (σ : Fin 3 ↪ Fin k), |ρ| ≤ ρ₀ →
      ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 →
      c * (propellerDistance A ^ 2 + massOutsideThreeLargest A ^ ((3 : ℝ) / 2)) ≤
        noiseStabilitySlope ρ (propeller u v σ) - noiseStabilitySlope ρ A := by
  obtain ⟨c, ρ₀, hc, hρ₀, h⟩ := thm_stability
  exact ⟨c, ρ₀, hc, hρ₀, fun d k A hd hk hA ↦ (h d k A hd hk hA).1⟩

theorem triF_bounds {L U s₁ s₂ s₃ : ℝ} (hL : 0 < L) (hLU : 3 * U ≤ 4 * L) (a₁ : L ≤ s₁)
    (b₁ : s₁ ≤ U) (a₂ : L ≤ s₂) (b₂ : s₂ ≤ U) (a₃ : L ≤ s₃) (b₃ : s₃ ≤ U) :
    9 * L / (16 * π) ≤ triF s₁ s₂ s₃ ∧ triF s₁ s₂ s₃ ≤ 9 * U / (16 * π) := by
  have ha₁ : 0 ≤ s₁ - L := by linarith
  have ha₂ : 0 ≤ s₂ - L := by linarith
  have ha₃ : 0 ≤ s₃ - L := by linarith
  have hb₁ : 0 ≤ U - s₁ := by linarith
  have hb₂ : 0 ≤ U - s₂ := by linarith
  have hb₃ : 0 ≤ U - s₃ := by linarith
  have hw₀ : 0 ≤ 4 * L - 3 * U := by linarith
  have hL₀ : 0 ≤ L := hL.le
  have hup : ((s₂ + s₃ - s₁) * (s₃ + s₁ - s₂) + (s₃ + s₁ - s₂) * (s₁ + s₂ - s₃) +
      (s₁ + s₂ - s₃) * (s₂ + s₃ - s₁)) ^ 2 ≤
      9 * U * ((s₂ + s₃ - s₁) * (s₃ + s₁ - s₂) * (s₁ + s₂ - s₃)) := by
    linarith [
      mul_nonneg (pow_nonneg hL₀ 3) (hb₁),
      mul_nonneg (pow_nonneg hL₀ 3) (hb₂),
      mul_nonneg (pow_nonneg hL₀ 3) (hb₃),
      mul_nonneg (pow_nonneg hL₀ 2) (mul_nonneg (ha₁) hb₁),
      mul_nonneg (pow_nonneg hL₀ 2) (mul_nonneg (ha₂) hb₂),
      mul_nonneg (pow_nonneg hL₀ 2) (mul_nonneg (ha₃) hb₃),
      mul_nonneg (pow_nonneg hL₀ 2) (mul_nonneg (hb₁) hw₀),
      mul_nonneg (pow_nonneg hL₀ 2) (mul_nonneg (hb₂) hw₀),
      mul_nonneg (pow_nonneg hL₀ 2) (mul_nonneg (hb₃) hw₀),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₁) ha₁) hb₁),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₁) ha₂) hb₃),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₁) ha₃) hb₂),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₁) hb₁) hb₂),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₁) hb₁) hb₃),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₁) hb₁) hw₀),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₁) hb₂) hw₀),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₁) hb₃) hw₀),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₂) ha₂) hb₂),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₂) ha₃) hb₁),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₂) hb₁) hb₂),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₂) hb₁) hw₀),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₂) hb₂) hb₃),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₂) hb₃) hw₀),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₃) ha₃) hb₃),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₃) hb₁) hb₃),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₃) hb₂) hb₃),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (ha₃) hb₂) hw₀),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (hb₁) hb₁) hw₀),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (hb₁) hb₂) hb₃),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (hb₂) hb₂) hw₀),
      mul_nonneg (pow_nonneg hL₀ 1) (mul_nonneg (mul_nonneg (hb₃) hb₃) hw₀),
      mul_nonneg (mul_nonneg (mul_nonneg (ha₁) ha₁) ha₁) hb₁,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₁) ha₁) ha₃) hb₂,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₁) ha₁) hb₁) hb₂,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₁) ha₁) hb₁) hb₃,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₁) ha₁) hb₂) hw₀,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₁) ha₁) hb₃) hw₀,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₁) ha₂) ha₂) hb₃,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₁) hb₁) hb₂) hb₂,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₁) hb₂) hb₃) hw₀,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₂) ha₂) ha₂) hb₂,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₂) ha₂) hb₁) hb₂,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₂) ha₂) hb₁) hw₀,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₂) ha₂) hb₂) hb₃,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₂) ha₂) hb₃) hw₀,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₂) ha₃) ha₃) hb₁,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₂) hb₁) hb₁) hb₂,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₂) hb₁) hb₃) hw₀,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₂) hb₂) hb₃) hb₃,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₂) hb₂) hw₀) hw₀,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₃) ha₃) ha₃) hb₃,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₃) ha₃) hb₁) hb₃,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₃) ha₃) hb₁) hw₀,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₃) ha₃) hb₂) hb₃,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₃) ha₃) hb₂) hw₀,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₃) hb₁) hb₁) hb₃,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₃) hb₁) hb₂) hw₀,
      mul_nonneg (mul_nonneg (mul_nonneg (ha₃) hb₃) hw₀) hw₀,
      mul_nonneg (mul_nonneg (mul_nonneg (hb₁) hb₁) hb₁) hb₁,
      mul_nonneg (mul_nonneg (mul_nonneg (hb₁) hb₁) hb₁) hw₀,
      mul_nonneg (mul_nonneg (mul_nonneg (hb₂) hb₂) hb₂) hb₂,
      mul_nonneg (mul_nonneg (mul_nonneg (hb₃) hb₃) hb₃) hb₃,
      mul_nonneg (mul_nonneg (mul_nonneg (hb₃) hb₃) hb₃) hw₀]
  obtain ⟨x₁, hx₁⟩ : ∃ x, x = s₂ + s₃ - s₁ := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x, x = s₃ + s₁ - s₂ := ⟨_, rfl⟩
  obtain ⟨x₃, hx₃⟩ : ∃ x, x = s₁ + s₂ - s₃ := ⟨_, rfl⟩
  have p₁ : 0 < x₁ := by rw [hx₁]; linarith
  have p₂ : 0 < x₂ := by rw [hx₂]; linarith
  have p₃ : 0 < x₃ := by rw [hx₃]; linarith
  have hP : 0 < x₁ * x₂ * x₃ := by positivity
  have hsum : 1 / x₁ + 1 / x₂ + 1 / x₃ = (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) / (x₁ * x₂ * x₃) := by
    have q₁ := p₁.ne'
    have q₂ := p₂.ne'
    have q₃ := p₃.ne'
    field_simp
    ring
  have key : triF s₁ s₂ s₃ = (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) ^ 2 / (x₁ * x₂ * x₃) / (16 * π) := by
    unfold triF
    rw [show s₁ + s₂ + s₃ - 2 * s₁ = x₁ by rw [hx₁]; ring,
      show s₁ + s₂ + s₃ - 2 * s₂ = x₂ by rw [hx₂]; ring,
      show s₁ + s₂ + s₃ - 2 * s₃ = x₃ by rw [hx₃]; ring, hsum,
      show 2 * (s₁ * s₂ + s₂ * s₃ + s₃ * s₁) - s₁ ^ 2 - s₂ ^ 2 - s₃ ^ 2 =
        x₁ * x₂ + x₂ * x₃ + x₃ * x₁ by rw [hx₁, hx₂, hx₃]; ring]
    ring
  have hlow : 9 * L * (x₁ * x₂ * x₃) ≤ (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) ^ 2 := by
    have h3 : 3 * (x₁ * x₂ * x₃) * (x₁ + x₂ + x₃) ≤ (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) ^ 2 := by
      nlinarith [sq_nonneg (x₁ * x₂ - x₂ * x₃), sq_nonneg (x₂ * x₃ - x₃ * x₁),
        sq_nonneg (x₃ * x₁ - x₁ * x₂)]
    have h4 : 3 * L ≤ x₁ + x₂ + x₃ := by rw [hx₁, hx₂, hx₃]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 3 * (x₁ * x₂ * x₃))]
  rw [key]
  have hπ : 0 < 16 * π := by positivity
  constructor
  · rw [div_le_div_iff_of_pos_right hπ, le_div_iff₀ hP]
    exact hlow
  · rw [div_le_div_iff_of_pos_right hπ, div_le_iff₀ hP]
    rw [hx₁, hx₂, hx₃]
    exact hup

theorem value_near_identity : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 14 ∧
    (∀ (k n : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (ε : ℝ), 3 ≤ k → 2 ≤ n → 0 ≤ ε → ε ≤ ε₀ →
      B.PosSemidef → (∀ i j, |B i j - if i = j then 1 else 0| ≤ ε) →
      (∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
        kernelValue B A ≤ tripleMax B) ∧
      (∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧
        kernelValue B A = tripleMax B) ∧
      |tripleMax B - 9 / (8 * π)| ≤ 2 * (9 / (8 * π)) * ε) ∧
    ∀ (k : ℕ) (ε : ℝ), 3 ≤ k → 0 ≤ ε → ε ≤ ε₀ →
      (Matrix.of fun i j : Fin k ↦ if i = j then 1 - ε else ε).PosSemidef ∧
      (∀ i j, |(Matrix.of fun i j : Fin k ↦ if i = j then 1 - ε else ε) i j -
        if i = j then 1 else 0| ≤ ε) ∧
      |tripleMax (Matrix.of fun i j : Fin k ↦ if i = j then 1 - ε else ε) - 9 / (8 * π)| =
        2 * (9 / (8 * π)) * ε := by
  obtain ⟨ε₀, h0, h14, hR⟩ := reduction_restated
  refine ⟨ε₀, h0, h14, fun k n B ε hk hn hε0 hεε hB hε ↦ ?_, fun k ε hk hε0 hεε ↦ ?_⟩
  · have hε' : ∀ i j, |B i j - if i = j then 1 else 0| ≤ ε₀ := fun i j ↦ (hε i j).trans hεε
    obtain ⟨hup, hex, -⟩ := hR k n B hk hn hB hε'
    refine ⟨hup, hex, ?_⟩
    have hs : ∀ a b : Fin k, a ≠ b → 2 - 4 * ε ≤ B a a + B b b - 2 * B a b ∧
        B a a + B b b - 2 * B a b ≤ 2 + 4 * ε := by
      intro a b hab
      have h1 : |B a a - 1| ≤ ε := by simpa using hε a a
      have h2 : |B b b - 1| ≤ ε := by simpa using hε b b
      have h3 : |B a b| ≤ ε := by simpa [hab] using hε a b
      have g1 := abs_le.1 h1
      have g2 := abs_le.1 h2
      have g3 := abs_le.1 h3
      constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]
    have hL : 0 < 2 - 4 * ε := by linarith
    have hw : 3 * (2 + 4 * ε) ≤ 4 * (2 - 4 * ε) := by linarith
    have hT : ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l →
        9 * (2 - 4 * ε) / (16 * π) ≤ tripleValue B i j l ∧
          tripleValue B i j l ≤ 9 * (2 + 4 * ε) / (16 * π) := by
      intro i j l hij hjl hil
      obtain ⟨a₁, b₁⟩ := hs i j hij
      obtain ⟨a₂, b₂⟩ := hs j l hjl
      obtain ⟨a₃, b₃⟩ := hs l i (Ne.symm hil)
      unfold tripleValue
      exact triF_bounds hL hw a₁ b₁ a₂ b₂ a₃ b₃
    have hne : Nonempty {t : Fin k × Fin k × Fin k // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧
        t.2.2 ≠ t.1} :=
      ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.ext_iff]⟩⟩
    have hbdd : BddAbove (Set.range fun p : {t : Fin k × Fin k × Fin k //
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1} ↦ tripleValue B p.1.1 p.1.2.1 p.1.2.2) :=
      (Set.finite_range _).bddAbove
    have hupper : tripleMax B ≤ 9 * (2 + 4 * ε) / (16 * π) :=
      ciSup_le fun p ↦ (hT _ _ _ p.2.1 p.2.2.1 (Ne.symm p.2.2.2)).2
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have h12 : (⟨1, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have h02 : (⟨0, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have hlower : 9 * (2 - 4 * ε) / (16 * π) ≤ tripleMax B :=
      (hT _ _ _ h01 h12 h02).1.trans
        (le_ciSup hbdd ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), h01, h12, Ne.symm h02⟩)
    have e1 : 9 * (2 - 4 * ε) / (16 * π) = 9 / (8 * π) - 2 * (9 / (8 * π)) * ε := by ring
    have e2 : 9 * (2 + 4 * ε) / (16 * π) = 9 / (8 * π) + 2 * (9 / (8 * π)) * ε := by ring
    rw [abs_le]
    constructor <;> linarith
  · have hε14 : ε ≤ 1 / 14 := hεε.trans h14
    have hEq : (Matrix.of fun i j : Fin k ↦ if i = j then 1 - ε else ε) =
        (1 - 2 * ε) • (1 : Matrix (Fin k) (Fin k) ℝ) +
          ε • Matrix.vecMulVec (fun _ : Fin k ↦ (1 : ℝ)) (star fun _ : Fin k ↦ (1 : ℝ)) := by
      ext i j
      rcases eq_or_ne i j with rfl | h
      · simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.vecMulVec_apply, Pi.star_apply, star_one, smul_eq_mul, ite_true, mul_one]
        ring
      · simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h,
          Matrix.vecMulVec_apply, Pi.star_apply, star_one, smul_eq_mul, ite_eq_right h, mul_one,
          mul_zero, zero_add]
    have hd : ∀ i : Fin k, (Matrix.of fun i j : Fin k ↦ if i = j then 1 - ε else ε) i i = 1 - ε :=
      fun i ↦ by simp
    have ho : ∀ i j : Fin k, i ≠ j →
        (Matrix.of fun i j : Fin k ↦ if i = j then 1 - ε else ε) i j = ε :=
      fun i j h ↦ by simp [h]
    have hpsd : (Matrix.of fun i j : Fin k ↦ if i = j then 1 - ε else ε).PosSemidef := by
      rw [hEq]
      exact (Matrix.PosSemidef.one.smul (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)).add
        ((Matrix.posSemidef_vecMulVec_self_star _).smul hε0)
    have hent : ∀ i j, |(Matrix.of fun i j : Fin k ↦ if i = j then 1 - ε else ε) i j -
        if i = j then 1 else 0| ≤ ε := by
      intro i j
      rcases eq_or_ne i j with rfl | h
      · rw [hd, ite_eq_left rfl, show 1 - ε - 1 = -ε by ring, abs_neg, abs_of_nonneg hε0]
      · rw [ho i j h, ite_eq_right h, sub_zero, abs_of_nonneg hε0]
    refine ⟨hpsd, hent, ?_⟩
    have hs0 : 0 < 2 - 4 * ε := by linarith
    have htri : triF (2 - 4 * ε) (2 - 4 * ε) (2 - 4 * ε) = 9 * (2 - 4 * ε) / (16 * π) := by
      unfold triF
      rw [show 2 - 4 * ε + (2 - 4 * ε) + (2 - 4 * ε) - 2 * (2 - 4 * ε) = 2 - 4 * ε by ring]
      have := hs0.ne'
      have := Real.pi_pos.ne'
      field_simp
      ring
    have hconst : ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l →
        tripleValue (Matrix.of fun i j : Fin k ↦ if i = j then 1 - ε else ε) i j l =
          9 * (2 - 4 * ε) / (16 * π) := by
      intro i j l hij hjl hil
      unfold tripleValue
      rw [hd, hd, hd, ho i j hij, ho j l hjl, ho l i (Ne.symm hil),
        show 1 - ε + (1 - ε) - 2 * ε = 2 - 4 * ε by ring]
      exact htri
    have hne : Nonempty {t : Fin k × Fin k × Fin k // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧
        t.2.2 ≠ t.1} :=
      ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.ext_iff]⟩⟩
    have hbdd : BddAbove (Set.range fun p : {t : Fin k × Fin k × Fin k //
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1} ↦
          tripleValue (Matrix.of fun i j : Fin k ↦ if i = j then 1 - ε else ε)
            p.1.1 p.1.2.1 p.1.2.2) :=
      (Set.finite_range _).bddAbove
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have h12 : (⟨1, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have h02 : (⟨0, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have hmax : tripleMax (Matrix.of fun i j : Fin k ↦ if i = j then 1 - ε else ε) =
        9 * (2 - 4 * ε) / (16 * π) :=
      le_antisymm (ciSup_le fun p ↦ (hconst _ _ _ p.2.1 p.2.2.1 (Ne.symm p.2.2.2)).le)
        ((hconst _ _ _ h01 h12 h02).ge.trans
          (le_ciSup hbdd ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), h01, h12, Ne.symm h02⟩))
    have hnn : 0 ≤ 2 * (9 / (8 * π)) * ε := mul_nonneg (by positivity) hε0
    rw [hmax, show 9 * (2 - 4 * ε) / (16 * π) - 9 / (8 * π) = -(2 * (9 / (8 * π)) * ε) by ring,
      abs_neg, abs_of_nonneg hnn]

end P0059
