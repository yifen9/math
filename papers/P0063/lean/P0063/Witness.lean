module

public import P0063.Theorems

@[expose] public section

noncomputable section

namespace P0063

open B0176 B0176.Series

universe u v w

section Degree

variable {B : Type u} {X : Type w}

def DegreeAtMost [Zero B] (n : ℕ) (f : Series B X) : Prop :=
  ∀ w : List X, n < w.length → f.coeff w = 0

theorem DegreeAtMost.mono [Zero B] {m n : ℕ} {f : Series B X} (hf : DegreeAtMost m f)
    (hmn : m ≤ n) : DegreeAtMost n f := fun w hw => hf w (by omega)

theorem DegreeAtMost.mul [Ring B] {m n : ℕ} {f g : Series B X} (hf : DegreeAtMost m f)
    (hg : DegreeAtMost n g) : DegreeAtMost (m + n) (f * g) := by
  intro w hw
  rw [Series.coeff_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  by_cases him : m < i
  · rw [hf _ (by rw [List.length_take]; omega), zero_mul]
  · rw [hg _ (by rw [List.length_drop]; omega), mul_zero]

theorem DegreeAtMost.neg [Ring B] {n : ℕ} {f : Series B X} (hf : DegreeAtMost n f) :
    DegreeAtMost n (-f) := fun w hw => by rw [Series.coeff_neg, hf w hw, neg_zero]

theorem degreeAtMost_C [Ring B] (b : B) : DegreeAtMost 0 (Series.C b : Series B X) :=
  fun w hw => by rw [Series.coeff_C, ite_eq_right (by omega)]

theorem degreeAtMost_letterSeries {K : Type u} [Field K] {ι : Type w} (x : ι → X) (c : ι → K) :
    DegreeAtMost 1 (Series.letterSeries x c) := by
  classical
  intro w hw
  have h : ¬ ∃ i, w = [x i] := fun ⟨i, hi⟩ => by
    rw [hi] at hw
    simp at hw
  show (if h : ∃ i, w = [x i] then c h.choose else 0) = 0
  rw [dite_eq_right h]

end Degree

section Obstruction

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)} {X : Type w}

theorem degreeAtMost_of_map {n : ℕ} {f : Series (integer v) X}
    (h : DegreeAtMost n (Series.map (Subtype.val : integer v → K) f)) : DegreeAtMost n f :=
  fun w hw => Subtype.ext (h w hw)

theorem cor_small_obstruction (hsurj : ∀ γ : Γ, ∃ x, v x = γ) {I : Type w} [Nonempty I]
    (h : ¬ InterpolationOver Γ I) (e : I ⊕ I → X) (he : Function.Injective e) :
    ∃ (T : Mat (Series (integer v) X) 1 2) (Z : Mat (Series (integer v) X) 2 2),
      (∀ p q, DegreeAtMost 2 (T p q)) ∧ (∀ p q, DegreeAtMost 2 (Z p q)) ∧ T * Z = 0 ∧
      innerRank T = 1 ∧ innerRank Z = 2 ∧
      innerRank (Z.map (Series.map (Subtype.val : integer v → K))) = 1 ∧ ¬ FlatKernel T := by
  obtain ⟨ℓ, u, a, ha0, haV, huV, hℓu, haℓ, hno⟩ := exists_failure_data hsurj h
  let x : I → X := fun i => e (Sum.inl i)
  let y : I → X := fun j => e (Sum.inr j)
  have hx : Function.Injective x := fun i i' hii => Sum.inl_injective (he hii)
  have hy : Function.Injective y := fun j j' hjj => Sum.inr_injective (he hjj)
  let f : Series K X := letterSeries x ℓ
  let g : Series K X := letterSeries y u
  have hf_nil : f.coeff [] = 0 := coeff_letterSeries_nil x ℓ
  have hg_nil : g.coeff [] = 0 := coeff_letterSeries_nil y u
  have hf_x : ∀ i, f.coeff [x i] = ℓ i := coeff_letterSeries_letter hx ℓ
  have hg_y : ∀ j, g.coeff [y j] = u j := coeff_letterSeries_letter hy u
  have hfd : DegreeAtMost 1 f := degreeAtMost_letterSeries x ℓ
  have hgd : DegreeAtMost 1 g := degreeAtMost_letterSeries y u
  have hCd : DegreeAtMost 0 (C a : Series K X) := degreeAtMost_C a
  have hc : ∀ p : Series K X, C a * p = p * C a := C_mul_comm a
  have hcf : f * C a = C a * f := (hc f).symm
  have hcg : g * C a = C a * g := (hc g).symm
  have hfCg : f * (C a * g) = C a * (f * g) := by rw [← mul_assoc, hcf, mul_assoc]
  have hCa : IsIntegral v (C a : Series K X) := isIntegral_C haV
  have hg : IsIntegral v g := fun w => by
    rcases coeff_letterSeries_cases y u w with h0 | ⟨j, hj⟩
    · rw [show g.coeff w = 0 from h0]
      exact (integer v).zero_mem
    · rw [show g.coeff w = u j from hj]
      exact huV j
  have haf : IsIntegral v (C a * f) := fun w => by
    rw [coeff_C_mul]
    rcases coeff_letterSeries_cases x ℓ w with h0 | ⟨i, hi⟩
    · rw [show f.coeff w = 0 from h0, mul_zero]
      exact (integer v).zero_mem
    · rw [show f.coeff w = ℓ i from hi]
      exact haℓ i
  have hfg : IsIntegral v (f * g) := fun w => by
    rw [coeff_mul]
    refine Subring.sum_mem _ fun k _ => ?_
    rcases coeff_letterSeries_cases x ℓ (w.take k) with h0 | ⟨i, hi⟩
    · rw [show f.coeff (w.take k) = 0 from h0, zero_mul]
      exact (integer v).zero_mem
    · rcases coeff_letterSeries_cases y u (w.drop k) with h0 | ⟨j, hj⟩
      · rw [show g.coeff (w.drop k) = 0 from h0, mul_zero]
        exact (integer v).zero_mem
      · rw [show f.coeff (w.take k) = ℓ i from hi, show g.coeff (w.drop k) = u j from hj]
        exact hℓu i j
  let ZK : Mat (Series K X) 2 2 := !![C a, g; C a * f, f * g]
  have hZK : ∀ p q, IsIntegral v (ZK p q) := by
    intro p q
    fin_cases p <;> fin_cases q
    · exact hCa
    · exact hg
    · exact haf
    · exact hfg
  have hZKd : ∀ p q, DegreeAtMost 2 (ZK p q) := by
    intro p q
    fin_cases p <;> fin_cases q
    · exact hCd.mono (by omega)
    · exact hgd.mono (by omega)
    · exact (hCd.mul hfd).mono (by omega)
    · exact hfd.mul hgd
  let Z := Series.liftMatrix ZK hZK
  have hZmap : Z.map (map (Subtype.val : integer v → K)) = ZK := Series.map_liftMatrix ZK hZK
  have hC0 : (C a : Series K X) ≠ 0 := by
    intro h0
    have h1 : (C a : Series K X).coeff [] = (0 : Series K X).coeff [] := by rw [h0]
    rw [coeff_C_nil, coeff_zero] at h1
    exact ha0 h1
  have hscalar : ∀ b : K, b ≠ 0 → (∀ i, ℓ i * b ∈ integer v) → (∀ j, v b ≤ v (u j)) → False :=
    hno
  have hrank : 2 ≤ innerRank Z := by
    refine le_innerRank fun s P Q hPQ => ?_
    by_contra hs
    push Not at hs
    interval_cases s
    · have h1 := eq_zero_of_eq_mul_width_zero P Q hPQ
      have h2 : ZK 0 0 = map (Subtype.val : integer v → K) (Z 0 0) := by rw [← hZmap]; rfl
      rw [h1] at h2
      exact hC0 (h2.trans map_val_zero)
    · have hK : ZK = P.map (map (Subtype.val : integer v → K)) *
          Q.map (map (Subtype.val : integer v → K)) := by
        rw [← hZmap, hPQ, matrix_map_val_mul]
      set PK := P.map (map (Subtype.val : integer v → K))
      set QK := Q.map (map (Subtype.val : integer v → K))
      have e : ∀ p q, ZK p q = PK p 0 * QK 0 q := fun p q => by
        rw [hK, Matrix.mul_apply, Fin.sum_univ_one]
      have hPint : ∀ p w, (PK p 0).coeff w ∈ integer v := fun p w => isIntegral_map (P p 0) w
      have hQint : ∀ q w, (QK 0 q).coeff w ∈ integer v := fun q w => isIntegral_map (Q 0 q) w
      have e00 : C a = PK 0 0 * QK 0 0 := e 0 0
      have e01 : g = PK 0 0 * QK 0 1 := e 0 1
      have e10 : C a * f = PK 1 0 * QK 0 0 := e 1 0
      have c00 : a = (PK 0 0).coeff [] * (QK 0 0).coeff [] := by
        rw [← coeff_mul_nil', ← e00, coeff_C_nil]
      have hp0 : (PK 0 0).coeff [] ≠ 0 := fun h0 => ha0 (by rw [c00, h0, zero_mul])
      have hq0 : (QK 0 0).coeff [] ≠ 0 := fun h0 => ha0 (by rw [c00, h0, mul_zero])
      have c01 : (0 : K) = (PK 0 0).coeff [] * (QK 0 1).coeff [] := by
        rw [← coeff_mul_nil', ← e01, hg_nil]
      have hq1 : (QK 0 1).coeff [] = 0 := (mul_eq_zero.mp c01.symm).resolve_left hp0
      have c10 : (0 : K) = (PK 1 0).coeff [] * (QK 0 0).coeff [] := by
        rw [← coeff_mul_nil', ← e10, coeff_mul_nil', hf_nil, mul_zero]
      have hp1 : (PK 1 0).coeff [] = 0 := (mul_eq_zero.mp c10.symm).resolve_right hq0
      refine hscalar ((PK 0 0).coeff []) hp0 (fun i => ?_) (fun j => ?_)
      · have d10 : (C a * f).coeff [x i] = (PK 1 0 * QK 0 0).coeff [x i] := by rw [e10]
        rw [coeff_C_mul, hf_x, coeff_mul_singleton, hp1, zero_mul, zero_add] at d10
        have h3 : (ℓ i * (PK 0 0).coeff []) * (QK 0 0).coeff [] =
            (PK 1 0).coeff [x i] * (QK 0 0).coeff [] := by
          rw [← d10, c00]
          ring
        rw [mul_right_cancel₀ hq0 h3]
        exact hPint 1 [x i]
      · have d01 : g.coeff [y j] = (PK 0 0 * QK 0 1).coeff [y j] := by rw [e01]
        rw [hg_y, coeff_mul_singleton, hq1, mul_zero, add_zero] at d01
        rw [d01, v.map_mul]
        exact le_add_of_nonneg_right (hQint 1 [y j])
  have hrankK : innerRank (Z.map (map (Subtype.val : integer v → K))) ≤ 1 := by
    rw [hZmap]
    refine innerRank_le_of_eq_mul (!![1; f] : Mat (Series K X) 2 1)
      (!![C a, g] : Mat (Series K X) 1 2) ?_
    refine Matrix.ext fun p q => ?_
    fin_cases p <;> fin_cases q <;> simp [ZK, Matrix.mul_apply, hc f]
  have hrankK' : 1 ≤ innerRank (Z.map (map (Subtype.val : integer v → K))) := by
    rw [hZmap]
    exact one_le_innerRank (i := 0) (j := 0) hC0
  let TK : Mat (Series K X) 1 2 := !![C a * f, -C a]
  let RK : Mat (Series K X) 2 1 := !![-g; C a]
  have hTK : ∀ p q, IsIntegral v (TK p q) := by
    intro p q
    fin_cases p
    fin_cases q
    · exact haf
    · exact isIntegral_neg hCa
  have hTKd : ∀ p q, DegreeAtMost 2 (TK p q) := by
    intro p q
    fin_cases p
    fin_cases q
    · exact (hCd.mul hfd).mono (by omega)
    · exact hCd.neg.mono (by omega)
  have hRK : ∀ p q, IsIntegral v (RK p q) := by
    intro p q
    fin_cases p <;> fin_cases q
    · exact isIntegral_neg hg
    · exact hCa
  let T := Series.liftMatrix TK hTK
  let R := Series.liftMatrix RK hRK
  have hTmap : T.map (map (Subtype.val : integer v → K)) = TK := Series.map_liftMatrix TK hTK
  have hRmap : R.map (map (Subtype.val : integer v → K)) = RK := Series.map_liftMatrix RK hRK
  have hTZ : T * Z = 0 := by
    apply matrix_map_val_injective
    simp only
    rw [matrix_map_val_mul, hTmap, hZmap]
    refine Matrix.ext fun p q => ?_
    fin_cases p
    fin_cases q <;>
      simp [TK, ZK, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, hcf, map_val_zero]
  have hZR : Z * R = 0 := by
    apply matrix_map_val_injective
    simp only
    rw [matrix_map_val_mul, hZmap, hRmap]
    refine Matrix.ext fun p q => ?_
    fin_cases p <;> fin_cases q <;>
      simp [ZK, RK, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, hcg, hfCg, map_val_zero]
  have hT1 : 1 ≤ innerRank T := by
    refine one_le_innerRank (i := 0) (j := 1) fun h0 => hC0 ?_
    have h1 := congrArg (map (Subtype.val : integer v → K)) h0
    have h2 : map (Subtype.val : integer v → K) (T 0 1) = TK 0 1 :=
      congrFun (congrFun hTmap 0) 1
    rw [h2] at h1
    exact neg_eq_zero.mp (h1.trans map_val_zero)
  have hflat : ¬ FlatKernel T := by
    intro hW
    obtain ⟨l, U, D, hTU, hZUD, hDR⟩ := hW 2 1 Z R hTZ hZR
    set UK := U.map (map (Subtype.val : integer v → K))
    set DK := D.map (map (Subtype.val : integer v → K))
    have hTUK : TK * UK = 0 := by
      rw [← hTmap, ← matrix_map_val_mul, hTU]
      exact Matrix.map_zero _ (by ext w; rfl)
    have hZK' : ZK = UK * DK := by rw [← hZmap, hZUD, matrix_map_val_mul]
    have hDRK : DK * RK = 0 := by
      rw [← hRmap, ← matrix_map_val_mul, hDR]
      exact Matrix.map_zero _ (by ext w; rfl)
    have hUint : ∀ p k w, (UK p k).coeff w ∈ integer v := fun p k w => isIntegral_map (U p k) w
    have hDint : ∀ k q w, (DK k q).coeff w ∈ integer v := fun k q w => isIntegral_map (D k q) w
    have hsum : a = ∑ k, (UK 0 k).coeff [] * (DK k 0).coeff [] := by
      have h1 : (C a : Series K X).coeff [] = ((UK * DK) 0 0).coeff [] := by
        rw [← hZK']
        rfl
      rw [coeff_C_nil, Matrix.mul_apply, coeff_sum] at h1
      simp only [coeff_mul_nil'] at h1
      exact h1
    have hrow : ∀ i k, ℓ i * (UK 0 k).coeff [] ∈ integer v := by
      intro i k
      have h1 : ((TK * UK) 0 k).coeff [x i] = 0 := by
        rw [hTUK]
        rfl
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
      have h2 : (C a * f * UK 0 k + -C a * UK 1 k).coeff [x i] = 0 := h1
      rw [coeff_add, mul_assoc, coeff_C_mul, coeff_mul_singleton, hf_nil, hf_x, zero_mul,
        zero_add, neg_mul, coeff_neg, coeff_C_mul] at h2
      have h3 : a * (ℓ i * (UK 0 k).coeff []) = a * (UK 1 k).coeff [x i] :=
        add_neg_eq_zero.mp h2
      rw [mul_left_cancel₀ ha0 h3]
      exact hUint 1 k [x i]
    have hcol : ∀ j k, (DK k 0).coeff [] * u j = a * (DK k 1).coeff [y j] := by
      intro j k
      have h1 : ((DK * RK) k 0).coeff [y j] = 0 := by
        rw [hDRK]
        rfl
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
      have h2 : (DK k 0 * -g + DK k 1 * C a).coeff [y j] = 0 := h1
      rw [coeff_add, mul_neg, coeff_neg, coeff_mul_singleton, hg_nil, hg_y, mul_zero, add_zero,
        coeff_mul_C] at h2
      rw [neg_add_eq_zero.mp h2, mul_comm]
    have hex : ∃ k, (UK 0 k).coeff [] * (DK k 0).coeff [] ≠ 0 := by
      by_contra hall
      push Not at hall
      apply ha0
      rw [hsum]
      exact Finset.sum_eq_zero fun k _ => hall k
    obtain ⟨k₀, μ, hμ, hmin⟩ := exists_min_val (v := v)
      (fun k => (UK 0 k).coeff [] * (DK k 0).coeff []) hex
    have hle : v ((UK 0 k₀).coeff [] * (DK k₀ 0).coeff []) ≤ v a := by
      rw [hμ, hsum]
      exact v.map_le_sum fun k _ => hmin k
    have hne : (UK 0 k₀).coeff [] * (DK k₀ 0).coeff [] ≠ 0 := by
      intro h0
      rw [h0, v.map_zero] at hμ
      exact WithTop.top_ne_coe hμ
    have hb0 : (UK 0 k₀).coeff [] ≠ 0 := left_ne_zero_of_mul hne
    have hd0 : (DK k₀ 0).coeff [] ≠ 0 := right_ne_zero_of_mul hne
    refine hscalar ((UK 0 k₀).coeff []) hb0 (fun i => hrow i k₀) (fun j => ?_)
    have h1 : v a ≤ v ((DK k₀ 0).coeff [] * u j) := by
      rw [hcol j k₀, v.map_mul]
      exact le_add_of_nonneg_right (hDint k₀ 1 [y j])
    have h2 := hle.trans h1
    rw [v.map_mul, v.map_mul, add_comm] at h2
    exact (WithTop.add_le_add_iff_left ((v.ne_top_iff).mpr hd0)).mp h2
  refine ⟨T, Z, fun p q => degreeAtMost_of_map ?_, fun p q => degreeAtMost_of_map ?_, hTZ,
    le_antisymm (innerRank_le_of_eq_mul (1 : Mat (Series (integer v) X) 1 1) T
      (Matrix.one_mul T).symm) hT1, le_antisymm (innerRank_le_width Z) hrank,
    le_antisymm hrankK hrankK', hflat⟩
  · rw [show map (Subtype.val : integer v → K) (T p q) = TK p q from
      congrFun (congrFun hTmap p) q]
    exact hTKd p q
  · rw [show map (Subtype.val : integer v → K) (Z p q) = ZK p q from
      congrFun (congrFun hZmap p) q]
    exact hZKd p q

end Obstruction

end P0063
