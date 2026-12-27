module

public import P0028Entropy.Arithmetic

@[expose] public section

namespace P0028Entropy

open Finset B0116

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

local notation "SL₃" => Matrix.SpecialLinearGroup (Fin 3) (ZMod p)

local notation "mat" g => ((g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
  Matrix (Fin 3) (Fin 3) (ZMod p))

def firstColumn (g : SL₃) : Fin 3 → ZMod p := fun a => (mat g) a 0

omit hp in
theorem firstColumn_mul_congr (x : SL₃) {y z : SL₃} (h : firstColumn y = firstColumn z) :
    firstColumn (x * y) = firstColumn (x * z) := by
  funext a
  simp only [firstColumn, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [show (mat y) c 0 = (mat z) c 0 from congrFun h c]

theorem exists_firstColumn {u : Fin 3 → ZMod p} (hu : u ≠ 0) : ∃ r : SL₃, firstColumn r = u := by
  by_cases h0 : u 0 = 0
  · by_cases h1 : u 1 = 0
    · have h2 : u 2 ≠ 0 := by
        intro h2
        apply hu
        funext a
        fin_cases a <;> simp [h0, h1, h2]
      refine ⟨⟨!![0, 0, -(u 2)⁻¹; 0, 1, 0; u 2, 0, 0], ?_⟩, ?_⟩
      · rw [Matrix.det_fin_three]
        simp [h2]
      · funext a
        fin_cases a <;> simp [firstColumn, h0, h1]
    · refine ⟨⟨!![0, -(u 1)⁻¹, 0; u 1, 0, 0; u 2, 0, 1], ?_⟩, ?_⟩
      · rw [Matrix.det_fin_three]
        simp [h1]
      · funext a
        fin_cases a <;> simp [firstColumn, h0]
  · refine ⟨⟨!![u 0, 0, 0; u 1, (u 0)⁻¹, 0; u 2, 0, 1], ?_⟩, ?_⟩
    · rw [Matrix.det_fin_three]
      simp [h0]
    · funext a
      fin_cases a <;> simp [firstColumn]

theorem card_fiber_firstColumn {u : Fin 3 → ZMod p} (hu : u ≠ 0) :
    #(univ.filter fun g : SL₃ => firstColumn g = u) =
      #(univ.filter fun g : SL₃ => firstColumn g = firstColumn 1) := by
  obtain ⟨r, hr⟩ := exists_firstColumn hu
  symm
  refine card_nbij' (r * ·) (r⁻¹ * ·) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hs ⊢
    rw [firstColumn_mul_congr r hs, mul_one, hr]
  · intro g hg
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hg ⊢
    rw [firstColumn_mul_congr r⁻¹ (hg.trans hr.symm), inv_mul_cancel]
  · intro s _
    simp
  · intro g _
    simp

theorem card_fiber_firstColumn_zero :
    #(univ.filter fun g : SL₃ => firstColumn g = 0) = 0 :=
  card_eq_zero.2 (filter_false_of_mem fun g _ h =>
    not_column_zero g ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩)

theorem card_specialLinear_eq : Fintype.card SL₃ =
    (p ^ 3 - 1) * #(univ.filter fun g : SL₃ => firstColumn g = firstColumn 1) := by
  have H := card_eq_sum_card_fiberwise (s := (univ : Finset SL₃))
    (t := (univ : Finset (Fin 3 → ZMod p))) (f := firstColumn)
    (fun _ _ => mem_coe.2 (mem_univ _))
  have hs : ∑ u ∈ (univ : Finset (Fin 3 → ZMod p)).erase 0,
      #(univ.filter fun g : SL₃ => firstColumn g = u) =
        ∑ _u ∈ (univ : Finset (Fin 3 → ZMod p)).erase 0,
          #(univ.filter fun g : SL₃ => firstColumn g = firstColumn 1) :=
    sum_congr rfl fun u hu => card_fiber_firstColumn (ne_of_mem_erase hu)
  rw [← sum_erase_add _ _ (mem_univ (0 : Fin 3 → ZMod p)), card_fiber_firstColumn_zero,
    add_zero, hs, sum_const, card_erase_of_mem (mem_univ _), card_univ (α := Fin 3 → ZMod p),
    Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at H
  rw [← H, card_univ]

theorem card_vector_head (c : ZMod p) :
    #(univ.filter fun u : Fin 3 → ZMod p => u 0 = c) = p ^ 2 := by
  rw [← Fintype.card_subtype]
  have e : {u : Fin 3 → ZMod p // u 0 = c} ≃ (Fin 2 → ZMod p) :=
    { toFun := fun u => Fin.tail u.1
      invFun := fun v => ⟨(Fin.cons c v : Fin 3 → ZMod p), Fin.cons_zero (α := fun _ => ZMod p) c v⟩
      left_inv := fun ⟨u, hu⟩ => Subtype.ext (by
        show (Fin.cons c (Fin.tail u) : Fin 3 → ZMod p) = u
        rw [← hu]
        exact Fin.cons_self_tail u)
      right_inv := fun v => by
        funext i
        exact Fin.cons_succ (α := fun _ => ZMod p) c v i }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem card_entry_zero_zero_eq (c : ZMod p) :
    #(univ.filter fun g : SL₃ => (mat g) 0 0 = c) =
      (if c = 0 then p ^ 2 - 1 else p ^ 2) *
        #(univ.filter fun g : SL₃ => firstColumn g = firstColumn 1) := by
  have H := card_eq_sum_card_fiberwise (s := univ.filter fun g : SL₃ => (mat g) 0 0 = c)
    (t := univ.filter fun u : Fin 3 → ZMod p => u 0 = c) (f := firstColumn)
    (fun g hg => by
      rw [mem_coe, mem_filter] at hg ⊢
      exact ⟨mem_univ _, hg.2⟩)
  have key : ∀ u ∈ univ.filter (fun u : Fin 3 → ZMod p => u 0 = c),
      #((univ.filter fun g : SL₃ => (mat g) 0 0 = c).filter fun g => firstColumn g = u) =
        if u = 0 then 0 else #(univ.filter fun g : SL₃ => firstColumn g = firstColumn 1) := by
    intro u hu
    have hu0 : u 0 = c := (mem_filter.1 hu).2
    have e : ((univ.filter fun g : SL₃ => (mat g) 0 0 = c).filter fun g => firstColumn g = u) =
        univ.filter fun g : SL₃ => firstColumn g = u := by
      ext g
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨(congrFun h 0).trans hu0, h⟩⟩
    rw [e]
    split_ifs with h0
    · rw [h0]
      exact card_fiber_firstColumn_zero
    · exact card_fiber_firstColumn h0
  rw [sum_congr rfl key, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul] at H
  rw [H]
  congr 1
  split_ifs with hc
  · have e : (univ.filter fun u : Fin 3 → ZMod p => u 0 = c).filter (fun u => ¬ u = 0) =
        (univ.filter fun u : Fin 3 → ZMod p => u 0 = c).erase 0 := by
      ext u
      simp only [mem_filter, mem_erase, mem_univ, true_and]
      exact and_comm
    have h0 : (0 : Fin 3 → ZMod p) ∈ univ.filter fun u : Fin 3 → ZMod p => u 0 = c :=
      mem_filter.2 ⟨mem_univ _, hc.symm⟩
    rw [e, card_erase_of_mem h0, card_vector_head]
  · have ht : ∀ u ∈ univ.filter (fun u : Fin 3 → ZMod p => u 0 = c), ¬ u = 0 :=
      fun u hu h0 => hc (by rw [← (mem_filter.1 hu).2, h0]; rfl)
    rw [filter_true_of_mem ht, card_vector_head]

theorem cor_entry_count (c : ZMod p) :
    (p ^ 3 - 1) * #(univ.filter fun g : SL₃ => (mat g) 0 0 = c) =
      (if c = 0 then p ^ 2 - 1 else p ^ 2) * Fintype.card SL₃ := by
  rw [card_entry_zero_zero_eq, card_specialLinear_eq]
  ring

theorem card_rationalHeight_lt_le_slopes {T : ℕ} (hT : 1 ≤ T) :
    #(univ.filter fun a : ZMod p => rationalHeight p a < T) ≤ (2 * T - 1) * (T - 1) := by
  calc #(univ.filter fun a : ZMod p => rationalHeight p a < T)
      ≤ #((Icc (-((T : ℤ) - 1)) ((T : ℤ) - 1) ×ˢ Icc (1 : ℤ) ((T : ℤ) - 1)).image
          fun uv : ℤ × ℤ => (uv.1 : ZMod p) * (uv.2 : ZMod p)⁻¹) := by
        refine card_le_card fun a ha => ?_
        rw [mem_filter] at ha
        obtain ⟨u, v, hv, huv, hu, hvL⟩ := exists_rationalHeight_rep a
        have h1 : |u| ≤ (T : ℤ) - 1 := by
          rw [Int.abs_eq_natAbs]
          have := hu.trans_lt ha.2
          omega
        have h2 : |v| ≤ (T : ℤ) - 1 := by
          rw [Int.abs_eq_natAbs]
          have := hvL.trans_lt ha.2
          omega
        have hv0 : v ≠ 0 := by
          rintro rfl
          exact hv Int.cast_zero
        obtain ⟨hu1, hu2⟩ := abs_le.1 h1
        obtain ⟨hv1, hv2⟩ := abs_le.1 h2
        rcases lt_or_gt_of_ne hv0 with hneg | hpos
        · refine mem_image.2 ⟨(-u, -v), mem_product.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩,
            mem_Icc.2 ⟨by omega, by omega⟩⟩, ?_⟩
          show ((-u : ℤ) : ZMod p) * ((-v : ℤ) : ZMod p)⁻¹ = a
          rw [Int.cast_neg, Int.cast_neg, inv_neg, neg_mul_neg, huv, mul_assoc,
            mul_inv_cancel₀ hv, mul_one]
        · refine mem_image.2 ⟨(u, v), mem_product.2 ⟨mem_Icc.2 ⟨hu1, hu2⟩,
            mem_Icc.2 ⟨by omega, hv2⟩⟩, ?_⟩
          show (u : ZMod p) * (v : ZMod p)⁻¹ = a
          rw [huv, mul_assoc, mul_inv_cancel₀ hv, mul_one]
    _ ≤ #(Icc (-((T : ℤ) - 1)) ((T : ℤ) - 1) ×ˢ Icc (1 : ℤ) ((T : ℤ) - 1)) := card_image_le
    _ = (2 * T - 1) * (T - 1) := by
        rw [card_product, Int.card_Icc, Int.card_Icc]
        have e1 : ((T : ℤ) - 1 + 1 - -((T : ℤ) - 1)).toNat = 2 * T - 1 := by omega
        have e2 : ((T : ℤ) - 1 + 1 - 1).toNat = T - 1 := by omega
        rw [e1, e2]

theorem card_le_two_mul_card_height_ge_of_lt {T : ℕ} (hT1 : 1 ≤ T)
    (hT : 2 * (2 * T - 1) * (T - 1) * p ^ 2 < p ^ 3) :
    Fintype.card SL₃ ≤ 2 * #(univ.filter fun k : SL₃ => T ≤ matrixHeight p 3 k) := by
  set m := #(univ.filter fun g : SL₃ => firstColumn g = firstColumn 1) with hm
  set S := univ.filter fun a : ZMod p => rationalHeight p a < T
  have hsub : (univ.filter fun k : SL₃ => matrixHeight p 3 k < T) ⊆
      S.biUnion fun a => univ.filter fun k : SL₃ => (mat k) 0 0 = a := by
    intro k hk
    rw [mem_filter] at hk
    refine mem_biUnion.2 ⟨(mat k) 0 0, ?_, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    exact mem_filter.2 ⟨mem_univ _, (rationalHeight_le_matrixHeight k 0 0).trans_lt hk.2⟩
  have hentry : ∀ a : ZMod p, #(univ.filter fun k : SL₃ => (mat k) 0 0 = a) ≤ p ^ 2 * m := by
    intro a
    rw [card_entry_zero_zero_eq]
    exact Nat.mul_le_mul_right _ (by split_ifs <;> omega)
  have hlt : #(univ.filter fun k : SL₃ => matrixHeight p 3 k < T) ≤
      (2 * T - 1) * (T - 1) * (p ^ 2 * m) :=
    calc #(univ.filter fun k : SL₃ => matrixHeight p 3 k < T)
        ≤ ∑ a ∈ S, #(univ.filter fun k : SL₃ => (mat k) 0 0 = a) :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _a ∈ S, p ^ 2 * m := sum_le_sum fun a _ => hentry a
      _ = #S * (p ^ 2 * m) := by rw [sum_const, smul_eq_mul]
      _ ≤ (2 * T - 1) * (T - 1) * (p ^ 2 * m) :=
          Nat.mul_le_mul_right _ (card_rationalHeight_lt_le_slopes hT1)
  have h2 : 2 * #(univ.filter fun k : SL₃ => matrixHeight p 3 k < T) ≤ Fintype.card SL₃ := by
    rw [card_specialLinear_eq, ← hm]
    calc 2 * #(univ.filter fun k : SL₃ => matrixHeight p 3 k < T)
        ≤ 2 * ((2 * T - 1) * (T - 1) * (p ^ 2 * m)) := Nat.mul_le_mul_left 2 hlt
      _ = 2 * (2 * T - 1) * (T - 1) * p ^ 2 * m := by ring
      _ ≤ (p ^ 3 - 1) * m := Nat.mul_le_mul_right m (Nat.le_sub_one_of_lt hT)
  have hcompl : #(univ.filter fun k : SL₃ => T ≤ matrixHeight p 3 k) +
      #(univ.filter fun k : SL₃ => matrixHeight p 3 k < T) = Fintype.card SL₃ := by
    have h : #(univ.filter fun k : SL₃ => T ≤ matrixHeight p 3 k) +
        #(univ.filter fun k : SL₃ => ¬ T ≤ matrixHeight p 3 k) = #(univ : Finset SL₃) :=
      card_filter_add_card_filter_not _
    have e : #(univ.filter fun k : SL₃ => ¬ T ≤ matrixHeight p 3 k) =
        #(univ.filter fun k : SL₃ => matrixHeight p 3 k < T) :=
      congrArg card (filter_congr fun k _ => not_le)
    rw [e, card_univ] at h
    exact h
  omega

theorem cor_inner_product_mean_six {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : SL₃ → E) (E0 : ℝ) (hedge : ∀ g i j, ‖F (g * elementary i j 1) - F g‖ ≤ E0) :
    (∑ g, ∑ h, ‖F g - F h‖ ^ 2) / (Fintype.card SL₃ : ℝ) ^ 2 ≤ 600000000 * E0 ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card SL₃ := Nat.cast_pos.2 Fintype.card_pos
  have hrow : ∀ (x : ℝ) (i : Fin 3), ∑ j : Fin 3, (if i = j then 0 else x) = 2 * x := by
    intro x i
    rw [← sum_erase_add _ _ (mem_univ i), ite_eq_left rfl, add_zero]
    have hc : ∑ j ∈ univ.erase i, (if i = j then (0 : ℝ) else x) = ∑ _j ∈ univ.erase i, x :=
      sum_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj).symm
    rw [hc, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hsix : ∀ x : ℝ, ∑ i : Fin 3, ∑ j : Fin 3, (if i = j then 0 else x) = 6 * x := by
    intro x
    simp only [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hE : ∑ i : Fin 3, ∑ j : Fin 3, ∑ g : SL₃, ‖F (g * elementary i j 1) - F g‖ ^ 2 ≤
      6 * ((Fintype.card SL₃ : ℝ) * E0 ^ 2) := by
    calc _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
          (if i = j then 0 else (Fintype.card SL₃ : ℝ) * E0 ^ 2) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          split_ifs with hij
          · rw [hij]
            simp only [elementary_self, mul_one, sub_self, norm_zero]
            simp
          · calc ∑ g : SL₃, ‖F (g * elementary i j 1) - F g‖ ^ 2 ≤ ∑ _g : SL₃, E0 ^ 2 :=
                  sum_le_sum fun g _ => pow_le_pow_left₀ (norm_nonneg _) (hedge g i j) 2
              _ = (Fintype.card SL₃ : ℝ) * E0 ^ 2 := by
                  rw [sum_const, card_univ, nsmul_eq_mul]
      _ = 6 * ((Fintype.card SL₃ : ℝ) * E0 ^ 2) := hsix _
  rw [div_le_iff₀ (pow_pos hN 2)]
  calc ∑ g, ∑ h, ‖F g - F h‖ ^ 2
      ≤ 100000000 * Fintype.card SL₃ *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ g, ‖F (g * elementary i j 1) - F g‖ ^ 2 :=
        sum_sum_norm_sub_sq_le F
    _ ≤ 100000000 * Fintype.card SL₃ * (6 * ((Fintype.card SL₃ : ℝ) * E0 ^ 2)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = 600000000 * E0 ^ 2 * (Fintype.card SL₃ : ℝ) ^ 2 := by ring

theorem cor_orbit_mean_relaxed : B0039.NoHadamardExpanders → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime], ∃ (X : B0039.HadamardSpace)
      (ρ : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) →* (X ≃ᵢ X)) (o : X),
      Function.Injective (fun g => ρ g o) ∧
      (∀ g, c * Real.log (matrixHeight p 3 g) - C ≤ dist o (ρ g o) ^ 2 ∧
        dist o (ρ g o) ^ 2 ≤ C * (1 + Real.log (matrixHeight p 3 g))) ∧
      (∀ i j : Fin 3, dist o (ρ (elementary i j 1) o) ^ 2 ≤ C) ∧
      ∀ T : ℕ, 1 ≤ T → 2 * (2 * T - 1) * (T - 1) * p ^ 2 < p ^ 3 →
        (c * Real.log T - C) / 2 ≤
          (∑ g, ∑ h, dist (ρ g o) (ρ h o) ^ 2) /
            (Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : ℝ) ^ 2 := by
  intro hH
  obtain ⟨c, C, hc, hC, hall⟩ := thm_height.2 hH 3 (by norm_num)
  refine ⟨c, C, hc, hC, fun p _ => ?_⟩
  obtain ⟨X, ρ, o, hinj, hb⟩ := hall p
  refine ⟨X, ρ, o, hinj, hb, fun i j => ?_, fun T hT1 hT => ?_⟩
  · have hle := (hb (elementary i j 1)).2
    have hh : Real.log (matrixHeight p 3 (elementary i j 1)) ≤ 0 :=
      Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast matrixHeight_elementary_le i j)
    have h1 := mul_le_mul_of_nonneg_left hh hC.le
    nlinarith
  · have hiso : ∀ g h : Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
        dist (ρ g o) (ρ h o) = dist o (ρ (g⁻¹ * h) o) := by
      intro g h
      have e : ρ h o = ρ g (ρ (g⁻¹ * h) o) := by
        rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
      rw [e, (ρ g).dist_eq]
    have hsum : ∀ g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
        ∑ h, dist (ρ g o) (ρ h o) ^ 2 = ∑ k, dist o (ρ k o) ^ 2 := by
      intro g
      simp only [hiso g]
      exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) fun k => dist o (ρ k o) ^ 2
    have hN : (0 : ℝ) < Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :=
      Nat.cast_pos.2 Fintype.card_pos
    have hdiv : ∀ x : ℝ, (Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : ℝ) * x /
        (Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : ℝ) ^ 2 =
          x / Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) := fun x => by
      rw [pow_two, mul_div_mul_left _ _ hN.ne']
    rw [sum_congr rfl fun g _ => hsum g, sum_const, card_univ, nsmul_eq_mul, hdiv,
      le_div_iff₀ hN]
    have hgood := card_le_two_mul_card_height_ge_of_lt (p := p) hT1 hT
    have hgood' : (Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : ℝ) ≤
        2 * (#(univ.filter fun k : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) =>
          T ≤ matrixHeight p 3 k) : ℝ) := by exact_mod_cast hgood
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
    have hterm : ∀ k ∈ univ.filter fun k : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) =>
        T ≤ matrixHeight p 3 k, c * Real.log T - C ≤ dist o (ρ k o) ^ 2 := by
      intro k hk
      have hlog : Real.log T ≤ Real.log (matrixHeight p 3 k) :=
        Real.log_le_log hT0 (by exact_mod_cast (mem_filter.1 hk).2)
      have h1 := (hb k).1
      have h2 := mul_le_mul_of_nonneg_left hlog hc.le
      linarith
    have hS1 : (#(univ.filter fun k : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) =>
        T ≤ matrixHeight p 3 k) : ℝ) * (c * Real.log T - C) ≤
          ∑ k ∈ univ.filter (fun k : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) =>
            T ≤ matrixHeight p 3 k), dist o (ρ k o) ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum hterm
    have hS2 : ∑ k ∈ univ.filter (fun k : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) =>
        T ≤ matrixHeight p 3 k), dist o (ρ k o) ^ 2 ≤ ∑ k, dist o (ρ k o) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hS0 : 0 ≤ ∑ k, dist o (ρ k o) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rcases le_or_gt (c * Real.log T - C) 0 with ha | ha
    · have h0 := mul_nonneg (neg_nonneg.2 ha) hN.le
      nlinarith
    · have h0 := mul_le_mul_of_nonneg_left hgood' ha.le
      nlinarith

end

end P0028Entropy
