module

public import P0028Entropy.Theorems

@[expose] public section

namespace P0028Entropy

open Finset B0116

noncomputable section

section Orbit

variable {p : ℕ} [hp : Fact p.Prime]

local notation "SL₃" => Matrix.SpecialLinearGroup (Fin 3) (ZMod p)

theorem card_le_two_mul_card_height_ge {T : ℕ} (hT : 6 * (2 * T + 1) ^ 2 ≤ p) :
    Fintype.card SL₃ ≤ 2 * #(univ.filter fun k : SL₃ => T ≤ matrixHeight p 3 k) := by
  obtain ⟨good, hgood⟩ : ∃ m, #(univ.filter fun k : SL₃ => T ≤ matrixHeight p 3 k) = m :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ m, #(univ.filter fun k : SL₃ => matrixHeight p 3 k < T) = m := ⟨_, rfl⟩
  have hcount := card_matrixHeight_lt_le (p := p) T
  rw [hc] at hcount
  have hc2 : 2 * c ≤ Fintype.card SL₃ := by
    have h1 : p * (2 * c) ≤ p * Fintype.card SL₃ := by
      calc p * (2 * c) = 2 * (p * c) := by ring
        _ ≤ 2 * (3 * (2 * T + 1) ^ 2 * Fintype.card SL₃) := Nat.mul_le_mul_left 2 hcount
        _ = 6 * (2 * T + 1) ^ 2 * Fintype.card SL₃ := by ring
        _ ≤ p * Fintype.card SL₃ := Nat.mul_le_mul_right _ hT
    exact Nat.le_of_mul_le_mul_left h1 hp.out.pos
  have hcompl : good + c = Fintype.card SL₃ := by
    have h : #(univ.filter fun k : SL₃ => T ≤ matrixHeight p 3 k) +
        #(univ.filter fun k : SL₃ => ¬ T ≤ matrixHeight p 3 k) = #(univ : Finset SL₃) :=
      card_filter_add_card_filter_not _
    have e : #(univ.filter fun k : SL₃ => ¬ T ≤ matrixHeight p 3 k) = c := by
      rw [← hc]
      exact congrArg card (filter_congr fun k _ => not_le)
    rw [hgood, e, card_univ] at h
    exact h
  rw [hgood]
  omega

theorem cor_orbit_mean : B0039.NoHadamardExpanders → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime], ∃ (X : B0039.HadamardSpace)
      (ρ : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) →* (X ≃ᵢ X)) (o : X),
      Function.Injective (fun g => ρ g o) ∧
      (∀ g, c * Real.log (matrixHeight p 3 g) - C ≤ dist o (ρ g o) ^ 2 ∧
        dist o (ρ g o) ^ 2 ≤ C * (1 + Real.log (matrixHeight p 3 g))) ∧
      (∀ i j : Fin 3, dist o (ρ (elementary i j 1) o) ^ 2 ≤ C) ∧
      ∀ T : ℕ, 1 ≤ T → 6 * (2 * T + 1) ^ 2 ≤ p →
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
    have hgood := card_le_two_mul_card_height_ge (p := p) hT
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

theorem cor_inner_product_mean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : SL₃ → E) (E0 : ℝ) (hedge : ∀ g i j, ‖F (g * elementary i j 1) - F g‖ ≤ E0) :
    (∑ g, ∑ h, ‖F g - F h‖ ^ 2) / (Fintype.card SL₃ : ℝ) ^ 2 ≤ 900000000 * E0 ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card SL₃ := Nat.cast_pos.2 Fintype.card_pos
  have hE : ∑ i : Fin 3, ∑ j : Fin 3, ∑ g : SL₃, ‖F (g * elementary i j 1) - F g‖ ^ 2 ≤
      9 * (Fintype.card SL₃ : ℝ) * E0 ^ 2 := by
    calc _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _g : SL₃, E0 ^ 2 :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun g _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hedge g i j) 2
      _ = 9 * (Fintype.card SL₃ : ℝ) * E0 ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
          ring
  rw [div_le_iff₀ (pow_pos hN 2)]
  calc ∑ g, ∑ h, ‖F g - F h‖ ^ 2
      ≤ 100000000 * Fintype.card SL₃ *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ g, ‖F (g * elementary i j 1) - F g‖ ^ 2 :=
        sum_sum_norm_sub_sq_le F
    _ ≤ 100000000 * Fintype.card SL₃ * (9 * (Fintype.card SL₃ : ℝ) * E0 ^ 2) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = 900000000 * E0 ^ 2 * (Fintype.card SL₃ : ℝ) ^ 2 := by ring

end Orbit

def intElementary (i j : Fin 3) (t : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun a b => if a = b then 1 else if a = i ∧ b = j then t else 0

def unitSign (s : Bool) : ℤ := if s then 1 else -1

def intWord (l : List (Fin 3 × Fin 3 × Bool)) : Matrix (Fin 3) (Fin 3) ℤ :=
  (l.map fun e => intElementary e.1 e.2.1 (unitSign e.2.2)).prod

theorem intWord_cons (e : Fin 3 × Fin 3 × Bool) (l : List (Fin 3 × Fin 3 × Bool)) :
    intWord (e :: l) = intElementary e.1 e.2.1 (unitSign e.2.2) * intWord l := by
  simp only [intWord, List.map_cons, List.prod_cons]

theorem abs_intElementary_le (i j : Fin 3) (s : Bool) (a c : Fin 3) :
    |intElementary i j (unitSign s) a c| ≤
      (if a = c then 1 else 0) + (if c = j then 1 else 0) := by
  simp only [intElementary, Matrix.of_apply, unitSign]
  split_ifs <;> simp_all

theorem abs_intWord_apply_le (l : List (Fin 3 × Fin 3 × Bool)) :
    ∀ a b, |intWord l a b| ≤ 2 ^ l.length := by
  induction l with
  | nil =>
    intro a b
    simp only [intWord, List.map_nil, List.prod_nil, List.length_nil, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | cons e l ih =>
    intro a b
    rw [intWord_cons, Matrix.mul_apply, List.length_cons, pow_succ]
    calc |∑ c, intElementary e.1 e.2.1 (unitSign e.2.2) a c * intWord l c b|
        ≤ ∑ c, |intElementary e.1 e.2.1 (unitSign e.2.2) a c| * |intWord l c b| :=
          (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun c _ => abs_mul _ _)
      _ ≤ ∑ c, ((if a = c then (1 : ℤ) else 0) + (if c = e.2.1 then 1 else 0)) *
            2 ^ l.length :=
          sum_le_sum fun c _ => mul_le_mul (abs_intElementary_le _ _ _ _ _) (ih c b)
            (abs_nonneg _) (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
      _ = 2 ^ l.length * 2 := by
          rw [← sum_mul, sum_add_distrib, sum_ite_eq, sum_ite_eq']
          simp only [mem_univ, ↓reduceIte]
          ring

section Diagonal

variable {p : ℕ} [hp : Fact p.Prime]

local notation "SL₃" => Matrix.SpecialLinearGroup (Fin 3) (ZMod p)

theorem two_ne_zero_of_ne_two (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h')

def diagElem (a : ZMod p) (ha : a ≠ 0) : SL₃ :=
  ⟨Matrix.diagonal ![a, a⁻¹, 1], by simp [Matrix.det_diagonal, Fin.prod_univ_three, ha]⟩

theorem diagElem_mul_inv (a : ZMod p) (ha : a ≠ 0) :
    diagElem a ha * diagElem a⁻¹ (inv_ne_zero ha) = 1 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
  show (Matrix.diagonal ![a, a⁻¹, 1] * Matrix.diagonal ![a⁻¹, a⁻¹⁻¹, 1]) i j =
    (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) i j
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    fin_cases i <;> simp [ha]
  · rfl

theorem rationalHeight_diagElem_le {B : ℕ} (hB : 1 ≤ B) (b : ZMod p) (hb0 : b ≠ 0)
    (h1 : rationalHeight p b ≤ B) (h2 : rationalHeight p b⁻¹ ≤ B) (i j : Fin 3) :
    rationalHeight p (((diagElem b hb0 : SL₃) : Matrix (Fin 3) (Fin 3) (ZMod p)) i j) ≤ B := by
  show rationalHeight p (Matrix.diagonal ![b, b⁻¹, 1] i j) ≤ B
  rw [Matrix.diagonal_apply]
  split_ifs
  · fin_cases i
    · simpa using h1
    · simpa using h2
    · simpa using (rationalHeight_le_one_of_mem (p := p) 1 (Or.inr (Or.inl rfl))).trans hB
  · exact (rationalHeight_le_one_of_mem (p := p) 0 (Or.inl rfl)).trans hB

theorem matrixHeight_diagElem_le {B : ℕ} (hB : 1 ≤ B) (a : ZMod p) (ha : a ≠ 0)
    (h1 : rationalHeight p a ≤ B) (h2 : rationalHeight p a⁻¹ ≤ B) :
    matrixHeight p 3 (diagElem a ha) ≤ B := by
  have hinv : (diagElem a ha)⁻¹ = diagElem a⁻¹ (inv_ne_zero ha) :=
    inv_eq_of_mul_eq_one_right (diagElem_mul_inv a ha)
  unfold matrixHeight
  refine Finset.sup_le fun ij _ => max_le (rationalHeight_diagElem_le hB a ha h1 h2 _ _) ?_
  rw [hinv]
  exact rationalHeight_diagElem_le hB a⁻¹ (inv_ne_zero ha) h2 (by rwa [inv_inv]) _ _

def halfDiagonal (hp2 : p ≠ 2) : SL₃ := diagElem 2 (two_ne_zero_of_ne_two hp2)

def UnitWordLengthLE (k : ℕ) (g : SL₃) : Prop :=
  ∃ l : List (Fin 3 × Fin 3 × Bool), l.length ≤ k ∧
    (l.map fun e => elementary e.1 e.2.1 (if e.2.2 then (1 : ZMod p) else -1)).prod = g

theorem map_intWord (l : List (Fin 3 × Fin 3 × Bool)) :
    (intWord l).map (Int.castRingHom (ZMod p)) =
      (((l.map fun e => elementary e.1 e.2.1 (if e.2.2 then (1 : ZMod p) else -1)).prod :
        SL₃) : Matrix (Fin 3) (Fin 3) (ZMod p)) := by
  induction l with
  | nil =>
    ext a b
    simp only [intWord, List.map_nil, List.prod_nil, Matrix.map_apply, Matrix.one_apply,
      Matrix.SpecialLinearGroup.coe_one]
    split_ifs <;> simp
  | cons e l ih =>
    rw [intWord_cons, Matrix.map_mul, ih, List.map_cons, List.prod_cons,
      Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    ext a b
    simp only [Matrix.map_apply, intElementary, Matrix.of_apply, elementary_apply, unitSign]
    split_ifs <;> simp

theorem not_unitWordLengthLE_halfDiagonal (hp2 : p ≠ 2) {N : ℕ} (hN : 2 ^ (N + 1) + 1 < p) :
    ¬ UnitWordLengthLE N (halfDiagonal hp2) := by
  rintro ⟨l, hl, hprod⟩
  have h2 := two_ne_zero_of_ne_two hp2
  have hmap := map_intWord (p := p) l
  rw [hprod] at hmap
  have h11 := congrFun (congrFun hmap 1) 1
  have hD : ((halfDiagonal hp2 : SL₃) : Matrix (Fin 3) (Fin 3) (ZMod p)) 1 1 = 2⁻¹ := by
    show Matrix.diagonal ![(2 : ZMod p), 2⁻¹, 1] 1 1 = 2⁻¹
    simp
  rw [hD, Matrix.map_apply, eq_intCast] at h11
  have hb := abs_intWord_apply_le l 1 1
  generalize intWord l 1 1 = a at h11 hb
  have hz : ((2 * a - 1 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [h11, mul_inv_cancel₀ h2, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have hne : 2 * a - 1 ≠ 0 := by omega
  have hle := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hz)
  have hb' : (2 : ℤ) ^ l.length ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hl
  have hcast : ((2 ^ (N + 1) + 1 : ℕ) : ℤ) < p := by exact_mod_cast hN
  push_cast at hcast
  rw [pow_succ] at hcast
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have h3 : |2 * a - 1| ≤ 2 * 2 ^ N + 1 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

theorem cor_bounded_height_unbounded_length (hp2 : p ≠ 2) :
    ((halfDiagonal hp2 : SL₃) : Matrix (Fin 3) (Fin 3) (ZMod p)) =
        Matrix.diagonal ![2, 2⁻¹, 1] ∧
      matrixHeight p 3 (halfDiagonal hp2) ≤ 2 ∧ ElementaryWordLengthLE 10 (halfDiagonal hp2) ∧
        ∀ N : ℕ, 2 ^ (N + 1) + 1 < p → ¬ UnitWordLengthLE N (halfDiagonal hp2) := by
  have h2 := two_ne_zero_of_ne_two hp2
  have ha : rationalHeight p 2 ≤ 2 :=
    (rationalHeight_le (u := 2) (v := 1) (by simp) (by simp)).trans (by norm_num)
  have hb : rationalHeight p 2⁻¹ ≤ 2 :=
    (rationalHeight_le (u := 1) (v := 2) (by exact_mod_cast h2)
      (by push_cast; exact (inv_mul_cancel₀ h2).symm)).trans (by norm_num)
  exact ⟨rfl, matrixHeight_diagElem_le (by norm_num) 2 h2 ha hb, wordLength_le_ten _,
    fun N hN => not_unitWordLengthLE_halfDiagonal hp2 hN⟩

end Diagonal

end

end P0028Entropy
