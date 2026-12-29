module

public import P0044.Theorems

@[expose] public section

namespace P0044

open B0107 Finset

theorem cor_fibre_card {k : ℕ} {A : Type*} (E : Message k (ZMod 2) → A) (hE : Decodable E)
    (a : A) :
    (Nat.card {z : Message k (ZMod 2) // E z = a} : ℝ) ≤
      2 ^ ((2 * k + 1) * 2 ^ (2 * k + 1)) * (2 * k + 1) / (2 ^ (k + 1) + (2 * k + 1)) := by
  classical
  set c : ℝ := 2 ^ Fintype.card (Point k) * ((2 * k + 1) * 2 ^ k) with hc
  have h := card_mul_le_of_independent
    (fun τ : Point k × (Point k → ZMod 2) => Function.uncurry (kernelVector τ.1 τ.2)) c
    (by rw [hc]; positivity) (fun ℓ _ => spectrum_lower_bound ℓ)
    (univ.filter fun w : Point k × Coordinate k → ZMod 2 => E (Function.curry w) = a) (by
      intro w hw τ hτ
      simp only [mem_filter, mem_univ, true_and] at hw hτ
      have hcurry : Function.curry (w + Function.uncurry (kernelVector τ.1 τ.2)) =
          Function.curry w + kernelVector τ.1 τ.2 := rfl
      rw [hcurry] at hτ
      exact encoder_add_step_ne E hE (Function.curry w) τ.1 τ.2 (hτ.trans hw.symm))
  have hI : Nat.card {z : Message k (ZMod 2) // E z = a} =
      (univ.filter fun w : Point k × Coordinate k → ZMod 2 => E (Function.curry w) = a).card := by
    rw [Nat.card_congr (Equiv.subtypeEquiv (p := fun z : Message k (ZMod 2) => E z = a)
      (q := fun w : Point k × Coordinate k → ZMod 2 => E (Function.curry w) = a)
      (Equiv.curry _ _ _).symm fun z => by simp)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hm : (Fintype.card (Point k) : ℝ) = 2 ^ k * 2 ^ (k + 1) := by
    simp only [Fintype.card_fun, ZMod.card]
    push_cast
    rw [← pow_add]
    congr 1
    ring
  have hT : (Fintype.card (Point k × (Point k → ZMod 2)) : ℝ) =
      2 ^ k * 2 ^ (k + 1) * 2 ^ Fintype.card (Point k) := by
    rw [Fintype.card_prod, Fintype.card_fun (α := Point k) (β := ZMod 2), ZMod.card 2]
    push_cast
    rw [hm]
  have hN : Fintype.card (Point k × Coordinate k) = (2 * k + 1) * 2 ^ (2 * k + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    ring
  rw [hT, hN, hc] at h
  rw [hI]
  set I : ℝ := ((univ.filter fun w : Point k × Coordinate k → ZMod 2 =>
    E (Function.curry w) = a).card : ℝ)
  set N : ℝ := (2 : ℝ) ^ ((2 * k + 1) * 2 ^ (2 * k + 1))
  have hQ : (0 : ℝ) < 2 ^ Fintype.card (Point k) * 2 ^ k := by positivity
  have key : (2 ^ Fintype.card (Point k) * 2 ^ k) * (I * (2 ^ (k + 1) + (2 * k + 1))) ≤
      (2 ^ Fintype.card (Point k) * 2 ^ k) * (N * (2 * k + 1)) := by
    linarith
  have h1 := le_of_mul_le_mul_left key hQ
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem row_sum_eq {k : ℕ} (ξ : Point k × Coordinate k → ZMod 2) (y : Point k) :
    ∏ x, ∑ c : ZMod 2, signCharacter ((if x = y then 1 else c) * rowValue ξ y x) =
      2 ^ Fintype.card (Point k) *
        ((if y ∈ univ.filter (fun y => ∀ x, rowValue ξ y x = 0) then 1 else 0) -
          (if y ∈ indicatorRows ξ then 1 else 0)) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  by_cases hall : ∀ x, x ≠ y → rowValue ξ y x = 0
  · have hf : ∀ x, ∑ c : ZMod 2, signCharacter ((if x = y then 1 else c) * rowValue ξ y x) =
        2 * (if x = y then signCharacter (rowValue ξ y y) else 1) := by
      intro x
      rw [sum_zmod_two]
      by_cases hxy : x = y
      · rw [ite_eq_left hxy, ite_eq_left hxy, ite_eq_left hxy, one_mul, hxy]
        ring
      · norm_num [hxy, hall x hxy, signCharacter]
    rw [prod_congr rfl fun x _ => hf x]
    simp only [prod_mul_distrib, prod_const, card_univ, prod_ite_eq', mem_univ, ↓reduceIte]
    rcases zmod_two_eq_zero_or_one (rowValue ξ y y) with h | h
    · have hZ : y ∈ univ.filter (fun y => ∀ x, rowValue ξ y x = 0) := by
        simp only [mem_filter, mem_univ, true_and]
        intro x
        by_cases hxy : x = y
        · rw [hxy]
          exact h
        · exact hall x hxy
      have hI : y ∉ indicatorRows ξ := by
        intro hy
        have h1 := (mem_filter.1 hy).2.1
        rw [h] at h1
        exact h10 h1.symm
      rw [ite_eq_left hZ, ite_eq_right hI, h]
      norm_num [signCharacter]
    · have hZ : y ∉ univ.filter (fun y => ∀ x, rowValue ξ y x = 0) := by
        intro hy
        have h0 := (mem_filter.1 hy).2 y
        rw [h] at h0
        exact h10 h0
      have hI : y ∈ indicatorRows ξ := by
        simp only [indicatorRows, mem_filter, mem_univ, true_and]
        exact ⟨h, hall⟩
      rw [ite_eq_right hZ, ite_eq_left hI, h]
      norm_num [signCharacter, h10]
  · obtain ⟨x, hx'⟩ := not_forall.1 hall
    obtain ⟨hxy, hx⟩ := not_imp.1 hx'
    have hx1 := zmod_two_eq_one_of_ne_zero hx
    have hZ : y ∉ univ.filter (fun y => ∀ x, rowValue ξ y x = 0) := fun hy =>
      hx ((mem_filter.1 hy).2 x)
    have hI : y ∉ indicatorRows ξ := fun hy => hx ((mem_filter.1 hy).2.2 x hxy)
    have hx0 : ∑ c : ZMod 2, signCharacter ((if x = y then 1 else c) * rowValue ξ y x) = 0 := by
      rw [sum_zmod_two]
      norm_num [hxy, hx1, signCharacter, h10]
    rw [prod_eq_zero (mem_univ x) hx0, ite_eq_right hZ, ite_eq_right hI, sub_self, mul_zero]

theorem spectrum_eq {k : ℕ} (ξ : Point k × Coordinate k → ZMod 2) :
    ∑ y, ∑ ε : Point k → ZMod 2, character ξ (Function.uncurry (kernelVector y ε)) =
      2 ^ Fintype.card (Point k) *
        (((univ.filter fun y => ∀ x, rowValue ξ y x = 0).card : ℝ) - (indicatorRows ξ).card) := by
  have hcard : ∀ s : Finset (Point k), ∑ y, (if y ∈ s then (1 : ℝ) else 0) = s.card := by
    intro s
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  rw [sum_congr rfl fun y _ => (sum_character_step ξ y).trans (row_sum_eq ξ y), ← mul_sum,
    sum_sub_distrib, hcard, hcard]

end P0044
