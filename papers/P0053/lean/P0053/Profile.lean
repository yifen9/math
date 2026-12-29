module

public import P0053.Theorems

@[expose] public section

namespace P0053

open Finset Real B0167 B0167.Statements
open B0118 (IsWeight)

noncomputable section

variable {n s : ℕ}

theorem two_le_of_counts {k : Fin s → ℕ} (hs : 2 ≤ s) (hk1 : ∀ a, 1 ≤ k a)
    (hk : ∑ a, k a = n) : 2 ≤ n := by
  have h : ∑ _a : Fin s, (1 : ℕ) ≤ ∑ a, k a := Finset.sum_le_sum fun a _ => hk1 a
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [hk] at h
  omega

theorem inverse_of_products {R ρ a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ)
    (h1 : R * ρ ≤ a) (h2 : 1 ≤ b * R * ρ) :
    0 < R ∧ 0 < ρ ∧ R / a ≤ 1 / ρ ∧ 1 / ρ ≤ b * R := by
  have hRρ : 0 < R * ρ := by
    by_contra hneg
    have hneg' := not_lt.1 hneg
    nlinarith [mul_le_mul_of_nonneg_left hneg' hb.le]
  have hρpos : 0 < ρ := lt_of_le_of_ne hρ fun h => by
    rw [← h, mul_zero] at hRρ
    exact lt_irrefl _ hRρ
  have hR : 0 < R := by
    by_contra hneg
    have hneg' := not_lt.1 hneg
    nlinarith
  refine ⟨hR, hρpos, ?_, ?_⟩
  · rw [div_le_div_iff₀ ha hρpos]
    linarith
  · rw [div_le_iff₀ hρpos]
    linarith

theorem le_of_products {R ρ ρ' a b : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (h1 : R * ρ ≤ a)
    (h2 : 1 ≤ b * R * ρ') : ρ ≤ a * b * ρ' := by
  have h : R * ρ ≤ R * (a * b * ρ') := by
    nlinarith [mul_le_mul_of_nonneg_left h2 ha]
  exact le_of_mul_le_mul_left h hR

theorem exchangeConstant_nonneg_of_field {k : Fin s → ℕ} {K : ℝ} {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : IsWeight w) {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) :
    0 ≤ exchangeConstant k A w :=
  exchangeConstant_nonneg hw.2.2 fun x a => lt_of_lt_of_le one_pos (hA x a).1

theorem cor_inverse_form (K : ℝ) (hK : 1 ≤ K) (n s : ℕ) (k : Fin s → ℕ) (hs : 2 ≤ s)
    (hk1 : ∀ a, 1 ≤ k a) (hk : ∑ a, k a = n) (w : Matrix (Fin n) (Fin n) ℝ) (hw : IsWeight w)
    (hc : IsConnectedWeight w) (A : Fin n → Fin s → ℝ) (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) :
    0 < truncatedProfile w (minCount k) ∧ 0 < exchangeConstant k A w ∧
      truncatedProfile w (minCount k) / max (98304 * K ^ 4) (16384 * K ^ 12) ≤
        1 / exchangeConstant k A w ∧
      1 / exchangeConstant k A w ≤
        10 ^ 21 * (511200 : ℝ) ^ ⌈256 * K ^ 6 * log K⌉₊ * truncatedProfile w (minCount k) := by
  obtain ⟨h1, h2⟩ := thm_bounded_field K hK n s k hs hk1 hk w hw hc A hA
  have ha : (0 : ℝ) < max (98304 * K ^ 4) (16384 * K ^ 12) :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hb : (0 : ℝ) < 10 ^ 21 * (511200 : ℝ) ^ ⌈256 * K ^ 6 * log K⌉₊ := by positivity
  exact inverse_of_products ha hb (exchangeConstant_nonneg_of_field hw hA) h1 h2

theorem cor_unit_field (n s : ℕ) (k : Fin s → ℕ) (hs : 2 ≤ s) (hk1 : ∀ a, 1 ≤ k a)
    (hk : ∑ a, k a = n) (w : Matrix (Fin n) (Fin n) ℝ) (hw : IsWeight w)
    (hc : IsConnectedWeight w) :
    0 < truncatedProfile w (minCount k) ∧ 0 < exchangeConstant k (fun _ _ => 1) w ∧
      truncatedProfile w (minCount k) / 98304 ≤ 1 / exchangeConstant k (fun _ _ => 1) w ∧
      1 / exchangeConstant k (fun _ _ => 1) w ≤ 10 ^ 21 * truncatedProfile w (minCount k) := by
  obtain ⟨h1, h2⟩ := exclusion_truncated_profile n s k hs hk1 hk w hw hc
  exact inverse_of_products (by norm_num) (by norm_num)
    (exchangeConstant_nonneg_of_field (K := 1) hw fun _ _ => ⟨le_rfl, le_rfl⟩) h1 h2

theorem minCount_two (r m : ℕ) : minCount ![r, m] = min r m := by
  unfold minCount
  refine le_antisymm (le_min (ciInf_le (OrderBot.bddBelow _) 0)
    (ciInf_le (OrderBot.bddBelow _) 1))
    (le_ciInf (Fin.forall_fin_two.2 ⟨min_le_left _ _, min_le_right _ _⟩))

theorem cor_two_colour (n r : ℕ) (hr : 1 ≤ r) (hrn : r < n) (w : Matrix (Fin n) (Fin n) ℝ)
    (hw : IsWeight w) (hc : IsConnectedWeight w) :
    0 < truncatedProfile w (min r (n - r)) ∧ 0 < exchangeConstant ![r, n - r] (fun _ _ => 1) w ∧
      truncatedProfile w (min r (n - r)) / 98304 ≤
        1 / exchangeConstant ![r, n - r] (fun _ _ => 1) w ∧
      1 / exchangeConstant ![r, n - r] (fun _ _ => 1) w ≤
        10 ^ 21 * truncatedProfile w (min r (n - r)) := by
  have hk1 : ∀ a, 1 ≤ ![r, n - r] a :=
    Fin.forall_fin_two.2 ⟨hr, show 1 ≤ n - r by omega⟩
  have hk : ∑ a, ![r, n - r] a = n := by
    rw [Fin.sum_univ_two]
    show r + (n - r) = n
    omega
  have h := cor_unit_field n 2 ![r, n - r] le_rfl hk1 hk w hw hc
  rwa [minCount_two] at h

theorem cor_same_minimum (K : ℝ) (hK : 1 ≤ K) (n s s' : ℕ) (k : Fin s → ℕ) (k' : Fin s' → ℕ)
    (hs : 2 ≤ s) (hs' : 2 ≤ s') (hk1 : ∀ a, 1 ≤ k a) (hk1' : ∀ a, 1 ≤ k' a)
    (hk : ∑ a, k a = n) (hk' : ∑ a, k' a = n) (hm : minCount k = minCount k')
    (w : Matrix (Fin n) (Fin n) ℝ) (hw : IsWeight w) (hc : IsConnectedWeight w)
    (A : Fin n → Fin s → ℝ) (A' : Fin n → Fin s' → ℝ) (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K)
    (hA' : ∀ x a, 1 ≤ A' x a ∧ A' x a ≤ K) :
    exchangeConstant k A w ≤ max (98304 * K ^ 4) (16384 * K ^ 12) *
        (10 ^ 21 * (511200 : ℝ) ^ ⌈256 * K ^ 6 * log K⌉₊) * exchangeConstant k' A' w ∧
      exchangeConstant k' A' w ≤ max (98304 * K ^ 4) (16384 * K ^ 12) *
        (10 ^ 21 * (511200 : ℝ) ^ ⌈256 * K ^ 6 * log K⌉₊) * exchangeConstant k A w := by
  obtain ⟨h1, h2⟩ := thm_bounded_field K hK n s k hs hk1 hk w hw hc A hA
  obtain ⟨h1', h2'⟩ := thm_bounded_field K hK n s' k' hs' hk1' hk' w hw hc A' hA'
  rw [← hm] at h1' h2'
  have hR := (cor_inverse_form K hK n s k hs hk1 hk w hw hc A hA).1
  have ha : (0 : ℝ) ≤ max (98304 * K ^ 4) (16384 * K ^ 12) :=
    le_trans (by positivity) (le_max_left _ _)
  exact ⟨le_of_products hR ha h1 h2', le_of_products hR ha h1' h2⟩

theorem cor_change_to_unit_field (K : ℝ) (hK : 1 ≤ K) (n s : ℕ) (k : Fin s → ℕ) (hs : 2 ≤ s)
    (hk1 : ∀ a, 1 ≤ k a) (hk : ∑ a, k a = n) (w : Matrix (Fin n) (Fin n) ℝ) (hw : IsWeight w)
    (hc : IsConnectedWeight w) (A : Fin n → Fin s → ℝ) (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) :
    exchangeConstant k A w ≤
        max (98304 * K ^ 4) (16384 * K ^ 12) * 10 ^ 21 * exchangeConstant k (fun _ _ => 1) w ∧
      exchangeConstant k (fun _ _ => 1) w ≤
        98304 * (10 ^ 21 * (511200 : ℝ) ^ ⌈256 * K ^ 6 * log K⌉₊) * exchangeConstant k A w := by
  obtain ⟨h1, h2⟩ := thm_bounded_field K hK n s k hs hk1 hk w hw hc A hA
  obtain ⟨u1, u2⟩ := exclusion_truncated_profile n s k hs hk1 hk w hw hc
  have hR := (cor_inverse_form K hK n s k hs hk1 hk w hw hc A hA).1
  have ha : (0 : ℝ) ≤ max (98304 * K ^ 4) (16384 * K ^ 12) :=
    le_trans (by positivity) (le_max_left _ _)
  exact ⟨le_of_products hR ha h1 u2, le_of_products hR (by norm_num) u1 h2⟩

theorem ent_sq_le_truncatedProfile_one {w : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n)
    (hw : IsWeight w) (hc : IsConnectedWeight w) {g : Fin n → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => g x ^ 2) ≤
      142 * truncatedProfile w 1 * (edgeEnergy w g / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hp : ∀ _x : Fin n, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ => inv_nonneg.2 hn0.le
  have hp1 : ∑ _x : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn0.ne']
  have hgR : ∀ x, g x ^ 2 ≤ (n : ℝ) * l2Norm (fun _ : Fin n => (n : ℝ)⁻¹) g ^ 2 := by
    intro x
    rw [l2Norm_sq hp]
    have hs : ∑ y, g y ^ 2 = (n : ℝ) * ∑ y : Fin n, (n : ℝ)⁻¹ * g y ^ 2 := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
    calc g x ^ 2 ≤ ∑ y, g y ^ 2 :=
          Finset.single_le_sum (fun y _ => sq_nonneg (g y)) (Finset.mem_univ x)
      _ = _ := hs
  have h1 := ent_sq_le_truncatedEnergy (p := fun _ : Fin n => (n : ℝ)⁻¹) (g := g) hn1 hp hp1 hg
    hn1 hgR
  have hpl : posLog ((n : ℝ) / n) = 0 :=
    (posLog_eq_zero_iff _).2 (le_of_eq (by rw [div_self hn0.ne', abs_one]))
  rw [hpl, mul_zero, zero_mul, add_zero] at h1
  have h2 := truncatedEnergy_uniform_le_profile hw hc (k := 1) le_rfl (by omega) hg
  rw [Nat.cast_one, div_one] at h2
  linarith

theorem one_le_mul_truncatedProfile_one_mul {w : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n)
    (hw : IsWeight w) (hc : IsConnectedWeight w) :
    1 ≤ 142 * truncatedProfile w 1 * oneParticleConstant w := by
  have hR := truncatedProfile_one_pos hn hw hc
  have h : 1 / (142 * truncatedProfile w 1) ≤ oneParticleConstant w := by
    refine le_oneParticleConstant hn fun f hf => ?_
    have e : (fun x => f x ^ 2) = fun x => |f x| ^ 2 := funext fun x => (sq_abs _).symm
    have h1 := ent_sq_le_truncatedProfile_one hn hw hc (g := fun x => |f x|)
      fun x => abs_nonneg _
    have h2 := edgeEnergy_abs_le hw.2.2 f
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [le_div_iff₀ hf, one_div, inv_mul_le_iff₀ (mul_pos (by norm_num) hR)]
    rw [e]
    calc ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => |f x| ^ 2)
        ≤ 142 * truncatedProfile w 1 * (edgeEnergy w (fun x => |f x|) / n) := h1
      _ ≤ 142 * truncatedProfile w 1 * (edgeEnergy w f / n) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_pos (by norm_num) hR).le
          exact div_le_div_of_nonneg_right h2 hn0.le
  rw [div_le_iff₀ (mul_pos (by norm_num) hR)] at h
  calc (1 : ℝ) ≤ oneParticleConstant w * (142 * truncatedProfile w 1) := h
    _ = 142 * truncatedProfile w 1 * oneParticleConstant w := by ring

theorem cor_walk_profile (n : ℕ) (hn : 2 ≤ n) (w : Matrix (Fin n) (Fin n) ℝ) (hw : IsWeight w)
    (hc : IsConnectedWeight w) :
    1 / 142 ≤ truncatedProfile w 1 * oneParticleConstant w ∧
      truncatedProfile w 1 * oneParticleConstant w ≤ 1 := by
  have h1 := truncatedProfile_mul_oneParticleConstant_le_one hn hw hc
  have h2 := one_le_mul_truncatedProfile_one_mul hn hw hc
  refine ⟨?_, h1⟩
  linarith

theorem cor_singleton_colour (K : ℝ) (hK : 1 ≤ K) (n s : ℕ) (k : Fin s → ℕ) (hs : 2 ≤ s)
    (hk1 : ∀ a, 1 ≤ k a) (hk : ∑ a, k a = n) (hm : minCount k = 1)
    (w : Matrix (Fin n) (Fin n) ℝ) (hw : IsWeight w) (hc : IsConnectedWeight w)
    (A : Fin n → Fin s → ℝ) (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) :
    oneParticleConstant w / (10 ^ 21 * (511200 : ℝ) ^ ⌈256 * K ^ 6 * log K⌉₊) ≤
        exchangeConstant k A w ∧
      exchangeConstant k A w ≤
        142 * max (98304 * K ^ 4) (16384 * K ^ 12) * oneParticleConstant w := by
  have hn := two_le_of_counts hs hk1 hk
  obtain ⟨h1, h2⟩ := thm_bounded_field K hK n s k hs hk1 hk w hw hc A hA
  rw [hm] at h1 h2
  have hR := truncatedProfile_one_pos hn hw hc
  have w1 := truncatedProfile_mul_oneParticleConstant_le_one hn hw hc
  have w2 := one_le_mul_truncatedProfile_one_mul hn hw hc
  have hb : (0 : ℝ) < 10 ^ 21 * (511200 : ℝ) ^ ⌈256 * K ^ 6 * log K⌉₊ := by positivity
  have ha : (0 : ℝ) ≤ max (98304 * K ^ 4) (16384 * K ^ 12) :=
    le_trans (by positivity) (le_max_left _ _)
  have e1 := le_of_products hR zero_le_one w1 h2
  have e2 := le_of_products hR ha h1 w2
  refine ⟨?_, by linarith⟩
  rw [div_le_iff₀ hb]
  linarith

end

end P0053
