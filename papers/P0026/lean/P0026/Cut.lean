module

public import P0026.Defs

@[expose] public section

namespace P0026

open Finset B0056 B0056.Statements
open scoped BigOperators ComplexConjugate

noncomputable section

theorem cor_two_factor_at_norm (s m : ℕ) (hs : 2 ≤ s) (hm : 0 < m) (A B : Type)
    [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B] (hA : ∀ a : A, m • a = 0)
    (hB : Function.Injective (fun b : B => m • b)) (f : A × B → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1)
    (h0 : 0 < gowersNorm s f) :
    ∃ (u : A → ℂ) (v : B → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
      gowersNorm s f ^ twoFactorExponent s m ≤ ‖𝔼 z : A × B, f z * u z.1 * v z.2‖ ∧
      ∀ δ : ℝ, 0 < δ → δ < gowersNorm s f →
        δ ^ twoFactorExponent s m < ‖𝔼 z : A × B, f z * u z.1 * v z.2‖ := by
  obtain ⟨u, v, hu, hv, h⟩ := thm_two_factor s m hs hm A B hA hB f hf _ h0 le_rfl
  exact ⟨u, v, hu, hv, h, fun δ hδ hδf =>
    (pow_lt_pow_left₀ hδf hδ.le (twoFactorExponent_pos s m).ne').trans_le h⟩

theorem cor_coprime_factor_at_norm (n s : ℕ) (hn : 2 ≤ n) (hs : 2 ≤ s) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (A : Fin n → Type) [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)]
    (hA : ∀ i, ∀ a : A i, m i • a = 0) (f : (∀ i, A i) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (h0 : 0 < gowersNorm s f) :
    ∃ u : ∀ i, A i → ℂ, (∀ i a, ‖u i a‖ ≤ 1) ∧
      gowersNorm s f ^ productExponent s m ≤ ‖𝔼 x, f x * ∏ i, u i (x i)‖ ∧
      ∀ δ : ℝ, 0 < δ → δ < gowersNorm s f →
        δ ^ productExponent s m < ‖𝔼 x, f x * ∏ i, u i (x i)‖ := by
  obtain ⟨u, hu, h⟩ := thm_coprime_factor n s hn hs m hm hcop A hA f hf _ h0 le_rfl
  exact ⟨u, hu, h, fun δ hδ hδf =>
    (pow_lt_pow_left₀ hδf hδ.le (productExponent_pos s m).ne').trans_le h⟩

theorem cor_two_factor_inner (s m : ℕ) (hs : 2 ≤ s) (A B : Type)
    [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B] (hA : ∀ a : A, m • a = 0)
    (hB : Function.Injective (fun b : B => m • b)) (f : A × B → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hδf : δ ≤ gowersNorm s f) :
    ∃ (u : A → ℂ) (v : B → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
      δ ^ innerTwoFactorExponent s m ≤ ‖𝔼 z : A × B, f z * u z.1 * v z.2‖ := by
  classical
  obtain ⟨u, v, hu, hv, h⟩ := exists_cut_of_gowersAvg m hA hB s hs f hf
  refine ⟨u, v, hu, hv, le_trans ?_ h⟩
  have h1 := pow_le_norm_gowersAvg s f δ hδ hδf
  rw [norm_gowersAvg (by omega)] at h1
  unfold innerTwoFactorExponent innerBound
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) h1 _

theorem cor_coprime_factor_inner (n s : ℕ) (hs : 2 ≤ s) (m : Fin n → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (A : Fin n → Type) [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)]
    (hA : ∀ i, ∀ a : A i, m i • a = 0) (f : (∀ i, A i) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hδf : δ ≤ gowersNorm s f) :
    ∃ u : ∀ i, A i → ℂ, (∀ i a, ‖u i a‖ ≤ 1) ∧
      δ ^ innerProductExponent s m ≤ ‖𝔼 x, f x * ∏ i, u i (x i)‖ := by
  classical
  have hε0 : δ ^ 2 ^ s ≤ ‖gowersInner s (fun _ => f)‖ := pow_le_norm_gowersAvg s f δ hδ hδf
  obtain ⟨u, hu, hIP⟩ := exists_pow_le_norm_gowersInner_prod hs m hcop A hA f hf (δ ^ 2 ^ s)
    (by positivity) hε0 (univ.erase fun _ => false) (notMem_erase _ _)
  have hcard : #(univ.erase (fun _ => false : Fin s → Bool)) = 2 ^ s - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  rw [hcard] at hIP
  rw [gowersInner, Finset.expect_comm] at hIP
  obtain ⟨h, hh⟩ := exists_norm_expect_le (fun h : Fin s → (∀ i, A i) => 𝔼 x, cubeProduct
    (fun ω => if ω ∈ univ.erase (fun _ => false) then (fun x => ∏ i, u ω i (x i)) else f) x h)
  refine ⟨fun i a => ∏ ω ∈ univ.erase (fun _ => false), conjPow #{j | ω j}
    (u ω i (a + cubeSum ω h i)), fun i a => norm_prod_le_one _ _ fun ω _ => by
      rw [norm_conjPow]; exact hu ω i _, ?_⟩
  unfold innerProductExponent innerBound
  rw [pow_mul]
  refine hIP.trans (hh.trans (le_of_eq (congrArg _ (Finset.expect_congr rfl fun x _ => ?_))))
  rw [cubeProduct, ← Finset.mul_prod_erase univ _ (mem_univ (fun _ => false : Fin s → Bool))]
  have h0 : #{i | (fun _ => false : Fin s → Bool) i} = 0 := by simp
  have h1 : cubeSum (fun _ => false : Fin s → Bool) h = 0 := by simp [cubeSum]
  rw [h0, h1, conjPow_zero, add_zero,
    ite_eq_right_iff.2 (fun h => absurd h (notMem_erase _ _))]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun ω hω => ?_
  rw [ite_eq_left_iff.2 (fun h => absurd hω h), conjPow_prod]
  rfl

theorem cor_four_cycle (s m : ℕ) (hs : 2 ≤ s) (A B : Type)
    [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B] (hA : ∀ a : A, m • a = 0)
    (hB : Function.Injective (fun b : B => m • b)) (f : A × B → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hδf : δ < gowersNorm s f) :
    δ ^ twoFactorExponent s m < (boxAvg f).re ∧
      δ ^ twoFactorExponent s m < (boxAvg f).re ^ ((1 : ℝ) / 4) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hN0 : 0 < gowersNorm (r + 2) f := hδ.trans hδf
  have h1 := pow_le_norm_gowersAvg (r + 2) f _ hN0 le_rfl
  rw [norm_gowersAvg (by omega)] at h1
  have hJ1 : (gowersAvg (r + 2) f).re ≤ 1 := by
    rw [← norm_gowersAvg (by omega)]
    exact norm_gowersAvg_le_one f hf
  have hZ : (gowersAvg (r + 2) f).re ^ innerBound m ^ r ≤ (boxAvg f).re :=
    (pow_le_pow_left₀ (re_gowersAvg_nonneg (by omega) f)
      (re_gowersAvg_le_re_boxDerivGowersAvg r f) _).trans
      (re_boxDerivGowersAvg_pow_le m hA hB r f hf)
  have hlt : δ ^ 2 ^ (r + 2) < (gowersAvg (r + 2) f).re :=
    (pow_lt_pow_left₀ hδf hδ.le (by positivity)).trans_le h1
  have hle1 : δ ^ 2 ^ (r + 2) ≤ 1 := hlt.le.trans hJ1
  have hE : δ ^ twoFactorExponent (r + 2) m = (δ ^ 2 ^ (r + 2)) ^ factorBound m ^ r := by
    rw [twoFactorExponent, Nat.add_sub_cancel, pow_mul]
  have key : δ ^ twoFactorExponent (r + 2) m < (boxAvg f).re := by
    rw [hE]
    calc (δ ^ 2 ^ (r + 2)) ^ factorBound m ^ r ≤ (δ ^ 2 ^ (r + 2)) ^ innerBound m ^ r :=
          pow_le_pow_of_le_one (by positivity) hle1
            (Nat.pow_le_pow_left (innerBound_le_factorBound m) r)
      _ < (gowersAvg (r + 2) f).re ^ innerBound m ^ r :=
          pow_lt_pow_left₀ hlt (by positivity) (pow_pos (innerBound_pos m) r).ne'
      _ ≤ (boxAvg f).re := hZ
  refine ⟨key, ?_⟩
  have hX0 : 0 < δ ^ twoFactorExponent (r + 2) m := by positivity
  have hX1 : δ ^ twoFactorExponent (r + 2) m ≤ 1 := by
    rw [hE]
    exact pow_le_one₀ (by positivity) hle1
  calc δ ^ twoFactorExponent (r + 2) m
      = (δ ^ twoFactorExponent (r + 2) m) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (δ ^ twoFactorExponent (r + 2) m) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_ge hX0 hX1 (by norm_num)
    _ < (boxAvg f).re ^ ((1 : ℝ) / 4) := Real.rpow_lt_rpow hX0.le key (by norm_num)

theorem twoFactorExponent_le_productExponent (s : ℕ) (hs : 2 ≤ s) (m : Fin 2 → ℕ) :
    twoFactorExponent s (m 0) ≤ productExponent s m := by
  unfold twoFactorExponent productExponent
  refine Nat.mul_le_mul_left _ ?_
  rw [Fin.prod_univ_two]
  have hx : 0 < 2 ^ (s + 1) := pow_pos (by norm_num) _
  have hy : 0 < 2 ^ (s + 1) * factorBound (m 1) ^ (s - 2) :=
    Nat.mul_pos hx (pow_pos (factorBound_pos _) _)
  have h4 : 4 ≤ 2 ^ s := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  calc factorBound (m 0) ^ (s - 2)
      ≤ 2 ^ (s + 1) * factorBound (m 0) ^ (s - 2) := Nat.le_mul_of_pos_left _ hx
    _ ≤ 2 ^ (s + 1) * factorBound (m 0) ^ (s - 2) *
        (2 ^ (s + 1) * factorBound (m 1) ^ (s - 2)) := Nat.le_mul_of_pos_right _ hy
    _ ≤ _ := Nat.le_self_pow (by omega) _

theorem cor_four_cycle_pair (s : ℕ) (hs : 2 ≤ s) (m : Fin 2 → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (A : Fin 2 → Type) [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)]
    (hA : ∀ i, ∀ a : A i, m i • a = 0) (f : (∀ i, A i) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hδf : δ < gowersNorm s f) :
    δ ^ productExponent s m < (boxAvg (fun z => f (piFinTwoAddEquiv A z))).re ∧
      δ ^ productExponent s m <
        (boxAvg (fun z => f (piFinTwoAddEquiv A z))).re ^ ((1 : ℝ) / 4) := by
  have hg : gowersNorm s (fun z => f (piFinTwoAddEquiv A z)) = gowersNorm s f := by
    rw [gowersNorm_eq, gowersNorm_eq, gowersAvg_comp_addEquiv]
  have hB : Function.Injective (fun b : A 1 => m 0 • b) :=
    injective_nsmul_of_coprime (hcop (show (0 : Fin 2) ≠ 1 by decide)) (hA 1)
  obtain ⟨h1, h2⟩ := cor_four_cycle s (m 0) hs (A 0) (A 1) (hA 0) hB
    (fun z => f (piFinTwoAddEquiv A z)) (fun z => hf _) δ hδ (by rw [hg]; exact hδf)
  have hδ1 : δ ≤ 1 := hδf.le.trans (gowersNorm_le_one s f hf)
  have hle : δ ^ productExponent s m ≤ δ ^ twoFactorExponent s (m 0) :=
    pow_le_pow_of_le_one hδ.le hδ1 (twoFactorExponent_le_productExponent s hs m)
  exact ⟨hle.trans_lt h1, hle.trans_lt h2⟩

end

end P0026
