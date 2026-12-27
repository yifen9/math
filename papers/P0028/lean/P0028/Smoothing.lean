module

public import P0028.Theorems

@[expose] public section

namespace P0028

open B0039 B0039.Statements

noncomputable section

theorem admissible_le (hH : NoHadamardExpanders) {d : ℕ} (hd : 0 < d) (G : RegMultigraph d)
    (hn : 2 ≤ Fintype.card G.V) {b : ℝ} (hb1 : 1 ≤ b)
    (hG : ∀ X : HadamardSpace, PoincareBound G X b) {s : ℕ} (hs : 1 ≤ s)
    (hadm : 2 * (2 * d + 1) ^ (2 * s) ≤ Fintype.card G.V) : (s : ℝ) ≤ 3462 * b := by
  by_contra hcon
  push Not at hcon
  choose F hFcard hFp using fun Gh : RegMultigraph (2 * d) => exists_step hd G Gh hs hadm
  let seq : ℕ → RegMultigraph (2 * d) := fun k =>
    Nat.rec (motive := fun _ => RegMultigraph (2 * d)) (loopGraph (2 * d)) (fun _ Gh => F Gh) k
  have hseq_succ : ∀ k, seq (k + 1) = F (seq k) := fun k => rfl
  have hcard : ∀ k, Fintype.card (seq k).V = Fintype.card G.V ^ k := by
    intro k
    induction k with
    | zero => exact card_loopGraph (2 * d)
    | succ k ih => rw [hseq_succ, hFcard, ih, pow_succ]
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hb0 : (0 : ℝ) ≤ b := by linarith
  have hgap : (0 : ℝ) < (s : ℝ) - 3462 * b := by linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 6924 * b * s / ((s : ℝ) - 3462 * b) := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by
    rw [hγ]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb0) hs'.le) hgap.le
  have hγδ : γ * ((s : ℝ) - 3462 * b) = 6924 * b * s := by
    rw [hγ]
    exact div_mul_cancel₀ _ hgap.ne'
  have hu : γ / (2 * (s : ℝ)) * (2 * s) = γ := div_mul_cancel₀ γ (by positivity)
  have hkey0 : (s : ℝ) * (2 * (γ / (2 * (s : ℝ))) * ((s : ℝ) - 3462 * b)) =
      (s : ℝ) * (6924 * b) := by
    linear_combination ((s : ℝ) - 3462 * b) * hu + hγδ
  have hkey : 2 * (γ / (2 * (s : ℝ))) * ((s : ℝ) - 3462 * b) = 6924 * b :=
    mul_left_cancel₀ hs'.ne' hkey0
  have hfix : 6924 * b * (1 + γ / (2 * (s : ℝ))) = γ := by
    linear_combination hu - hkey
  have hP : ∀ k (X : HadamardSpace), PoincareBound (seq k) X γ := by
    intro k
    induction k with
    | zero =>
      intro X
      exact poincareBound_mono _ (poincare_loopGraph _ X) hγ0
    | succ k ih =>
      intro X
      rw [hseq_succ]
      exact poincareBound_mono _ (hFp (seq k) X b b γ (hG X) hb1 le_rfl hγ0 (ih X)) hfix.le
  have hfamily : HasUniformPoincareFamily := by
    refine ⟨2 * d, γ, seq, by omega, fun N => ⟨N, ?_⟩, fun X k => hP k X⟩
    rw [hcard N]
    exact (Nat.lt_pow_self (by omega : 1 < Fintype.card G.V)).le
  exact not_hasUniformPoincareFamily_of_noHadamardExpanders hH hfamily

theorem log_obstruction_floor (hH : NoHadamardExpanders) {d : ℕ} (hd : 0 < d)
    (G : RegMultigraph d) (hn : 2 ≤ Fintype.card G.V) {b : ℝ} (hb1 : 1 ≤ b)
    (hG : ∀ X : HadamardSpace, PoincareBound G X b) :
    Real.logb 2 (Fintype.card G.V) ≤
      (4 * ((⌊3462 * b⌋₊ : ℝ) + 1) + 1) * Real.logb 2 (d + 1) := by
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = ⌊3462 * b⌋₊ + 1 := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by omega
  have hscast : (s : ℝ) = (⌊3462 * b⌋₊ : ℝ) + 1 := by
    rw [hsdef, Nat.cast_add, Nat.cast_one]
  have hgt : 3462 * b < (s : ℝ) := by
    rw [hscast]
    exact Nat.lt_floor_add_one _
  have hnot : ¬ (2 * (2 * d + 1) ^ (2 * s) ≤ Fintype.card G.V) := by
    intro hadm
    have := admissible_le hH hd G hn hb1 hG hs1 hadm
    linarith
  push Not at hnot
  have hpow : 2 * (2 * d + 1) ^ (2 * s) ≤ (d + 1) ^ (4 * s + 1) := by
    have h1 : 2 * d + 1 ≤ (d + 1) ^ 2 := by nlinarith
    have h2 : (2 * d + 1) ^ (2 * s) ≤ ((d + 1) ^ 2) ^ (2 * s) :=
      Nat.pow_le_pow_left h1 _
    rw [← pow_mul] at h2
    have h3 : 2 ≤ d + 1 := by omega
    calc 2 * (2 * d + 1) ^ (2 * s)
        ≤ (d + 1) * (d + 1) ^ (2 * (2 * s)) := Nat.mul_le_mul h3 h2
      _ = (d + 1) ^ (4 * s + 1) := by ring
  have hreal : (Fintype.card G.V : ℝ) ≤ ((d : ℝ) + 1) ^ (4 * s + 1) := by
    exact_mod_cast (lt_of_lt_of_le hnot hpow).le
  have hpos : (0 : ℝ) < Fintype.card G.V := Nat.cast_pos.2 Fintype.card_pos
  have hlog : Real.logb 2 (Fintype.card G.V) ≤
      ((4 * s + 1 : ℕ) : ℝ) * Real.logb 2 ((d : ℝ) + 1) := by
    rw [← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) hpos hreal
  have hcoef : ((4 * s + 1 : ℕ) : ℝ) = 4 * ((⌊3462 * b⌋₊ : ℝ) + 1) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, hscast, Nat.cast_one, Nat.cast_ofNat]
  rw [hcoef] at hlog
  exact hlog

end

end P0028
