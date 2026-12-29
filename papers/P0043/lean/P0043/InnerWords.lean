module

public import P0043.Flags

@[expose] public section

namespace P0043

open B0114 Matrix

theorem mem_thresholdWords_ends {h l : ℕ} (hl : 1 ≤ l) (hlt : l < h + 2)
    (w : Fin l → Fin (h + 2)) :
    w ∈ thresholdWords (h + 2) l {1, h + 1} ↔
      (∀ t, (w t).val ≠ h + 1) ∧ ∃ t, (w t).val = 0 := by
  have hmem : w ∈ thresholdWords (h + 2) l {1, h + 1} ↔
      l * 1 < (h + 2) * lowerCount w 1 ∧ l * (h + 1) < (h + 2) * lowerCount w (h + 1) := by
    simp [thresholdWords]
  rw [hmem]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => ?_, ?_⟩
    · have hc : lowerCount w (h + 1) + 1 ≤ l := by
        unfold lowerCount
        have hsub : Finset.univ.filter (fun s => (w s).val < h + 1) ⊆ Finset.univ.erase t := by
          intro s hs
          rw [Finset.mem_filter] at hs
          rw [Finset.mem_erase]
          exact ⟨fun hst => by rw [hst] at hs; omega, Finset.mem_univ s⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ,
          Fintype.card_fin] at this
        omega
      nlinarith [Nat.mul_le_mul_left (h + 2) hc]
    · by_contra hno
      simp only [not_exists] at hno
      have h0 : lowerCount w 1 = 0 := by
        unfold lowerCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _
        have := hno t
        omega
      rw [h0] at h1
      omega
  · rintro ⟨htop, t, ht⟩
    constructor
    · have hpos : 1 ≤ lowerCount w 1 := by
        unfold lowerCount
        exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      nlinarith
    · have hfull : lowerCount w (h + 1) = l := by
        unfold lowerCount
        rw [Finset.filter_true_of_mem (fun s _ => by
          have := (w s).isLt
          have := htop s
          omega), Finset.card_univ, Fintype.card_fin]
      rw [hfull]
      nlinarith

theorem card_thresholdWords_ends {h l : ℕ} (hl : 1 ≤ l) (hlt : l < h + 2) :
    (thresholdWords (h + 2) l {1, h + 1}).card + h ^ l = (h + 1) ^ l := by
  set A : Finset (Fin (h + 2)) := Finset.univ.filter fun k => k.val ≠ h + 1 with hAdef
  set B : Finset (Fin (h + 2)) := Finset.univ.filter fun k => k.val ≠ h + 1 ∧ k.val ≠ 0
    with hBdef
  have hA : A.card = h + 1 := by
    have : A = Finset.univ.filter fun k : Fin (h + 2) => k.val < h + 1 := by
      ext k
      simp only [hAdef, Finset.mem_filter, Finset.mem_univ, true_and]
      have := k.isLt
      omega
    rw [this, card_filter_val_lt (by omega)]
  have hB : B.card = h := by
    have : B = (Finset.univ.filter fun k : Fin (h + 2) => k.val < h + 1).erase 0 := by
      ext k
      simp only [hBdef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        ne_eq, Fin.ext_iff, Fin.val_zero]
      have := k.isLt
      omega
    rw [this, Finset.card_erase_of_mem (by simp), card_filter_val_lt (by omega)]
    omega
  have hsub : Fintype.piFinset (fun _ : Fin l => B) ⊆ Fintype.piFinset (fun _ : Fin l => A) := by
    intro w hw
    rw [Fintype.mem_piFinset] at hw ⊢
    intro t
    have := hw t
    simp only [hAdef, hBdef, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
    exact this.1
  have heq : thresholdWords (h + 2) l {1, h + 1} =
      Fintype.piFinset (fun _ : Fin l => A) \ Fintype.piFinset (fun _ : Fin l => B) := by
    ext w
    rw [mem_thresholdWords_ends hl hlt, Finset.mem_sdiff, Fintype.mem_piFinset,
      Fintype.mem_piFinset]
    simp only [hAdef, hBdef, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, t, ht⟩
      exact ⟨h1, fun hall => (hall t).2 ht⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hno
      simp only [not_exists] at hno
      exact h2 fun t => ⟨h1 t, hno t⟩
  have hsd := Finset.card_sdiff_add_card_eq_card hsub
  rw [Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hA, hB] at hsd
  rw [heq]
  exact hsd

theorem haemers_compl_le_words {h l : ℕ} (hh : 1 ≤ h) (hl : 1 ≤ l) (hlt : l < h + 2)
    (F : Type) [Field F] [CharP F 2] :
    fractionalHaemers (conflictGraph (innerProductSign h))ᶜ F ≤
      ((h + 2 : ℕ) : ℝ) ^ l / (((h + 1 : ℕ) : ℝ) ^ l - (h : ℝ) ^ l) := by
  have hc := card_thresholdWords_ends hl hlt
  have hpos : 0 < (thresholdWords (h + 2) l {1, h + 1}).card := by
    have : h ^ l < (h + 1) ^ l := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  have hle := fractionalHaemers_compl_le (F := F) hh l hpos
  have hcr : ((thresholdWords (h + 2) l {1, h + 1}).card : ℝ) =
      ((h + 1 : ℕ) : ℝ) ^ l - (h : ℝ) ^ l := by
    have : ((thresholdWords (h + 2) l {1, h + 1}).card : ℝ) + (h : ℝ) ^ l =
        ((h + 1 : ℕ) : ℝ) ^ l := by exact_mod_cast hc
    linarith
  rwa [hcr] at hle

end P0043
