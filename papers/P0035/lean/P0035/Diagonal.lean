module

public import P0035.Theorems
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

namespace P0035

open Finset Matrix B0088

def diagonalFamily (m : ℕ) (i : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j => if i ≤ j then 1 else 0

theorem sub_diagonalFamily_eq {m : ℕ} (T : Finset (Fin m)) (i : Fin m) (α : ℝ) :
    (∑ j ∈ T, diagonalFamily m j) - α • diagonalFamily m i =
      Matrix.diagonal fun l =>
        (∑ j ∈ T, if j ≤ l then (1 : ℝ) else 0) - α * (if i ≤ l then 1 else 0) := by
  ext a b
  by_cases h : a = b
  · subst h
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, diagonalFamily,
      diagonal_apply_eq, smul_eq_mul]
  · simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, diagonalFamily,
      diagonal_apply_ne _ h, smul_eq_mul, sum_const_zero, mul_zero, sub_zero]

theorem connectivityParameter_diagonalFamily {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) : connectivityParameter α (diagonalFamily m) = 2 := by
  have h2 : 2 ∈ {k : ℕ | ∀ T : Finset (Fin m), k ≤ T.card → ∃ i ∈ T,
      ((∑ j ∈ T.erase i, diagonalFamily m j) - α • diagonalFamily m i).PosSemidef} := by
    intro T hT
    have hTne : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨j, hj⟩ : (T.erase (T.max' hTne)).Nonempty := by
      rw [← card_pos, card_erase_of_mem (max'_mem T hTne)]
      omega
    have hji : j < T.max' hTne :=
      lt_of_le_of_ne (le_max' T j (mem_of_mem_erase hj)) (ne_of_mem_erase hj)
    refine ⟨T.max' hTne, max'_mem T hTne, ?_⟩
    rw [sub_diagonalFamily_eq, posSemidef_diagonal_iff]
    intro l
    show 0 ≤ (∑ k ∈ T.erase (T.max' hTne), if k ≤ l then (1 : ℝ) else 0) -
      α * (if T.max' hTne ≤ l then 1 else 0)
    have hs : 0 ≤ ∑ k ∈ T.erase (T.max' hTne), (if k ≤ l then (1 : ℝ) else 0) :=
      sum_nonneg fun k _ => by split_ifs <;> norm_num
    by_cases hil : T.max' hTne ≤ l
    · have h1 : (if j ≤ l then (1 : ℝ) else 0) ≤
          ∑ k ∈ T.erase (T.max' hTne), (if k ≤ l then (1 : ℝ) else 0) :=
        single_le_sum (f := fun k => if k ≤ l then (1 : ℝ) else 0)
          (fun k _ => by split_ifs <;> norm_num) hj
      rw [ite_eq_left (hji.le.trans hil)] at h1
      rw [ite_eq_left hil]
      linarith
    · rw [ite_eq_right hil]
      linarith
  unfold connectivityParameter
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ fun k hk => ?_)
  by_contra hlt'
  have hlt : k < 2 := not_le.mp hlt'
  obtain ⟨i, hi, hpsd⟩ := hk {⟨0, by omega⟩} (by rw [card_singleton]; omega)
  rw [mem_singleton] at hi
  rw [hi, sub_diagonalFamily_eq, posSemidef_diagonal_iff] at hpsd
  have h := hpsd ⟨0, by omega⟩
  simp at h
  linarith

theorem sum_boole_le_fin {m : ℕ} (L : Fin m) :
    ∑ i : Fin m, (if i ≤ L then (1 : ℝ) else 0) = L.val + 1 := by
  rw [sum_boole (fun i => i ≤ L)]
  have e : (univ.filter fun i : Fin m => i ≤ L) = Iic L := by
    ext i
    simp
  rw [e, Fin.card_Iic, Nat.cast_add, Nat.cast_one]

theorem card_support_ge_diagonalFamily {m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (μ : Fin m → ℝ)
    (hlow : ((∑ i, μ i • diagonalFamily m i) - (1 - ε) • ∑ i, diagonalFamily m i).PosSemidef)
    (hup : ((1 + ε) • (∑ i, diagonalFamily m i) - ∑ i, μ i • diagonalFamily m i).PosSemidef) :
    (m : ℝ) ≤ (1 + ε) / (1 - ε) *
      (((1 + ε) / (1 - ε)) ^ (univ.filter fun i => μ i ≠ 0).card - 1) /
        ((1 + ε) / (1 - ε) - 1) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hρ1 : 1 < (1 + ε) / (1 - ε) := by
    rw [lt_div_iff₀ h1ε]
    linarith
  have hρ0 : 0 < (1 + ε) / (1 - ε) := by linarith
  have hSl : ∀ L : Fin m,
      (1 - ε) * (L.val + 1) ≤ ∑ i, μ i * (if i ≤ L then (1 : ℝ) else 0) := by
    intro L
    have h := hlow.diag_nonneg (i := L)
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, diagonalFamily,
      diagonal_apply_eq, smul_eq_mul, sum_boole_le_fin] at h
    linarith
  have hSu : ∀ L : Fin m,
      ∑ i, μ i * (if i ≤ L then (1 : ℝ) else 0) ≤ (1 + ε) * (L.val + 1) := by
    intro L
    have h := hup.diag_nonneg (i := L)
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, diagonalFamily,
      diagonal_apply_eq, smul_eq_mul, sum_boole_le_fin] at h
    linarith
  set ρ := (1 + ε) / (1 - ε) with hρ
  have hratio : ∀ L K : Fin m, ∑ i, μ i * (if i ≤ L then (1 : ℝ) else 0) =
      ∑ i, μ i * (if i ≤ K then (1 : ℝ) else 0) → (L.val : ℝ) + 1 ≤ ρ * (K.val + 1) := by
    intro L K hLK
    have a := hSl L
    have b := hSu K
    rw [hρ, div_mul_eq_mul_div, le_div_iff₀ h1ε]
    linarith
  have hgs : ∀ c : ℕ, ∑ t ∈ range (c + 1), ρ ^ (t + 1) = ρ * ∑ t ∈ range c, ρ ^ (t + 1) + ρ := by
    intro c
    rw [sum_range_succ', mul_sum]
    congr 1
    · exact sum_congr rfl fun t _ => by ring
    · ring
  have hgm : Monotone fun c : ℕ => ∑ t ∈ range c, ρ ^ (t + 1) := fun a b hab =>
    sum_le_sum_of_subset_of_nonneg (range_mono hab) fun t _ _ => (pow_pos hρ0 _).le
  have hg1 : ∀ c : ℕ, 1 ≤ c → ρ ≤ ∑ t ∈ range c, ρ ^ (t + 1) := by
    intro c hc
    have h := single_le_sum (f := fun t => ρ ^ (t + 1)) (fun t _ => (pow_pos hρ0 _).le)
      (mem_range.mpr (by omega : 0 < c))
    simpa using h
  have key : ∀ l : ℕ, ∀ L : Fin m, L.val = l →
      (L.val : ℝ) + 1 ≤
        ∑ t ∈ range (univ.filter fun i => i ≤ L ∧ μ i ≠ 0).card, ρ ^ (t + 1) := by
    intro l
    refine Nat.strong_induction_on l ?_
    intro l ih L hL
    have hJ : (univ.filter fun i => i ≤ L ∧ μ i ≠ 0).Nonempty := by
      by_contra hJ
      have h0 : ∑ i, μ i * (if i ≤ L then (1 : ℝ) else 0) = 0 := sum_eq_zero fun i _ => by
        by_cases hi : i ≤ L
        · have hμ : μ i = 0 := by
            by_contra hne
            exact hJ ⟨i, mem_filter.mpr ⟨mem_univ _, hi, hne⟩⟩
          rw [hμ, zero_mul]
        · rw [ite_eq_right hi, mul_zero]
      have a := hSl L
      rw [h0] at a
      have : (0 : ℝ) < (1 - ε) * (L.val + 1) := mul_pos h1ε (by positivity)
      linarith
    set J := univ.filter fun i => i ≤ L ∧ μ i ≠ 0
    set K := J.max' hJ
    have hKJ : K ∈ J := max'_mem J hJ
    have hKL : K ≤ L := (mem_filter.mp hKJ).2.1
    have hSeq : ∑ i, μ i * (if i ≤ L then (1 : ℝ) else 0) =
        ∑ i, μ i * (if i ≤ K then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hμ : μ i = 0
      · rw [hμ, zero_mul, zero_mul]
      · congr 1
        exact if_congr ⟨fun hi => le_max' J i (mem_filter.mpr ⟨mem_univ _, hi, hμ⟩),
          fun hi => hi.trans hKL⟩ rfl rfl
    have hr := hratio L K hSeq
    rcases Nat.eq_zero_or_pos K.val with hK0 | hKpos
    · have hc : 1 ≤ J.card := card_pos.mpr hJ
      have h1 := hg1 J.card hc
      rw [hK0] at hr
      push_cast at hr
      linarith
    · obtain ⟨j, hj⟩ : ∃ j, K.val = j + 1 := ⟨K.val - 1, by omega⟩
      have hjm : j < m := by
        have := K.isLt
        omega
      have hjl : j < l := by
        have : K.val ≤ L.val := Fin.le_def.mp hKL
        omega
      have hIH : (j : ℝ) + 1 ≤
          ∑ t ∈ range (univ.filter fun i : Fin m => i ≤ ⟨j, hjm⟩ ∧ μ i ≠ 0).card,
            ρ ^ (t + 1) := ih j hjl ⟨j, hjm⟩ rfl
      have hsub : insert K (univ.filter fun i : Fin m => i ≤ ⟨j, hjm⟩ ∧ μ i ≠ 0) ⊆ J := by
        intro i hi
        rcases mem_insert.mp hi with h | h
        · rw [h]
          exact hKJ
        · have hi' := (mem_filter.mp h).2
          refine mem_filter.mpr ⟨mem_univ _, ?_, hi'.2⟩
          have h3 : i.val ≤ j := Fin.le_def.mp hi'.1
          have h4 : K.val ≤ L.val := Fin.le_def.mp hKL
          exact Fin.le_def.mpr (by omega)
      have hnot : K ∉ univ.filter fun i : Fin m => i ≤ ⟨j, hjm⟩ ∧ μ i ≠ 0 := by
        intro h
        have h3 : K.val ≤ j := Fin.le_def.mp (mem_filter.mp h).2.1
        omega
      have hcard : (univ.filter fun i : Fin m => i ≤ ⟨j, hjm⟩ ∧ μ i ≠ 0).card + 1 ≤ J.card := by
        rw [← card_insert_of_notMem hnot]
        exact card_le_card hsub
      have hmono : ∑ t ∈ range ((univ.filter fun i : Fin m => i ≤ ⟨j, hjm⟩ ∧ μ i ≠ 0).card + 1),
          ρ ^ (t + 1) ≤ ∑ t ∈ range J.card, ρ ^ (t + 1) := hgm hcard
      rw [hgs] at hmono
      have hKr : (K.val : ℝ) = j + 1 := by rw [hj, Nat.cast_add, Nat.cast_one]
      rw [hKr] at hr
      have h5 := mul_le_mul_of_nonneg_left hIH hρ0.le
      nlinarith
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    simp
  · have hk := key (m - 1) ⟨m - 1, by omega⟩ rfl
    have e : (univ.filter fun i : Fin m => i ≤ ⟨m - 1, by omega⟩ ∧ μ i ≠ 0) =
        univ.filter fun i => μ i ≠ 0 := by
      refine filter_congr fun i _ => ⟨fun h => h.2, fun h => ⟨Fin.le_def.mpr ?_, h⟩⟩
      have := i.isLt
      show i.val ≤ m - 1
      omega
    rw [e] at hk
    have hgeom : ∑ t ∈ range (univ.filter fun i => μ i ≠ 0).card, ρ ^ (t + 1) =
        ρ * (ρ ^ (univ.filter fun i => μ i ≠ 0).card - 1) / (ρ - 1) := by
      rw [mul_div_assoc, ← geom_sum_eq hρ1.ne', mul_sum]
      exact sum_congr rfl fun t _ => by ring
    rw [← hgeom]
    calc (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          ring
      _ ≤ _ := hk

end P0035
