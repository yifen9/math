module

public import P0050.Copies
public import P0050.Corollaries
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace P0050

open Finset Real Classical B0154

noncomputable section

theorem cor_split_example :
    IsLaw (splitLaw fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2) ∧
      IsUniformIndep (splitLaw fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2) (fun q => q.1)
        (fun q => ((0 : Fin 1), ((0 : Fin 1), q.2), (0 : Fin 1))) ∧
      ({0} : Finset (Fin 1)) ∩ {0} = {0} ∧
      ∀ u : Fin 1 → ZMod 2, 0 < splitLaw (fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2) (u, true) ∧
        0 < splitLaw (fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2) (u, false) ∧
        ((0 : Fin 1), true) ≠ ((0 : Fin 1), false) ∧
        law (splitLaw fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2)
          (fun q => ((0 : Fin 1), ((0 : Fin 1), q.2), (0 : Fin 1)))
          ((0 : Fin 1), ((0 : Fin 1), true), (0 : Fin 1)) = 2 / 3 ∧
        law (splitLaw fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2)
          (fun q => ((0 : Fin 1), ((0 : Fin 1), q.2), (0 : Fin 1)))
          ((0 : Fin 1), ((0 : Fin 1), false), (0 : Fin 1)) = 1 / 3 := by
  have h0 : IsLaw (fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2) := by
    refine ⟨fun _ => by norm_num, ?_⟩
    rw [sum_const, card_univ, card_cube]
    norm_num
  have h1 : IsUniformIndep (fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2) (fun ω => ω)
      (fun _ => ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1))) := by
    intro u w
    obtain rfl : w = ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1)) :=
      Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    show law (fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2)
        (fun ω => (ω, ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1))))
        (u, ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1))) =
      law (fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2)
        (fun _ => ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1)))
        ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1)) / 2 ^ 1
    rw [law_const h0, law_eq_law (f := fun ω => (ω, ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1))))
      (s := (u, ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1)))) (g := fun ω => ω) (t := u)
      fun ω => by simp, law_id_eq]
    norm_num
  have ew : ∀ t, law (splitLaw fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2)
      (fun q => ((0 : Fin 1), ((0 : Fin 1), q.2), (0 : Fin 1)))
      ((0 : Fin 1), ((0 : Fin 1), t), (0 : Fin 1)) = copyWeight t := by
    intro t
    calc law (splitLaw fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2)
          (fun q => ((0 : Fin 1), ((0 : Fin 1), q.2), (0 : Fin 1)))
          ((0 : Fin 1), ((0 : Fin 1), t), (0 : Fin 1)) =
          law (splitLaw fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2)
            (fun q => ((fun _ : Fin 1 → ZMod 2 => ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1))) q.1,
              q.2)) (((0 : Fin 1), (0 : Fin 1), (0 : Fin 1)), t) :=
          law_eq_law fun q => by
            simp only [Prod.mk.injEq]
            tauto
      _ = law (fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2)
            (fun _ => ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1)))
            ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1)) * copyWeight t :=
          law_split_pair (fun _ : Fin 1 → ZMod 2 => (1 : ℝ) / 2)
            (fun _ : Fin 1 → ZMod 2 => ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1))) _ t
      _ = copyWeight t := by rw [law_const h0, one_mul]
  refine ⟨isLaw_split h0, isUniformIndep_split (X := fun _ => (0 : Fin 1))
    (Y := fun _ => (0 : Fin 1)) (Z := fun _ => (0 : Fin 1)) (U := fun ω => ω) h1,
    inter_self _, fun u => ⟨?_, ?_, by simp, ?_, ?_⟩⟩
  · show (0 : ℝ) < 1 / 2 * (2 / 3)
    norm_num
  · show (0 : ℝ) < 1 / 2 * (1 / 3)
    norm_num
  · rw [ew]
    rfl
  · rw [ew]
    rfl

def decompLaw {L R : Type} (E : Finset (L × R)) (d : ℕ) : {e // e ∈ E} × (Fin d → ZMod 2) → ℝ :=
  fun _ => 1 / ((E.card : ℝ) * 2 ^ d)

def decompColour {L R : Type} {d : ℕ} (E : Finset (L × R)) (col : L × R → ℕ) (Γ : Finset ℕ)
    (hΓ : E.image col ⊆ Γ) (θ : {i // i ∈ Γ} ≃ Fin d) (e : {e // e ∈ E}) : Fin d :=
  θ ⟨col e.1, hΓ (mem_image_of_mem col e.2)⟩

def decompLeft {L R : Type} {d : ℕ} (E : Finset (L × R)) (col : L × R → ℕ) (Γ : Finset ℕ)
    (θ : {i // i ∈ Γ} ≃ Fin d) (x : L) : Finset (Fin d) :=
  univ.filter fun z => ∃ e ∈ E, e.1 = x ∧ col e = (θ.symm z).1

def decompRight {L R : Type} {d : ℕ} (E : Finset (L × R)) (col : L × R → ℕ) (Γ : Finset ℕ)
    (θ : {i // i ∈ Γ} ≃ Fin d) (y : R) : Finset (Fin d) :=
  univ.filter fun z => ∃ e ∈ E, e.2 = y ∧ col e = (θ.symm z).1

theorem cor_decomposition_law {L R : Type} {d : ℕ} {E : Finset (L × R)} {col : L × R → ℕ}
    (hE : IsInducedMatchingDecomposition E col) (hne : E.Nonempty) (Γ : Finset ℕ)
    (hΓ : E.image col ⊆ Γ) (θ : {i // i ∈ Γ} ≃ Fin d) :
    IsLaw (decompLaw E d) ∧
      IsUniformIndep (decompLaw E d) (fun ω => ω.2)
        (fun ω => (ω.1.1.1, ω.1.1.2, decompColour E col Γ hΓ θ ω.1)) ∧
      (∀ ω, 0 < decompLaw E d ω → decompLeft E col Γ θ ω.1.1.1 ∩ decompRight E col Γ θ ω.1.1.2 =
        {decompColour E col Γ hΓ θ ω.1}) ∧
      ∀ c ε τ : ℝ, PaletteTests c ε τ (decompLaw E d) (fun ω => ω.1.1.1) (fun ω => ω.1.1.2)
          (fun ω => decompColour E col Γ hΓ θ ω.1) (fun ω => ω.2) (decompLeft E col Γ θ)
          (decompRight E col Γ θ) → PaletteParityLaw c ε τ := by
  have hcard : 0 < Fintype.card {e // e ∈ E} := by
    rw [Fintype.card_coe]
    exact hne.card_pos
  have hμ : IsLaw (decompLaw E d) := by
    have h := isLaw_uniform (Ω₀ := {e // e ∈ E}) (d := d) hcard
    rw [Fintype.card_coe] at h
    exact h
  have hU : IsUniformIndep (decompLaw E d) (fun ω => ω.2)
      (fun ω => (ω.1.1.1, ω.1.1.2, decompColour E col Γ hΓ θ ω.1)) :=
    isUniformIndep_prod _ (fun e => (e.1.1, e.1.2, decompColour E col Γ hΓ θ e))
  have hPQ : ∀ ω : {e // e ∈ E} × (Fin d → ZMod 2), 0 < decompLaw E d ω →
      decompLeft E col Γ θ ω.1.1.1 ∩ decompRight E col Γ θ ω.1.1.2 =
        {decompColour E col Γ hΓ θ ω.1} := by
    rintro ⟨⟨⟨x, y⟩, hxy⟩, u⟩ _
    ext z
    simp only [decompLeft, decompRight, decompColour, mem_inter, mem_filter, mem_univ, true_and,
      mem_singleton]
    constructor
    · rintro ⟨⟨⟨x1, y1⟩, he1, hx1, hc1⟩, ⟨⟨x2, y2⟩, he2, hy2, hc2⟩⟩
      simp only at hx1 hy2 hc1 hc2
      subst hx1 hy2
      have hi := hE.2 x1 x2 y2 y1 hxy he1 he2 (hc1.trans hc2.symm)
      rw [eq_comm, ← Equiv.eq_symm_apply, Subtype.ext_iff]
      exact hi.trans hc1
    · rintro rfl
      refine ⟨⟨(x, y), hxy, rfl, ?_⟩, ⟨(x, y), hxy, rfl, ?_⟩⟩ <;> simp
  exact ⟨hμ, hU, hPQ, fun c ε τ ht => ⟨{e // e ∈ E} × (Fin d → ZMod 2), inferInstance,
    decompLaw E d, d, L, R, fun ω => ω.1.1.1, fun ω => ω.1.1.2,
    fun ω => decompColour E col Γ hΓ θ ω.1, fun ω => ω.2, decompLeft E col Γ θ,
    decompRight E col Γ θ, hμ, hU, hPQ, ht⟩⟩

theorem cor_graph_law {L R : Type} {d : ℕ} {E : Finset (L × R)} {col : L × R → ℕ}
    (hE : IsInducedMatchingDecomposition E col) (hne : E.Nonempty)
    (θ : {i // i ∈ E.image col} ≃ Fin d) :
    IsLaw (decompLaw E d) ∧
      IsUniformIndep (decompLaw E d) (fun ω => ω.2)
        (fun ω => (ω.1.1.1, ω.1.1.2, decompColour E col (E.image col) (subset_refl _) θ ω.1)) ∧
      (∀ ω, 0 < decompLaw E d ω → decompLeft E col (E.image col) θ ω.1.1.1 ∩
        decompRight E col (E.image col) θ ω.1.1.2 =
          {decompColour E col (E.image col) (subset_refl _) θ ω.1}) ∧
      ∀ c ε τ : ℝ, PaletteTests c ε τ (decompLaw E d) (fun ω => ω.1.1.1) (fun ω => ω.1.1.2)
          (fun ω => decompColour E col (E.image col) (subset_refl _) θ ω.1) (fun ω => ω.2)
          (decompLeft E col (E.image col) θ) (decompRight E col (E.image col) θ) →
        PaletteParityLaw c ε τ :=
  cor_decomposition_law hE hne (E.image col) (subset_refl _) θ

theorem cor_decomposition_iff {L R : Type} (E : Finset (L × R)) (col : L × R → ℕ) :
    IsInducedMatchingDecomposition E col ↔ ∀ i : ℕ,
      (∀ e ∈ E, ∀ e' ∈ E, col e = i → col e' = i → e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2) ∧
      ∀ x y, (x, y) ∈ E → (∃ e ∈ E, col e = i ∧ e.1 = x) → (∃ e ∈ E, col e = i ∧ e.2 = y) →
        col (x, y) = i := by
  constructor
  · intro h i
    refine ⟨fun e he e' he' hc hc' hne => h.1 e he e' he' (hc.trans hc'.symm) hne, ?_⟩
    rintro x y hxy ⟨⟨x1, y1⟩, h1, hc1, hx⟩ ⟨⟨x2, y2⟩, h2, hc2, hy⟩
    simp only at hx hy
    subst hx hy
    exact (h.2 x1 x2 y2 y1 hxy h1 h2 (hc1.trans hc2.symm)).trans hc1
  · intro h
    refine ⟨fun e he e' he' hc hne => (h (col e)).1 e he e' he' rfl hc.symm hne, ?_⟩
    intro x x' y y' hxy hxy' hx'y hc
    exact (h (col (x, y'))).2 x y hxy ⟨(x, y'), hxy', rfl, rfl⟩ ⟨(x', y), hx'y, hc.symm, rfl⟩

theorem degree_add_degree_le {L R : Type} {E : Finset (L × R)} {col : L × R → ℕ}
    (hE : IsInducedMatchingDecomposition E col) {x : L} {y : R} (hxy : (x, y) ∈ E) :
    (E.filter fun e => e.1 = x).card + (E.filter fun e => e.2 = y).card ≤
      (E.image col).card + 1 := by
  have h1 : ((E.filter fun e => e.1 = x).image col).card = (E.filter fun e => e.1 = x).card :=
    card_image_of_injOn fun e he e' he' hc => eq_of_fst_eq_of_col_eq hE
      (mem_filter.1 (mem_coe.1 he)).1 (mem_filter.1 (mem_coe.1 he')).1
      ((mem_filter.1 (mem_coe.1 he)).2.trans (mem_filter.1 (mem_coe.1 he')).2.symm) hc
  have h2 : ((E.filter fun e => e.2 = y).image col).card = (E.filter fun e => e.2 = y).card :=
    card_image_of_injOn fun e he e' he' hc => eq_of_snd_eq_of_col_eq hE
      (mem_filter.1 (mem_coe.1 he)).1 (mem_filter.1 (mem_coe.1 he')).1
      ((mem_filter.1 (mem_coe.1 he)).2.trans (mem_filter.1 (mem_coe.1 he')).2.symm) hc
  have h3 := card_union_add_card_inter ((E.filter fun e => e.1 = x).image col)
    ((E.filter fun e => e.2 = y).image col)
  rw [palette_inter hE hxy, card_singleton, h1, h2] at h3
  have h4 : ((E.filter fun e => e.1 = x).image col ∪
      (E.filter fun e => e.2 = y).image col).card ≤ (E.image col).card :=
    card_le_card (union_subset (image_subset_image (filter_subset _ _))
      (image_subset_image (filter_subset _ _)))
  omega

theorem cor_degree_bound {L R : Type} [Fintype L] [Fintype R] {E : Finset (L × R)}
    {col : L × R → ℕ} (hE : IsInducedMatchingDecomposition E col) :
    (E.card : ℝ) ^ 2 / Fintype.card L + (E.card : ℝ) ^ 2 / Fintype.card R ≤
      ((E.image col).card + 1) * E.card := by
  have hdeg : ∀ e ∈ E, ((E.filter fun e' => e'.1 = e.1).card : ℝ) +
      (E.filter fun e' => e'.2 = e.2).card ≤ (E.image col).card + 1 := fun e he => by
    exact_mod_cast degree_add_degree_le hE (x := e.1) (y := e.2) he
  have hL : ∑ e ∈ E, ((E.filter fun e' => e'.1 = e.1).card : ℝ) =
      ∑ x : L, ((E.filter fun e => e.1 = x).card : ℝ) ^ 2 := by
    rw [← sum_fiberwise E Prod.fst (fun e => ((E.filter fun e' => e'.1 = e.1).card : ℝ))]
    refine sum_congr rfl fun x _ => ?_
    rw [sq, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun e he => by rw [(mem_filter.1 he).2]
  have hR : ∑ e ∈ E, ((E.filter fun e' => e'.2 = e.2).card : ℝ) =
      ∑ y : R, ((E.filter fun e => e.2 = y).card : ℝ) ^ 2 := by
    rw [← sum_fiberwise E Prod.snd (fun e => ((E.filter fun e' => e'.2 = e.2).card : ℝ))]
    refine sum_congr rfl fun y _ => ?_
    rw [sq, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun e he => by rw [(mem_filter.1 he).2]
  have hL1 : ∑ x : L, ((E.filter fun e => e.1 = x).card : ℝ) = E.card := by
    have h := sum_fiberwise E Prod.fst (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    exact h
  have hR1 : ∑ y : R, ((E.filter fun e => e.2 = y).card : ℝ) = E.card := by
    have h := sum_fiberwise E Prod.snd (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    exact h
  have csL : (∑ x : L, ((E.filter fun e => e.1 = x).card : ℝ)) ^ 2 ≤
      ((univ : Finset L).card : ℝ) * ∑ x : L, ((E.filter fun e => e.1 = x).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have csR : (∑ y : R, ((E.filter fun e => e.2 = y).card : ℝ)) ^ 2 ≤
      ((univ : Finset R).card : ℝ) * ∑ y : R, ((E.filter fun e => e.2 = y).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hL1, card_univ] at csL
  rw [hR1, card_univ] at csR
  have k1 : (E.card : ℝ) ^ 2 / Fintype.card L ≤
      ∑ x : L, ((E.filter fun e => e.1 = x).card : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card L) with h | h
    · rw [h, Nat.cast_zero, div_zero]
      exact sum_nonneg fun _ _ => sq_nonneg _
    · rw [div_le_iff₀ (by exact_mod_cast h)]
      linarith
  have k2 : (E.card : ℝ) ^ 2 / Fintype.card R ≤
      ∑ y : R, ((E.filter fun e => e.2 = y).card : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card R) with h | h
    · rw [h, Nat.cast_zero, div_zero]
      exact sum_nonneg fun _ _ => sq_nonneg _
    · rw [div_le_iff₀ (by exact_mod_cast h)]
      linarith
  have hs := sum_le_sum hdeg
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hs
  linarith

theorem cor_matching_density {N : ℕ} {E : Finset (Fin N × Fin N)} {col : Fin N × Fin N → ℕ}
    (hE : IsInducedMatchingPartition E col) (hN : 0 < N) (hM : 0 < E.card) :
    2 * (E.card : ℝ) ^ 2 / N ≤ ((E.image col).card + 1) * E.card ∧
      (E.card : ℝ) / (N * (E.image col).card) ≤ 1 / 2 + 1 / (2 * (E.image col).card) := by
  have h := cor_degree_bound (L := Fin N) (R := Fin N) (E := E) (col := col) hE
  rw [Fintype.card_fin] at h
  have h1 : 2 * (E.card : ℝ) ^ 2 / N ≤ ((E.image col).card + 1) * E.card := by
    have e : 2 * (E.card : ℝ) ^ 2 / N = (E.card : ℝ) ^ 2 / N + (E.card : ℝ) ^ 2 / N := by ring
    rw [e]
    exact h
  refine ⟨h1, ?_⟩
  have hk : (1 : ℝ) ≤ (E.image col).card :=
    Nat.one_le_cast.2 (card_pos.2 ((card_pos.1 hM).image col))
  have hMr : (0 : ℝ) < E.card := by exact_mod_cast hM
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 2 * (E.card : ℝ) ≤ ((E.image col).card + 1) * N := by
    have e : 2 * (E.card : ℝ) ^ 2 / N = 2 * E.card / N * E.card := by ring
    rw [e] at h1
    have h3 := le_of_mul_le_mul_right h1 hMr
    rwa [div_le_iff₀ hNr] at h3
  have key : ∀ {M n k : ℝ}, 0 < n → 1 ≤ k → 2 * M ≤ (k + 1) * n →
      M / (n * k) ≤ 1 / 2 + 1 / (2 * k) := by
    intro M n k hn hk h
    have hk0 : 0 < k := by linarith
    rw [div_add_div _ _ two_ne_zero (mul_pos two_pos hk0).ne',
      div_le_div_iff₀ (mul_pos hn hk0) (mul_pos two_pos (mul_pos two_pos hk0))]
    nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 2 * k)]
  exact key hNr hk h2

theorem cor_avg_density_le {N : ℕ} {k α : ℝ} (hk : 1 ≤ k)
    (h : RuzsaSzemerediGraphAvg N k (α * N)) : α ≤ 1 / 2 + 1 / (2 * k) := by
  obtain ⟨E, col, hE, hkE, hsE⟩ := h
  have hc : (0 : ℝ) < (E.image col).card := by linarith
  have hc' : 0 < (E.image col).card := by exact_mod_cast hc
  obtain ⟨i, hi⟩ := card_pos.1 hc'
  obtain ⟨e, he, -⟩ := mem_image.1 hi
  have hM : 0 < E.card := card_pos.2 ⟨e, he⟩
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) e.1.isLt
  obtain ⟨-, h2⟩ := cor_matching_density hE hN hM
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : α ≤ (E.card : ℝ) / (N * (E.image col).card) := by
    rw [le_div_iff₀ (mul_pos hNr hc)]
    linarith
  have h4 : 1 / (2 * ((E.image col).card : ℝ)) ≤ 1 / (2 * k) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

end

end P0050
