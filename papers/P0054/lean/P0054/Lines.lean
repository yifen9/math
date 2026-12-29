module

public import B0165

@[expose] public section

namespace P0054

open B0165 Finset Real Filter Topology

noncomputable section

section Law

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
  {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → K × K} {Y : Ω → LineHyperplane K}

theorem line_shape_value (hQ : 4 ≤ Fintype.card K) (hμ : IsLaw μ)
    (hE : IsUniformEdge lineIncidence μ X Y) (α β : ℝ) :
    shapeValue μ X Y (fun ω => (Y ω).1) α β =
      α * log (Fintype.card K : ℝ) +
        β * (log 2 + log ((Fintype.card K : ℝ) - 1)) - log 2 := by
  obtain ⟨-, -, -, eW, eXW, eYW, eXYW, -⟩ := lineIncidence_entropies hQ hμ hE
  simp only [shapeValue, condEntropy, condMutualInfo, eW, eXW, eYW, eXYW]
  ring

theorem line_minimal_shape (hQ : 4 ≤ Fintype.card K) (hμ : IsLaw μ)
    (hE : IsUniformEdge lineIncidence μ X Y) (α β : ℝ) :
    minimalShape μ X Y α β =
      max (α * (2 * log (Fintype.card K : ℝ)) +
          β * (log ((Fintype.card K : ℝ) + 1) + log (Fintype.card K : ℝ) +
            log ((Fintype.card K : ℝ) - 1) + log 2) - (log (Fintype.card K : ℝ) + log 2))
        (max (α * (log (Fintype.card K : ℝ) - log 2))
          (β * (log ((Fintype.card K : ℝ) + 1) + log ((Fintype.card K : ℝ) - 1)))) := by
  obtain ⟨eX, eY, eXY, -, -, -, -, eYX⟩ := lineIncidence_entropies hQ hμ hE
  simp only [minimalShape, condEntropy, mutualInfo, eX, eY, eXY, eYX]
  congr 1
  · ring
  · congr 1 <;> ring

theorem cor_line_values (hQ : 4 ≤ Fintype.card K) (hμ : IsLaw μ)
    (hE : IsUniformEdge lineIncidence μ X Y) :
    minimalShape μ X Y (2 / 5) (1 / 5) = log ((Fintype.card K : ℝ) ^ 2 - 1) / 5 ∧
    shapeValue μ X Y (fun ω => (Y ω).1) (2 / 5) (1 / 5) =
      2 / 5 * log (Fintype.card K : ℝ) + log (2 * ((Fintype.card K : ℝ) - 1)) / 5 -
        log 2 := by
  have hq4 : (4 : ℝ) ≤ Fintype.card K := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith
  have hq1 : (0 : ℝ) < (Fintype.card K : ℝ) - 1 := by linarith
  have hq2 : (0 : ℝ) < (Fintype.card K : ℝ) + 1 := by linarith
  have hsq : log ((Fintype.card K : ℝ) ^ 2 - 1) =
      log ((Fintype.card K : ℝ) + 1) + log ((Fintype.card K : ℝ) - 1) := by
    rw [← log_mul hq2.ne' hq1.ne']
    ring_nf
  have h2 : log (2 * ((Fintype.card K : ℝ) - 1)) = log 2 + log ((Fintype.card K : ℝ) - 1) :=
    log_mul two_ne_zero hq1.ne'
  have hb1 : log (Fintype.card K : ℝ) ≤ log ((Fintype.card K : ℝ) + 1) :=
    log_le_log hq0 (by linarith)
  have ha2 : log (Fintype.card K : ℝ) ≤ log 2 + log ((Fintype.card K : ℝ) - 1) := by
    rw [← log_mul two_ne_zero hq1.ne']
    exact log_le_log hq0 (by linarith)
  have hc : 0 ≤ log 2 := log_nonneg one_le_two
  refine ⟨?_, ?_⟩
  · rw [line_minimal_shape hQ hμ hE, hsq, max_three_eq] <;> linarith
  · rw [line_shape_value hQ hμ hE, h2]
    ring

theorem cor_line_region_formula (hQ : 4 ≤ Fintype.card K) (hμ : IsLaw μ)
    (hE : IsUniformEdge lineIncidence μ X Y) (α β : ℝ) :
    shapeValue μ X Y (fun ω => (Y ω).1) α β - minimalShape μ X Y α β =
      min ((1 - α - 2 * β) * log (Fintype.card K : ℝ) -
          β * log (1 + 1 / (Fintype.card K : ℝ)))
        (min (β * log (2 * ((Fintype.card K : ℝ) - 1)) - (1 - α) * log 2)
          ((α - β) * log (Fintype.card K : ℝ) - β * log (1 + 1 / (Fintype.card K : ℝ)) -
            (1 - β) * log 2)) := by
  have hq4 : (4 : ℝ) ≤ Fintype.card K := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith
  have hq1 : (0 : ℝ) < (Fintype.card K : ℝ) - 1 := by linarith
  have h1 : log (1 + 1 / (Fintype.card K : ℝ)) =
      log ((Fintype.card K : ℝ) + 1) - log (Fintype.card K : ℝ) := by
    rw [← log_div (by linarith) hq0.ne']
    congr 1
    field_simp
  have h2 : log (2 * ((Fintype.card K : ℝ) - 1)) = log 2 + log ((Fintype.card K : ℝ) - 1) :=
    log_mul two_ne_zero hq1.ne'
  rw [line_shape_value hQ hμ hE, line_minimal_shape hQ hμ hE, ← min_sub_sub_left,
    ← min_sub_sub_left, h1, h2]
  congr 1
  · ring
  · congr 1 <;> ring

theorem cor_line_region_bound (hQ : 4 ≤ Fintype.card K) (hμ : IsLaw μ)
    (hE : IsUniformEdge lineIncidence μ X Y) {α β : ℝ}
    (hc : 0 < min (1 - α - 2 * β) (min β (α - β))) :
    min (1 - α - 2 * β) (min β (α - β)) * log (Fintype.card K : ℝ) - log 2 ≤
      shapeValue μ X Y (fun ω => (Y ω).1) α β - minimalShape μ X Y α β := by
  set c := min (1 - α - 2 * β) (min β (α - β))
  have hc1 : c ≤ 1 - α - 2 * β := min_le_left _ _
  have hc2 : c ≤ β := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ α - β := (min_le_right _ _).trans (min_le_right _ _)
  have hβ : 0 < β := hc.trans_le hc2
  have hβ1 : β ≤ 1 := by linarith
  have hα : 0 ≤ α := by linarith
  have hq4 : (4 : ℝ) ≤ Fintype.card K := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith
  have hl : 0 ≤ log (Fintype.card K : ℝ) := log_nonneg (by linarith)
  have hlo : log (1 + 1 / (Fintype.card K : ℝ)) ≤ log 2 := by
    refine log_le_log (by positivity) ?_
    have : 1 / (Fintype.card K : ℝ) ≤ 1 := by
      rw [div_le_one hq0]
      linarith
    linarith
  have h2q : log (Fintype.card K : ℝ) ≤ log (2 * ((Fintype.card K : ℝ) - 1)) :=
    log_le_log hq0 (by linarith)
  have hl2 : 0 ≤ log 2 := log_nonneg one_le_two
  have p1 : 0 ≤ (1 - α - 2 * β - c) * log (Fintype.card K : ℝ) :=
    mul_nonneg (by linarith) hl
  have p2 : 0 ≤ (β - c) * log (Fintype.card K : ℝ) := mul_nonneg (by linarith) hl
  have p3 : 0 ≤ (α - β - c) * log (Fintype.card K : ℝ) := mul_nonneg (by linarith) hl
  have p4 : β * log (1 + 1 / (Fintype.card K : ℝ)) ≤ β * log 2 :=
    mul_le_mul_of_nonneg_left hlo hβ.le
  have p5 : β * log (Fintype.card K : ℝ) ≤ β * log (2 * ((Fintype.card K : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left h2q hβ.le
  have p6 : β * log 2 ≤ log 2 := mul_le_of_le_one_left hl2 hβ1
  have p7 : 0 ≤ α * log 2 := mul_nonneg hα hl2
  rw [cor_line_region_formula hQ hμ hE]
  refine le_min ?_ (le_min ?_ ?_) <;> linarith

end Law

theorem exists_line_edge (s : ℕ) (hs : 2 ≤ s) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : CharP K 2),
      Fintype.card K = 2 ^ s ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (X : Ω → K × K) (Y : Ω → LineHyperplane K),
        IsLaw μ ∧ IsUniformEdge lineIncidence μ X Y := by
  let _ : Fintype (GaloisField 2 s) := Fintype.ofFinite _
  classical
  have hcard : Fintype.card (GaloisField 2 s) = 2 ^ s := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 s (by omega)]
  have hQ : 4 ≤ Fintype.card (GaloisField 2 s) := by
    rw [hcard]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right two_pos hs
  have hpos : 0 < edgeCount (lineIncidence (K := GaloisField 2 s)) := by
    have := edgeCount_lineIncidence (K := GaloisField 2 s)
    have h4 : (4 : ℝ) ≤ Fintype.card (GaloisField 2 s) := by exact_mod_cast hQ
    have : (0 : ℝ) < edgeCount (lineIncidence (K := GaloisField 2 s)) := by
      rw [this]
      have h16 : (16 : ℝ) ≤ (Fintype.card (GaloisField 2 s) : ℝ) ^ 2 := by nlinarith
      exact mul_pos (by positivity) (by linarith)
    exact_mod_cast this
  obtain ⟨Ω, _, μ, X, Y, hμ, hE⟩ := exists_isUniformEdge _ hpos
  exact ⟨GaloisField 2 s, inferInstance, inferInstance, inferInstance, inferInstance, hcard, Ω,
    inferInstance, μ, X, Y, hμ, hE⟩

theorem log_entropy_line_le {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → K × K} {Y : Ω → LineHyperplane K}
    (hQ : 4 ≤ Fintype.card K) (hμ : IsLaw μ) (hE : IsUniformEdge lineIncidence μ X Y)
    (C : ℝ) :
    C * log (entropy μ (fun ω => (X ω, Y ω))) ≤ |C| * log (4 * log (Fintype.card K : ℝ)) := by
  obtain ⟨-, hH, -⟩ := lineIncidence_shape hQ hμ hE
  set q : ℝ := (Fintype.card K : ℝ) with hq
  have hq4 : (4 : ℝ) ≤ q := by rw [hq]; exact_mod_cast hQ
  have h16 : (16 : ℝ) ≤ q ^ 2 := by nlinarith
  have hEpos : 0 < q ^ 2 * (q ^ 2 - 1) := mul_pos (by positivity) (by linarith)
  have hH1 : 1 ≤ log (q ^ 2 * (q ^ 2 - 1)) := by
    rw [le_log_iff_exp_le hEpos]
    have := exp_one_lt_d9
    nlinarith
  have hH2 : log (q ^ 2 * (q ^ 2 - 1)) ≤ 4 * log q := by
    rw [show 4 * log q = log (q ^ 4) by rw [log_pow]; push_cast; ring]
    exact log_le_log hEpos (by nlinarith)
  rw [hH]
  calc C * log (log (q ^ 2 * (q ^ 2 - 1))) ≤ |C| * log (log (q ^ 2 * (q ^ 2 - 1))) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (log_nonneg hH1)
    _ ≤ |C| * log (4 * log q) :=
        mul_le_mul_of_nonneg_left (log_le_log (by linarith) hH2) (abs_nonneg C)

theorem cor_line_region {α β : ℝ} (hc : 0 < min (1 - α - 2 * β) (min β (α - β))) (C D : ℝ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : CharP K 2),
      4 ≤ Fintype.card K ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (X : Ω → K × K) (Y : Ω → LineHyperplane K),
        IsLaw μ ∧ IsUniformEdge lineIncidence μ X Y ∧
          minimalShape μ X Y α β + C * log (entropy μ (fun ω => (X ω, Y ω))) + D <
            shapeValue μ X Y (fun ω => (Y ω).1) α β := by
  set c := min (1 - α - 2 * β) (min β (α - β)) with hcdef
  have h5 : 0 < 5 * c := by linarith
  obtain ⟨s, hs2, hgap⟩ := exists_galoisField_gap (C / (5 * c)) ((D + log 2) / (5 * c) - log 2)
  obtain ⟨K, _, _, _, _, hcard, Ω, _, μ, X, Y, hμ, hE⟩ := exists_line_edge s hs2
  have hQ : 4 ≤ Fintype.card K := by
    rw [hcard]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right two_pos hs2
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hQ, Ω, inferInstance,
    μ, X, Y, hμ, hE, ?_⟩
  have hb := cor_line_region_bound hQ hμ hE hc
  rw [← hcdef] at hb
  have hCH := log_entropy_line_le hQ hμ hE C
  have hlq : log (Fintype.card K : ℝ) = s * log 2 := by
    rw [hcard]
    push_cast
    rw [log_pow]
  rw [hlq] at hb hCH
  rw [abs_div, abs_of_pos h5] at hgap
  have e : |C| / (5 * c) * log (4 * (s * log 2)) + ((D + log 2) / (5 * c) - log 2) =
      (|C| * log (4 * (s * log 2)) + D + log 2) / (5 * c) - log 2 := by ring
  rw [e] at hgap
  have h1 : (|C| * log (4 * (s * log 2)) + D + log 2) / (5 * c) < s * log 2 / 5 := by linarith
  rw [div_lt_iff₀ h5] at h1
  linarith

section Law

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
  {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → K × K} {Y : Ω → LineHyperplane K}

theorem cor_line_signs (hQ : 4 ≤ Fintype.card K) (hμ : IsLaw μ)
    (hE : IsUniformEdge lineIncidence μ X Y) :
    ((Fintype.card K = 4 ∨ Fintype.card K = 8 ∨ Fintype.card K = 16) →
      shapeValue μ X Y (fun ω => (Y ω).1) (2 / 5) (1 / 5) <
        minimalShape μ X Y (2 / 5) (1 / 5)) ∧
    (32 ≤ Fintype.card K →
      minimalShape μ X Y (2 / 5) (1 / 5) <
        shapeValue μ X Y (fun ω => (Y ω).1) (2 / 5) (1 / 5)) := by
  rw [lineIncidence_shape_eq hQ hμ hE]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hneg : log ((Fintype.card K : ℝ) ^ 2 / (16 * ((Fintype.card K : ℝ) + 1))) < 0 := by
      rcases h with h | h | h <;> rw [h] <;> exact log_neg (by norm_num) (by norm_num)
    linarith
  · have hq : (32 : ℝ) ≤ Fintype.card K := by exact_mod_cast h
    have hpos : 0 < log ((Fintype.card K : ℝ) ^ 2 / (16 * ((Fintype.card K : ℝ) + 1))) := by
      refine log_pos ?_
      rw [one_lt_div (by positivity)]
      nlinarith
    linarith

theorem cor_line_class (hQ : 4 ≤ Fintype.card K) :
    (3 : ℝ) ≤ edgeCount (lineIncidence (K := K)) ∧
    0 < singularValue (lineIncidence (K := K)) 1 ^ 2 ∧
    singularValue (lineIncidence (K := K)) 1 ^ 2 ≤ ((Fintype.card K ^ 2 - 1 : ℕ) : ℝ) ∧
    singularValue (lineIncidence (K := K)) 1 ^ 2 / ((Fintype.card K / 2 : ℕ) : ℝ) =
      2 * (Fintype.card K : ℝ) - 1 ∧
    (IsLaw μ → IsUniformEdge lineIncidence μ X Y → log 2 < mutualInfo μ X Y) := by
  have hq4 : (4 : ℝ) ≤ Fintype.card K := by exact_mod_cast hQ
  have hsv := singularValue_lineIncidence hQ
  obtain ⟨m, hm⟩ := two_dvd_card (K := K)
  have hm' : ((Fintype.card K / 2 : ℕ) : ℝ) = (Fintype.card K : ℝ) / 2 := by
    rw [hm, Nat.mul_div_cancel_left _ two_pos]
    push_cast
    ring
  have h1 : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow _ _ Fintype.card_pos
  refine ⟨?_, ?_, ?_, ?_, fun hμ hE => ?_⟩
  · rw [edgeCount_lineIncidence]
    nlinarith
  · rw [hsv]
    nlinarith
  · rw [hsv, Nat.cast_sub h1]
    push_cast
    linarith
  · rw [hsv, hm']
    field_simp
  · rw [(lineIncidence_shape hQ hμ hE).1]
    exact log_lt_log (by norm_num) (by linarith)

theorem cor_line_ratio (hQ : 4 ≤ Fintype.card K) (hμ : IsLaw μ)
    (hE : IsUniformEdge lineIncidence μ X Y) :
    (shapeValue μ X Y (fun ω => (Y ω).1) (2 / 5) (1 / 5) - minimalShape μ X Y (2 / 5) (1 / 5)) /
        entropy μ (fun ω => (X ω, Y ω)) =
      log ((Fintype.card K : ℝ) ^ 2 / (16 * ((Fintype.card K : ℝ) + 1))) / 5 /
        log ((Fintype.card K : ℝ) ^ 2 * ((Fintype.card K : ℝ) ^ 2 - 1)) := by
  rw [lineIncidence_shape_eq hQ hμ hE, (lineIncidence_shape hQ hμ hE).2.1]
  ring

end Law

theorem line_ratio_close (x : ℝ) (hx4 : 4 ≤ x) :
    |log (x ^ 2 / (16 * (x + 1))) / 5 / log (x ^ 2 * (x ^ 2 - 1)) - 1 / 20| ≤
      20 * log 2 / (20 * (3 * log x)) := by
  have hL : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hx2 : 0 < x ^ 2 := pow_pos hx0 2
  have hx3 : 0 < x ^ 2 - 1 := by nlinarith
  have hA : log (x ^ 2 / (16 * (x + 1))) = 2 * log x - 4 * log 2 - log (x + 1) := by
    rw [log_div hx2.ne' (by positivity), log_mul (by norm_num) hx1.ne', log_pow,
      show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    push_cast
    ring
  have hB : log (x ^ 2 * (x ^ 2 - 1)) = 2 * log x + log (x ^ 2 - 1) := by
    rw [log_mul hx2.ne' hx3.ne', log_pow]
    push_cast
    ring
  have h1 : log x ≤ log (x + 1) := log_le_log hx0 (by linarith)
  have h2 : log (x + 1) ≤ log x + log 2 := by
    rw [← log_mul hx0.ne' two_ne_zero]
    exact log_le_log hx1 (by linarith)
  have hsq : log (x ^ 2) = 2 * log x := by
    rw [log_pow]
    push_cast
    ring
  have h3 : log (x ^ 2 - 1) ≤ 2 * log x := by
    rw [← hsq]
    exact log_le_log hx3 (by linarith)
  have h4 : 2 * log x - log 2 ≤ log (x ^ 2 - 1) := by
    have e : log (x ^ 2 / 2) = 2 * log x - log 2 := by rw [log_div hx2.ne' two_ne_zero, hsq]
    rw [← e]
    exact log_le_log (by positivity) (by nlinarith)
  have hl2 : log 2 ≤ log x := log_le_log two_pos (by linarith)
  rw [hA, hB]
  have hBpos : 3 * log x ≤ 2 * log x + log (x ^ 2 - 1) := by linarith
  have hB0 : 0 < 2 * log x + log (x ^ 2 - 1) := by linarith
  have hBne := hB0.ne'
  rw [show (2 * log x - 4 * log 2 - log (x + 1)) / 5 / (2 * log x + log (x ^ 2 - 1)) - 1 / 20 =
      (4 * (2 * log x - 4 * log 2 - log (x + 1)) - (2 * log x + log (x ^ 2 - 1))) /
        (20 * (2 * log x + log (x ^ 2 - 1))) by field_simp; ring,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 20 * (2 * log x + log (x ^ 2 - 1)))]
  have hnum : |4 * (2 * log x - 4 * log 2 - log (x + 1)) - (2 * log x + log (x ^ 2 - 1))| ≤
      20 * log 2 := by
    rw [abs_le]
    constructor <;> linarith
  calc |4 * (2 * log x - 4 * log 2 - log (x + 1)) - (2 * log x + log (x ^ 2 - 1))| /
        (20 * (2 * log x + log (x ^ 2 - 1)))
      ≤ 20 * log 2 / (20 * (2 * log x + log (x ^ 2 - 1))) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ 20 * log 2 / (20 * (3 * log x)) :=
        div_le_div_of_nonneg_left (by positivity) (by nlinarith) (by linarith)

theorem tendsto_line_ratio :
    Tendsto (fun r : ℕ => log (((2 : ℝ) ^ r) ^ 2 / (16 * ((2 : ℝ) ^ r + 1))) / 5 /
      log (((2 : ℝ) ^ r) ^ 2 * (((2 : ℝ) ^ r) ^ 2 - 1))) atTop (𝓝 (1 / 20)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  refine ⟨max n 2, fun r hr => ?_⟩
  have hr2 : 2 ≤ r := le_of_max_le_right hr
  have hrn : (n : ℝ) ≤ r := by exact_mod_cast le_of_max_le_left hr
  have hL : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hr0 : (0 : ℝ) < r := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    linarith
  have hx4 : (4 : ℝ) ≤ 2 ^ r := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr2
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (line_ratio_close _ hx4) ?_
  have hL' := hL.ne'
  have hr' := hr0.ne'
  rw [log_pow, show 20 * log 2 / (20 * (3 * (r * log 2))) = 1 / (3 * r) by field_simp,
    div_lt_iff₀ (by linarith)]
  have h1 : 1 < ε * r := by
    rw [div_lt_iff₀ hε] at hn
    nlinarith
  nlinarith

end

end P0054
