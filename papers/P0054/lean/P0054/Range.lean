module

public import P0054.Extrema

@[expose] public section

namespace P0054

open B0165 Finset Real Filter Topology

noncomputable section

theorem cor_region_max (α β : ℝ) :
    min (1 - α - 2 * β) (min β (α - β)) ≤ 1 / 5 ∧
      (min (1 - α - 2 * β) (min β (α - β)) = 1 / 5 ↔ α = 2 / 5 ∧ β = 1 / 5) := by
  set c := min (1 - α - 2 * β) (min β (α - β)) with hc
  have h1 : c ≤ 1 - α - 2 * β := min_le_left _ _
  have h2 : c ≤ β := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : c ≤ α - β := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨by linarith, ⟨fun h => ?_, fun ⟨ha, hb⟩ => ?_⟩⟩
  · rw [h] at h1 h2 h3
    constructor <;> linarith
  · rw [hc, ha, hb, show (1 : ℝ) - 2 / 5 - 2 * (1 / 5) = 1 / 5 by norm_num,
      show (2 : ℝ) / 5 - 1 / 5 = 1 / 5 by norm_num, min_self, min_self]

section Square

variable {L R : Type} [Fintype L] [Fintype R] {E : L → R → Prop} {d₁ d₂ : ℕ} {Ω : Type}
  [Fintype Ω] {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R}

theorem cor_extension_shape_square (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 1 ≤ α + β) :
    extensionShape E α β = α * entropy μ X + β * entropy μ Y - mutualInfo μ X Y := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, mem_shapeValues hμ hE (fun _ => ()) _ _⟩ ?_
    rintro s ⟨Ω', S', _, μ', X', Y', W', hμ', hE', rfl⟩
    have ha1 : min α 1 ≤ 1 := min_le_right _ _
    have hb1 : min β 1 ≤ 1 := min_le_right _ _
    have hs : 1 ≤ min α 1 + min β 1 := by
      rcases le_total α 1 with k1 | k1
      · rcases le_total β 1 with k2 | k2
        · rw [min_eq_left k1, min_eq_left k2]
          exact hαβ
        · rw [min_eq_left k1, min_eq_right k2]
          linarith
      · rw [min_eq_right k1]
        linarith [le_min hβ zero_le_one]
    have h := upper_triangle_identity (X := X') (Y := Y') hμ' W' (min α 1) (min β 1)
    have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - min β 1)
      (condMutualInfo_nonneg hμ' W' X' Y')
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - min α 1)
      (condMutualInfo_nonneg hμ' W' Y' X')
    have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ min α 1 + min β 1 - 1)
      (mutualInfo_nonneg hμ' W' (fun ω => (X' ω, Y' ω)))
    have hd : α * entropy μ' X' + β * entropy μ' Y' - shapeValue μ' X' Y' W' α β -
        (min α 1 * entropy μ' X' + min β 1 * entropy μ' Y' -
          shapeValue μ' X' Y' W' (min α 1) (min β 1)) =
        (α - min α 1) * mutualInfo μ' X' W' + (β - min β 1) * mutualInfo μ' Y' W' := by
      unfold shapeValue condEntropy mutualInfo
      ring
    have h4 := mul_nonneg (sub_nonneg.2 (min_le_left α 1)) (mutualInfo_nonneg hμ' X' W')
    have h5 := mul_nonneg (sub_nonneg.2 (min_le_left β 1)) (mutualInfo_nonneg hμ' Y' W')
    rw [hE'.entropy_fst hμ' hb, hE'.entropy_snd hμ' hb,
      mutualInfo_eq_of_uniform hb hμ hE hμ' hE'] at h
    rw [hE'.entropy_fst hμ' hb, hE'.entropy_snd hμ' hb] at hd
    rw [hE.entropy_fst hμ hb, hE.entropy_snd hμ hb]
    linarith
  · have h := le_extensionShape hb hμ hE (fun _ => ()) hα hβ
    rwa [shapeValue_unit X Y hμ] at h

end Square

section Lines

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
  {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → K × K} {Y : Ω → LineHyperplane K}

theorem cor_line_uniform_loss (hQ : 4 ≤ Fintype.card K) (hμ : IsLaw μ)
    (hE : IsUniformEdge lineIncidence μ X Y) :
    log (Fintype.card K : ℝ) / 5 - (4 / 5 * log 2 + log (5 / 4) / 5) ≤
        shapeValue μ X Y (fun ω => (Y ω).1) (2 / 5) (1 / 5) - minimalShape μ X Y (2 / 5) (1 / 5) ∧
      (Fintype.card K = 4 →
        shapeValue μ X Y (fun ω => (Y ω).1) (2 / 5) (1 / 5) - minimalShape μ X Y (2 / 5) (1 / 5) =
          log (Fintype.card K : ℝ) / 5 - (4 / 5 * log 2 + log (5 / 4) / 5)) := by
  obtain ⟨e1, e2⟩ := cor_line_values hQ hμ hE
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
  have hd : log ((Fintype.card K : ℝ) + 1) - log (Fintype.card K : ℝ) =
      log (1 + 1 / (Fintype.card K : ℝ)) := by
    rw [← log_div hq2.ne' hq0.ne']
    congr 1
    field_simp
  rw [e1, e2, hsq, h2]
  refine ⟨?_, fun h4 => ?_⟩
  · have hle : log (1 + 1 / (Fintype.card K : ℝ)) ≤ log (5 / 4) := by
      refine log_le_log (by positivity) ?_
      have : 1 / (Fintype.card K : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hq4
      linarith
    linarith
  · have hc : (Fintype.card K : ℝ) = 4 := by exact_mod_cast h4
    have he : log (1 + 1 / (Fintype.card K : ℝ)) = log (5 / 4) := by
      rw [hc]
      norm_num
    linarith

theorem cor_line_loss_sharp (hQ : 4 ≤ Fintype.card K) (hμ : IsLaw μ)
    (hE : IsUniformEdge lineIncidence μ X Y) :
    Tendsto (fun β : ℝ => shapeValue μ X Y (fun ω => (Y ω).1) (2 * β) β -
        minimalShape μ X Y (2 * β) β -
          min (1 - 2 * β - 2 * β) (min β (2 * β - β)) * log (Fintype.card K : ℝ))
      (𝓝[>] 0) (𝓝 (-log 2)) := by
  have hq4 : (4 : ℝ) ≤ Fintype.card K := by exact_mod_cast hQ
  have hl : 0 ≤ log (Fintype.card K : ℝ) := log_nonneg (by linarith)
  have hl2 : 0 < log 2 := log_pos one_lt_two
  simp_rw [cor_line_region_formula hQ hμ hE]
  have hc : Continuous fun β : ℝ =>
      min ((1 - 2 * β - 2 * β) * log (Fintype.card K : ℝ) -
          β * log (1 + 1 / (Fintype.card K : ℝ)))
        (min (β * log (2 * ((Fintype.card K : ℝ) - 1)) - (1 - 2 * β) * log 2)
          ((2 * β - β) * log (Fintype.card K : ℝ) -
            β * log (1 + 1 / (Fintype.card K : ℝ)) - (1 - β) * log 2)) -
        min (1 - 2 * β - 2 * β) (min β (2 * β - β)) * log (Fintype.card K : ℝ) := by
    fun_prop
  convert (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) using 2
  simp only [mul_zero, sub_zero, zero_mul, one_mul, zero_sub, sub_self, min_self,
    min_eq_right zero_le_one, min_eq_right (show -log 2 ≤ log (Fintype.card K : ℝ) by linarith)]

end Lines

end

end P0054
