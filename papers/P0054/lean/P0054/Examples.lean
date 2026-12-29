module

public import P0054.Uniform

@[expose] public section

namespace P0054

open B0165 Finset Real

noncomputable section

section General

variable {Ω S T : Type} [Fintype Ω] {μ : Ω → ℝ}

theorem condMutualInfo_self_left (hμ : IsLaw μ) (X : Ω → S) (Y : Ω → T) :
    condMutualInfo μ X Y X = 0 := by
  have e1 : entropy μ (fun ω => (X ω, X ω)) = entropy μ X :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp
  have e2 : entropy μ (fun ω => (X ω, Y ω, X ω)) = entropy μ (fun ω => (Y ω, X ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by
      simp only [Prod.mk.injEq]
      tauto
  unfold condMutualInfo
  rw [e1, e2]
  ring

theorem condMutualInfo_self_right (hμ : IsLaw μ) (X : Ω → S) (Y : Ω → T) :
    condMutualInfo μ X Y Y = 0 := by
  have e1 : entropy μ (fun ω => (Y ω, Y ω)) = entropy μ Y :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp
  have e2 : entropy μ (fun ω => (X ω, Y ω, Y ω)) = entropy μ (fun ω => (X ω, Y ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by
      simp only [Prod.mk.injEq]
      tauto
  unfold condMutualInfo
  rw [e1, e2]
  ring

theorem deficit_self (hμ : IsLaw μ) (X : Ω → S) (Y : Ω → T) :
    ingletonDeficit μ X Y X Y = 0 := by
  unfold ingletonDeficit
  rw [condMutualInfo_self_left hμ, condMutualInfo_self_right hμ]
  ring

end General

theorem isBiregular_eq_fin (n : ℕ) : IsBiregular (fun x y : Fin n => x = y) 1 1 := by
  refine ⟨fun x => card_eq_one.2 ⟨x, ?_⟩, fun y => card_eq_one.2 ⟨y, ?_⟩⟩
  · ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact eq_comm
  · ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton]

theorem cor_matching_literal {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {X Y : Ω → Fin 2}
    (hμ : IsLaw μ) (hE : IsUniformEdge (fun x y : Fin 2 => x = y) μ X Y) :
    condMutualInfo μ X Y X + condMutualInfo μ X X Y + condMutualInfo μ X Y X = 0 ∧
    mutualInfo μ X Y = log 2 ∧ entropy μ (fun ω => (X ω, Y ω)) = log 2 ∧
    singularValue (fun x y : Fin 2 => x = y) 0 = 1 ∧
    singularValue (fun x y : Fin 2 => x = y) 1 = 1 ∧
    ∀ C : ℝ, 0 < C →
      condMutualInfo μ X Y X + condMutualInfo μ X X Y + condMutualInfo μ X Y X <
        min (mutualInfo μ X Y)
            (2 * log (singularValue (fun x y : Fin 2 => x = y) 0 /
              singularValue (fun x y : Fin 2 => x = y) 1)) -
          C * log (entropy μ (fun ω => (X ω, Y ω))) := by
  have hb := isBiregular_eq_fin 2
  have hN : (edgeCount (fun x y : Fin 2 => x = y) : ℝ) = 2 := by
    rw [edgeCount_of_isBiregular hb]
    simp
  have hH : entropy μ (fun ω => (X ω, Y ω)) = log 2 := by
    rw [hE.entropy_pair hμ, hN]
  have hY : entropy μ Y = log 2 := by
    rw [hE.entropy_snd hμ hb]
    simp
  have hI : mutualInfo μ X Y = log 2 := by
    rw [(cor_uniform_entropies hb hμ hE).2.2, hN]
    norm_num
  have e3 : entropy μ (fun ω => (X ω, X ω, Y ω)) = entropy μ (fun ω => (X ω, Y ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by
      simp only [Prod.mk.injEq]
      tauto
  have hT : condMutualInfo μ X Y X + condMutualInfo μ X X Y + condMutualInfo μ X Y X = 0 := by
    rw [condMutualInfo_self_left hμ]
    unfold condMutualInfo
    rw [e3, hH, hY]
    ring
  have h0 : 0 ≤ singularValue (fun x y : Fin 2 => x = y) 0 :=
    (gramMap (fun x y : Fin 2 => x = y)).singularValues_nonneg 0
  have h1 : 0 ≤ singularValue (fun x y : Fin 2 => x = y) 1 :=
    (gramMap (fun x y : Fin 2 => x = y)).singularValues_nonneg 1
  have hσ0 : singularValue (fun x y : Fin 2 => x = y) 0 = 1 := by
    rw [← sqrt_sq h0, singularValue_zero_sq hb]
    norm_num
  have hσ1 : singularValue (fun x y : Fin 2 => x = y) 1 = 1 := by
    have h := singularValue_one_sq_of_codegree hb one_pos (by simp) 0 fun x x' hxx' =>
      card_eq_zero.2 (by
        ext y
        simp only [mem_filter, mem_univ, true_and, iff_false_intro (notMem_empty y), iff_false]
        exact fun hy => hxx' (hy.1.trans hy.2.symm))
    rw [← sqrt_sq h1, h]
    norm_num
  refine ⟨hT, hI, hH, hσ0, hσ1, fun C hC => ?_⟩
  rw [hT, hI, hH, hσ0, hσ1, div_one, log_one, mul_zero, min_eq_right (log_pos one_lt_two).le]
  have h2 : log 2 < 1 := by
    have := log_two_lt_d9
    norm_num at this
    linarith
  have hl : log (log 2) < 0 := log_neg (log_pos one_lt_two) h2
  have := mul_neg_of_pos_of_neg hC hl
  linarith

theorem isBiregular_ne_fin (n : ℕ) :
    IsBiregular (fun x y : Fin n => x ≠ y) (n - 1) (n - 1) := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · calc _ = (univ.erase x).card := congrArg card (by
          ext z
          simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq]
          exact not_congr eq_comm)
      _ = n - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  · calc _ = (univ.erase y).card := congrArg card (by
          ext z
          simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq])
      _ = n - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem cor_complement_facts {n : ℕ} (hn : 3 ≤ n) {Ω : Type} [Fintype Ω] {μ : Ω → ℝ}
    {X Y : Ω → Fin n} (hμ : IsLaw μ) (hE : IsUniformEdge (fun x y : Fin n => x ≠ y) μ X Y) :
    singularValue (fun x y : Fin n => x ≠ y) 0 = n - 1 ∧
    singularValue (fun x y : Fin n => x ≠ y) 1 = 1 ∧
    exp (-mutualInfo μ X Y) = 1 - 1 / n ∧ ingletonDeficit μ X Y X Y = 0 := by
  have hb := isBiregular_ne_fin n
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hc1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h0 : 0 ≤ singularValue (fun x y : Fin n => x ≠ y) 0 :=
    (gramMap (fun x y : Fin n => x ≠ y)).singularValues_nonneg 0
  have h1 : 0 ≤ singularValue (fun x y : Fin n => x ≠ y) 1 :=
    (gramMap (fun x y : Fin n => x ≠ y)).singularValues_nonneg 1
  refine ⟨?_, ?_, ?_, deficit_self hμ X Y⟩
  · rw [← sqrt_sq h0, singularValue_zero_sq hb, sqrt_mul_self (Nat.cast_nonneg _), hc1]
  · have h := singularValue_one_sq_of_codegree hb (by omega) (by simp; omega) (n - 2)
      fun x x' hxx' => by
        calc _ = ((univ.erase x).erase x').card := congrArg card (by
              ext z
              simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq]
              exact ⟨fun h => ⟨fun e => h.2 e.symm, fun e => h.1 e.symm⟩,
                fun h => ⟨fun e => h.2 e.symm, fun e => h.1 e.symm⟩⟩)
          _ = n - 2 := by
            rw [card_erase_of_mem (mem_erase.2 ⟨fun e => hxx' e.symm, mem_univ _⟩),
              card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
            omega
    have e : ((n - 1 : ℕ) : ℝ) - ((n - 2 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
      push_cast
      ring
    rw [← sqrt_sq h1, h, e, sqrt_one]
  · rw [exp_neg_mutualInfo hb hμ hE, hc1, Fintype.card_fin]
    have : (n : ℝ) ≠ 0 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp

theorem cor_unit_coefficient {C₂ C₃ : ℝ} (hC : C₂ < 1) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (X Y : Ω → Fin n),
      IsLaw μ ∧ IsUniformEdge (fun x y : Fin n => x ≠ y) μ X Y ∧
      log (singularValue (fun x y : Fin n => x ≠ y) 1 ^ 2 /
          singularValue (fun x y : Fin n => x ≠ y) 0) -
        C₂ * log (1 - exp (-mutualInfo μ X Y)) + C₃ < ingletonDeficit μ X Y X Y := by
  obtain ⟨m, hm⟩ := exists_nat_gt (exp ((C₃ + log 2) / (1 - C₂)))
  obtain ⟨n, hn3, hnm⟩ : ∃ n : ℕ, 3 ≤ n ∧ (m : ℝ) ≤ n :=
    ⟨m + 3, by omega, by push_cast; linarith⟩
  have hb := isBiregular_ne_fin n
  have hN : 0 < edgeCount (fun x y : Fin n => x ≠ y) := by
    have h := edgeCount_of_isBiregular hb
    have hp : (0 : ℝ) < (Fintype.card (Fin n) : ℝ) * ((n - 1 : ℕ) : ℝ) :=
      mul_pos (by simp; omega) (by exact_mod_cast (by omega : 0 < n - 1))
    rw [← h] at hp
    exact_mod_cast hp
  obtain ⟨Ω, _, μ, X, Y, hμ, hE⟩ := exists_isUniformEdge _ hN
  refine ⟨n, hn3, Ω, inferInstance, μ, X, Y, hμ, hE, ?_⟩
  obtain ⟨h0, h1, hI, hD⟩ := cor_complement_facts hn3 hμ hE
  rw [h0, h1, hI, hD, one_pow, sub_sub_cancel]
  simp only [one_div, log_inv]
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have h2 : log (n : ℝ) ≤ log 2 + log ((n : ℝ) - 1) := by
    rw [← log_mul two_ne_zero (by linarith)]
    exact log_le_log (by linarith) (by linarith)
  have hl : (C₃ + log 2) / (1 - C₂) < log n := by
    rw [lt_log_iff_exp_lt (by linarith)]
    linarith
  have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 1 - C₂)).1 hl
  linarith

end

end P0054
