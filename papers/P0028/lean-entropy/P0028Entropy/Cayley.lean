module

public import P0028Entropy.Theorems
public import B0039.Comparison.LogObstruction

@[expose] public section

namespace P0028Entropy

open Finset B0116

noncomputable section

variable (p : ℕ) [Fact p.Prime]

local notation "SL₃" => Matrix.SpecialLinearGroup (Fin 3) (ZMod p)

def cayleySign (s : Bool) : ZMod p := if s then 1 else -1

theorem cayleySign_not (s : Bool) : cayleySign p (!s) = -cayleySign p s := by
  cases s <;> simp [cayleySign]

def cayleyAdj (g h : SL₃) : ℕ :=
  #(univ.filter fun x : Fin 3 × Fin 3 × Bool =>
    x.1 ≠ x.2.1 ∧ h = g * elementary x.1 x.2.1 (cayleySign p x.2.2))

theorem cayleyAdj_symm (g h : SL₃) : cayleyAdj p g h = cayleyAdj p h g := by
  unfold cayleyAdj
  refine card_nbij' (fun x => (x.1, x.2.1, !x.2.2)) (fun x => (x.1, x.2.1, !x.2.2))
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [hx.2, mul_assoc, cayleySign_not, elementary_mul_neg, mul_one]
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [hx.2, mul_assoc, cayleySign_not, elementary_mul_neg, mul_one]
  · intro x _
    simp
  · intro x _
    simp

theorem cayleyAdj_row_sum (g : SL₃) : ∑ h, cayleyAdj p g h = 12 := by
  have H := card_eq_sum_card_fiberwise
    (s := univ.filter fun x : Fin 3 × Fin 3 × Bool => x.1 ≠ x.2.1) (t := univ)
    (f := fun x => g * elementary x.1 x.2.1 (cayleySign p x.2.2))
    (fun _ _ => mem_coe.2 (mem_univ _))
  have h12 : #(univ.filter fun x : Fin 3 × Fin 3 × Bool => x.1 ≠ x.2.1) = 12 := by decide
  rw [h12] at H
  rw [H]
  refine sum_congr rfl fun h _ => ?_
  unfold cayleyAdj
  rw [filter_filter]
  exact congrArg card (filter_congr fun x _ => and_congr_right fun _ => eq_comm)

def cayleyGraph : B0039.RegMultigraph 12 where
  V := SL₃
  adj := cayleyAdj p
  symm := cayleyAdj_symm p
  row_sum := cayleyAdj_row_sum p

theorem le_card_specialLinear : p ≤ Fintype.card SL₃ := by
  have hinj : Function.Injective fun t : ZMod p => (elementary (0 : Fin 3) 1 t : SL₃) := by
    intro s t h
    have := congrArg (fun g : SL₃ => (g : Matrix (Fin 3) (Fin 3) (ZMod p)) 0 1) h
    simpa [elementary_apply] using this
  have := Fintype.card_le_of_injective _ hinj
  rwa [ZMod.card] at this

theorem cor_sl3 : B0039.NoHadamardExpanders → ∀ c : ℝ, 0 < c → c < 1 / (27701 * Real.logb 2 13) →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∃ X : B0039.HadamardSpace, ¬ B0039.PoincareBound (cayleyGraph p) X (c * Real.log p) := by
  intro hH c hc hc'
  have hL : 0 < Real.logb 2 13 := Real.logb_pos one_lt_two (by norm_num)
  have hcL : c * (27701 * Real.logb 2 13) < 1 := (lt_div_iff₀ (mul_pos (by norm_num) hL)).1 hc'
  refine ⟨⌈Real.exp (1 / c)⌉₊ + 2, fun p _ hp0 => ?_⟩
  by_contra hall
  have hall' : ∀ X : B0039.HadamardSpace, B0039.PoincareBound (cayleyGraph p) X (c * Real.log p) :=
    fun X => by_contra fun hX => hall ⟨X, hX⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hexp : Real.exp (1 / c) ≤ p :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp (1 / c)⌉₊ ≤ p))
  have hlogp : 1 / c ≤ Real.log p :=
    (Real.log_exp (1 / c)).symm.le.trans (Real.log_le_log (Real.exp_pos _) hexp)
  have hb1 : 1 ≤ c * Real.log p := by
    have := mul_le_mul_of_nonneg_left hlogp hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  have hcard : p ≤ Fintype.card (cayleyGraph p).V := le_card_specialLinear p
  have hn : 2 ≤ Fintype.card (cayleyGraph p).V := hp2.trans hcard
  have h := B0039.log_obstruction hH (by norm_num) (cayleyGraph p) hn hb1 hall'
  have e13 : ((12 : ℕ) : ℝ) + 1 = 13 := by norm_num
  rw [e13] at h
  have hlp : Real.logb 2 p ≤ Real.logb 2 (Fintype.card (cayleyGraph p).V) :=
    Real.logb_le_logb_of_le (by norm_num) hpR (by exact_mod_cast hcard)
  have hlogpos : 0 < Real.log p := lt_of_lt_of_le (one_div_pos.2 hc) hlogp
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hge : Real.log p < Real.logb 2 p := by
    rw [Real.logb, lt_div_iff₀ hl2]
    nlinarith [mul_pos hlogpos (sub_pos.2 hl2')]
  have hlt : 27701 * (c * Real.log p) * Real.logb 2 13 < Real.log p := by
    have := mul_lt_mul_of_pos_right hcL hlogpos
    nlinarith
  linarith

end

end P0028Entropy
