module

public import P0057Exact.Sizes

@[expose] public section

namespace P0057Exact

open Finset Matrix B0173 B0118
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

theorem cor_walk {K : ℝ} (hK : 1 ≤ K) {a : ℝ} (ha : 0 < a) {s : Fin n → ℝ}
    (hs : ∀ i, a ≤ s i ∧ s i ≤ a * K) (ψ : (Fin n → Fin 2) → ℂ) (v : ℕ → Fin n) (t : ℕ) :
    biasedEnergy s ψ (v 0) (v t) ≤
      (2 * K ^ 2) ^ Nat.clog 2 t * ∑ i ∈ range t, biasedEnergy s ψ (v i) (v (i + 1)) :=
  (exchangeEnergyBounds K hK a ha n s hs ψ).2 v t (Nat.clog 2 t) (Nat.le_pow_clog one_lt_two t)

def occupationMeasure (s : Fin n → ℝ) (c : Fin n → Fin 2) : ℝ :=
  ∏ k, (if c k = 1 then (s k ^ 2)⁻¹ else 1) / (1 + (s k ^ 2)⁻¹)

def exclusionEnergy (s : Fin n → ℝ) (F : (Fin n → Fin 2) → ℂ) (i j : Fin n) : ℝ :=
  ∑ c, if c i = 0 ∧ c j = 0 then
    occupationMeasure s c * ‖F (Function.update c i 1) - F (Function.update c j 1)‖ ^ 2 else 0

def amplitude (s : Fin n → ℝ) (c : Fin n → Fin 2) : ℝ :=
  ∏ k, if c k = 1 then (s k)⁻¹ else 1

def partitionFactor (s : Fin n → ℝ) : ℝ :=
  ∏ k, (1 + (s k ^ 2)⁻¹)

theorem amplitude_pos {s : Fin n → ℝ} (hs : ∀ k, 0 < s k) (c : Fin n → Fin 2) :
    0 < amplitude s c :=
  Finset.prod_pos fun k _ => by
    split_ifs
    · exact inv_pos.2 (hs k)
    · exact one_pos

theorem partitionFactor_pos (s : Fin n → ℝ) : 0 < partitionFactor s :=
  Finset.prod_pos fun _ _ => by positivity

theorem occupationMeasure_eq (s : Fin n → ℝ) (c : Fin n → Fin 2) :
    occupationMeasure s c = amplitude s c ^ 2 / partitionFactor s := by
  unfold occupationMeasure amplitude partitionFactor
  rw [Finset.prod_div_distrib, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs
  · rw [inv_pow]
  · rw [one_pow]

theorem sqrt_occupationMeasure {s : Fin n → ℝ} (hs : ∀ k, 0 < s k) (c : Fin n → Fin 2) :
    Real.sqrt (occupationMeasure s c) = amplitude s c / Real.sqrt (partitionFactor s) := by
  rw [occupationMeasure_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (amplitude_pos hs c).le]

theorem amplitude_update {s : Fin n → ℝ} (hs : ∀ k, 0 < s k) {c : Fin n → Fin 2} {k : Fin n}
    (hk : c k = 1) : s k * amplitude s c = amplitude s (Function.update c k 0) := by
  unfold amplitude
  rw [← Finset.mul_prod_erase univ _ (mem_univ k), ← Finset.mul_prod_erase univ _ (mem_univ k)]
  have hrest : ∏ x ∈ univ.erase k, (if c x = 1 then (s x)⁻¹ else 1) =
      ∏ x ∈ univ.erase k, (if Function.update c k 0 x = 1 then (s x)⁻¹ else 1) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest, Function.update_self, ite_eq_left hk, ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
    one_mul,
    ← mul_assoc, mul_inv_cancel₀ (hs k).ne', one_mul]

theorem comp_swap_eq_update {c : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j) (hi : c i = 1)
    (hj : c j = 0) : c ∘ Equiv.swap i j = Function.update (Function.update c i 0) j 1 := by
  funext x
  rcases eq_or_ne x j with rfl | hxj
  · rw [Function.update_self, Function.comp_apply, Equiv.swap_apply_right, hi]
  · rw [Function.update_of_ne hxj, Function.comp_apply]
    rcases eq_or_ne x i with rfl | hxi
    · rw [Function.update_self, Equiv.swap_apply_left, hj]
    · rw [Function.update_of_ne hxi, Equiv.swap_apply_of_ne_of_ne hxi hxj]

theorem norm_sq_exchange_eq {s : Fin n → ℝ} (hs : ∀ k, 0 < s k) (F : (Fin n → Fin 2) → ℂ)
    {i j : Fin n} (hij : i ≠ j) {c : Fin n → Fin 2} (hi : c i = 1) (hj : c j = 0) :
    ‖(s i : ℂ) * ((Real.sqrt (occupationMeasure s c) : ℂ) * F c) -
        (s j : ℂ) * ((Real.sqrt (occupationMeasure s (c ∘ Equiv.swap i j)) : ℂ) *
          F (c ∘ Equiv.swap i j))‖ ^ 2 =
      occupationMeasure s (Function.update c i 0) * ‖F c - F (c ∘ Equiv.swap i j)‖ ^ 2 := by
  have h1 : s i * amplitude s c = amplitude s (Function.update c i 0) := amplitude_update hs hi
  have hc' : (c ∘ Equiv.swap i j) j = 1 := by
    rw [Function.comp_apply, Equiv.swap_apply_right, hi]
  have hU : Function.update c i 0 j = 0 := by
    rw [Function.update_of_ne hij.symm, hj]
  have h2 : s j * amplitude s (c ∘ Equiv.swap i j) = amplitude s (Function.update c i 0) := by
    rw [amplitude_update hs hc', comp_swap_eq_update hij hi hj, Function.update_idem,
      Function.update_eq_self_iff.2 hU.symm]
  have e : (s i : ℂ) * ((Real.sqrt (occupationMeasure s c) : ℂ) * F c) -
      (s j : ℂ) * ((Real.sqrt (occupationMeasure s (c ∘ Equiv.swap i j)) : ℂ) *
        F (c ∘ Equiv.swap i j)) =
      ((amplitude s (Function.update c i 0) / Real.sqrt (partitionFactor s) : ℝ) : ℂ) *
        (F c - F (c ∘ Equiv.swap i j)) := by
    rw [sqrt_occupationMeasure hs, sqrt_occupationMeasure hs]
    calc _ = ((s i * amplitude s c / Real.sqrt (partitionFactor s) : ℝ) : ℂ) * F c -
          ((s j * amplitude s (c ∘ Equiv.swap i j) / Real.sqrt (partitionFactor s) : ℝ) : ℂ) *
            F (c ∘ Equiv.swap i j) := by
          push_cast
          ring
      _ = _ := by
          rw [h1, h2]
          ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
    Real.sq_sqrt (partitionFactor_pos s).le, ← occupationMeasure_eq]

theorem biasedEnergy_eq_exclusionEnergy {s : Fin n → ℝ} (hs : ∀ k, 0 < s k)
    (F : (Fin n → Fin 2) → ℂ) (i j : Fin n) :
    biasedEnergy s (fun c => (Real.sqrt (occupationMeasure s c) : ℂ) * F c) i j =
      exclusionEnergy s F i j := by
  rcases eq_or_ne i j with rfl | hij
  · rw [biasedEnergy_self]
    unfold exclusionEnergy
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs
    · rw [sub_self, norm_zero]
      ring
    · rfl
  unfold biasedEnergy exclusionEnergy
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun c => Function.update c i 0) (fun U => Function.update U i 1)
    ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨Function.update_self i 0 c, by rw [Function.update_of_ne hij.symm, hc.2]⟩
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
    exact ⟨Function.update_self i 1 U, by rw [Function.update_of_ne hij.symm, hU.2]⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [Function.update_idem, Function.update_eq_self_iff.2 hc.1.symm]
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    rw [Function.update_idem, Function.update_eq_self_iff.2 hU.1.symm]
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hci : Function.update c i 1 = c := Function.update_eq_self_iff.2 hc.1.symm
    rw [norm_sq_exchange_eq hs F hij hc.1 hc.2, Function.update_idem, hci,
      ← comp_swap_eq_update hij hc.1 hc.2]

theorem sum_occupationMeasure (s : Fin n → ℝ) : ∑ c, occupationMeasure s c = 1 := by
  have key := Fintype.prod_sum (fun (k : Fin n) (b : Fin 2) =>
    (if b = 1 then (s k ^ 2)⁻¹ else 1) / (1 + (s k ^ 2)⁻¹))
  unfold occupationMeasure
  rw [← key]
  refine Finset.prod_eq_one fun k _ => ?_
  have hk : (0 : ℝ) < 1 + (s k ^ 2)⁻¹ := by positivity
  rw [Fin.sum_univ_two, ite_eq_right (by decide : (0 : Fin 2) ≠ 1), ite_eq_left rfl, ← add_div,
    div_self hk.ne']

theorem occupationMeasure_nonneg (s : Fin n → ℝ) (c : Fin n → Fin 2) :
    0 ≤ occupationMeasure s c := by
  rw [occupationMeasure_eq]
  exact div_nonneg (sq_nonneg _) (partitionFactor_pos s).le

theorem cor_exclusionForm {s : Fin n → ℝ} (hs : ∀ k, 0 < s k) (F : (Fin n → Fin 2) → ℂ) :
    (∀ c, 0 ≤ occupationMeasure s c) ∧ ∑ c, occupationMeasure s c = 1 ∧
      ∀ i j, biasedEnergy s (fun c => (Real.sqrt (occupationMeasure s c) : ℂ) * F c) i j =
        exclusionEnergy s F i j :=
  ⟨occupationMeasure_nonneg s, sum_occupationMeasure s, biasedEnergy_eq_exclusionEnergy hs F⟩

theorem cor_exclusionComparison {K : ℝ} (hK : 1 ≤ K) {a : ℝ} (ha : 0 < a) {s : Fin n → ℝ}
    (hs : ∀ i, a ≤ s i ∧ s i ≤ a * K) (F : (Fin n → Fin 2) → ℂ) :
    (∀ u w : Matrix (Fin n) (Fin n) ℝ, IsWeight u → IsWeight w →
      (laplacian w - laplacian u).PosSemidef →
        ∑ i, ∑ j, (if i < j then u i j * exclusionEnergy s F i j else 0) ≤
          146 * 2 ^ ⌈16 * K ^ 2 * Real.log K⌉₊ * K ^ 4 *
            ∑ i, ∑ j, (if i < j then w i j * exclusionEnergy s F i j else 0)) ∧
    (∀ (v : ℕ → Fin n) (t m : ℕ), t ≤ 2 ^ m →
      exclusionEnergy s F (v 0) (v t) ≤
        (2 * K ^ 2) ^ m * ∑ i ∈ range t, exclusionEnergy s F (v i) (v (i + 1))) := by
  have hpos : ∀ k, 0 < s k := fun k => ha.trans_le (hs k).1
  simp only [← biasedEnergy_eq_exclusionEnergy hpos F]
  exact exchangeEnergyBounds K hK a ha n s hs _

theorem sum_lt_eq_half {v : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v)
    {d : Fin n → Fin n → ℝ} (hd : ∀ i j, d i j = d j i) :
    ∑ i, ∑ j, (if i < j then v i j * d i j else 0) = (∑ i, ∑ j, v i j * d i j) / 2 := by
  have h := sum_ne_eq_two_mul_lt univ (fun i j => v i j * d i j) fun i j => by
    show v i j * d i j = v j i * d j i
    rw [hv.1.apply i j, hd]
  have e : ∑ i, ∑ j, (if i ≠ j then v i j * d i j else 0) = ∑ i, ∑ j, v i j * d i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rfl
    · rw [not_not.1 hij, hv.2.1 j, zero_mul]
  rw [e] at h
  linarith

theorem pairSum_smul (c : ℝ) (v : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, (if i < j then (c • v) i j * d i j else 0) =
      c * ∑ i, ∑ j, (if i < j then v i j * d i j else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  · rw [mul_zero]

theorem isWeight_smul {c : ℝ} (hc : 0 ≤ c) {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) :
    IsWeight (c • w) :=
  ⟨hw.1.smul c, fun i => by rw [Matrix.smul_apply, hw.2.1 i, smul_zero], fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hc (hw.2.2 i j)⟩

theorem laplacian_smul (c : ℝ) (w : Matrix (Fin n) (Fin n) ℝ) :
    laplacian (c • w) = c • laplacian w := by
  ext i j
  simp only [laplacian, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs
  · rw [mul_sub, Finset.mul_sum]
  · ring

theorem dirichletEnergy_smul (c : ℝ) (v : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    dirichletEnergy (c • v) g = c * dirichletEnergy v g := by
  unfold dirichletEnergy
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem cor_oneEdge {K : ℝ} (hK : 1 ≤ K) {a : ℝ} (ha : 0 < a) {s : Fin n → ℝ}
    (hs : ∀ i, a ≤ s i ∧ s i ≤ a * K) (ψ : (Fin n → Fin 2) → ℂ)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) {x y : Fin n} (hxy : x ≠ y) {t : ℝ}
    (ht : 0 ≤ t)
    (hf : ∀ f : Fin n → ℝ,
      t * (f x - f y) ^ 2 ≤ ∑ i, ∑ j, (if i < j then w i j * (f i - f j) ^ 2 else 0)) :
    t * biasedEnergy s ψ x y ≤ 146 * 2 ^ ⌈16 * K ^ 2 * Real.log K⌉₊ * K ^ 4 *
      ∑ i, ∑ j, (if i < j then w i j * biasedEnergy s ψ i j else 0) := by
  have hE := isWeight_edgeWeight hxy
  have hu := isWeight_smul ht hE
  have hL : (laplacian w - laplacian (t • edgeWeight x y)).PosSemidef := by
    refine posSemidef_of_dirichletEnergy_le hu hw fun g => ?_
    rw [dirichletEnergy_smul, dirichletEnergy_edgeWeight hxy]
    have h := hf g
    have hsym : ∀ i j, (g i - g j) ^ 2 = (g j - g i) ^ 2 := fun i j => by ring
    rw [sum_lt_eq_half hw (d := fun i j => (g i - g j) ^ 2) hsym] at h
    exact h
  have h := (exchangeEnergyBounds K hK a ha n s hs ψ).1 (t • edgeWeight x y) w hu hw hL
  have hLHS : ∑ i, ∑ j, (if i < j then (t • edgeWeight x y) i j * biasedEnergy s ψ i j else 0) =
      t * biasedEnergy s ψ x y := by
    rw [pairSum_smul, sum_lt_eq_half hE fun i j => (biasedEnergy_comm s ψ i j).symm]
    have h2 := weightedPairSum_edgeWeight hxy (biasedEnergy s ψ) (biasedEnergy_comm s ψ x y)
    unfold B0167.weightedPairSum at h2
    rw [h2]
    ring
  rw [hLHS] at h
  exact h

theorem cor_twoSided {K : ℝ} (hK : 1 ≤ K) {a : ℝ} (ha : 0 < a) {s : Fin n → ℝ}
    (hs : ∀ i, a ≤ s i ∧ s i ≤ a * K) (ψ : (Fin n → Fin 2) → ℂ)
    {u w : Matrix (Fin n) (Fin n) ℝ} (hu : IsWeight u) (hw : IsWeight w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ < 1) (h1 : (laplacian u - (1 - δ) • laplacian w).PosSemidef)
    (h2 : ((1 + δ) • laplacian w - laplacian u).PosSemidef) :
    (1 - δ) / (146 * 2 ^ ⌈16 * K ^ 2 * Real.log K⌉₊ * K ^ 4) *
        ∑ i, ∑ j, (if i < j then w i j * biasedEnergy s ψ i j else 0) ≤
      ∑ i, ∑ j, (if i < j then u i j * biasedEnergy s ψ i j else 0) ∧
    ∑ i, ∑ j, (if i < j then u i j * biasedEnergy s ψ i j else 0) ≤
      (1 + δ) * (146 * 2 ^ ⌈16 * K ^ 2 * Real.log K⌉₊ * K ^ 4) *
        ∑ i, ∑ j, (if i < j then w i j * biasedEnergy s ψ i j else 0) := by
  have hK0 : 0 < K := by linarith
  have hC : 0 < 146 * 2 ^ ⌈16 * K ^ 2 * Real.log K⌉₊ * K ^ 4 := by positivity
  have hA := (exchangeEnergyBounds K hK a ha n s hs ψ).1 ((1 - δ) • w) u
    (isWeight_smul (by linarith) hw) hu (by rw [laplacian_smul]; exact h1)
  have hB := (exchangeEnergyBounds K hK a ha n s hs ψ).1 u ((1 + δ) • w) hu
    (isWeight_smul (by linarith) hw) (by rw [laplacian_smul]; exact h2)
  rw [pairSum_smul] at hA hB
  set C := 146 * 2 ^ ⌈16 * K ^ 2 * Real.log K⌉₊ * K ^ 4
  set U := ∑ i, ∑ j, (if i < j then u i j * biasedEnergy s ψ i j else 0)
  set W := ∑ i, ∑ j, (if i < j then w i j * biasedEnergy s ψ i j else 0)
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    have e : C * U = U * C := mul_comm C U
    linarith
  · have e : C * ((1 + δ) * W) = (1 + δ) * C * W := by ring
    linarith

end

end P0057Exact
