module

public import P0035.Theorems
public import P0035.Representations

@[expose] public section

namespace P0035

open Finset B0088

theorem total_importance_le {G : Type} [Group G] [Fintype G] {m : ℕ} (s : Fin m → G)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    {H : Fin m → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (π : ∀ i, G →* H i ≃ₗᵢ[ℂ] H i) (v : ∀ i, H i) :
    ∑ i, w i * ‖π i (s i) (v i) - v i‖ ^ 2 / (∑ j, w j * ‖π i (s j) (v i) - v i‖ ^ 2) ≤
      256 * Real.log (Fintype.card G) := by
  classical
  set r : Fin m → ℝ := fun i =>
    ‖π i (s i) (v i) - v i‖ ^ 2 / (∑ l, w l * ‖π i (s l) (v i) - v i‖ ^ 2)
  set σ := Tuple.sort fun i => -r i
  have hmono : Monotone ((fun i => -r i) ∘ σ) := Tuple.monotone_sort _
  have h := total_importance_le_of_antitone (fun k => s (σ k)) (fun k => w (σ k))
    (fun k => hw (σ k)) (H := fun k => H (σ k)) (fun k => π (σ k)) (fun k => v (σ k))
    (fun i j hij => by
      have hm := hmono hij
      simp only [Function.comp_apply, neg_le_neg_iff] at hm
      have e : ∀ k, (∑ l, w (σ l) * ‖π (σ k) (s (σ l)) (v (σ k)) - v (σ k)‖ ^ 2) =
          ∑ l, w l * ‖π (σ k) (s l) (v (σ k)) - v (σ k)‖ ^ 2 := fun k =>
        Equiv.sum_comp σ fun l => w l * ‖π (σ k) (s l) (v (σ k)) - v (σ k)‖ ^ 2
      rw [e, e]
      exact hm)
  have e : ∀ k, (∑ j, w (σ j) * ‖π (σ k) (s (σ j)) (v (σ k)) - v (σ k)‖ ^ 2) =
      ∑ j, w j * ‖π (σ k) (s j) (v (σ k)) - v (σ k)‖ ^ 2 := fun k =>
    Equiv.sum_comp σ fun j => w j * ‖π (σ k) (s j) (v (σ k)) - v (σ k)‖ ^ 2
  simp only [e] at h
  rw [← Equiv.sum_comp σ (fun i => w i * ‖π i (s i) (v i) - v i‖ ^ 2 /
    (∑ j, w j * ‖π i (s j) (v i) - v i‖ ^ 2))]
  exact h

theorem cor_important_generators {G : Type} [Group G] [Fintype G] {m : ℕ} (s : Fin m → G)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    {H : Fin m → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (π : ∀ i, G →* H i ≃ₗᵢ[ℂ] H i) (v : ∀ i, H i) {α : ℝ} (hα : 0 < α) :
    ((univ.filter fun i => α ≤ w i * ‖π i (s i) (v i) - v i‖ ^ 2 /
        (∑ j, w j * ‖π i (s j) (v i) - v i‖ ^ 2)).card : ℝ) ≤
      256 * Real.log (Fintype.card G) / α := by
  have htot := total_importance_le s w hw π v
  set a : Fin m → ℝ := fun i =>
    w i * ‖π i (s i) (v i) - v i‖ ^ 2 / (∑ j, w j * ‖π i (s j) (v i) - v i‖ ^ 2)
  have ha0 : ∀ i, 0 ≤ a i := fun i =>
    div_nonneg (mul_nonneg (hw i) (sq_nonneg _))
      (sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _))
  have h1 : ((univ.filter fun i => α ≤ a i).card : ℝ) * α ≤
      ∑ i ∈ univ.filter (fun i => α ≤ a i), a i := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun i hi => (mem_filter.mp hi).2
  have h2 : ∑ i ∈ univ.filter (fun i => α ≤ a i), a i ≤ ∑ i, a i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => ha0 i
  rw [le_div_iff₀ hα]
  linarith

def hypercubeGenerator (k : ℕ) (i : Fin k) : Multiplicative (Fin k → ZMod 2) :=
  Multiplicative.ofAdd (Pi.single i 1)

noncomputable def hypercubeCharacter (k : ℕ) (i : Fin k) :
    EuclideanSpace ℂ (Multiplicative (Fin k → ZMod 2)) :=
  WithLp.toLp 2 fun x => if Multiplicative.toAdd x i = 0 then 1 else -1

theorem norm_sq_hypercube (k : ℕ) (i j : Fin k) :
    ‖regularRepresentation _ (hypercubeGenerator k j) (hypercubeCharacter k i) -
        hypercubeCharacter k i‖ ^ 2 =
      if j = i then 4 * (Fintype.card (Multiplicative (Fin k → ZMod 2)) : ℝ) else 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hx : ∀ x : Multiplicative (Fin k → ZMod 2),
      ‖((if Multiplicative.toAdd (x * hypercubeGenerator k j) i = 0 then 1 else -1 : ℂ)) -
          (if Multiplicative.toAdd x i = 0 then 1 else -1 : ℂ)‖ ^ 2 =
        if j = i then 4 else 0 := by
    intro x
    simp only [hypercubeGenerator, toAdd_mul, toAdd_ofAdd, Pi.add_apply]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same]
      rcases h2 (Multiplicative.toAdd x j) with h | h <;> norm_num [h, h11, h10]
    · simp [Ne.symm hji, hji]
  simp only [hypercubeCharacter]
  rw [norm_sq_regularRepresentation, sum_congr rfl fun x _ => hx x]
  split_ifs
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  · exact sum_const_zero

theorem total_importance_hypercube (k : ℕ) :
    (∀ i : Fin k, 1 * ‖regularRepresentation _ (hypercubeGenerator k i) (hypercubeCharacter k i) -
        hypercubeCharacter k i‖ ^ 2 /
      (∑ j, 1 * ‖regularRepresentation _ (hypercubeGenerator k j) (hypercubeCharacter k i) -
        hypercubeCharacter k i‖ ^ 2) = 1) ∧
    ∑ i : Fin k, 1 * ‖regularRepresentation _ (hypercubeGenerator k i) (hypercubeCharacter k i) -
        hypercubeCharacter k i‖ ^ 2 /
      (∑ j, 1 * ‖regularRepresentation _ (hypercubeGenerator k j) (hypercubeCharacter k i) -
        hypercubeCharacter k i‖ ^ 2) = (k : ℝ) ∧
    Real.log (Fintype.card (Multiplicative (Fin k → ZMod 2))) = k * Real.log 2 := by
  have hN : (0 : ℝ) < Fintype.card (Multiplicative (Fin k → ZMod 2)) := by
    exact_mod_cast Fintype.card_pos
  have hshare : ∀ i : Fin k,
      1 * ‖regularRepresentation _ (hypercubeGenerator k i) (hypercubeCharacter k i) -
        hypercubeCharacter k i‖ ^ 2 /
      (∑ j, 1 * ‖regularRepresentation _ (hypercubeGenerator k j) (hypercubeCharacter k i) -
        hypercubeCharacter k i‖ ^ 2) = 1 := by
    intro i
    rw [norm_sq_hypercube, ite_eq_left rfl, one_mul]
    simp only [norm_sq_hypercube, one_mul]
    rw [sum_eq_single i (fun j _ hj => ite_eq_right hj) (fun h => absurd (mem_univ i) h),
      ite_eq_left rfl]
    exact div_self (ne_of_gt (by linarith))
  refine ⟨hshare, ?_, ?_⟩
  · rw [sum_congr rfl fun i _ => hshare i, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  · have hc : Fintype.card (Multiplicative (Fin k → ZMod 2)) = 2 ^ k := by simp
    rw [hc, Nat.cast_pow, Real.log_pow]
    norm_num

theorem total_importance_constant {c : ℝ}
    (h : ∀ (G : Type) [Group G] [Fintype G], 2 ≤ Fintype.card G →
      ∀ (m : ℕ) (s : Fin m → G) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) →
      ∀ (H : Fin m → Type) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
        [∀ i, CompleteSpace (H i)] (π : ∀ i, G →* H i ≃ₗᵢ[ℂ] H i) (v : ∀ i, H i),
        ∑ i, w i * ‖π i (s i) (v i) - v i‖ ^ 2 / (∑ j, w j * ‖π i (s j) (v i) - v i‖ ^ 2) ≤
          c * Real.log (Fintype.card G)) :
    1 / Real.log 2 ≤ c := by
  have hk := total_importance_hypercube 1
  have hc : Fintype.card (Multiplicative (Fin 1 → ZMod 2)) = 2 := by simp
  have h1 := h (Multiplicative (Fin 1 → ZMod 2)) hc.symm.le 1 (hypercubeGenerator 1)
    (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => EuclideanSpace ℂ (Multiplicative (Fin 1 → ZMod 2)))
    (fun _ => regularRepresentation _) (hypercubeCharacter 1)
  have h2 := hk.2.1.symm.trans_le h1
  rw [hk.2.2] at h2
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  push_cast at h2
  linarith

end P0035
