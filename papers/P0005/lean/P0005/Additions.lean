import P0005.Theorems

namespace P0005

open B0021 B0021.Statements Filter Topology

universe u

private theorem bound_eq (n : ℕ) (hn : 0 < n) :
    ((2 * n + 1 : ℕ) : ENNReal) / ((3 * n : ℕ) : ENNReal) = 2 / 3 + 1 / (3 * n : ENNReal) := by
  have h0 : (n : ENNReal) ≠ 0 := by exact_mod_cast hn.ne'
  have ht : (n : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top n
  push_cast
  rw [← ENNReal.mul_div_mul_left 2 3 h0 ht, mul_comm (n : ENNReal) 2,
    mul_comm (n : ENNReal) 3, ENNReal.div_add_div_same]

private theorem two_thirds_le {K : Type*} [CommSemiring K] {ι κ : Type*} [Fintype ι]
    [Fintype κ] {S : Tensor ι K} {T : Tensor κ K}
    (hr : Restricts (tensorPower S 3) (tensorPower T 2)) : 2 / 3 ≤ conversionRate S T := by
  have h := le_conversionRate (by norm_num : 0 < 3) hr
  exact_mod_cast h

private theorem rate_le_bound {K : Type*} [CommSemiring K] {ι κ : Type*} [Fintype ι]
    [Fintype κ] {n : ℕ} (hn : 0 < n) {S : Tensor ι K} {T : Tensor κ K}
    (hb : ∀ m h, Restricts (tensorPower S m) (tensorPower T h) →
      6 * n * h ≤ (4 * n + 2) * m) :
    conversionRate S T ≤ 2 / 3 + 1 / (3 * n : ENNReal) := by
  rw [← bound_eq n hn]
  refine conversionRate_le (by omega) fun m h hr => ?_
  have hmh := hb m h hr
  refine Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 2)
  calc 2 * (3 * n * h) = 6 * n * h := by ring
    _ ≤ (4 * n + 2) * m := hmh
    _ = 2 * ((2 * n + 1) * m) := by ring

theorem cor_rates (n : ℕ) (hn : 0 < n) :
    ∃ (ι : Type) (_ : Fintype ι) (S T : Tensor ι ℕ),
      (∀ x, S x ≤ 1) ∧ (∀ x, T x ≤ 1) ∧
      (∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T) ∧
      ∀ (K : Type u) [Field K],
        (2 / 3 ≤ conversionRate (castTensor K S) (castTensor K T) ∧
          conversionRate (castTensor K S) (castTensor K T) ≤
            (⨆ π : Equiv.Perm (Fin 4),
              conversionRate (castTensor K S) (relabel π (castTensor K T))) ∧
          (⨆ π : Equiv.Perm (Fin 4),
              conversionRate (castTensor K S) (relabel π (castTensor K T))) ≤
            2 / 3 + 1 / (3 * n : ENNReal)) ∧
        (2 / 3 ≤ conversionRate (castTensor K T) (castTensor K S) ∧
          conversionRate (castTensor K T) (castTensor K S) ≤
            (⨆ π : Equiv.Perm (Fin 4),
              conversionRate (castTensor K T) (relabel π (castTensor K S))) ∧
          (⨆ π : Equiv.Perm (Fin 4),
              conversionRate (castTensor K T) (relabel π (castTensor K S))) ≤
            2 / 3 + 1 / (3 * n : ENNReal)) := by
  obtain ⟨ι, hι, S, T, hS, hT, hG, hK⟩ := thm_bounds.{u} n hn
  refine ⟨ι, hι, S, T, hS, hT, hG, fun K _ => ⟨⟨two_thirds_le (hK K).1,
    le_iSup_of_le 1 (by rw [relabel_one]),
    iSup_le fun π => rate_le_bound hn fun m h hr => ((hK K).2.2 π m h).1 hr⟩,
    ⟨two_thirds_le (hK K).2.1, le_iSup_of_le 1 (by rw [relabel_one]),
    iSup_le fun π => rate_le_bound hn fun m h hr => ((hK K).2.2 π m h).2 hr⟩⟩⟩

private theorem succ_eq (k : ℕ) : (3 * ((k + 1 : ℕ) : ENNReal)) = 3 * k + 3 := by
  push_cast
  ring

private theorem tendsto_bound :
    Tendsto (fun k : ℕ => (2 / 3 : ENNReal) + 1 / (3 * k + 3 : ENNReal)) atTop
      (𝓝 (2 / 3)) := by
  have h : Tendsto (fun k : ℕ => 3 * (k + 1)) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 3 * (k + 1) by omega) tendsto_id
  have e : ∀ k : ℕ, 1 / (3 * k + 3 : ENNReal) = ((3 * (k + 1) : ℕ) : ENNReal)⁻¹ := by
    intro k
    rw [one_div, ← succ_eq]
    push_cast
    rfl
  simp_rw [e]
  simpa only [add_zero, Function.comp_def] using
    (ENNReal.tendsto_inv_nat_nhds_zero.comp h).const_add (2 / 3 : ENNReal)

private theorem tendsto_two_thirds {f : ℕ → ENNReal} (hl : ∀ k, 2 / 3 ≤ f k)
    (hu : ∀ k, f k ≤ 2 / 3 + 1 / (3 * k + 3 : ENNReal)) :
    Tendsto f atTop (𝓝 (2 / 3)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_bound hl hu

theorem cor_sequence :
    ∃ (ι : ℕ → Type) (_ : ∀ k, Fintype (ι k)) (S T : (k : ℕ) → Tensor (ι k) ℕ),
      (∀ k x, S k x ≤ 1) ∧ (∀ k x, T k x ≤ 1) ∧
      (∀ k (c : Fin 4 → Fin 4), ¬ Function.Injective c → GroupedEquivalent c (S k) (T k)) ∧
      ∀ (K : Type u) [Field K],
        (∀ k, 2 / 3 ≤ conversionRate (castTensor K (S k)) (castTensor K (T k)) ∧
          2 / 3 ≤ conversionRate (castTensor K (T k)) (castTensor K (S k))) ∧
        Tendsto (fun k => conversionRate (castTensor K (S k)) (castTensor K (T k)))
          atTop (𝓝 (2 / 3)) ∧
        Tendsto (fun k => conversionRate (castTensor K (T k)) (castTensor K (S k)))
          atTop (𝓝 (2 / 3)) ∧
        Tendsto (fun k => ⨆ π : Equiv.Perm (Fin 4),
            conversionRate (castTensor K (S k)) (relabel π (castTensor K (T k))))
          atTop (𝓝 (2 / 3)) ∧
        Tendsto (fun k => ⨆ π : Equiv.Perm (Fin 4),
            conversionRate (castTensor K (T k)) (relabel π (castTensor K (S k))))
          atTop (𝓝 (2 / 3)) ∧
        ∀ k, (⨆ π : Equiv.Perm (Fin 4),
            conversionRate (castTensor K (S k)) (relabel π (castTensor K (T k)))) ≤
              2 / 3 + 1 / (3 * k + 3 : ENNReal) ∧
          (⨆ π : Equiv.Perm (Fin 4),
            conversionRate (castTensor K (T k)) (relabel π (castTensor K (S k)))) ≤
              2 / 3 + 1 / (3 * k + 3 : ENNReal) := by
  choose ι hι S T hS hT hG hK using fun k : ℕ => cor_rates.{u} (k + 1) k.succ_pos
  refine ⟨ι, hι, S, T, hS, hT, hG, fun K _ => ?_⟩
  have u1 : ∀ k, (⨆ π : Equiv.Perm (Fin 4),
      conversionRate (castTensor K (S k)) (relabel π (castTensor K (T k)))) ≤
        2 / 3 + 1 / (3 * k + 3 : ENNReal) := fun k => by
    rw [← succ_eq]
    exact ((hK k K).1.2.2)
  have u2 : ∀ k, (⨆ π : Equiv.Perm (Fin 4),
      conversionRate (castTensor K (T k)) (relabel π (castTensor K (S k)))) ≤
        2 / 3 + 1 / (3 * k + 3 : ENNReal) := fun k => by
    rw [← succ_eq]
    exact ((hK k K).2.2.2)
  exact ⟨fun k => ⟨(hK k K).1.1, (hK k K).2.1⟩,
    tendsto_two_thirds (fun k => (hK k K).1.1) fun k => ((hK k K).1.2.1).trans (u1 k),
    tendsto_two_thirds (fun k => (hK k K).2.1) fun k => ((hK k K).2.2.1).trans (u2 k),
    tendsto_two_thirds (fun k => (hK k K).1.1.trans (hK k K).1.2.1) u1,
    tendsto_two_thirds (fun k => (hK k K).2.1.trans (hK k K).2.2.1) u2,
    fun k => ⟨u1 k, u2 k⟩⟩

end P0005
