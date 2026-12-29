module

public import B0073.Graph.Potential

@[expose] public section

namespace P0036Incidence

open B0073 Finset

theorem sum_mul_indicator_sub {V : Type*} [Fintype V] [DecidableEq V] (π : V → ℝ) (x y : V) :
    ∑ v, π v * ((if x = v then 1 else 0) - (if y = v then 1 else 0)) = π x - π y := by
  simp [mul_sub, Finset.sum_sub_distrib]

theorem sum_mul_netOutflow (N : B0073.Network) (π : N.V → ℝ) (f : N.E → Bool → ℝ) :
    ∑ v, π v * N.netOutflow f v =
      ∑ e, (f e true - f e false) * (π (N.ends e).1 - π (N.ends e).2) := by
  simp only [Network.netOutflow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sum_mul_indicator_sub π (N.ends e).1 (N.ends e).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

theorem session_flow_le (N : B0073.Network) {g : ℕ} (hg : 2 ≤ g)
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ m + 1)
    {r : ℝ} {f : N.S → N.E → Bool → ℝ} (hf : N.IsMulticommodityFlow r f) (i : N.S) :
    ((g : ℝ) - 1) * r ≤ ∑ e, (f i e true + f i e false) := by
  have hcyc' : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → ∀ _ : Fin (m + 1), (g : ℝ) ≤ ∑ _k : Fin (m + 1), (1 : ℝ) := by
    intro m c v h _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hcyc m c v h
  have hlt : (1 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨π, hπe, hπ⟩ := exists_potential (ends := N.augmentedEnds) (l := fun _ => (1 : ℝ))
    (γ := fun _ => (g : ℝ)) (fun _ => one_pos) hcyc' (.inr i) hlt
  have hsrc : π (N.src i) - π (N.snk i) = (g : ℝ) - 1 := hπe
  have hlhs : ∑ v, π v * N.netOutflow (f i) v = ((g : ℝ) - 1) * r := by
    simp only [hf.2.2 i, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linear_combination r * hsrc
  rw [← hlhs, sum_mul_netOutflow]
  refine Finset.sum_le_sum fun e _ => ?_
  have h1 : |π (N.ends e).2 - π (N.ends e).1| ≤ 1 := hπ (.inl e) Sum.inl_ne_inr
  have h0t := hf.1 i e true
  have h0f := hf.1 i e false
  calc (f i e true - f i e false) * (π (N.ends e).1 - π (N.ends e).2)
      ≤ |(f i e true - f i e false) * (π (N.ends e).1 - π (N.ends e).2)| := le_abs_self _
    _ = |f i e true - f i e false| * |π (N.ends e).1 - π (N.ends e).2| := abs_mul _ _
    _ ≤ |f i e true - f i e false| * 1 :=
        mul_le_mul_of_nonneg_left (by rwa [abs_sub_comm]) (abs_nonneg _)
    _ ≤ f i e true + f i e false := by
        rw [mul_one]
        exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem flow_mul_card_le (N : B0073.Network) {g : ℕ} (hg : 2 ≤ g)
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ m + 1)
    {r : ℝ} {f : N.S → N.E → Bool → ℝ} (hf : N.IsMulticommodityFlow r f) :
    ((g : ℝ) - 1) * r * Fintype.card N.S ≤ ∑ e, (N.cap e : ℝ) :=
  calc ((g : ℝ) - 1) * r * Fintype.card N.S = ∑ _i : N.S, ((g : ℝ) - 1) * r := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ∑ i, ∑ e, (f i e true + f i e false) :=
        Finset.sum_le_sum fun i _ => session_flow_le N hg hcyc hf i
    _ = ∑ e, ∑ i, (f i e true + f i e false) := Finset.sum_comm
    _ ≤ ∑ e, (N.cap e : ℝ) := Finset.sum_le_sum fun e _ => hf.2.1 e

end P0036Incidence
