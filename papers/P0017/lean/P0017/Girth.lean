module

public import P0017.Theorems
public import Mathlib.Tactic.FinCases

public section

universe u

namespace P0017

open B0073

theorem cor_girth_rate (N : Network) (K : Type u) [Field K] [CharZero K] (g : ℕ)
    (hcyc : ∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
      B0073.IsCycle N.augmentedEnds c v → g ≤ n + 1)
    {k n : ℕ} (h : N.AchievesRate K k n) :
    (g - 1) * (Fintype.card N.S * k) ≤ (∑ e, N.cap e) * n := by
  obtain ⟨C, hC, hload⟩ := h
  have hg := thm_girth_bound.{u} N K (N.S × Fin k) Prod.fst C hC g hcyc
  rw [Fintype.card_prod, Fintype.card_fin] at hg
  rw [Finset.sum_mul]
  exact hg.trans (Finset.sum_le_sum fun e _ => hload e)

theorem cor_girth_capacity (N : Network) (K : Type u) [Field K] [CharZero K] (g : ℕ)
    (hg : 2 ≤ g) (hS : 0 < Fintype.card N.S)
    (hcyc : ∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
      B0073.IsCycle N.augmentedEnds c v → g ≤ n + 1) :
    N.linearCodingCapacity K ≤
      ENNReal.ofReal ((∑ e, (N.cap e : ℝ)) / (((g : ℝ) - 1) * Fintype.card N.S)) := by
  unfold Network.linearCodingCapacity
  refine iSup₂_le fun k n => iSup₂_le fun _ h => ?_
  have h1 := cor_girth_rate N K g hcyc h
  have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
  have h2 : ((g - 1 : ℕ) : ℝ) * ((Fintype.card N.S : ℝ) * k) ≤ (∑ e, (N.cap e : ℝ)) * n := by
    exact_mod_cast h1
  rw [hcast] at h2
  have hgr : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hSr : (0 : ℝ) < Fintype.card N.S := by exact_mod_cast hS
  have hD : (0 : ℝ) < ((g : ℝ) - 1) * Fintype.card N.S := mul_pos (by linarith) hSr
  have hreal : (k : ℝ) ≤
      (∑ e, (N.cap e : ℝ)) / (((g : ℝ) - 1) * Fintype.card N.S) * n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hD]
    linarith
  refine ENNReal.div_le_of_le_mul ?_
  have hx : (0 : ℝ) ≤ (∑ e, (N.cap e : ℝ)) / (((g : ℝ) - 1) * Fintype.card N.S) :=
    div_nonneg (Finset.sum_nonneg fun e _ => Nat.cast_nonneg (N.cap e)) hD.le
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_natCast k]
  exact ENNReal.ofReal_le_ofReal hreal

theorem card_filter_fst (S : Type) [Fintype S] [DecidableEq S] (k : ℕ) (i : S) :
    (Finset.univ.filter fun j : S × Fin k => j.1 = i).card = k := by
  calc (Finset.univ.filter fun j : S × Fin k => j.1 = i).card
      = (({i} : Finset S) ×ˢ (Finset.univ : Finset (Fin k))).card := by
        congr 1
        ext ⟨s, a⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
        exact ⟨fun h => ⟨h.2, Finset.mem_univ _⟩, fun h => ⟨Finset.mem_univ _, h.1⟩⟩
    _ = k := by
      rw [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin, one_mul]

theorem cor_weighted_capacity (N : Network) (K : Type u) [Field K] [CharZero K]
    (l γ : N.E ⊕ N.S → ℝ) (hl : ∀ a, 0 < l a) (hγ : ∀ a, 0 < γ a)
    (hcyc : ∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
      B0073.IsCycle N.augmentedEnds c v → ∀ i, γ (c i) ≤ ∑ k, l (c k))
    (hσ : 0 < ∑ s, (1 - l (.inr s) / γ (.inr s))) :
    N.linearCodingCapacity K ≤ ENNReal.ofReal
      ((∑ e, l (.inl e) * N.cap e / γ (.inl e)) / ∑ s, (1 - l (.inr s) / γ (.inr s))) := by
  unfold Network.linearCodingCapacity
  refine iSup₂_le fun k n => iSup₂_le fun _ h => ?_
  obtain ⟨C, hC, hload⟩ := h
  have hw := thm_weighted_girth_bound.{u} N K (N.S × Fin k) Prod.fst C hC l γ hl hγ hcyc
  simp only [card_filter_fst] at hw
  rw [Fintype.card_prod, Fintype.card_fin] at hw
  push_cast at hw
  have hE : ∑ e, l (.inl e) * N.load C e / γ (.inl e) ≤
      (∑ e, l (.inl e) * N.cap e / γ (.inl e)) * n := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    have hc : (N.load C e : ℝ) ≤ N.cap e * n := by exact_mod_cast hload e
    calc l (.inl e) * N.load C e / γ (.inl e) ≤ l (.inl e) * (N.cap e * n) / γ (.inl e) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (hl _).le) (hγ _).le
      _ = l (.inl e) * N.cap e / γ (.inl e) * n := by ring
  have hS : (∑ s, (1 - l (.inr s) / γ (.inr s))) * k =
      (Fintype.card N.S : ℝ) * k - ∑ s, l (.inr s) * k / γ (.inr s) := by
    rw [Finset.sum_mul, show (Fintype.card N.S : ℝ) * k = ∑ _s : N.S, (k : ℝ) by simp,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sub_mul, one_mul, div_mul_eq_mul_div]
  have hreal : (k : ℝ) ≤ (∑ e, l (.inl e) * N.cap e / γ (.inl e)) /
      (∑ s, (1 - l (.inr s) / γ (.inr s))) * n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
    linarith
  refine ENNReal.div_le_of_le_mul ?_
  have hx : (0 : ℝ) ≤ (∑ e, l (.inl e) * N.cap e / γ (.inl e)) /
      ∑ s, (1 - l (.inr s) / γ (.inr s)) :=
    div_nonneg (Finset.sum_nonneg fun e _ =>
      div_nonneg (mul_nonneg (hl _).le (Nat.cast_nonneg _)) (hγ _).le) hσ.le
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_natCast k]
  exact ENNReal.ofReal_le_ofReal hreal

theorem cor_girth_bound_small (N : Network) {F J : Type*} [Fintype J]
    (C : List (N.Transmission F J)) (g : ℕ) (hg : g ≤ 1) :
    (g - 1) * Fintype.card J ≤ ∑ e, N.load C e := by
  rw [Nat.sub_eq_zero_of_le hg, zero_mul]
  exact Nat.zero_le _

theorem cor_girth_loop (N : Network) (a : N.E ⊕ N.S) (w : N.V)
    (ha : N.augmentedEnds a = (w, w)) (g : ℕ)
    (hcyc : ∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
      B0073.IsCycle N.augmentedEnds c v → g ≤ n + 1) :
    g ≤ 1 :=
  hcyc 0 (fun _ => a) (fun _ => w)
    ⟨fun i j _ => Subsingleton.elim (α := Fin 1) i j,
      fun i j _ => Subsingleton.elim (α := Fin 1) i j, fun _ => Or.inl ha⟩

theorem injective_pair {α : Type*} {a b : α} (h : a ≠ b) : Function.Injective ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij h | exact absurd hij.symm h

theorem cor_girth_parallel (N : Network) (a b : N.E ⊕ N.S) (hab : a ≠ b) (u w : N.V)
    (huw : u ≠ w)
    (ha : N.augmentedEnds a = (u, w) ∨ N.augmentedEnds a = (w, u))
    (hb : N.augmentedEnds b = (w, u) ∨ N.augmentedEnds b = (u, w)) (g : ℕ)
    (hcyc : ∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
      B0073.IsCycle N.augmentedEnds c v → g ≤ n + 1) :
    g ≤ 2 :=
  hcyc 1 ![a, b] ![u, w]
    ⟨injective_pair hab, injective_pair huw, Fin.forall_fin_two.mpr ⟨ha, hb⟩⟩

theorem cor_girth_acyclic (N : Network) (K : Type u) [Field K] [CharZero K] (J : Type)
    [Fintype J] [DecidableEq J] (owner : J → N.S) (C : List (N.Transmission K J))
    (hC : N.IsLinearCode owner C)
    (hacyc : ∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
      ¬ B0073.IsCycle N.augmentedEnds c v) :
    Fintype.card J = 0 := by
  have h := thm_girth_bound.{u} N K J owner C hC (∑ e, N.load C e + 1 + 1)
    (fun n c v hcv => absurd hcv (hacyc n c v))
  rw [Nat.add_sub_cancel] at h
  rcases Nat.eq_zero_or_pos (Fintype.card J) with h0 | hpos
  · exact h0
  · exact absurd ((Nat.le_mul_of_pos_right _ hpos).trans h) (by omega)

theorem cor_weighted_trivial (N : Network) {F J : Type*} [Fintype J] [DecidableEq J]
    (owner : J → N.S) (C : List (N.Transmission F J)) (l γ : N.E ⊕ N.S → ℝ)
    (hl : ∀ a, 0 < l a) (hγ : ∀ a, 0 < γ a) (hlγ : ∀ s, γ (.inr s) ≤ l (.inr s)) :
    (Fintype.card J : ℝ) ≤ ∑ e, l (.inl e) * N.load C e / γ (.inl e) +
      ∑ i, l (.inr i) * (Finset.univ.filter fun j => owner j = i).card / γ (.inr i) := by
  have hsum : ∑ i : N.S, ((Finset.univ.filter fun j => owner j = i).card : ℝ) =
      Fintype.card J := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_univ _)]
    rfl
  have h1 : 0 ≤ ∑ e, l (.inl e) * N.load C e / γ (.inl e) :=
    Finset.sum_nonneg fun e _ => div_nonneg (mul_nonneg (hl _).le (Nat.cast_nonneg _)) (hγ _).le
  have h2 : ∑ i : N.S, ((Finset.univ.filter fun j => owner j = i).card : ℝ) ≤
      ∑ i, l (.inr i) * (Finset.univ.filter fun j => owner j = i).card / γ (.inr i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [le_div_iff₀ (hγ _), mul_comm (l _)]
    exact mul_le_mul_of_nonneg_left (hlγ i) (Nat.cast_nonneg _)
  linarith

theorem cor_weighted_cycle_condition (N : Network) (l γ : N.E ⊕ N.S → ℝ)
    (hl : ∀ a, 0 < l a) (hγl : ∀ a, γ a ≤ l a) :
    ∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
      B0073.IsCycle N.augmentedEnds c v → ∀ i, γ (c i) ≤ ∑ k, l (c k) :=
  fun _ c _ _ i => (hγl (c i)).trans
    (Finset.single_le_sum (f := fun k => l (c k)) (fun k _ => (hl (c k)).le) (Finset.mem_univ i))

theorem cor_capacity_no_sessions (N : Network) (K : Type*) [Field K] [IsEmpty N.S] :
    N.linearCodingCapacity K = ⊤ := by
  have hr : ∀ k : ℕ, N.AchievesRate K k 1 := fun k =>
    ⟨[], ⟨fun l₁ t l₂ h => by simp at h, fun j => (IsEmpty.false j.1).elim⟩,
      fun e => Nat.zero_le (N.cap e * 1)⟩
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  calc (r : ENNReal) ≤ (⌈r⌉₊ : ENNReal) := by exact_mod_cast Nat.le_ceil r
    _ = (⌈r⌉₊ : ENNReal) / ((1 : ℕ) : ENNReal) := by simp
    _ ≤ N.linearCodingCapacity K := by
      unfold Network.linearCodingCapacity
      exact le_iSup₂_of_le ⌈r⌉₊ 1 (le_iSup₂_of_le one_pos (hr _) le_rfl)

end P0017
