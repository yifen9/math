module

public import P0005.Theorems
public import P0005.Strict
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace P0005

open B0021 B0021.Statements Finset Filter Topology

universe u

theorem bound_eq (n : ℕ) (hn : 0 < n) :
    ((2 * n + 1 : ℕ) : ENNReal) / ((3 * n : ℕ) : ENNReal) = 2 / 3 + 1 / (3 * n : ENNReal) := by
  have h0 : (n : ENNReal) ≠ 0 := by exact_mod_cast hn.ne'
  have ht : (n : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top n
  push_cast
  rw [← ENNReal.mul_div_mul_left 2 3 h0 ht, mul_comm (n : ENNReal) 2,
    mul_comm (n : ENNReal) 3, ENNReal.div_add_div_same]

theorem rate_le_bound {K : Type*} [CommSemiring K] {ι κ : Type*} [Fintype ι]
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
  have u : ∀ k, (⨆ π : Equiv.Perm (Fin 4),
      conversionRate (castTensor K (S k)) (relabel π (castTensor K (T k)))) ≤
        2 / 3 + 1 / (3 * k + 3 : ENNReal) ∧ (⨆ π : Equiv.Perm (Fin 4),
      conversionRate (castTensor K (T k)) (relabel π (castTensor K (S k)))) ≤
        2 / 3 + 1 / (3 * k + 3 : ENNReal) := fun k => by
    rw [← succ_eq]
    exact ⟨(hK k K).1.2.2, (hK k K).2.2.2⟩
  exact ⟨fun k => ⟨(hK k K).1.1, (hK k K).2.1⟩,
    tendsto_two_thirds (fun k => (hK k K).1.1) fun k => ((hK k K).1.2.1).trans (u k).1,
    tendsto_two_thirds (fun k => (hK k K).2.1) fun k => ((hK k K).2.2.1).trans (u k).2,
    tendsto_two_thirds (fun k => (hK k K).1.1.trans (hK k K).1.2.1) fun k => (u k).1,
    tendsto_two_thirds (fun k => (hK k K).2.1.trans (hK k K).2.2.1) fun k => (u k).2, u⟩

theorem bound_strictAnti : StrictAnti fun n : ℕ => (2 / 3 : ENNReal) + 1 / (3 * n : ENNReal) := by
  intro a b hab
  show (2 / 3 : ENNReal) + 1 / (3 * (b : ENNReal)) < 2 / 3 + 1 / (3 * (a : ENNReal))
  refine ENNReal.add_lt_add_left (ENNReal.div_ne_top (by simp) (by simp)) ?_
  rw [one_div, one_div, ENNReal.inv_lt_inv]
  exact_mod_cast (show 3 * a < 3 * b by omega)

theorem bound_lt_one (n : ℕ) (hn : 2 ≤ n) : (2 / 3 : ENNReal) + 1 / (3 * n : ENNReal) < 1 := by
  rw [← bound_eq n (by omega),
    ENNReal.div_lt_iff (Or.inl (by exact_mod_cast (show 3 * n ≠ 0 by omega)))
      (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast (show 2 * n + 1 < 3 * n by omega)

theorem exists_iSup_rate_le_bound_lt_one (n : ℕ) (hn : 2 ≤ n) :
    ∃ (ι : Type) (_ : Fintype ι) (S T : Tensor ι ℕ),
      (∀ x, S x ≤ 1) ∧ (∀ x, T x ≤ 1) ∧
      (∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T) ∧
      ∀ (K : Type u) [Field K],
        (⨆ π : Equiv.Perm (Fin 4),
            conversionRate (castTensor K S) (relabel π (castTensor K T))) ≤
              2 / 3 + 1 / (3 * n : ENNReal) ∧
          (⨆ π : Equiv.Perm (Fin 4),
            conversionRate (castTensor K T) (relabel π (castTensor K S))) ≤
              2 / 3 + 1 / (3 * n : ENNReal) ∧
          (2 / 3 : ENNReal) + 1 / (3 * n : ENNReal) < 1 := by
  obtain ⟨ι, hι, S, T, hS, hT, hG, hK⟩ := cor_rates.{u} n (by omega)
  exact ⟨ι, hι, S, T, hS, hT, hG, fun K _ => ⟨(hK K).1.2.2, (hK K).2.2.2, bound_lt_one n hn⟩⟩

theorem two_thirds_lt_one : (2 / 3 : ENNReal) < 1 := by
  rw [ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
  exact_mod_cast (show (2 : ℕ) < 3 by norm_num)

theorem exists_tendsto_rate_lt_one :
    ∃ (ι : ℕ → Type) (_ : ∀ k, Fintype (ι k)) (S T : (k : ℕ) → Tensor (ι k) ℕ),
      (∀ k x, S k x ≤ 1) ∧ (∀ k x, T k x ≤ 1) ∧
      (∀ k (c : Fin 4 → Fin 4), ¬ Function.Injective c → GroupedEquivalent c (S k) (T k)) ∧
      ∀ (K : Type u) [Field K], ∃ r : ENNReal, r < 1 ∧
        Tendsto (fun k => ⨆ π : Equiv.Perm (Fin 4),
            conversionRate (castTensor K (S k)) (relabel π (castTensor K (T k))))
          atTop (𝓝 r) ∧
        Tendsto (fun k => ⨆ π : Equiv.Perm (Fin 4),
            conversionRate (castTensor K (T k)) (relabel π (castTensor K (S k))))
          atTop (𝓝 r) := by
  obtain ⟨ι, hι, S, T, hS, hT, hG, hK⟩ := cor_sequence.{u}
  exact ⟨ι, hι, S, T, hS, hT, hG, fun K _ =>
    ⟨2 / 3, two_thirds_lt_one, (hK K).2.2.2.1, (hK K).2.2.2.2.1⟩⟩

noncomputable def reciprocalRate {K : Type*} [CommSemiring K] {ι κ : Type*} [Fintype ι]
    (S : Tensor ι K) (T : Tensor κ K) : ENNReal :=
  ⨅ (m : ℕ) (h : ℕ) (_ : 0 < m) (_ : Restricts (tensorPower S m) (tensorPower T h)),
    (m : ENNReal) / (h : ENNReal)

theorem reciprocalRate_eq {K : Type*} [CommSemiring K] {ι κ : Type*} [Fintype ι]
    (S : Tensor ι K) (T : Tensor κ K) : reciprocalRate S T = (conversionRate S T)⁻¹ := by
  simp only [reciprocalRate, conversionRate, ENNReal.inv_iSup]
  refine iInf_congr fun m => iInf_congr fun h => iInf_congr fun hm => iInf_congr fun _ => ?_
  rw [ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top _))
    (Or.inl (by exact_mod_cast hm.ne'))]

theorem iSup_rate_listT_jOf_le (n : ℕ) (hn : 0 < n) (p q : Fin (Nj (jOf n)) → Graph)
    (hp : univ.val.map p = Pj (jOf n)) (hq : univ.val.map q = Qj (jOf n)) (K : Type u)
    [Field K] :
    (∀ (π : Equiv.Perm (Fin 4)) (m h : ℕ),
      (Restricts (tensorPower (castTensor K (listT (jOf n) p)) m)
          (tensorPower (relabel π (castTensor K (listT (jOf n) q))) h) →
        6 * (3 * jOf n) * h ≤ (4 * (3 * jOf n) + 2) * m) ∧
      (Restricts (tensorPower (castTensor K (listT (jOf n) q)) m)
          (tensorPower (relabel π (castTensor K (listT (jOf n) p))) h) →
        6 * (3 * jOf n) * h ≤ (4 * (3 * jOf n) + 2) * m)) ∧
    (⨆ π : Equiv.Perm (Fin 4),
      conversionRate (castTensor K (listT (jOf n) p)) (relabel π (castTensor K (listT (jOf n) q))))
        ≤ 2 / 3 + 1 / (3 * ((3 * jOf n : ℕ) : ENNReal)) ∧
    (⨆ π : Equiv.Perm (Fin 4),
      conversionRate (castTensor K (listT (jOf n) q)) (relabel π (castTensor K (listT (jOf n) p))))
        ≤ 2 / 3 + 1 / (3 * ((3 * jOf n : ℕ) : ENNReal)) := by
  have hb := (prop_tensors.{u} (twoThirds_jOf hn hp hq)).2.2.2 K
  have hj : 0 < 3 * jOf n := by unfold jOf; omega
  exact ⟨hb.2.2, iSup_le fun π => rate_le_bound hj fun m h hr => (hb.2.2 π m h).1 hr,
    iSup_le fun π => rate_le_bound hj fun m h hr => (hb.2.2 π m h).2 hr⟩

theorem bound_jOf_one :
    (2 / 3 : ENNReal) + 1 / (3 * ((3 * jOf 1 : ℕ) : ENNReal)) = 7 / 9 ∧
      (2 / 3 : ENNReal) + 1 / (3 * ((1 : ℕ) : ENNReal)) = 1 := by
  constructor
  · rw [show jOf 1 = 1 from rfl, ← bound_eq 3 (by norm_num)]
    norm_num
  · rw [← bound_eq 1 one_pos, show 2 * 1 + 1 = 3 * 1 from rfl]
    exact ENNReal.div_self (by exact_mod_cast (show 3 * 1 ≠ 0 by norm_num))
      (ENNReal.natCast_ne_top _)

theorem bound_jOf_lt_bound (n : ℕ) (h3 : ¬ 3 ∣ n) :
    (2 / 3 : ENNReal) + 1 / (3 * ((3 * jOf n : ℕ) : ENNReal)) <
      2 / 3 + 1 / (3 * (n : ENNReal)) := by
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  exact bound_strictAnti (show n < 3 * jOf n by unfold jOf; omega)

theorem budget_jOf_strict (n : ℕ) (h3 : ¬ 3 ∣ n) :
    (∀ m h : ℕ, 6 * (3 * jOf n) * h ≤ (4 * (3 * jOf n) + 2) * m →
        6 * n * h ≤ (4 * n + 2) * m) ∧
      6 * n * (2 * n + 1) ≤ (4 * n + 2) * (3 * n) ∧
        ¬ 6 * (3 * jOf n) * (2 * n + 1) ≤ (4 * (3 * jOf n) + 2) * (3 * n) := by
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  have hj : n < 3 * jOf n := by unfold jOf; omega
  refine ⟨fun m h => budget_mono hj.le (by omega), le_of_eq (by ring), fun hb => ?_⟩
  nlinarith

end P0005
