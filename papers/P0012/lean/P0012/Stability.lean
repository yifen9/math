module

public import P0012.Theorems
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

namespace P0012

open B0041.Statements Finset Filter Asymptotics Topology commutatorElement

noncomputable section

def normalizedHammingDist {X : Type*} (σ τ : Equiv.Perm X) : ℝ :=
  (Nat.card {x // σ x ≠ τ x} : ℝ) / Nat.card X

def assignmentDist {S X : Type*} [Fintype S] (Φ Ψ : S → Equiv.Perm X) : ℝ :=
  ∑ a, normalizedHammingDist (Φ a) (Ψ a)

def commDefect {X : Type*} {d : ℕ} (s : Fin d → Equiv.Perm X) : ℝ :=
  ∑ p ∈ univ.filter (fun p : Fin d × Fin d => p.1 < p.2),
    normalizedHammingDist (s p.1 * s p.2) (s p.2 * s p.1)

def localDefect {S X : Type*} (E : Finset (FreeGroup S)) (Φ : S → Equiv.Perm X) : ℝ :=
  ∑ w ∈ E, normalizedHammingDist (FreeGroup.lift Φ w) 1

def IsSolution {S X : Type*} (E : Finset (FreeGroup S)) (Ψ : S → Equiv.Perm X) : Prop :=
  ∀ w ∈ E, FreeGroup.lift Ψ w = 1

def globalDefect {S X : Type*} [Fintype S] (E : Finset (FreeGroup S))
    (Φ : S → Equiv.Perm X) : ℝ :=
  sInf {r | ∃ Ψ : S → Equiv.Perm X, IsSolution E Ψ ∧ assignmentDist Φ Ψ = r}

def stabilityRate {S : Type*} [Fintype S] (E : Finset (FreeGroup S)) (δ : ℝ) : ℝ :=
  sSup {r | ∃ n : ℕ, 0 < n ∧ ∃ Φ : S → Equiv.Perm (Fin n),
    localDefect E Φ ≤ δ ∧ globalDefect E Φ = r}

def rateDegree (F : ℝ → ℝ) : EReal :=
  sInf (((↑) : ℝ → EReal) '' {k : ℝ | 1 ≤ k ∧ F =O[𝓝[>] 0] fun δ => δ ^ (1 / k)})

def polynomialStabilityDegree {S : Type*} [Fintype S] (E : Finset (FreeGroup S)) : EReal :=
  rateDegree (stabilityRate E)

def commEquations (d : ℕ) : Finset (FreeGroup (Fin d)) :=
  (univ.filter fun p : Fin d × Fin d => p.1 < p.2).image fun p =>
    ⁅FreeGroup.of p.1, FreeGroup.of p.2⁆

theorem normalizedHammingDist_nonneg {X : Type*} (σ τ : Equiv.Perm X) :
    0 ≤ normalizedHammingDist σ τ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem normalizedHammingDist_le_one {X : Type*} [Finite X] (σ τ : Equiv.Perm X) :
    normalizedHammingDist σ τ ≤ 1 := by
  unfold normalizedHammingDist
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finite.card_subtype_le _

theorem normalizedHammingDist_permCongr {X Y : Type*} (e : X ≃ Y) (σ τ : Equiv.Perm X) :
    normalizedHammingDist (e.permCongr σ) (e.permCongr τ) = normalizedHammingDist σ τ := by
  have h1 : Nat.card {y // e.permCongr σ y ≠ e.permCongr τ y} = Nat.card {x // σ x ≠ τ x} :=
    Nat.card_congr (Equiv.subtypeEquiv e.symm fun y => by simp)
  unfold normalizedHammingDist
  rw [h1, ← Nat.card_congr e]

theorem assignmentDist_nonneg {S X : Type*} [Fintype S] (Φ Ψ : S → Equiv.Perm X) :
    0 ≤ assignmentDist Φ Ψ :=
  Finset.sum_nonneg fun _ _ => normalizedHammingDist_nonneg _ _

theorem changeCount_eq_sum {X : Type*} [Finite X] {d : ℕ} (s t : Fin d → Equiv.Perm X) :
    changeCount s t = ∑ i, Nat.card {x // s i x ≠ t i x} := by
  have h : Nat.card {p : Fin d × X // s p.1 p.2 ≠ t p.1 p.2} =
      Nat.card (Σ i, {x // s i x ≠ t i x}) :=
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun i x => s i x ≠ t i x)
  unfold changeCount
  rw [h, Nat.card_sigma]

theorem assignmentDist_eq_changeCount_div {X : Type*} [Finite X] {d : ℕ}
    (s t : Fin d → Equiv.Perm X) :
    assignmentDist s t = changeCount s t / Nat.card X := by
  rw [changeCount_eq_sum, Nat.cast_sum, Finset.sum_div]
  rfl

theorem defectCount_eq_sum {X : Type*} [Finite X] {d : ℕ} (s : Fin d → Equiv.Perm X) :
    defectCount s = ∑ q ∈ univ.filter (fun q : Fin d × Fin d => q.1 < q.2),
      Nat.card {x // s q.1 (s q.2 x) ≠ s q.2 (s q.1 x)} := by
  have e1 : {p : X × Fin d × Fin d //
      p.2.1 < p.2.2 ∧ s p.2.1 (s p.2.2 p.1) ≠ s p.2.2 (s p.2.1 p.1)} ≃
      {q : (Fin d × Fin d) × X // q.1.1 < q.1.2 ∧ s q.1.1 (s q.1.2 q.2) ≠ s q.1.2 (s q.1.1 q.2)} :=
    Equiv.subtypeEquiv (Equiv.prodComm _ _) fun _ => Iff.rfl
  have h : Nat.card {p : X × Fin d × Fin d //
      p.2.1 < p.2.2 ∧ s p.2.1 (s p.2.2 p.1) ≠ s p.2.2 (s p.2.1 p.1)} =
      Nat.card (Σ q : Fin d × Fin d, {x // q.1 < q.2 ∧ s q.1 (s q.2 x) ≠ s q.2 (s q.1 x)}) :=
    Nat.card_congr (e1.trans (Equiv.subtypeProdEquivSigmaSubtype fun (q : Fin d × Fin d) (x : X) =>
      q.1 < q.2 ∧ s q.1 (s q.2 x) ≠ s q.2 (s q.1 x)))
  unfold defectCount
  rw [h, Nat.card_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hq
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun x => and_iff_right hq)
  · have : IsEmpty {x // q.1 < q.2 ∧ s q.1 (s q.2 x) ≠ s q.2 (s q.1 x)} :=
      ⟨fun x => hq x.2.1⟩
    exact Nat.card_of_isEmpty

theorem commDefect_eq_defectCount_div {X : Type*} [Finite X] {d : ℕ} (s : Fin d → Equiv.Perm X) :
    commDefect s = defectCount s / Nat.card X := by
  rw [defectCount_eq_sum, Nat.cast_sum, Finset.sum_div]
  rfl

theorem cor_normalised : ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∀ s : Fin d → Equiv.Perm (Fin n), ∃ t : Fin d → Equiv.Perm (Fin n), PairwiseCommuting t ∧
      assignmentDist s t ^ d ≤ C * commDefect s := by
  intro d hd
  obtain ⟨C, hC⟩ := thm_upper d hd
  refine ⟨C, fun n hn s => ?_⟩
  obtain ⟨t, ht, h⟩ := hC n s
  refine ⟨t, ht, ?_⟩
  rw [assignmentDist_eq_changeCount_div, commDefect_eq_defectCount_div, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : (n : ℝ) ^ d = n ^ (d - 1) * n := (pow_sub_one_mul (by omega) _).symm
  have hR : (changeCount s t : ℝ) ^ d ≤ C * n ^ (d - 1) * defectCount s := by exact_mod_cast h
  rw [div_pow, div_le_iff₀ (pow_pos hn0 d), hnd]
  exact hR.trans_eq (by field_simp)

theorem natCard_ne_zero_fun_zmod (d k : ℕ) [NeZero k] :
    Nat.card {x : Fin d → ZMod k // x ≠ 0} = k ^ d - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem four_le_pow {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) : 4 ≤ k ^ d :=
  (Nat.pow_le_pow_left hk 2).trans (Nat.pow_le_pow_right (by omega) hd)

theorem cor_example : ∀ d k : ℕ, 2 ≤ d → 2 ≤ k →
    Nat.card {x : Fin d → ZMod k // x ≠ 0} = k ^ d - 1 ∧
    ∃ s : Fin d → Equiv.Perm {x : Fin d → ZMod k // x ≠ 0},
      (∀ i x, (s i x).1 = skipShift i x.1) ∧
      commDefect s = 3 * d * (d - 1) / (2 * ((k ^ d - 1 : ℕ) : ℝ)) ∧
      ∀ t : Fin d → Equiv.Perm {x : Fin d → ZMod k // x ≠ 0}, PairwiseCommuting t →
        (k : ℝ) ^ (d - 1) / (8 * (d + 1) * ((k ^ d - 1 : ℕ) : ℝ)) ≤ assignmentDist s t := by
  intro d k hd hk
  have : NeZero k := ⟨by omega⟩
  have hN := natCard_ne_zero_fun_zmod d k
  obtain ⟨s, hs1, hs2, hs3⟩ := thm_lower d k hd hk
  have h4 := four_le_pow hd hk
  have hNpos : (0 : ℝ) < ((k ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k ^ d - 1)
  refine ⟨hN, s, hs1, ?_, fun t ht => ?_⟩
  · rw [commDefect_eq_defectCount_div, hs2, hN]
    push_cast [Nat.cast_choose_two]
    ring
  · rw [assignmentDist_eq_changeCount_div, hN,
      div_le_div_iff₀ (mul_pos (by positivity) hNpos) hNpos]
    have hR : (k : ℝ) ^ (d - 1) ≤ 8 * (d + 1) * changeCount s t := by exact_mod_cast hs3 t ht
    calc (k : ℝ) ^ (d - 1) * ((k ^ d - 1 : ℕ) : ℝ)
        ≤ 8 * (d + 1) * changeCount s t * ((k ^ d - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hR hNpos.le
      _ = _ := by ring

theorem exists_perm_fin_commDefect_eq (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k) :
    ∃ s : Fin d → Equiv.Perm (Fin (k ^ d - 1)),
      commDefect s = 3 * d * (d - 1) / (2 * ((k ^ d - 1 : ℕ) : ℝ)) ∧
      ∀ t : Fin d → Equiv.Perm (Fin (k ^ d - 1)), PairwiseCommuting t →
        (k : ℝ) ^ (d - 1) / (8 * (d + 1) * ((k ^ d - 1 : ℕ) : ℝ)) ≤ assignmentDist s t := by
  obtain ⟨hN, s, -, hs2, hs3⟩ := cor_example d k hd hk
  have : NeZero k := ⟨by omega⟩
  let e := Finite.equivFinOfCardEq hN
  refine ⟨fun i => e.permCongr (s i), ?_, fun t ht => ?_⟩
  · rw [← hs2]
    unfold commDefect
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [← Equiv.permCongr_mul, normalizedHammingDist_permCongr]
  · have h := hs3 (fun i => e.symm.permCongr (t i)) fun i j => by
      simp only [← Equiv.permCongr_mul, ht i j]
    refine h.trans (le_of_eq ?_)
    unfold assignmentDist
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [← normalizedHammingDist_permCongr e]
    congr 1
    ext x
    simp

theorem eventually_mul_rpow_lt (d : ℕ) (hd : 2 ≤ d) (e C : ℝ) (he : 1 / (d : ℝ) < e) :
    ∀ᶠ k : ℕ in atTop, C * (3 * d * (d - 1) / (2 * ((k ^ d - 1 : ℕ) : ℝ))) ^ e <
      (k : ℝ) ^ (d - 1) / (8 * (d + 1) * ((k ^ d - 1 : ℕ) : ℝ)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hA0 : (0 : ℝ) < 3 * d * (d - 1) := by nlinarith
  have he1 : 1 < e * d := (div_lt_iff₀ hd0).1 he
  have he0 : 0 < e := by nlinarith
  have hr : 0 < (d : ℝ) * e - 1 := by nlinarith
  have ht := (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (8 * (d + 1) * max C 0 * (3 * d * (d - 1)) ^ e),
    eventually_ge_atTop 2] with k hkM hk2
  have hkM' : 8 * (d + 1) * max C 0 * (3 * d * (d - 1)) ^ e < (k : ℝ) ^ ((d : ℝ) * e - 1) :=
    hkM
  have h4 := four_le_pow hd hk2
  have hx : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hx0 : (0 : ℝ) < k := by linarith
  have hNc : ((k ^ d - 1 : ℕ) : ℝ) = (k : ℝ) ^ d - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  have hX4 : (4 : ℝ) ≤ (k : ℝ) ^ d := by exact_mod_cast h4
  have hXd : (k : ℝ) ^ d = (k : ℝ) ^ (d - 1) * k := (pow_sub_one_mul (by omega) _).symm
  rw [hNc]
  have hN0 : (0 : ℝ) < (k : ℝ) ^ d - 1 := by linarith
  have hr0 : (0 : ℝ) < (k : ℝ) ^ ((d : ℝ) * e - 1) := Real.rpow_pos_of_pos hx0 _
  have hc0 : (0 : ℝ) < 8 * (d + 1) := by positivity
  have hpow : (k : ℝ) ^ ((d : ℝ) * e) = (k : ℝ) ^ ((d : ℝ) * e - 1) * k := by
    rw [← Real.rpow_add_one hx0.ne', sub_add_cancel]
  have hAe : 0 ≤ (3 * d * (d - 1) : ℝ) ^ e := Real.rpow_nonneg hA0.le _
  calc C * (3 * d * (d - 1) / (2 * ((k : ℝ) ^ d - 1))) ^ e
      ≤ max C 0 * (3 * d * (d - 1) / (2 * ((k : ℝ) ^ d - 1))) ^ e :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (div_pos hA0 (by linarith)).le _)
    _ ≤ max C 0 * (3 * d * (d - 1) / (k : ℝ) ^ d) ^ e := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        refine Real.rpow_le_rpow (div_pos hA0 (by linarith)).le ?_ he0.le
        exact div_le_div_of_nonneg_left hA0.le (by linarith) (by linarith)
    _ = max C 0 * (3 * d * (d - 1)) ^ e / ((k : ℝ) ^ ((d : ℝ) * e - 1) * k) := by
        rw [Real.div_rpow hA0.le (by positivity), ← Real.rpow_natCast_mul hx0.le, hpow]
        ring
    _ < 1 / (8 * (d + 1) * k) := by
        rw [div_lt_div_iff₀ (mul_pos hr0 hx0) (mul_pos hc0 hx0), one_mul]
        have e1 : max C 0 * (3 * d * (d - 1)) ^ e * (8 * (d + 1) * k) =
            8 * (d + 1) * max C 0 * (3 * d * (d - 1)) ^ e * k := by ring
        rw [e1]
        exact mul_lt_mul_of_pos_right hkM' hx0
    _ = (k : ℝ) ^ (d - 1) / (8 * (d + 1) * (k : ℝ) ^ d) := by
        have hXpos : (0 : ℝ) < (k : ℝ) ^ (d - 1) * k := by rw [← hXd]; linarith
        rw [hXd, div_eq_div_iff (mul_pos hc0 hx0).ne' (mul_pos hc0 hXpos).ne']
        ring
    _ ≤ (k : ℝ) ^ (d - 1) / (8 * (d + 1) * ((k : ℝ) ^ d - 1)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hc0 hN0) (by nlinarith)

theorem cor_optimal : ∀ d : ℕ, 2 ≤ d → ∀ e : ℝ, 1 / d < e → ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∀ s : Fin d → Equiv.Perm (Fin n), ∃ t : Fin d → Equiv.Perm (Fin n), PairwiseCommuting t ∧
      assignmentDist s t ≤ C * commDefect s ^ e := by
  rintro d hd e he ⟨C, hC⟩
  obtain ⟨k, hlt, hk⟩ := ((eventually_mul_rpow_lt d hd e C he).and (eventually_ge_atTop 2)).exists
  obtain ⟨s, hs1, hs2⟩ := exists_perm_fin_commDefect_eq d k hd hk
  have h4 := four_le_pow hd hk
  obtain ⟨t, ht, hle⟩ := hC (k ^ d - 1) (by omega) s
  have h := (hs2 t ht).trans hle
  rw [hs1] at h
  linarith

theorem normalizedHammingDist_commutator {X : Type*} (a b : Equiv.Perm X) :
    normalizedHammingDist ⁅a, b⁆ 1 = normalizedHammingDist (a * b) (b * a) := by
  have h : Nat.card {x // ⁅a, b⁆ x ≠ (1 : Equiv.Perm X) x} =
      Nat.card {x // (a * b) x ≠ (b * a) x} :=
    (Nat.card_congr (Equiv.subtypeEquiv (b * a) fun x => by simp [commutatorElement_def])).symm
  unfold normalizedHammingDist
  rw [h]

theorem toWord_commutator {d : ℕ} {i j : Fin d} (h : i ≠ j) :
    ⁅FreeGroup.of i, FreeGroup.of j⁆.toWord = [(i, true), (j, true), (i, false), (j, false)] := by
  have hw : ⁅FreeGroup.of i, FreeGroup.of j⁆ =
      FreeGroup.mk [(i, true), (j, true), (i, false), (j, false)] := by
    rfl
  rw [hw, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq]
  simp [FreeGroup.isReduced_cons_cons, FreeGroup.IsReduced.singleton, h, Ne.symm h]

theorem commutator_injOn (d : ℕ) : Set.InjOn (fun p : Fin d × Fin d =>
    ⁅FreeGroup.of p.1, FreeGroup.of p.2⁆) ↑(univ.filter fun p : Fin d × Fin d => p.1 < p.2) := by
  rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq h
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  have h2 := congrArg FreeGroup.toWord h
  dsimp only at h2
  rw [toWord_commutator hp.ne, toWord_commutator hq.ne] at h2
  simp only [List.cons.injEq, Prod.mk.injEq] at h2
  rw [h2.1.1, h2.2.1.1]

theorem localDefect_commEquations {d : ℕ} {X : Type*} (s : Fin d → Equiv.Perm X) :
    localDefect (commEquations d) s = commDefect s := by
  unfold localDefect commEquations commDefect
  rw [Finset.sum_image (commutator_injOn d)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
    normalizedHammingDist_commutator]

theorem isSolution_commEquations_iff {d : ℕ} {X : Type*} (t : Fin d → Equiv.Perm X) :
    IsSolution (commEquations d) t ↔ PairwiseCommuting t := by
  have key : ∀ i j : Fin d,
      FreeGroup.lift t ⁅FreeGroup.of i, FreeGroup.of j⁆ = 1 ↔ t i * t j = t j * t i := by
    intro i j
    rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      commutatorElement_eq_one_iff_mul_comm]
  constructor
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact (key i j).1 (h _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ (i, j), hij⟩)))
    · rfl
    · exact ((key j i).1 (h _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ (j, i), hij⟩)))).symm
  · intro h w hw
    obtain ⟨p, -, rfl⟩ := mem_image.1 hw
    exact (key _ _).2 (h _ _)

theorem globalDefect_nonneg {S X : Type*} [Fintype S] (E : Finset (FreeGroup S))
    (Φ : S → Equiv.Perm X) : 0 ≤ globalDefect E Φ := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨Ψ, -, rfl⟩
  exact assignmentDist_nonneg _ _

theorem globalDefect_commEquations_le {d : ℕ} {X : Type*} (s t : Fin d → Equiv.Perm X)
    (ht : PairwiseCommuting t) : globalDefect (commEquations d) s ≤ assignmentDist s t := by
  refine csInf_le ⟨0, ?_⟩ ⟨t, (isSolution_commEquations_iff t).2 ht, rfl⟩
  rintro r ⟨Ψ, -, rfl⟩
  exact assignmentDist_nonneg _ _

theorem le_globalDefect_commEquations {d : ℕ} {X : Type*} (s : Fin d → Equiv.Perm X) (c : ℝ)
    (h : ∀ t, PairwiseCommuting t → c ≤ assignmentDist s t) :
    c ≤ globalDefect (commEquations d) s := by
  refine le_csInf ⟨_, 1, (isSolution_commEquations_iff 1).2 fun _ _ => rfl, rfl⟩ ?_
  rintro r ⟨Ψ, hΨ, rfl⟩
  exact h Ψ ((isSolution_commEquations_iff Ψ).1 hΨ)

theorem globalDefect_commEquations_le_natCast {d n : ℕ} (Φ : Fin d → Equiv.Perm (Fin n)) :
    globalDefect (commEquations d) Φ ≤ d := by
  refine (globalDefect_commEquations_le Φ 1 fun _ _ => rfl).trans ?_
  unfold assignmentDist
  calc ∑ i, normalizedHammingDist (Φ i) ((1 : Fin d → Equiv.Perm (Fin n)) i)
        ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => normalizedHammingDist_le_one _ _
    _ = d := by simp

theorem stabilityRate_nonneg {S : Type*} [Fintype S] {E : Finset (FreeGroup S)} (δ : ℝ) :
    0 ≤ stabilityRate E δ := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨n, -, Φ, -, rfl⟩
  exact globalDefect_nonneg _ _

theorem stabilityRate_commEquations_le (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 ≤ δ →
    stabilityRate (commEquations d) δ ≤ C * δ ^ (1 / (d : ℝ)) := by
  obtain ⟨C, hC⟩ := cor_normalised d hd
  refine ⟨(C : ℝ) ^ (1 / (d : ℝ)), by positivity, fun δ hδ => ?_⟩
  rw [← Real.mul_rpow (Nat.cast_nonneg _) hδ]
  refine Real.sSup_le ?_ (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) _)
  rintro r ⟨n, hn, Φ, hΦ, rfl⟩
  obtain ⟨t, ht, h⟩ := hC n hn Φ
  rw [← localDefect_commEquations] at h
  have h1 : assignmentDist Φ t ^ d ≤ C * δ :=
    h.trans (mul_le_mul_of_nonneg_left hΦ (Nat.cast_nonneg _))
  calc globalDefect (commEquations d) Φ ≤ assignmentDist Φ t := globalDefect_commEquations_le Φ t ht
    _ = (assignmentDist Φ t ^ d) ^ (1 / (d : ℝ)) := by
        rw [one_div, Real.pow_rpow_inv_natCast (assignmentDist_nonneg _ _) (by omega)]
    _ ≤ (C * δ) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg (assignmentDist_nonneg _ _) _) h1 (by positivity)

theorem stabilityRate_commEquations_isBigO (d : ℕ) (hd : 2 ≤ d) :
    stabilityRate (commEquations d) =O[𝓝[>] 0] fun δ => δ ^ (1 / (d : ℝ)) := by
  obtain ⟨C, -, hC⟩ := stabilityRate_commEquations_le d hd
  refine IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [Real.norm_of_nonneg (stabilityRate_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)]
  exact hC δ hδ.le

theorem tendsto_div_pow_sub_one_nhdsGT (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun k : ℕ => 3 * d * (d - 1) / (2 * ((k ^ d - 1 : ℕ) : ℝ))) atTop (𝓝[>] 0) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hA0 : (0 : ℝ) < 3 * d * (d - 1) := by nlinarith
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Tendsto.div_atTop tendsto_const_nhds ?_, ?_⟩
  · exact (tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat 1).comp
      (tendsto_pow_atTop (by omega)))).const_mul_atTop two_pos
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have h4 := four_le_pow hd hk
    have hN : (0 : ℝ) < ((k ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k ^ d - 1)
    exact div_pos hA0 (by linarith)

theorem natCast_le_of_stabilityRate_isBigO (d : ℕ) (hd : 2 ≤ d) (k : ℝ) (hk : 1 ≤ k)
    (h : stabilityRate (commEquations d) =O[𝓝[>] 0] fun δ => δ ^ (1 / k)) : (d : ℝ) ≤ k := by
  by_contra! hlt
  obtain ⟨c, hc⟩ := h.bound
  have he : 1 / (d : ℝ) < 1 / k := one_div_lt_one_div_of_lt (by linarith) hlt
  obtain ⟨m, hm1, hm2, hm3⟩ := (((tendsto_div_pow_sub_one_nhdsGT d hd).eventually hc).and
    ((eventually_mul_rpow_lt d hd (1 / k) c he).and (eventually_ge_atTop 2))).exists
  obtain ⟨s, hs1, hs2⟩ := exists_perm_fin_commDefect_eq d m hd hm3
  have h4 := four_le_pow hd hm3
  have hN : (0 : ℝ) < ((m ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m ^ d - 1)
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hA0 : (0 : ℝ) ≤ 3 * d * (d - 1) / (2 * ((m ^ d - 1 : ℕ) : ℝ)) :=
    div_nonneg (by nlinarith) (by linarith)
  have hG := le_globalDefect_commEquations s _ hs2
  have hSR : globalDefect (commEquations d) s ≤
      stabilityRate (commEquations d) (3 * d * (d - 1) / (2 * ((m ^ d - 1 : ℕ) : ℝ))) := by
    refine le_csSup ⟨d, ?_⟩ ⟨m ^ d - 1, by omega, s, by rw [localDefect_commEquations, hs1], rfl⟩
    rintro r ⟨n, -, Φ, -, rfl⟩
    exact globalDefect_commEquations_le_natCast Φ
  rw [Real.norm_of_nonneg (stabilityRate_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hA0 _)]
    at hm1
  linarith

theorem stabilityRate_commEquations_mono (d : ℕ) {δ δ' : ℝ} (h : δ ≤ δ') :
    stabilityRate (commEquations d) δ ≤ stabilityRate (commEquations d) δ' := by
  unfold stabilityRate
  rcases Set.eq_empty_or_nonempty {r | ∃ n : ℕ, 0 < n ∧ ∃ Φ : Fin d → Equiv.Perm (Fin n),
      localDefect (commEquations d) Φ ≤ δ ∧ globalDefect (commEquations d) Φ = r} with he | hne
  · rw [he, Real.sSup_empty]
    exact stabilityRate_nonneg δ'
  · refine csSup_le_csSup ⟨d, ?_⟩ hne ?_
    · rintro r ⟨n, -, Φ, -, rfl⟩
      exact globalDefect_commEquations_le_natCast Φ
    · rintro r ⟨n, hn, Φ, hΦ, rfl⟩
      exact ⟨n, hn, Φ, hΦ.trans h, rfl⟩

theorem le_stabilityRate_commEquations (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k) :
    (k : ℝ) ^ (d - 1) / (8 * (d + 1) * ((k ^ d - 1 : ℕ) : ℝ)) ≤
      stabilityRate (commEquations d) (3 * d * (d - 1) / (2 * ((k ^ d - 1 : ℕ) : ℝ))) := by
  obtain ⟨s, hs1, hs2⟩ := exists_perm_fin_commDefect_eq d k hd hk
  have h4 := four_le_pow hd hk
  have hG := le_globalDefect_commEquations s _ hs2
  have hSR : globalDefect (commEquations d) s ≤
      stabilityRate (commEquations d) (3 * d * (d - 1) / (2 * ((k ^ d - 1 : ℕ) : ℝ))) := by
    refine le_csSup ⟨d, ?_⟩ ⟨k ^ d - 1, by omega, s, by rw [localDefect_commEquations, hs1], rfl⟩
    rintro r ⟨n, -, Φ, -, rfl⟩
    exact globalDefect_commEquations_le_natCast Φ
  exact hG.trans hSR

theorem stabilityRate_commEquations_ge (d : ℕ) (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → c * δ ^ (1 / (d : ℝ)) ≤ stabilityRate (commEquations d) δ := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : (0 : ℝ) < 3 * d * (d - 1) := by nlinarith
  have hP : 0 < ((3 * d * (d - 1) : ℝ)) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hA _
  refine ⟨1 / (24 * (d + 1) * (3 * d * (d - 1) : ℝ) ^ (1 / (d : ℝ))),
    div_pos one_pos (mul_pos (by positivity) hP), 3 * d * (d - 1) / 2, by linarith,
    fun δ hδ hδ₀ => ?_⟩
  set A : ℝ := 3 * d * (d - 1) with hAdef
  have hy : 0 < δ ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hδ _
  obtain ⟨x, hx⟩ : ∃ x, x = (A / δ) ^ (1 / (d : ℝ)) := ⟨_, rfl⟩
  have hAδ : 2 ≤ A / δ := by rw [le_div_iff₀ hδ]; linarith
  have hx1 : 1 ≤ x := by rw [hx]; exact Real.one_le_rpow (by linarith) (by positivity)
  have hxd : x ^ d = A / δ := by
    rw [hx, one_div, Real.rpow_inv_natCast_pow (by linarith) (by omega)]
  have hxy : x * δ ^ (1 / (d : ℝ)) = A ^ (1 / (d : ℝ)) := by
    rw [hx, ← Real.mul_rpow (by linarith) hδ.le, div_mul_cancel₀ _ hδ.ne']
  obtain ⟨k, hk⟩ : ∃ k, k = ⌈x⌉₊ + 1 := ⟨_, rfl⟩
  have hk2 : 2 ≤ k := by have := Nat.ceil_pos.2 (by linarith : 0 < x); omega
  have hK : (k : ℝ) = ⌈x⌉₊ + 1 := by rw [hk, Nat.cast_add_one]
  have hxK : x ≤ k := by rw [hK]; linarith [Nat.le_ceil x]
  have hK3 : (k : ℝ) ≤ 3 * x := by
    rw [hK]; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
  have hKd : A / δ ≤ (k : ℝ) ^ d := by rw [← hxd]; exact pow_le_pow_left₀ (by linarith) hxK d
  have h4 := four_le_pow hd hk2
  have hNc : ((k ^ d - 1 : ℕ) : ℝ) = (k : ℝ) ^ d - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  have hX4 : (4 : ℝ) ≤ (k : ℝ) ^ d := by exact_mod_cast h4
  have hXd : (k : ℝ) ^ d = (k : ℝ) ^ (d - 1) * k := (pow_sub_one_mul (by omega) _).symm
  have hK0 : (0 : ℝ) < k := by linarith
  have hc0 : (0 : ℝ) < 8 * (d + 1) := by positivity
  have hle : A / (2 * ((k ^ d - 1 : ℕ) : ℝ)) ≤ δ := by
    rw [hNc, div_le_iff₀ (by linarith)]
    have := (div_le_iff₀ hδ).1 hKd
    nlinarith
  calc 1 / (24 * (d + 1) * A ^ (1 / (d : ℝ))) * δ ^ (1 / (d : ℝ))
      ≤ 1 / (8 * (d + 1) * k) := by
        rw [← hxy, div_mul_eq_mul_div, one_mul,
          div_le_div_iff₀ (mul_pos (by positivity) (mul_pos (by linarith) hy)) (mul_pos hc0 hK0)]
        have := mul_le_mul_of_nonneg_left hK3 (mul_pos hc0 hy).le
        nlinarith
    _ = (k : ℝ) ^ (d - 1) / (8 * (d + 1) * (k : ℝ) ^ d) := by
        have hXpos : (0 : ℝ) < (k : ℝ) ^ (d - 1) * k := by rw [← hXd]; linarith
        rw [hXd, div_eq_div_iff (mul_pos hc0 hK0).ne' (mul_pos hc0 hXpos).ne']
        ring
    _ ≤ (k : ℝ) ^ (d - 1) / (8 * (d + 1) * ((k ^ d - 1 : ℕ) : ℝ)) := by
        rw [hNc]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hc0 (by linarith)) (by nlinarith)
    _ ≤ stabilityRate (commEquations d) (A / (2 * ((k ^ d - 1 : ℕ) : ℝ))) :=
        le_stabilityRate_commEquations d k hd hk2
    _ ≤ stabilityRate (commEquations d) δ := stabilityRate_commEquations_mono d hle

theorem cor_rate : ∀ d : ℕ, 2 ≤ d →
    stabilityRate (commEquations d) =Θ[𝓝[>] 0] fun δ => δ ^ (1 / (d : ℝ)) := by
  intro d hd
  obtain ⟨c, hc, δ₀, hδ₀, h⟩ := stabilityRate_commEquations_ge d hd
  refine (stabilityRate_commEquations_isBigO d hd).antisymm (IsBigO.of_bound (1 / c) ?_)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hδ.1.le _),
    Real.norm_of_nonneg (stabilityRate_nonneg _), one_div_mul_eq_div, le_div_iff₀ hc]
  linarith [h δ hδ.1 hδ.2.le]

theorem cor_degree :∀ d : ℕ, 2 ≤ d →
    polynomialStabilityDegree (commEquations d) = ((d : ℝ) : EReal) ∧
    IsLeast {k : ℝ | 1 ≤ k ∧ stabilityRate (commEquations d) =O[𝓝[>] 0] fun δ => δ ^ (1 / k)}
      (d : ℝ) := by
  intro d hd
  have hL : IsLeast {k : ℝ | 1 ≤ k ∧
      stabilityRate (commEquations d) =O[𝓝[>] 0] fun δ => δ ^ (1 / k)} (d : ℝ) :=
    ⟨⟨by exact_mod_cast (by omega : 1 ≤ d), stabilityRate_commEquations_isBigO d hd⟩,
      fun k hk => natCast_le_of_stabilityRate_isBigO d hd k hk.1 hk.2⟩
  refine ⟨?_, hL⟩
  unfold polynomialStabilityDegree rateDegree
  refine le_antisymm (sInf_le ⟨d, hL.1, rfl⟩) (le_sInf ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact EReal.coe_le_coe_iff.2 (hL.2 hk)

theorem cor_degree_nat : ∀ d : ℕ, 2 ≤ d →
    IsLeast {k : ℕ | 1 ≤ k ∧
      stabilityRate (commEquations d) =O[𝓝[>] 0] fun δ => δ ^ (1 / (k : ℝ))} d := by
  intro d hd
  obtain ⟨-, hL⟩ := cor_degree d hd
  refine ⟨⟨by omega, hL.1.2⟩, fun k hk => ?_⟩
  have h : (d : ℝ) ≤ k := hL.2 ⟨by exact_mod_cast hk.1, hk.2⟩
  exact_mod_cast h

theorem isBigO_of_le_comp_mul_add {F G : ℝ → ℝ} {k C δ₀ : ℝ} (hk : 1 ≤ k) (hC : 0 < C)
    (hδ₀ : 0 < δ₀) (hG : ∀ δ, 0 < δ → δ < δ₀ → 0 ≤ G δ)
    (hGF : ∀ δ, 0 < δ → δ < δ₀ → G δ ≤ F (C * δ) + C * δ)
    (hF : F =O[𝓝[>] 0] fun δ => δ ^ (1 / k)) : G =O[𝓝[>] 0] fun δ => δ ^ (1 / k) := by
  obtain ⟨c, hc⟩ := hF.bound
  have hT : Tendsto (fun δ : ℝ => C * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact mul_pos hC hδ
  have hk1 : 1 / k ≤ 1 := (div_le_one (by linarith)).2 hk
  refine IsBigO.of_bound (c * C ^ (1 / k) + C) ?_
  filter_upwards [hT.eventually hc, self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos,
    Ioo_mem_nhdsGT hδ₀] with δ h1 (hδ : 0 < δ) h3 h9
  simp only [Real.norm_eq_abs] at h1 ⊢
  rw [abs_of_nonneg (Real.rpow_nonneg (mul_pos hC hδ).le _), Real.mul_rpow hC.le hδ.le] at h1
  rw [abs_of_nonneg (hG δ hδ h9.2), abs_of_nonneg (Real.rpow_nonneg hδ.le _)]
  have h4 : δ ≤ δ ^ (1 / k) := by
    have h5 := Real.rpow_le_rpow_of_exponent_ge hδ h3.2.le hk1
    rwa [Real.rpow_one] at h5
  have h6 := mul_le_mul_of_nonneg_left h4 hC.le
  have h7 := hGF δ hδ h9.2
  have h8 := le_abs_self (F (C * δ))
  nlinarith

theorem cor_degree_equiv : ∀ d : ℕ, 2 ≤ d → ∀ F : ℝ → ℝ,
    (∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → 0 ≤ F δ ∧
      F δ ≤ stabilityRate (commEquations d) (C * δ) + C * δ ∧
      stabilityRate (commEquations d) δ ≤ F (C * δ) + C * δ) →
    rateDegree F = ((d : ℝ) : EReal) ∧
    IsLeast {k : ℝ | 1 ≤ k ∧ F =O[𝓝[>] 0] fun δ => δ ^ (1 / k)} (d : ℝ) := by
  rintro d hd F ⟨C, hC, δ₀, hδ₀, h⟩
  obtain ⟨hD, hL⟩ := cor_degree d hd
  have hS : {k : ℝ | 1 ≤ k ∧ F =O[𝓝[>] 0] fun δ => δ ^ (1 / k)} =
      {k : ℝ | 1 ≤ k ∧ stabilityRate (commEquations d) =O[𝓝[>] 0] fun δ => δ ^ (1 / k)} := by
    ext k
    constructor
    · rintro ⟨hk, hO⟩
      exact ⟨hk, isBigO_of_le_comp_mul_add hk hC hδ₀ (fun δ _ _ => stabilityRate_nonneg δ)
        (fun δ hδ h' => (h δ hδ h').2.2) hO⟩
    · rintro ⟨hk, hO⟩
      exact ⟨hk, isBigO_of_le_comp_mul_add hk hC hδ₀ (fun δ hδ h' => (h δ hδ h').1)
        (fun δ hδ h' => (h δ hδ h').2.1) hO⟩
  refine ⟨?_, hS ▸ hL⟩
  unfold rateDegree
  rw [hS]
  exact hD

theorem exists_isSolution_globalDefect_eq {S X : Type*} [Fintype S] [Finite X]
    (E : Finset (FreeGroup S)) (Φ : S → Equiv.Perm X) :
    ∃ Ψ : S → Equiv.Perm X, IsSolution E Ψ ∧ assignmentDist Φ Ψ = globalDefect E Φ := by
  have h1 : IsSolution E (1 : S → Equiv.Perm X) := fun w _ => by
    rw [show FreeGroup.lift (1 : S → Equiv.Perm X) = 1 by ext a; simp]
    rfl
  have hne : {r | ∃ Ψ : S → Equiv.Perm X, IsSolution E Ψ ∧ assignmentDist Φ Ψ = r}.Nonempty :=
    ⟨_, 1, h1, rfl⟩
  have hfin : {r | ∃ Ψ : S → Equiv.Perm X, IsSolution E Ψ ∧ assignmentDist Φ Ψ = r}.Finite := by
    refine (Set.finite_range (assignmentDist Φ)).subset ?_
    rintro r ⟨Ψ, -, h⟩
    exact ⟨Ψ, h⟩
  obtain ⟨Ψ, hΨ, h⟩ := hne.csInf_mem hfin
  exact ⟨Ψ, hΨ, h⟩

end

end P0012
