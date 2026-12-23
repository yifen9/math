module

public import P0012Abelian.Theorems
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

namespace P0012Abelian

open B0041.Statements B0065.Statements Finset Filter Asymptotics Topology commutatorElement

universe u

noncomputable section

def normalizedHammingDist {X : Type*} (σ τ : Equiv.Perm X) : ℝ :=
  (Nat.card {x // σ x ≠ τ x} : ℝ) / Nat.card X

def assignmentDist {S X : Type*} [Fintype S] (Φ Ψ : S → Equiv.Perm X) : ℝ :=
  ∑ a, normalizedHammingDist (Φ a) (Ψ a)

def commDefect {X : Type*} {d : ℕ} (s : Fin d → Equiv.Perm X) : ℝ :=
  ∑ p ∈ univ.filter (fun p : Fin d × Fin d => p.1 < p.2),
    normalizedHammingDist (s p.1 * s p.2) (s p.2 * s p.1)

def torsionDefect {X : Type*} {m l : ℕ} (q : Fin l → ℕ) (s : Fin (m + l) → Equiv.Perm X) : ℝ :=
  ∑ ν, normalizedHammingDist (s (Fin.natAdd m ν) ^ q ν) 1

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

def relatorEquations (m : ℕ) {l : ℕ} (q : Fin l → ℕ) : Finset (FreeGroup (Fin (m + l))) :=
  commEquations (m + l) ∪ univ.image fun ν => FreeGroup.of (Fin.natAdd m ν) ^ q ν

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

theorem permCongr_one {X Y : Type*} (e : X ≃ Y) : e.permCongr 1 = 1 := by
  ext y
  simp [Equiv.permCongr_apply]

theorem permCongr_pow {X Y : Type*} (e : X ≃ Y) (σ : Equiv.Perm X) (n : ℕ) :
    e.permCongr (σ ^ n) = e.permCongr σ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, permCongr_one]
  | succ n ih => rw [pow_succ, pow_succ, ← ih, Equiv.permCongr_mul]

theorem commDefect_permCongr {X Y : Type*} (e : X ≃ Y) {d : ℕ} (s : Fin d → Equiv.Perm X) :
    commDefect (fun i => e.permCongr (s i)) = commDefect s := by
  unfold commDefect
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [← Equiv.permCongr_mul, normalizedHammingDist_permCongr]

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

theorem torsionCount_eq_sum {X : Type*} [Finite X] {m l : ℕ} (q : Fin l → ℕ)
    (s : Fin (m + l) → Equiv.Perm X) :
    torsionCount q s = ∑ ν, Nat.card {x // (s (Fin.natAdd m ν) ^ q ν) x ≠ x} := by
  have h : Nat.card {p : Fin l × X // (s (Fin.natAdd m p.1) ^ q p.1) p.2 ≠ p.2} =
      Nat.card (Σ ν, {x // (s (Fin.natAdd m ν) ^ q ν) x ≠ x}) :=
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun ν x => (s (Fin.natAdd m ν) ^ q ν) x ≠ x)
  unfold torsionCount
  rw [h, Nat.card_sigma]

theorem torsionDefect_eq_torsionCount_div {X : Type*} [Finite X] {m l : ℕ} (q : Fin l → ℕ)
    (s : Fin (m + l) → Equiv.Perm X) : torsionDefect q s = torsionCount q s / Nat.card X := by
  rw [torsionCount_eq_sum, Nat.cast_sum, Finset.sum_div]
  rfl

theorem cor_abelian_normalised_eq {X : Type*} [Finite X] {m l : ℕ} (q : Fin l → ℕ)
    (s t : Fin (m + l) → Equiv.Perm X) :
    commDefect s + torsionDefect q s = relatorCount q s / Nat.card X ∧
      assignmentDist s t = changeCount s t / Nat.card X := by
  refine ⟨?_, assignmentDist_eq_changeCount_div s t⟩
  rw [commDefect_eq_defectCount_div, torsionDefect_eq_torsionCount_div, relatorCount, Nat.cast_add,
    add_div]

theorem cor_abelian_normalised : ∀ m l : ℕ, 2 ≤ m → ∀ q : Fin l → ℕ, (∀ ν, 1 ≤ q ν) →
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ s : Fin (m + l) → Equiv.Perm (Fin n),
      ∃ t : Fin (m + l) → Equiv.Perm (Fin n), SatisfiesRelations q t ∧
        assignmentDist s t ^ m ≤ C * (commDefect s + torsionDefect q s) := by
  intro m l hm q hq
  obtain ⟨C, hC⟩ := thm_abelian_upper m l hm q hq
  refine ⟨C, fun n hn s => ?_⟩
  obtain ⟨t, ht, h⟩ := hC n s
  refine ⟨t, ht, ?_⟩
  rw [(cor_abelian_normalised_eq q s t).1, (cor_abelian_normalised_eq q s t).2,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : (n : ℝ) ^ m = n ^ (m - 1) * n := (pow_sub_one_mul (by omega) _).symm
  have hR : (changeCount s t : ℝ) ^ m ≤ C * n ^ (m - 1) * relatorCount q s := by exact_mod_cast h
  rw [div_pow, div_le_iff₀ (pow_pos hn0 m), hnd]
  exact hR.trans_eq (by field_simp)

theorem cor_abelian_linear_normalised : ∀ m l : ℕ, m ≤ 1 → ∀ q : Fin l → ℕ, (∀ ν, 1 ≤ q ν) →
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ s : Fin (m + l) → Equiv.Perm (Fin n),
      ∃ t : Fin (m + l) → Equiv.Perm (Fin n), SatisfiesRelations q t ∧
        assignmentDist s t ≤ C * (commDefect s + torsionDefect q s) := by
  intro m l hm q hq
  obtain ⟨C, hC⟩ := thm_abelian_linear m l hm q hq
  refine ⟨C, fun n _ s => ?_⟩
  obtain ⟨t, ht, h⟩ := hC n s
  refine ⟨t, ht, ?_⟩
  rw [(cor_abelian_normalised_eq q s t).1, (cor_abelian_normalised_eq q s t).2, mul_div_assoc']
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem natCard_ne_zero_fun_zmod (d k : ℕ) [NeZero k] :
    Nat.card {x : Fin d → ZMod k // x ≠ 0} = k ^ d - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem four_le_pow {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) : 4 ≤ k ^ d :=
  (Nat.pow_le_pow_left hk 2).trans (Nat.pow_le_pow_right (by omega) hd)

theorem cor_abelian_example : ∀ m l k : ℕ, 2 ≤ m → 2 ≤ k → ∀ q : Fin l → ℕ,
    Nat.card {x : Fin m → ZMod k // x ≠ 0} = k ^ m - 1 ∧
    ∃ s : Fin (m + l) → Equiv.Perm {x : Fin m → ZMod k // x ≠ 0},
      (∀ i x, (s (Fin.castAdd l i) x).1 = skipShift i x.1) ∧ (∀ ν, s (Fin.natAdd m ν) = 1) ∧
      commDefect s + torsionDefect q s = 3 * m * (m - 1) / (2 * ((k ^ m - 1 : ℕ) : ℝ)) ∧
      ∀ t : Fin (m + l) → Equiv.Perm {x : Fin m → ZMod k // x ≠ 0}, SatisfiesRelations q t →
        (k : ℝ) ^ (m - 1) / (8 * (m + 1) * ((k ^ m - 1 : ℕ) : ℝ)) ≤ assignmentDist s t := by
  intro m l k hm hk q
  have : NeZero k := ⟨by omega⟩
  have hN := natCard_ne_zero_fun_zmod m k
  obtain ⟨s, hs0, hs1, hs2, hs3⟩ := thm_abelian_lower m l k hm hk q
  have h4 := four_le_pow hm hk
  have hNpos : (0 : ℝ) < ((k ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k ^ m - 1)
  refine ⟨hN, s, hs0, hs1, ?_, fun t ht => ?_⟩
  · rw [(cor_abelian_normalised_eq q s s).1, hs2, hN]
    push_cast [Nat.cast_choose_two]
    ring
  · rw [(cor_abelian_normalised_eq q s t).2, hN,
      div_le_div_iff₀ (mul_pos (by positivity) hNpos) hNpos]
    have hR : (k : ℝ) ^ (m - 1) ≤ 8 * (m + 1) * changeCount s t := by exact_mod_cast hs3 t ht
    calc (k : ℝ) ^ (m - 1) * ((k ^ m - 1 : ℕ) : ℝ)
        ≤ 8 * (m + 1) * changeCount s t * ((k ^ m - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hR hNpos.le
      _ = _ := by ring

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

theorem relatorWords_inj (m : ℕ) {l : ℕ} (q : Fin l → ℕ) (hq : ∀ ν, 1 ≤ q ν) :
    Set.InjOn (fun p : Fin (m + l) × Fin (m + l) => ⁅FreeGroup.of p.1, FreeGroup.of p.2⁆)
      ↑(univ.filter fun p : Fin (m + l) × Fin (m + l) => p.1 < p.2) ∧
    Function.Injective (fun ν : Fin l => FreeGroup.of (Fin.natAdd m ν) ^ q ν) ∧
    ∀ (i j : Fin (m + l)) (ν : Fin l),
      ⁅FreeGroup.of i, FreeGroup.of j⁆ ≠ FreeGroup.of (Fin.natAdd m ν) ^ q ν := by
  refine ⟨commutator_injOn (m + l), fun ν μ h => ?_, fun i j ν h => ?_⟩
  · have h2 := congrArg FreeGroup.toWord h
    simp only [FreeGroup.toWord_of_pow] at h2
    have h3 : (Fin.natAdd m ν, true) ∈ List.replicate (q μ) (Fin.natAdd m μ, true) := by
      rw [← h2, List.mem_replicate]
      exact ⟨by have := hq ν; omega, rfl⟩
    rw [List.mem_replicate, Prod.mk.injEq] at h3
    exact Fin.ext (by simpa using congrArg Fin.val h3.2.1)
  · have h2 := congrArg FreeGroup.toWord h
    rcases eq_or_ne i j with rfl | hij
    · rw [commutatorElement_self, FreeGroup.toWord_one, FreeGroup.toWord_of_pow] at h2
      have h3 := congrArg List.length h2
      rw [List.length_nil, List.length_replicate] at h3
      have := hq ν
      omega
    · rw [toWord_commutator hij, FreeGroup.toWord_of_pow] at h2
      have h3 : (i, false) ∈ List.replicate (q ν) (Fin.natAdd m ν, true) := by
        rw [← h2]
        simp
      simp [List.mem_replicate] at h3

theorem disjoint_relatorEquations (m : ℕ) {l : ℕ} (q : Fin l → ℕ) (hq : ∀ ν, 1 ≤ q ν) :
    Disjoint (commEquations (m + l))
      (univ.image fun ν => FreeGroup.of (Fin.natAdd m ν) ^ q ν) := by
  rw [Finset.disjoint_left]
  rintro w hw hw'
  obtain ⟨p, -, rfl⟩ := mem_image.1 hw
  obtain ⟨ν, -, hν⟩ := mem_image.1 hw'
  exact (relatorWords_inj m q hq).2.2 p.1 p.2 ν hν.symm

theorem localDefect_relatorEquations {X : Type*} {m l : ℕ} (q : Fin l → ℕ)
    (hq : ∀ ν, 1 ≤ q ν) (s : Fin (m + l) → Equiv.Perm X) :
    localDefect (relatorEquations m q) s = commDefect s + torsionDefect q s := by
  unfold localDefect relatorEquations
  rw [Finset.sum_union (disjoint_relatorEquations m q hq),
    Finset.sum_image fun ν _ μ _ h => (relatorWords_inj m q hq).2.1 h]
  congr 1
  · exact localDefect_commEquations s
  · unfold torsionDefect
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_pow, FreeGroup.lift_apply_of]

theorem isSolution_relatorEquations_iff {X : Type*} {m l : ℕ} (q : Fin l → ℕ)
    (t : Fin (m + l) → Equiv.Perm X) :
    IsSolution (relatorEquations m q) t ↔ SatisfiesRelations q t := by
  constructor
  · intro h
    refine ⟨(isSolution_commEquations_iff t).1 fun w hw => h w (mem_union_left _ hw),
      fun ν => ?_⟩
    have := h _ (mem_union_right _ (mem_image_of_mem _ (mem_univ ν)))
    simpa only [map_pow, FreeGroup.lift_apply_of] using this
  · rintro ⟨h1, h2⟩ w hw
    rcases mem_union.1 hw with hw | hw
    · exact (isSolution_commEquations_iff t).2 h1 w hw
    · obtain ⟨ν, -, rfl⟩ := mem_image.1 hw
      simpa only [map_pow, FreeGroup.lift_apply_of] using h2 ν

theorem satisfiesRelations_one {X : Type*} {m l : ℕ} (q : Fin l → ℕ) :
    SatisfiesRelations q (1 : Fin (m + l) → Equiv.Perm X) :=
  ⟨fun _ _ => rfl, fun _ => by simp⟩

theorem globalDefect_relatorEquations_le {X : Type*} {m l : ℕ} (q : Fin l → ℕ)
    (s t : Fin (m + l) → Equiv.Perm X) (ht : SatisfiesRelations q t) :
    globalDefect (relatorEquations m q) s ≤ assignmentDist s t := by
  refine csInf_le ⟨0, ?_⟩ ⟨t, (isSolution_relatorEquations_iff q t).2 ht, rfl⟩
  rintro r ⟨Ψ, -, rfl⟩
  exact assignmentDist_nonneg _ _

theorem le_globalDefect_relatorEquations {X : Type*} {m l : ℕ} (q : Fin l → ℕ)
    (s : Fin (m + l) → Equiv.Perm X) (c : ℝ)
    (h : ∀ t, SatisfiesRelations q t → c ≤ assignmentDist s t) :
    c ≤ globalDefect (relatorEquations m q) s := by
  refine le_csInf ⟨_, 1, (isSolution_relatorEquations_iff q 1).2 (satisfiesRelations_one q), rfl⟩ ?_
  rintro r ⟨Ψ, hΨ, rfl⟩
  exact h Ψ ((isSolution_relatorEquations_iff q Ψ).1 hΨ)

theorem globalDefect_relatorEquations_le_natCast {m l n : ℕ} (q : Fin l → ℕ)
    (Φ : Fin (m + l) → Equiv.Perm (Fin n)) :
    globalDefect (relatorEquations m q) Φ ≤ (m + l : ℕ) := by
  refine (globalDefect_relatorEquations_le q Φ 1 (satisfiesRelations_one q)).trans ?_
  unfold assignmentDist
  calc ∑ i, normalizedHammingDist (Φ i) ((1 : Fin (m + l) → Equiv.Perm (Fin n)) i)
        ≤ ∑ _i : Fin (m + l), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => normalizedHammingDist_le_one _ _
    _ = (m + l : ℕ) := by simp

theorem cor_abelian_relators (m : ℕ) {l : ℕ} (q : Fin l → ℕ) (hq : ∀ ν, 1 ≤ q ν) :
    (Set.InjOn (fun p : Fin (m + l) × Fin (m + l) => ⁅FreeGroup.of p.1, FreeGroup.of p.2⁆)
      ↑(univ.filter fun p : Fin (m + l) × Fin (m + l) => p.1 < p.2) ∧
    Function.Injective (fun ν : Fin l => FreeGroup.of (Fin.natAdd m ν) ^ q ν) ∧
    ∀ (i j : Fin (m + l)) (ν : Fin l),
      ⁅FreeGroup.of i, FreeGroup.of j⁆ ≠ FreeGroup.of (Fin.natAdd m ν) ^ q ν) ∧
    (∀ (X : Type u) [Finite X] (s : Fin (m + l) → Equiv.Perm X),
      localDefect (relatorEquations m q) s = commDefect s + torsionDefect q s) ∧
    (∀ (X : Type u) (t : Fin (m + l) → Equiv.Perm X),
      IsSolution (relatorEquations m q) t ↔ SatisfiesRelations q t) ∧
    (∀ (n : ℕ) (Φ : Fin (m + l) → Equiv.Perm (Fin n)),
      globalDefect (relatorEquations m q) Φ ≤ (m + l : ℕ)) ∧
    (∀ (X : Type u) (s : Fin (m + l) → Equiv.Perm X) (c : ℝ),
      (∀ t, SatisfiesRelations q t → c ≤ assignmentDist s t) →
        c ≤ globalDefect (relatorEquations m q) s) :=
  ⟨relatorWords_inj m q hq, fun _ _ s => localDefect_relatorEquations q hq s,
    fun _ t => isSolution_relatorEquations_iff q t,
    fun _ Φ => globalDefect_relatorEquations_le_natCast q Φ,
    fun _ s c h => le_globalDefect_relatorEquations q s c h⟩

theorem stabilityRate_nonneg {S : Type*} [Fintype S] {E : Finset (FreeGroup S)} (δ : ℝ) :
    0 ≤ stabilityRate E δ := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨n, -, Φ, -, rfl⟩
  refine Real.sInf_nonneg ?_
  rintro r ⟨Ψ, -, rfl⟩
  exact assignmentDist_nonneg _ _

theorem stabilityRate_relatorEquations_le (m l : ℕ) (hm : 2 ≤ m) (q : Fin l → ℕ)
    (hq : ∀ ν, 1 ≤ q ν) : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 ≤ δ →
      stabilityRate (relatorEquations m q) δ ≤ C * δ ^ (1 / (m : ℝ)) := by
  obtain ⟨C, hC⟩ := cor_abelian_normalised m l hm q hq
  refine ⟨(C : ℝ) ^ (1 / (m : ℝ)), by positivity, fun δ hδ => ?_⟩
  rw [← Real.mul_rpow (Nat.cast_nonneg _) hδ]
  refine Real.sSup_le ?_ (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) _)
  rintro r ⟨n, hn, Φ, hΦ, rfl⟩
  obtain ⟨t, ht, h⟩ := hC n hn Φ
  rw [← localDefect_relatorEquations q hq] at h
  have h1 : assignmentDist Φ t ^ m ≤ C * δ :=
    h.trans (mul_le_mul_of_nonneg_left hΦ (Nat.cast_nonneg _))
  calc globalDefect (relatorEquations m q) Φ ≤ assignmentDist Φ t :=
        globalDefect_relatorEquations_le q Φ t ht
    _ = (assignmentDist Φ t ^ m) ^ (1 / (m : ℝ)) := by
        rw [one_div, Real.pow_rpow_inv_natCast (assignmentDist_nonneg _ _) (by omega)]
    _ ≤ (C * δ) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg (assignmentDist_nonneg _ _) _) h1 (by positivity)

theorem stabilityRate_relatorEquations_le_linear (m l : ℕ) (hm : m ≤ 1) (q : Fin l → ℕ)
    (hq : ∀ ν, 1 ≤ q ν) : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 ≤ δ →
      stabilityRate (relatorEquations m q) δ ≤ C * δ := by
  obtain ⟨C, hC⟩ := cor_abelian_linear_normalised m l hm q hq
  refine ⟨C, Nat.cast_nonneg _, fun δ hδ => ?_⟩
  refine Real.sSup_le ?_ (mul_nonneg (Nat.cast_nonneg _) hδ)
  rintro r ⟨n, hn, Φ, hΦ, rfl⟩
  obtain ⟨t, ht, h⟩ := hC n hn Φ
  rw [← localDefect_relatorEquations q hq] at h
  exact (globalDefect_relatorEquations_le q Φ t ht).trans
    (h.trans (mul_le_mul_of_nonneg_left hΦ (Nat.cast_nonneg _)))

theorem stabilityRate_relatorEquations_mono (m : ℕ) {l : ℕ} (q : Fin l → ℕ) {δ δ' : ℝ}
    (h : δ ≤ δ') :
    stabilityRate (relatorEquations m q) δ ≤ stabilityRate (relatorEquations m q) δ' := by
  unfold stabilityRate
  rcases Set.eq_empty_or_nonempty {r | ∃ n : ℕ, 0 < n ∧ ∃ Φ : Fin (m + l) → Equiv.Perm (Fin n),
      localDefect (relatorEquations m q) Φ ≤ δ ∧ globalDefect (relatorEquations m q) Φ = r}
    with he | hne
  · rw [he, Real.sSup_empty]
    exact stabilityRate_nonneg δ'
  · refine csSup_le_csSup ⟨((m + l : ℕ) : ℝ), ?_⟩ hne ?_
    · rintro r ⟨n, -, Φ, -, rfl⟩
      exact globalDefect_relatorEquations_le_natCast q Φ
    · rintro r ⟨n, hn, Φ, hΦ, rfl⟩
      exact ⟨n, hn, Φ, hΦ.trans h, rfl⟩

theorem exists_perm_fin_relatorDefect_eq (m l k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (q : Fin l → ℕ) : ∃ s : Fin (m + l) → Equiv.Perm (Fin (k ^ m - 1)),
      commDefect s + torsionDefect q s = 3 * m * (m - 1) / (2 * ((k ^ m - 1 : ℕ) : ℝ)) ∧
      ∀ t : Fin (m + l) → Equiv.Perm (Fin (k ^ m - 1)), SatisfiesRelations q t →
        (k : ℝ) ^ (m - 1) / (8 * (m + 1) * ((k ^ m - 1 : ℕ) : ℝ)) ≤ assignmentDist s t := by
  obtain ⟨hN, s, -, -, hs2, hs3⟩ := cor_abelian_example m l k hm hk q
  have : NeZero k := ⟨by omega⟩
  let e := Finite.equivFinOfCardEq hN
  refine ⟨fun i => e.permCongr (s i), ?_, fun t ht => ?_⟩
  · rw [← hs2, commDefect_permCongr]
    congr 1
    unfold torsionDefect
    refine Finset.sum_congr rfl fun ν _ => ?_
    beta_reduce
    rw [← permCongr_pow, ← permCongr_one e, normalizedHammingDist_permCongr]
  · have h := hs3 (fun i => e.symm.permCongr (t i))
      ⟨fun i j => by simp only [← Equiv.permCongr_mul, ht.1 i j], fun ν => by
        beta_reduce
        rw [← permCongr_pow, ht.2 ν, permCongr_one]⟩
    refine h.trans (le_of_eq ?_)
    unfold assignmentDist
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [← normalizedHammingDist_permCongr e]
    congr 1
    ext x
    simp

theorem le_stabilityRate_relatorEquations (m l k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (q : Fin l → ℕ) (hq : ∀ ν, 1 ≤ q ν) :
    (k : ℝ) ^ (m - 1) / (8 * (m + 1) * ((k ^ m - 1 : ℕ) : ℝ)) ≤
      stabilityRate (relatorEquations m q) (3 * m * (m - 1) / (2 * ((k ^ m - 1 : ℕ) : ℝ))) := by
  obtain ⟨s, hs1, hs2⟩ := exists_perm_fin_relatorDefect_eq m l k hm hk q
  have h4 := four_le_pow hm hk
  have hG := le_globalDefect_relatorEquations q s _ hs2
  have hSR : globalDefect (relatorEquations m q) s ≤ stabilityRate (relatorEquations m q)
      (3 * m * (m - 1) / (2 * ((k ^ m - 1 : ℕ) : ℝ))) := by
    refine le_csSup ⟨((m + l : ℕ) : ℝ), ?_⟩
      ⟨k ^ m - 1, by omega, s, by rw [localDefect_relatorEquations q hq, hs1], rfl⟩
    rintro r ⟨n, -, Φ, -, rfl⟩
    exact globalDefect_relatorEquations_le_natCast q Φ
  exact hG.trans hSR

theorem stabilityRate_relatorEquations_ge (m l : ℕ) (hm : 2 ≤ m) (q : Fin l → ℕ)
    (hq : ∀ ν, 1 ≤ q ν) : ∃ c : ℝ, 0 < c ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      c * δ ^ (1 / (m : ℝ)) ≤ stabilityRate (relatorEquations m q) δ := by
  have hdR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : (0 : ℝ) < 3 * m * (m - 1) := by nlinarith
  have hP : 0 < ((3 * m * (m - 1) : ℝ)) ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hA _
  refine ⟨1 / (24 * (m + 1) * (3 * m * (m - 1) : ℝ) ^ (1 / (m : ℝ))),
    div_pos one_pos (mul_pos (by positivity) hP), 3 * m * (m - 1) / 2, by linarith,
    fun δ hδ hδ₀ => ?_⟩
  set A : ℝ := 3 * m * (m - 1) with hAdef
  have hy : 0 < δ ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hδ _
  obtain ⟨x, hx⟩ : ∃ x, x = (A / δ) ^ (1 / (m : ℝ)) := ⟨_, rfl⟩
  have hAδ : 2 ≤ A / δ := by rw [le_div_iff₀ hδ]; linarith
  have hx1 : 1 ≤ x := by rw [hx]; exact Real.one_le_rpow (by linarith) (by positivity)
  have hxd : x ^ m = A / δ := by
    rw [hx, one_div, Real.rpow_inv_natCast_pow (by linarith) (by omega)]
  have hxy : x * δ ^ (1 / (m : ℝ)) = A ^ (1 / (m : ℝ)) := by
    rw [hx, ← Real.mul_rpow (by linarith) hδ.le, div_mul_cancel₀ _ hδ.ne']
  obtain ⟨k, hk⟩ : ∃ k, k = ⌈x⌉₊ + 1 := ⟨_, rfl⟩
  have hk2 : 2 ≤ k := by have := Nat.ceil_pos.2 (by linarith : 0 < x); omega
  have hK : (k : ℝ) = ⌈x⌉₊ + 1 := by rw [hk, Nat.cast_add_one]
  have hxK : x ≤ k := by rw [hK]; linarith [Nat.le_ceil x]
  have hK3 : (k : ℝ) ≤ 3 * x := by
    rw [hK]; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
  have hKd : A / δ ≤ (k : ℝ) ^ m := by rw [← hxd]; exact pow_le_pow_left₀ (by linarith) hxK m
  have h4 := four_le_pow hm hk2
  have hNc : ((k ^ m - 1 : ℕ) : ℝ) = (k : ℝ) ^ m - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  have hX4 : (4 : ℝ) ≤ (k : ℝ) ^ m := by exact_mod_cast h4
  have hXd : (k : ℝ) ^ m = (k : ℝ) ^ (m - 1) * k := (pow_sub_one_mul (by omega) _).symm
  have hK0 : (0 : ℝ) < k := by linarith
  have hc0 : (0 : ℝ) < 8 * (m + 1) := by positivity
  have hle : A / (2 * ((k ^ m - 1 : ℕ) : ℝ)) ≤ δ := by
    rw [hNc, div_le_iff₀ (by linarith)]
    have := (div_le_iff₀ hδ).1 hKd
    nlinarith
  calc 1 / (24 * (m + 1) * A ^ (1 / (m : ℝ))) * δ ^ (1 / (m : ℝ))
      ≤ 1 / (8 * (m + 1) * k) := by
        rw [← hxy, div_mul_eq_mul_div, one_mul,
          div_le_div_iff₀ (mul_pos (by positivity) (mul_pos (by linarith) hy)) (mul_pos hc0 hK0)]
        have := mul_le_mul_of_nonneg_left hK3 (mul_pos hc0 hy).le
        nlinarith
    _ = (k : ℝ) ^ (m - 1) / (8 * (m + 1) * (k : ℝ) ^ m) := by
        have hXpos : (0 : ℝ) < (k : ℝ) ^ (m - 1) * k := by rw [← hXd]; linarith
        rw [hXd, div_eq_div_iff (mul_pos hc0 hK0).ne' (mul_pos hc0 hXpos).ne']
        ring
    _ ≤ (k : ℝ) ^ (m - 1) / (8 * (m + 1) * ((k ^ m - 1 : ℕ) : ℝ)) := by
        rw [hNc]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hc0 (by linarith)) (by nlinarith)
    _ ≤ stabilityRate (relatorEquations m q) (A / (2 * ((k ^ m - 1 : ℕ) : ℝ))) :=
        le_stabilityRate_relatorEquations m l k hm hk2 q hq
    _ ≤ stabilityRate (relatorEquations m q) δ := stabilityRate_relatorEquations_mono m q hle

theorem isBigO_of_le {F : ℝ → ℝ} {e C : ℝ} (h0 : ∀ δ, 0 ≤ F δ)
    (h : ∀ δ : ℝ, 0 ≤ δ → F δ ≤ C * δ ^ e) : F =O[𝓝[>] 0] fun δ => δ ^ e := by
  refine IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [Real.norm_of_nonneg (h0 δ), Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)]
  exact h δ hδ.le

theorem cor_abelian_rate (m l : ℕ) (q : Fin l → ℕ) (hq : ∀ ν, 1 ≤ q ν) :
    (2 ≤ m → (∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 ≤ δ →
        stabilityRate (relatorEquations m q) δ ≤ C * δ ^ (1 / (m : ℝ))) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        c * δ ^ (1 / (m : ℝ)) ≤ stabilityRate (relatorEquations m q) δ) ∧
      stabilityRate (relatorEquations m q) =Θ[𝓝[>] 0] fun δ => δ ^ (1 / (m : ℝ))) ∧
    (m ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 ≤ δ →
      stabilityRate (relatorEquations m q) δ ≤ C * δ) := by
  refine ⟨fun hm => ?_, fun hm => stabilityRate_relatorEquations_le_linear m l hm q hq⟩
  obtain ⟨C, hC0, hC⟩ := stabilityRate_relatorEquations_le m l hm q hq
  obtain ⟨c, hc, δ₀, hδ₀, h⟩ := stabilityRate_relatorEquations_ge m l hm q hq
  refine ⟨⟨C, hC0, hC⟩, ⟨c, hc, δ₀, hδ₀, h⟩, ?_⟩
  refine (isBigO_of_le (fun δ => stabilityRate_nonneg δ) hC).antisymm
    (IsBigO.of_bound (1 / c) ?_)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hδ.1.le _),
    Real.norm_of_nonneg (stabilityRate_nonneg _), one_div_mul_eq_div, le_div_iff₀ hc]
  linarith [h δ hδ.1 hδ.2.le]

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

theorem natCast_le_of_stabilityRate_relatorEquations_isBigO (m l : ℕ) (hm : 2 ≤ m)
    (q : Fin l → ℕ) (hq : ∀ ν, 1 ≤ q ν) (k : ℝ) (hk : 1 ≤ k)
    (h : stabilityRate (relatorEquations m q) =O[𝓝[>] 0] fun δ => δ ^ (1 / k)) :
    (m : ℝ) ≤ k := by
  by_contra! hlt
  obtain ⟨c, hc⟩ := h.bound
  have he : 1 / (m : ℝ) < 1 / k := one_div_lt_one_div_of_lt (by linarith) hlt
  obtain ⟨j, hj1, hj2, hj3⟩ := (((tendsto_div_pow_sub_one_nhdsGT m hm).eventually hc).and
    ((eventually_mul_rpow_lt m hm (1 / k) c he).and (eventually_ge_atTop 2))).exists
  have h4 := four_le_pow hm hj3
  have hN : (0 : ℝ) < ((j ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j ^ m - 1)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hA0 : (0 : ℝ) ≤ 3 * m * (m - 1) / (2 * ((j ^ m - 1 : ℕ) : ℝ)) :=
    div_nonneg (by nlinarith) (by linarith)
  have hSR := le_stabilityRate_relatorEquations m l j hm hj3 q hq
  rw [Real.norm_of_nonneg (stabilityRate_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hA0 _)]
    at hj1
  linarith

theorem rateDegree_eq_of_isLeast {F : ℝ → ℝ} {k : ℝ}
    (h : IsLeast {k : ℝ | 1 ≤ k ∧ F =O[𝓝[>] 0] fun δ => δ ^ (1 / k)} k) :
    rateDegree F = (k : EReal) := by
  unfold rateDegree
  refine le_antisymm (sInf_le ⟨k, h.1, rfl⟩) (le_sInf ?_)
  rintro _ ⟨j, hj, rfl⟩
  exact EReal.coe_le_coe_iff.2 (h.2 hj)

theorem isLeast_relatorEquations (m l : ℕ) (q : Fin l → ℕ) (hq : ∀ ν, 1 ≤ q ν) :
    IsLeast {k : ℝ | 1 ≤ k ∧
      stabilityRate (relatorEquations m q) =O[𝓝[>] 0] fun δ => δ ^ (1 / k)}
      ((max m 1 : ℕ) : ℝ) := by
  rcases le_or_gt 2 m with hm | hm
  · rw [max_eq_left (by omega : 1 ≤ m)]
    obtain ⟨C, -, hC⟩ := stabilityRate_relatorEquations_le m l hm q hq
    exact ⟨⟨by exact_mod_cast (by omega : 1 ≤ m),
      isBigO_of_le (fun δ => stabilityRate_nonneg δ) hC⟩,
      fun k hk => natCast_le_of_stabilityRate_relatorEquations_isBigO m l hm q hq k hk.1 hk.2⟩
  · rw [max_eq_right (by omega : m ≤ 1), Nat.cast_one]
    obtain ⟨C, -, hC⟩ := stabilityRate_relatorEquations_le_linear m l (by omega) q hq
    refine ⟨⟨le_rfl, isBigO_of_le (C := C) (fun δ => stabilityRate_nonneg δ) fun δ hδ => ?_⟩,
      fun k hk => hk.1⟩
    rw [div_one, Real.rpow_one]
    exact hC δ hδ

theorem cor_abelian_degree (m l : ℕ) (q : Fin l → ℕ) (hq : ∀ ν, 1 ≤ q ν) :
    polynomialStabilityDegree (relatorEquations m q) = (((max m 1 : ℕ) : ℝ) : EReal) ∧
    IsLeast {k : ℝ | 1 ≤ k ∧
      stabilityRate (relatorEquations m q) =O[𝓝[>] 0] fun δ => δ ^ (1 / k)}
      ((max m 1 : ℕ) : ℝ) :=
  ⟨rateDegree_eq_of_isLeast (isLeast_relatorEquations m l q hq), isLeast_relatorEquations m l q hq⟩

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

theorem cor_abelian_degree_equiv (m l : ℕ) (q : Fin l → ℕ) (hq : ∀ ν, 1 ≤ q ν) (F : ℝ → ℝ)
    (hF : ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → 0 ≤ F δ ∧
      F δ ≤ stabilityRate (relatorEquations m q) (C * δ) + C * δ ∧
      stabilityRate (relatorEquations m q) δ ≤ F (C * δ) + C * δ) :
    rateDegree F = (((max m 1 : ℕ) : ℝ) : EReal) ∧
    IsLeast {k : ℝ | 1 ≤ k ∧ F =O[𝓝[>] 0] fun δ => δ ^ (1 / k)} ((max m 1 : ℕ) : ℝ) := by
  obtain ⟨C, hC, δ₀, hδ₀, h⟩ := hF
  have hS : {k : ℝ | 1 ≤ k ∧ F =O[𝓝[>] 0] fun δ => δ ^ (1 / k)} =
      {k : ℝ | 1 ≤ k ∧
        stabilityRate (relatorEquations m q) =O[𝓝[>] 0] fun δ => δ ^ (1 / k)} := by
    ext k
    constructor
    · rintro ⟨hk, hO⟩
      exact ⟨hk, isBigO_of_le_comp_mul_add hk hC hδ₀ (fun δ _ _ => stabilityRate_nonneg δ)
        (fun δ hδ h' => (h δ hδ h').2.2) hO⟩
    · rintro ⟨hk, hO⟩
      exact ⟨hk, isBigO_of_le_comp_mul_add hk hC hδ₀ (fun δ hδ h' => (h δ hδ h').1)
        (fun δ hδ h' => (h δ hδ h').2.1) hO⟩
  have hL := isLeast_relatorEquations m l q hq
  rw [← hS] at hL
  exact ⟨rateDegree_eq_of_isLeast hL, hL⟩

theorem natCard_torus (k : ℕ) : Nat.card (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) = 8 * k ^ 2 := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  ring

theorem cor_flexible : ∀ k r : ℕ, 1 ≤ k →
    ∃ s : Fin (r + 2) → Equiv.Perm (ZMod (2 * k) × ZMod (2 * k) × ZMod 2),
      (∀ p, s 0 p = (p.1 + 1, p.2.1, p.2.2)) ∧
      (∀ p, s 1 p = (p.1, p.2.1 + 1, p.2.2 + if p.2.1 = -1 ∧ p.1.val < k then 1 else 0)) ∧
      (∀ i : Fin (r + 2), 2 ≤ i.val → s i = 1) ∧
      Nat.card (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) = 8 * k ^ 2 ∧
      commDefect s = defectCount s / Nat.card (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) ∧
      commDefect s = 1 / (2 * (k : ℝ) ^ 2) ∧
      1 / (4 * (k : ℝ)) = Real.sqrt (commDefect s) / (2 * Real.sqrt 2) ∧
      ∀ (Y : Type u) (ζ : ZMod (2 * k) × ZMod (2 * k) × ZMod 2 → Y), Function.Injective ζ →
        ∀ t : Fin (r + 2) → Equiv.Perm Y, PairwiseCommuting t →
          1 / (4 * (k : ℝ)) ≤
            (Nat.card {p : Fin (r + 2) × (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) //
              ζ (s p.1 p.2) ≠ t p.1 (ζ p.2)} : ℝ) /
              Nat.card (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) ∧
          (Finite Y → 1 / (4 * (k : ℝ)) ≤
            ((Nat.card {p : Fin (r + 2) × (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) //
              ζ (s p.1 p.2) ≠ t p.1 (ζ p.2)} : ℝ) +
              (r + 2) * Nat.card {y // y ∉ Set.range ζ}) / Nat.card Y) := by
  intro k r hk
  have : NeZero (2 * k) := ⟨by omega⟩
  obtain ⟨s, h0, h1, h2, h3, h4⟩ := thm_flexible.{u} k r hk
  have hX := natCard_torus k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : commDefect s = 1 / (2 * (k : ℝ) ^ 2) := by
    rw [commDefect_eq_defectCount_div, h3, hX, div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    ring
  have hsq : 1 / (4 * (k : ℝ)) = Real.sqrt (commDefect s) / (2 * Real.sqrt 2) := by
    rw [hδ, eq_div_iff (by positivity),
      show 1 / (2 * (k : ℝ) ^ 2) = (1 / (4 * k) * (2 * Real.sqrt 2)) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        ring,
      Real.sqrt_sq (by positivity)]
  refine ⟨s, h0, h1, h2, hX, commDefect_eq_defectCount_div s, hδ, hsq,
    fun Y ζ hζ t ht => ?_⟩
  have hc : 2 * k ≤ Nat.card {p : Fin (r + 2) × (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) //
      ζ (s p.1 p.2) ≠ t p.1 (ζ p.2)} := h4 Y ⟨ζ, hζ⟩ t ht
  have hcR : (2 * k : ℝ) ≤ Nat.card {p : Fin (r + 2) × (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) //
      ζ (s p.1 p.2) ≠ t p.1 (ζ p.2)} := by exact_mod_cast hc
  refine ⟨?_, fun hY => ?_⟩
  · rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  · classical
    have hYc : Nat.card Y = Nat.card (Set.range ζ) + Nat.card {y // y ∉ Set.range ζ} := by
      rw [← Nat.card_sum]
      exact (Nat.card_congr (Equiv.sumCompl fun y => y ∈ Set.range ζ)).symm
    rw [Nat.card_range_of_injective hζ, hX] at hYc
    have hW : (0 : ℝ) ≤ Nat.card {y // y ∉ Set.range ζ} := Nat.cast_nonneg _
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    rw [hYc, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [mul_nonneg (mul_nonneg hr hW) hk0.le, mul_nonneg hW (sub_nonneg.2 hk1)]

theorem eventually_flexible_lt (θ : ℝ) (hθ : 1 / 2 < θ) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C * (1 / (2 * (k : ℝ) ^ 2)) ^ θ < 1 / (4 * (k : ℝ)) := by
  have hr : 0 < 2 * θ - 1 := by linarith
  have ht := (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (4 * max C 0), eventually_ge_atTop 1] with k hkM hk1
  have hkM' : 4 * max C 0 < (k : ℝ) ^ (2 * θ - 1) := hkM
  have hx : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hx0 : (0 : ℝ) < k := by linarith
  have hθ0 : 0 ≤ θ := by linarith
  have hp : (k : ℝ) ^ (2 * θ - 1) * k = (k : ℝ) ^ θ * (k : ℝ) ^ θ := by
    rw [← Real.rpow_add_one hx0.ne', ← Real.rpow_add hx0]
    congr 1
    ring
  have hr0 : (0 : ℝ) < (k : ℝ) ^ (2 * θ - 1) := Real.rpow_pos_of_pos hx0 _
  calc C * (1 / (2 * (k : ℝ) ^ 2)) ^ θ
      ≤ max C 0 * (1 / ((k : ℝ) * k)) ^ θ := by
        refine mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) ?_ hθ0)
          (by positivity) (le_max_right _ _)
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ = max C 0 / ((k : ℝ) ^ (2 * θ - 1) * k) := by
        rw [hp, Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
          Real.mul_rpow hx0.le hx0.le]
        ring
    _ < 1 / (4 * (k : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have := mul_lt_mul_of_pos_right hkM' hx0
        nlinarith

theorem cor_flexible_optimal : ∀ d : ℕ, 2 ≤ d → ∀ θ : ℝ, 1 / 2 < θ → ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∀ s : Fin d → Equiv.Perm (Fin n), ∃ (Y : Type u) (ζ : Fin n → Y), Function.Injective ζ ∧
      ∃ t : Fin d → Equiv.Perm Y, PairwiseCommuting t ∧
        (Nat.card {p : Fin d × Fin n // ζ (s p.1 p.2) ≠ t p.1 (ζ p.2)} : ℝ) / n ≤
          C * commDefect s ^ θ := by
  rintro d hd θ hθ ⟨C, hC⟩
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
  obtain ⟨k, hlt, hk⟩ := ((eventually_flexible_lt θ hθ C).and (eventually_ge_atTop 1)).exists
  obtain ⟨s, -, -, -, hX, -, hδ, -, hc⟩ := cor_flexible.{u} k r hk
  have : NeZero (2 * k) := ⟨by omega⟩
  let e := Finite.equivFinOfCardEq hX
  obtain ⟨Y, ζ, hζ, t, ht, hle⟩ :=
    hC (8 * k ^ 2) (by have := Nat.one_le_pow 2 k hk; omega) fun i => e.permCongr (s i)
  have h1 := (hc Y (ζ ∘ e) (hζ.comp e.injective) t ht).1
  have hcount : Nat.card {p : Fin (r + 2) × Fin (8 * k ^ 2) //
      ζ ((fun i => e.permCongr (s i)) p.1 p.2) ≠ t p.1 (ζ p.2)} =
      Nat.card {p : Fin (r + 2) × (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) //
        (ζ ∘ e) (s p.1 p.2) ≠ t p.1 ((ζ ∘ e) p.2)} :=
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr (Equiv.refl _) e.symm) fun p => by
      simp [Equiv.permCongr_apply])
  rw [hcount, commDefect_permCongr, hδ] at hle
  rw [hX] at h1
  linarith

theorem cor_flexible_two : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ s : Fin 2 → Equiv.Perm (Fin n),
    ∃ t : Fin 2 → Equiv.Perm (Fin n), PairwiseCommuting t ∧
      (Nat.card {p : Fin 2 × Fin n // s p.1 p.2 ≠ t p.1 p.2} : ℝ) / n ≤
        C * commDefect s ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := cor_abelian_normalised 2 0 le_rfl (fun ν => ν.elim0) (fun ν => ν.elim0)
  refine ⟨Real.sqrt C, fun n hn s => ?_⟩
  obtain ⟨t, ht, h⟩ := hC n hn s
  refine ⟨t, ht.1, ?_⟩
  simp only [torsionDefect, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  have hA : (Nat.card {p : Fin 2 × Fin n // s p.1 p.2 ≠ t p.1 p.2} : ℝ) / n =
      assignmentDist s t := by
    rw [assignmentDist_eq_changeCount_div, Nat.card_eq_fintype_card (α := Fin n),
      Fintype.card_fin]
    rfl
  rw [hA, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

end

end P0012Abelian
