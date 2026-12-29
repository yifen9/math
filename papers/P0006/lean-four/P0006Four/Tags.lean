module

public import P0006Four.Planes
import Mathlib.Tactic.Abel

@[expose] public section

namespace P0006Four

open B0145.FourFactors

def tag (r : ℕ) : ℕ := field (cochainWord 7 r) 4 0

def tagOne : Finset ℕ := {0, 96, 2296, 4601, 4603, 6342, 6447, 6858, 6913, 6923}

def tagOf (r : ℕ) : ℕ :=
  if r ∈ tagOne then 1 else if r = 4611 then 2 else if r = 4828 then 3 else 0

theorem tagOf_eq_one (r : ℕ) : tagOf r = 1 ↔ r ∈ tagOne := by
  constructor
  · intro h
    by_contra h1
    unfold tagOf at h
    rw [ite_eq_right h1] at h
    split_ifs at h <;> omega
  · intro h1
    unfold tagOf
    rw [ite_eq_left h1]

theorem tagOf_eq_two (r : ℕ) : tagOf r = 2 ↔ r = 4611 := by
  constructor
  · intro h
    unfold tagOf at h
    split_ifs at h <;> omega
  · rintro rfl
    unfold tagOf
    rw [ite_eq_right (show (4611 : ℕ) ∉ tagOne by decide), ite_eq_left rfl]

theorem tagOf_eq_three (r : ℕ) : tagOf r = 3 ↔ r = 4828 := by
  constructor
  · intro h
    unfold tagOf at h
    split_ifs at h <;> omega
  · rintro rfl
    unfold tagOf
    rw [ite_eq_right (show (4828 : ℕ) ∉ tagOne by decide),
      ite_eq_right (show ¬((4828 : ℕ) = 4611) by decide), ite_eq_left rfl]

theorem tagOf_eq_zero (r : ℕ) : tagOf r = 0 ↔ r ∉ tagOne ∧ r ≠ 4611 ∧ r ≠ 4828 := by
  constructor
  · intro h
    unfold tagOf at h
    split_ifs at h with h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    unfold tagOf
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem tagRange_0 : allRange 0 256 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_1 : allRange 256 512 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_2 : allRange 512 768 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_3 : allRange 768 1024 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_4 : allRange 1024 1280 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_5 : allRange 1280 1536 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_6 : allRange 1536 1792 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_7 : allRange 1792 2048 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_8 : allRange 2048 2304 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_9 : allRange 2304 2560 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_10 : allRange 2560 2816 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_11 : allRange 2816 3072 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_12 : allRange 3072 3328 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_13 : allRange 3328 3584 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_14 : allRange 3584 3840 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_15 : allRange 3840 4096 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_16 : allRange 4096 4352 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_17 : allRange 4352 4608 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_18 : allRange 4608 4864 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_19 : allRange 4864 5120 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_20 : allRange 5120 5376 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_21 : allRange 5376 5632 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_22 : allRange 5632 5888 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_23 : allRange 5888 6144 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_24 : allRange 6144 6400 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_25 : allRange 6400 6656 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_26 : allRange 6656 6912 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tagRange_27 : allRange 6912 6924 (fun r => decide (tag r = tagOf r)) = true := by
  decide +kernel

theorem tags_all : allRange 0 6924 (fun r => decide (tag r = tagOf r)) = true :=
  (allRange_join tagRange_0 (allRange_join tagRange_1 (allRange_join tagRange_2 (allRange_join
    tagRange_3 (allRange_join tagRange_4 (allRange_join tagRange_5 (allRange_join tagRange_6
    (allRange_join tagRange_7 (allRange_join tagRange_8 (allRange_join tagRange_9
    (allRange_join tagRange_10 (allRange_join tagRange_11 (allRange_join tagRange_12
    (allRange_join tagRange_13 (allRange_join tagRange_14 (allRange_join tagRange_15
    (allRange_join tagRange_16 (allRange_join tagRange_17 (allRange_join tagRange_18
    (allRange_join tagRange_19 (allRange_join tagRange_20 (allRange_join tagRange_21
    (allRange_join tagRange_22 (allRange_join tagRange_23 (allRange_join tagRange_24
    (allRange_join tagRange_25 (allRange_join tagRange_26
    tagRange_27)))))))))))))))))))))))))))

theorem tag_eq {r : ℕ} (h : r < repCount 7) : field (cochainWord 7 r) 4 0 = tagOf r :=
  of_decide_eq_true (of_allRange tags_all (Nat.zero_le r) h)

theorem tag_counts :
    ((Finset.range (repCount 7)).filter fun r => field (cochainWord 7 r) 4 0 = 0).card = 6912 ∧
    ((Finset.range (repCount 7)).filter fun r => field (cochainWord 7 r) 4 0 = 1).card = 10 ∧
    ((Finset.range (repCount 7)).filter fun r => field (cochainWord 7 r) 4 0 = 2).card = 1 ∧
    ((Finset.range (repCount 7)).filter fun r => field (cochainWord 7 r) 4 0 = 3).card = 1 := by
  have hcg : ∀ t : ℕ,
      ((Finset.range (repCount 7)).filter fun r => field (cochainWord 7 r) 4 0 = t) =
        (Finset.range 6924).filter fun r => tagOf r = t := fun t =>
    Finset.filter_congr fun r hr => by rw [tag_eq (Finset.mem_range.mp hr)]
  have below : ∀ r ∈ insert 4611 (insert 4828 tagOne), r < 6924 := by decide +kernel
  have f1 : (Finset.range 6924).filter (fun r => tagOf r = 1) = tagOne := by
    ext r
    rw [Finset.mem_filter, Finset.mem_range, tagOf_eq_one]
    exact ⟨And.right, fun h => ⟨below r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)), h⟩⟩
  have f2 : (Finset.range 6924).filter (fun r => tagOf r = 2) = {4611} := by
    ext r
    rw [Finset.mem_filter, Finset.mem_range, tagOf_eq_two, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
  have f3 : (Finset.range 6924).filter (fun r => tagOf r = 3) = {4828} := by
    ext r
    rw [Finset.mem_filter, Finset.mem_range, tagOf_eq_three, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
  have f0 : (Finset.range 6924).filter (fun r => tagOf r = 0) =
      Finset.range 6924 \ insert 4611 (insert 4828 tagOne) := by
    ext r
    rw [Finset.mem_filter, Finset.mem_sdiff, tagOf_eq_zero]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨h0, fun h => ?_⟩
      rcases Finset.mem_insert.mp h with e | h
      · exact h2 e
      rcases Finset.mem_insert.mp h with e | h
      · exact h3 e
      exact h1 h
    · rintro ⟨h0, h⟩
      exact ⟨h0, fun h1 => h (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1)),
        fun h2 => h (Finset.mem_insert.mpr (Or.inl h2)),
        fun h3 => h (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h3))))⟩
  have hsub : insert 4611 (insert 4828 tagOne) ⊆ Finset.range 6924 := fun r hr =>
    Finset.mem_range.mpr (below r hr)
  have c12 : (insert 4611 (insert 4828 tagOne)).card = 12 := by decide +kernel
  have c10 : tagOne.card = 10 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hcg, f0, Finset.card_sdiff_of_subset hsub, c12, Finset.card_range]
  · simp only [hcg, f1, c10]
  · simp only [hcg, f2, Finset.card_singleton]
  · simp only [hcg, f3, Finset.card_singleton]


theorem dotV_ite (c : Prop) [Decidable c] (n x : V) :
    dotV (if c then n else 0) x = if c then dotV n x else 0 := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc, dotV_zero_left]

theorem dotV_sum_left {ι : Type} (s : Finset ι) (f : ι → V) (x : V) :
    dotV (∑ i ∈ s, f i) x = ∑ i ∈ s, dotV (f i) x :=
  map_sum (AddMonoidHom.mk' (fun n => dotV n x) fun a b => dotV_add_left a b x) f s

theorem dot_regroup (n a b : V) (α : V → V) :
    dotV n (α (a + b)) + dotV n (α a) + dotV n (α b) =
      ∑ w, dotV ((if a + b = w then n else 0) + (if a = w then n else 0) +
        (if b = w then n else 0)) (α w) := by
  simp [dotV_add_left, dotV_ite, Finset.sum_add_distrib]

def acc {k : ℕ} (E : Fin k → Fin 50 × V × V × V) (w : V) : V :=
  ∑ t, ((if (E t).2.1 + (E t).2.2.1 = w then (E t).2.2.2 else 0) +
    (if (E t).2.1 = w then (E t).2.2.2 else 0) + (if (E t).2.2.1 = w then (E t).2.2.2 else 0))

theorem not_chartable_of_cert {Y : Finset (Fin 50)} {k : ℕ} (E : Fin k → Fin 50 × V × V × V)
    (hY : ∀ t, (E t).1 ∈ Y)
    (hu : ∀ t, (maskOf (E t).1).testBit (code (E t).2.1) = true)
    (hv : ∀ t, (maskOf (E t).1).testBit (code (E t).2.2.1) = true)
    (hn : ∀ t, ∀ x : V, (maskOf (E t).1).testBit (code x) = true → dotV (E t).2.2.2 x = 0)
    (hacc : ∀ w : V, w ≠ 0 → acc E w = 0)
    (hc : ∑ t, dotV (E t).2.2.2 (carry (E t).2.1 (E t).2.2.1) = 1) :
    ¬ Chartable Y := by
  rintro ⟨α, zero, comp⟩
  have each : ∀ t, dotV (E t).2.2.2 (defect α (E t).2.1 (E t).2.2.1) = 0 := fun t =>
    hn t _ (mem_sub.mp (comp _ (hY t) _ (mem_sub.mpr (hu t)) _ (mem_sub.mpr (hv t))))
  have sum0 : ∑ t, dotV (E t).2.2.2 (defect α (E t).2.1 (E t).2.2.1) = 0 :=
    Finset.sum_eq_zero fun t _ => each t
  have hsplit : ∀ t, dotV (E t).2.2.2 (defect α (E t).2.1 (E t).2.2.1) =
      dotV (E t).2.2.2 (carry (E t).2.1 (E t).2.2.1) +
        (dotV (E t).2.2.2 (α ((E t).2.1 + (E t).2.2.1)) + dotV (E t).2.2.2 (α (E t).2.1) +
          dotV (E t).2.2.2 (α (E t).2.2.1)) := fun t => by
    simp only [defect, dotV_add_right]
    abel
  rw [Finset.sum_congr rfl fun t _ => hsplit t, Finset.sum_add_distrib, hc] at sum0
  have rest : ∑ t, (dotV (E t).2.2.2 (α ((E t).2.1 + (E t).2.2.1)) +
      dotV (E t).2.2.2 (α (E t).2.1) + dotV (E t).2.2.2 (α (E t).2.2.1)) = 0 := by
    rw [Finset.sum_congr rfl fun t _ => dot_regroup (E t).2.2.2 (E t).2.1 (E t).2.2.1 α,
      Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [← dotV_sum_left]
    by_cases hw : w = 0
    · rw [hw, zero, dotV_zero_right]
    · exact (congrArg (fun z => dotV z (α w)) (hacc w hw)).trans (dotV_zero_left _)
  rw [rest, add_zero] at sum0
  exact absurd sum0 (by decide)

def cert_0 : Fin 7 → Fin 50 × V × V × V := ![
    (0, (0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0)),
    (1, (0, 0, 1, 0), (1, 0, 0, 0), (0, 1, 0, 0)),
    (2, (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0)),
    (3, (1, 0, 1, 0), (1, 1, 0, 0), (1, 1, 1, 0)),
    (4, (0, 0, 1, 0), (1, 1, 0, 0), (1, 1, 0, 0)),
    (5, (1, 0, 1, 0), (0, 1, 0, 0), (1, 0, 1, 0)),
    (6, (0, 1, 1, 0), (1, 0, 0, 0), (0, 1, 1, 0))]

theorem rep_0_not_chartable : ¬ Chartable (rep 7 0) :=
  not_chartable_of_cert cert_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert_96 : Fin 7 → Fin 50 × V × V × V := ![
    (7, (0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1)),
    (8, (0, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0)),
    (9, (0, 0, 0, 1), (0, 1, 0, 0), (1, 0, 0, 0)),
    (10, (1, 0, 0, 1), (1, 1, 0, 0), (1, 1, 0, 1)),
    (11, (0, 0, 0, 1), (1, 1, 0, 0), (1, 1, 0, 0)),
    (12, (1, 0, 0, 1), (0, 1, 0, 0), (1, 0, 0, 1)),
    (13, (0, 1, 0, 1), (1, 0, 0, 0), (0, 1, 0, 1))]

theorem rep_96_not_chartable : ¬ Chartable (rep 7 96) :=
  not_chartable_of_cert cert_96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert_2296 : Fin 7 → Fin 50 × V × V × V := ![
    (7, (0, 0, 1, 0), (1, 0, 0, 0), (0, 0, 0, 1)),
    (14, (0, 0, 0, 1), (1, 0, 0, 0), (0, 0, 1, 0)),
    (15, (0, 0, 0, 1), (0, 0, 1, 0), (1, 0, 0, 0)),
    (16, (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1)),
    (19, (0, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 0)),
    (20, (1, 0, 0, 1), (0, 0, 1, 0), (1, 0, 0, 1)),
    (23, (0, 0, 1, 1), (1, 0, 0, 0), (0, 0, 1, 1))]

theorem rep_2296_not_chartable : ¬ Chartable (rep 7 2296) :=
  not_chartable_of_cert cert_2296 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert_4601 : Fin 7 → Fin 50 × V × V × V := ![
    (7, (0, 0, 1, 0), (0, 1, 0, 0), (0, 0, 0, 1)),
    (14, (0, 0, 0, 1), (0, 1, 0, 0), (0, 0, 1, 0)),
    (17, (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1)),
    (24, (0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0)),
    (26, (0, 0, 0, 1), (0, 1, 1, 0), (0, 1, 1, 0)),
    (28, (0, 1, 0, 1), (0, 0, 1, 0), (0, 1, 0, 1)),
    (30, (0, 0, 1, 1), (0, 1, 0, 0), (0, 0, 1, 1))]

theorem rep_4601_not_chartable : ¬ Chartable (rep 7 4601) :=
  not_chartable_of_cert cert_4601 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert_4603 : Fin 7 → Fin 50 × V × V × V := ![
    (7, (0, 0, 1, 0), (0, 1, 0, 0), (0, 0, 0, 1)),
    (14, (0, 0, 0, 1), (0, 1, 0, 0), (0, 0, 1, 0)),
    (24, (0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0)),
    (25, (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1)),
    (26, (0, 0, 0, 1), (0, 1, 1, 0), (0, 1, 1, 0)),
    (28, (0, 1, 0, 1), (0, 0, 1, 0), (0, 1, 0, 1)),
    (30, (0, 0, 1, 1), (0, 1, 0, 0), (0, 0, 1, 1))]

theorem rep_4603_not_chartable : ¬ Chartable (rep 7 4603) :=
  not_chartable_of_cert cert_4603 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert_4611 : Fin 11 → Fin 50 × V × V × V := ![
    (7, (0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1)),
    (7, (0, 0, 1, 0), (1, 1, 0, 0), (0, 0, 0, 1)),
    (14, (0, 0, 0, 1), (1, 0, 0, 0), (0, 0, 1, 0)),
    (14, (0, 0, 0, 1), (0, 1, 0, 0), (0, 0, 1, 0)),
    (24, (0, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0)),
    (24, (0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0)),
    (25, (0, 1, 1, 0), (1, 0, 0, 0), (0, 1, 1, 1)),
    (25, (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1)),
    (27, (1, 0, 0, 1), (1, 1, 1, 0), (0, 1, 1, 0)),
    (28, (0, 1, 0, 1), (0, 0, 1, 0), (0, 1, 0, 1)),
    (30, (0, 0, 1, 1), (0, 1, 0, 0), (0, 0, 1, 1))]

theorem rep_4611_not_chartable : ¬ Chartable (rep 7 4611) :=
  not_chartable_of_cert cert_4611 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert_4828 : Fin 14 → Fin 50 × V × V × V := ![
    (7, (0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1)),
    (7, (0, 0, 1, 0), (1, 1, 0, 0), (0, 0, 0, 1)),
    (14, (0, 0, 0, 1), (1, 0, 0, 0), (0, 0, 1, 0)),
    (14, (0, 0, 0, 1), (0, 1, 0, 0), (0, 0, 1, 0)),
    (24, (0, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0)),
    (24, (0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0)),
    (25, (0, 1, 1, 0), (1, 0, 0, 0), (0, 1, 1, 1)),
    (25, (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1)),
    (31, (0, 0, 0, 1), (0, 1, 0, 0), (1, 0, 0, 0)),
    (31, (0, 0, 0, 1), (0, 0, 1, 0), (1, 0, 0, 0)),
    (32, (1, 0, 1, 0), (0, 1, 0, 0), (1, 0, 1, 1)),
    (32, (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1)),
    (34, (0, 0, 1, 0), (1, 1, 0, 0), (1, 1, 0, 1)),
    (34, (1, 0, 0, 1), (1, 1, 0, 0), (1, 1, 0, 1))]

theorem rep_4828_not_chartable : ¬ Chartable (rep 7 4828) :=
  not_chartable_of_cert cert_4828 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert_6342 : Fin 9 → Fin 50 × V × V × V := ![
    (0, (0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0)),
    (1, (0, 0, 1, 0), (1, 0, 0, 0), (0, 1, 0, 0)),
    (1, (0, 0, 1, 0), (1, 0, 0, 0), (0, 0, 0, 1)),
    (4, (0, 0, 1, 0), (1, 1, 0, 0), (1, 1, 0, 0)),
    (4, (0, 0, 1, 0), (1, 1, 0, 0), (0, 0, 0, 1)),
    (5, (1, 0, 1, 0), (0, 1, 0, 0), (1, 0, 1, 0)),
    (25, (0, 1, 1, 0), (1, 0, 0, 0), (0, 1, 1, 1)),
    (31, (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0)),
    (41, (1, 0, 1, 0), (1, 1, 0, 0), (1, 1, 1, 1))]

theorem rep_6342_not_chartable : ¬ Chartable (rep 7 6342) :=
  not_chartable_of_cert cert_6342 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert_6447 : Fin 9 → Fin 50 × V × V × V := ![
    (7, (0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1)),
    (8, (0, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0)),
    (8, (0, 0, 0, 1), (1, 0, 0, 0), (0, 0, 1, 0)),
    (11, (0, 0, 0, 1), (1, 1, 0, 0), (1, 1, 0, 0)),
    (11, (0, 0, 0, 1), (1, 1, 0, 0), (0, 0, 1, 0)),
    (12, (1, 0, 0, 1), (0, 1, 0, 0), (1, 0, 0, 1)),
    (25, (0, 1, 0, 1), (1, 0, 0, 0), (0, 1, 1, 1)),
    (31, (0, 0, 0, 1), (0, 1, 0, 0), (1, 0, 0, 0)),
    (41, (1, 0, 0, 1), (1, 1, 0, 0), (1, 1, 1, 1))]

theorem rep_6447_not_chartable : ¬ Chartable (rep 7 6447) :=
  not_chartable_of_cert cert_6447 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert_6858 : Fin 8 → Fin 50 × V × V × V := ![
    (0, (0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0)),
    (0, (0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1)),
    (4, (0, 0, 1, 0), (1, 1, 0, 0), (1, 1, 0, 0)),
    (24, (0, 0, 1, 0), (1, 0, 0, 0), (0, 1, 0, 0)),
    (25, (0, 1, 1, 0), (1, 0, 0, 0), (0, 1, 1, 1)),
    (31, (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0)),
    (32, (1, 0, 1, 0), (0, 1, 0, 0), (1, 0, 1, 1)),
    (41, (1, 0, 1, 0), (1, 1, 0, 0), (1, 1, 1, 1))]

theorem rep_6858_not_chartable : ¬ Chartable (rep 7 6858) :=
  not_chartable_of_cert cert_6858 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert_6913 : Fin 8 → Fin 50 × V × V × V := ![
    (0, (0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0)),
    (0, (0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1)),
    (24, (0, 0, 1, 0), (1, 0, 0, 0), (0, 1, 0, 0)),
    (25, (0, 1, 1, 0), (1, 0, 0, 0), (0, 1, 1, 1)),
    (31, (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0)),
    (32, (1, 0, 1, 0), (0, 1, 0, 0), (1, 0, 1, 1)),
    (41, (1, 0, 1, 0), (1, 1, 0, 0), (1, 1, 1, 1)),
    (42, (0, 0, 1, 0), (1, 1, 0, 0), (1, 1, 0, 0))]

theorem rep_6913_not_chartable : ¬ Chartable (rep 7 6913) :=
  not_chartable_of_cert cert_6913 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert_6923 : Fin 7 → Fin 50 × V × V × V := ![
    (7, (0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1)),
    (25, (0, 1, 0, 1), (1, 0, 0, 0), (0, 1, 1, 1)),
    (32, (1, 0, 0, 1), (0, 1, 0, 0), (1, 0, 1, 1)),
    (34, (1, 0, 0, 1), (1, 1, 0, 0), (1, 1, 0, 1)),
    (42, (0, 0, 0, 1), (1, 1, 0, 0), (1, 1, 0, 0)),
    (44, (0, 0, 0, 1), (0, 1, 0, 0), (1, 0, 1, 0)),
    (47, (0, 0, 0, 1), (1, 0, 0, 0), (0, 1, 1, 0))]

theorem rep_6923_not_chartable : ¬ Chartable (rep 7 6923) :=
  not_chartable_of_cert cert_6923 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem tagged_not_chartable {r : ℕ} (hr : r < repCount 7)
    (h : field (cochainWord 7 r) 4 0 ≠ 0) : ¬ Chartable (rep 7 r) := by
  rw [tag_eq hr] at h
  have hcases : r ∈ tagOne ∨ r = 4611 ∨ r = 4828 := by
    by_contra hc
    exact h ((tagOf_eq_zero r).mpr ⟨fun h1 => hc (Or.inl h1), fun h2 => hc (Or.inr (Or.inl h2)),
      fun h3 => hc (Or.inr (Or.inr h3))⟩)
  rcases hcases with h1 | rfl | rfl
  · simp only [tagOne, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rep_0_not_chartable
    · exact rep_96_not_chartable
    · exact rep_2296_not_chartable
    · exact rep_4601_not_chartable
    · exact rep_4603_not_chartable
    · exact rep_6342_not_chartable
    · exact rep_6447_not_chartable
    · exact rep_6858_not_chartable
    · exact rep_6913_not_chartable
    · exact rep_6923_not_chartable
  · exact rep_4611_not_chartable
  · exact rep_4828_not_chartable

end P0006Four
