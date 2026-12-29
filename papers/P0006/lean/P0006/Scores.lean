import P0006.Cones

namespace P0006

open B0017 B0017.Statements B0017.Threshold Finset

theorem setScore_ite (P : Subsets → Prop) [DecidablePred P] :
    setScore (fun t => if P t then (1 : ℝ) else 0) =
      ((setScore fun t => if P t then (1 : ℤ) else 0 : ℤ) : ℝ) := by
  rw [← setScore_cast]
  congr 1
  funext t
  split_ifs <;> simp

theorem score_coefficients :
    (univ.filter fun s : Subsets => setScore (fun t => if t = s then (1 : ℝ) else 0) ≠ 0).card =
      29 := by
  have z : (univ.filter fun s : Subsets =>
      setScore (fun t => if t = s then (1 : ℤ) else 0) ≠ 0).card = 29 := by
    decide +kernel
  rw [← z]
  congr 1
  exact filter_congr fun s _ => by rw [setScore_ite (· = s), Int.cast_ne_zero]

theorem setScore_eq {R : Type*} [AddCommGroup R] (h : Subsets → R) :
    setScore h = 3 • h {0, 1, 2} + h {7} + h {0, 5} + h {0, 6} + h {0, 7} + h {1, 4} +
      h {1, 6} + h {2, 3} + h {2, 6} + h {0, 1, 6} + h {0, 2, 6} + h {2, 6, 7} + h {3, 4, 5} +
      h {3, 4, 5, 6} - h {0} - h {1} - h {0, 2} - h {2, 7} - h {6, 7} - h {0, 1, 3} -
      h {0, 1, 7} - h {0, 2, 4} - h {1, 2, 5} - h {0, 1, 2, 6} -
      2 • (h {6} + h {0, 5, 6} + h {1, 4, 6} + h {2, 3, 6} + h {3, 4, 5, 7}) := by
  have e : ({6} ⊔ {2} : Subsets) = {2, 6} ∧ ({7} ⊔ {2, 6} : Subsets) = {2, 6, 7} ∧
      ({0} ⊔ {1} : Subsets) = {0, 1} ∧ ({7} ⊔ {0, 1} : Subsets) = {0, 1, 7} ∧
      ({7} ⊔ {2} : Subsets) = {2, 7} ∧ ({0, 1} ⊔ {2} : Subsets) = {0, 1, 2} ∧
      ({3} ⊔ {4} : Subsets) = {3, 4} ∧ ({3, 4} ⊔ {5} : Subsets) = {3, 4, 5} ∧
      ({7} ⊔ {3, 4, 5} : Subsets) = {3, 4, 5, 7} ∧ ({6} ⊔ {7} : Subsets) = {6, 7} ∧
      ({6} ⊔ {3, 4, 5} : Subsets) = {3, 4, 5, 6} ∧ ({3} ⊔ {0, 1} : Subsets) = {0, 1, 3} ∧
      ({0} ⊔ {2} : Subsets) = {0, 2} ∧ ({4} ⊔ {0, 2} : Subsets) = {0, 2, 4} ∧
      ({1} ⊔ {2} : Subsets) = {1, 2} ∧ ({5} ⊔ {1, 2} : Subsets) = {1, 2, 5} ∧
      ({3} ⊔ {2, 6} : Subsets) = {2, 3, 6} ∧ ({6} ⊔ {1} : Subsets) = {1, 6} ∧
      ({4} ⊔ {1, 6} : Subsets) = {1, 4, 6} ∧ ({6} ⊔ {0} : Subsets) = {0, 6} ∧
      ({5} ⊔ {0, 6} : Subsets) = {0, 5, 6} ∧ ({6} ⊔ {0, 1} : Subsets) = {0, 1, 6} ∧
      ({3} ⊔ {2} : Subsets) = {2, 3} ∧ ({6} ⊔ {2, 3} : Subsets) = {2, 3, 6} ∧
      ({4} ⊔ {1} : Subsets) = {1, 4} ∧ ({6} ⊔ {1, 4} : Subsets) = {1, 4, 6} ∧
      ({5} ⊔ {0} : Subsets) = {0, 5} ∧ ({6} ⊔ {0, 5} : Subsets) = {0, 5, 6} ∧
      ({7} ⊔ {0} : Subsets) = {0, 7} ∧ ({1} ⊔ {0, 2} : Subsets) = {0, 1, 2} ∧
      ({6} ⊔ {0, 2} : Subsets) = {0, 2, 6} ∧ ({1} ⊔ {0, 2, 6} : Subsets) = {0, 1, 2, 6} := by
    decide +kernel
  simp only [setScore, score, e]
  abel

theorem lem_witnessvalues :
    (∀ s : Subsets,
      witnessEntropy s = Real.log (Nat.card (Witness.joint s).range) / Real.log 2 ∧
      witnessEntropy s = 6 - Real.log (Nat.card ↥(s.inf kernels)) / Real.log 2 ∧
      ∃ k : ℤ, witnessEntropy s = k) ∧
    witnessEntropy = profile 2 kernels ∧
    ∀ i, witnessEntropy (univ.erase i) = 6 ∧ witnessEntropy univ = 6 := by
  have cube : Nat.card Cube = 2 ^ 6 := by simp [Nat.card_eq_fintype_card, Cube]
  have full : Witness.bits univ = 6 := by decide +kernel
  have drop : ∀ i, Witness.bits (univ.erase i) = 6 := by decide +kernel
  refine ⟨fun s => ⟨?_, ?_, ⟨_, Witness.witnessEntropy_eq s⟩⟩, profile_kernels.symm,
    fun i => ⟨?_, ?_⟩⟩
  · have split : Nat.card Cube =
        Nat.card (Witness.joint s).range * Nat.card (Witness.joint s).ker := by
      rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (Witness.joint s)).toEquiv]
      exact (Witness.joint s).ker.card_eq_card_quotient_mul_card_addSubgroup
    rw [← profile_kernels, profile, meet_kernels, split, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (Nat.card_pos (α := (Witness.joint s).range)).ne')
        (by exact_mod_cast (Nat.card_pos (α := (Witness.joint s).ker)).ne')]
    simp only [Nat.cast_ofNat]
    ring
  · rw [← profile_kernels, profile, cube, Nat.cast_pow, Real.log_pow]
    simp only [Nat.cast_ofNat]
    rw [sub_div, mul_div_assoc, div_self log_two_pos.ne', mul_one]
  · rw [Witness.witnessEntropy_eq, drop i]
    norm_num
  · rw [Witness.witnessEntropy_eq, full]
    norm_num

theorem def_witness :
    (∀ s : Subsets,
      witnessEntropy s = Real.log (Nat.card (Witness.joint s).range) / Real.log 2 ∧
      witnessEntropy s = 6 - Real.log (Nat.card ↥(s.inf kernels)) / Real.log 2 ∧
      ∃ k : ℤ, witnessEntropy s = k) ∧
    witnessEntropy = profile 2 kernels :=
  ⟨lem_witnessvalues.1, lem_witnessvalues.2.1⟩

theorem witness_table :
    (∀ s ∈ ({{0}, {1}, {2}, {6}} : Finset Subsets), witnessEntropy s = 2) ∧
    witnessEntropy {7} = 3 ∧
    (∀ s ∈ ({{0, 1}, {0, 2}, {0, 5}, {0, 6}, {1, 2}, {1, 4}, {1, 6}, {2, 3}, {2, 6}, {2, 7},
      {3, 4}, {6, 7}, {0, 1, 3}, {0, 2, 4}, {0, 5, 6}, {1, 2, 5}, {1, 4, 6}, {2, 3, 6}} :
        Finset Subsets), witnessEntropy s = 4) ∧
    (∀ s ∈ ({{0, 7}, {0, 1, 7}, {2, 6, 7}, {3, 4, 5}, {3, 4, 5, 7}} : Finset Subsets),
      witnessEntropy s = 5) ∧
    (∀ s ∈ ({{0, 1, 2}, {0, 1, 6}, {0, 2, 6}, {0, 2, 7}, {1, 2, 6}, {0, 1, 2, 6},
      {3, 4, 5, 6}} : Finset Subsets), witnessEntropy s = 6) := by
  have bits {S : Finset Subsets} {k : ℤ} (h : ∀ s ∈ S, Witness.bits s = k) :
      ∀ s ∈ S, witnessEntropy s = k :=
    fun s hs => by rw [Witness.witnessEntropy_eq, h s hs]
  refine ⟨fun s hs => ?_, ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact_mod_cast bits (k := 2) (by decide +kernel) s hs
  · rw [Witness.witnessEntropy_eq]
    exact_mod_cast (by decide +kernel : Witness.bits {7} = 3)
  · exact_mod_cast bits (k := 4) (by decide +kernel) s hs
  · exact_mod_cast bits (k := 5) (by decide +kernel) s hs
  · exact_mod_cast bits (k := 6) (by decide +kernel) s hs

theorem atom_scores :
    setScore (atom 0) = 0 ∧ setScore (atom 1) = -1 ∧ setScore (atom 2) = 0 ∧
    setScore (atom 3) = -2 ∧ setScore (atom 4) = -2 ∧ setScore (atom 5) = -2 ∧
    setScore (atom 6) = -3 ∧ setScore (atom 7) = -2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold atom <;> rw [setScore_ite] <;> norm_cast

def familyTwo {R : Type} [AddCommGroup R] (h : Subsets → R) : R :=
  let cond := fun u v : Subsets => h (u ⊔ v) - h v
  let common := fun u v : Subsets => h u + h v - h (u ⊔ v)
  let A : Fin 3 → Subsets := ![{0}, {1}, {2}]
  let D : Fin 3 → Subsets := ![{5}, {4}, {3}]
  let others := fun i : Fin 3 => (univ.erase i).sup A
  let S := univ.sup D
  let G : Subsets := {6}
  let X : Subsets := {7}
  cond G (X ⊔ A 2) - (cond G (X ⊔ A 2 ⊔ A 0) +
    (cond X (others 2) + cond X (A 2) - h X + common (others 2) (A 2)) + cond X S +
    (cond G X + cond X S - cond G S) +
    ∑ i, (common (A i) (others i) + common G (others i) + cond (D i) (others i) +
      cond (D i) (G ⊔ A i) + cond G (D i ⊔ A i)))

theorem prop_family_two : familyTwo witnessEntropy = 1 := by
  have eq : witnessEntropy = fun s => (Witness.bits s : ℝ) := funext Witness.witnessEntropy_eq
  have cast : familyTwo (fun s => (Witness.bits s : ℝ)) = ((familyTwo Witness.bits : ℤ) : ℝ) := by
    simp only [familyTwo, Int.cast_add, Int.cast_sub, Int.cast_sum]
  rw [eq, cast, show familyTwo Witness.bits = 1 by decide +kernel, Int.cast_one]

theorem familyTwo_valid (r : SetFunction) (rep : IsRankFunction r) : familyTwo r ≤ 0 := by
  obtain ⟨K, V, _, _, _, _, v, rfl⟩ := rep
  have others_eq (A : Fin 3 → Submodule K V) (i : Fin 3) :
      others A i = (univ.erase i).sup A := by
    apply le_antisymm
    · exact iSup₂_le fun j hj => Finset.le_sup (f := A) (mem_erase.mpr ⟨hj, mem_univ j⟩)
    · exact Finset.sup_le fun j hj => le_iSup₂_of_le j (mem_erase.mp hj).1 le_rfl
  have key := R0051 K V (Fin 3) ![v 0, v 1, v 2] ![v 5, v 4, v 3] (v 6) (v 7) 0 2 (by decide)
  have e0 : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have e1 : (univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have e2 : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have u3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [← Finset.sup_univ_eq_iSup] at key
  simp only [others_eq, Fin.sum_univ_three, e0, e1, e2] at key
  simp only [u3, Finset.sup_insert, Finset.sup_singleton, condDim, splitSlack, triangleSlack,
    mutualDim, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at key
  simp only [familyTwo, Fin.sum_univ_three, e0, e1, e2]
  simp only [u3, Finset.sup_insert, Finset.sup_singleton, Finset.sup_union,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  simp only [sup_assoc, sup_comm, sup_left_comm] at key ⊢
  linarith

end P0006
