module

public import P0043.Capacity
public import Mathlib.Combinatorics.SimpleGraph.Circulant

@[expose] public section

namespace P0043

open B0114 Matrix

def codeConflict (p q : ZMod 2 × ZMod 2 × ZMod 2) : Prop :=
  (p.1 = q.1 ∧ p.2.2 ≠ q.2.2) ∨ (p.2.1 = q.2.1 ∧ p.2.2 + p.1 * p.2.1 ≠ q.2.2 + q.1 * q.2.1)

instance : DecidableRel codeConflict := fun p q => by
  unfold codeConflict
  infer_instance

def codePoint (i : ZMod 8) : ZMod 2 × ZMod 2 × ZMod 2 :=
  ![(0, 0, 0), (0, 1, 0), (1, 1, 1), (1, 0, 1), (0, 0, 1), (0, 1, 1), (1, 1, 0), (1, 0, 0)]
    ⟨i.val, ZMod.val_lt i⟩

def codeIndex (p : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 8 :=
  ![![![0, 4], ![1, 5]], ![![7, 3], ![6, 2]]] ⟨p.1.val, ZMod.val_lt _⟩ ⟨p.2.1.val, ZMod.val_lt _⟩
    ⟨p.2.2.val, ZMod.val_lt _⟩

theorem codeConflict_iff : ∀ i j : ZMod 8,
    codeConflict (codePoint i) (codePoint j) ↔ (i - j = 3 ∨ i - j = 4 ∨ i - j = 5) := by
  decide

theorem codePoint_inj : ∀ i j : ZMod 8, codePoint i = codePoint j ↔ i = j := by
  decide

theorem codeIndex_codePoint : ∀ i : ZMod 8, codeIndex (codePoint i) = i := by
  decide

theorem neg_one_pow_val_eq_iff : ∀ a b : ZMod 2, (-1 : ℤˣ) ^ a.val = (-1) ^ b.val ↔ a = b := by
  decide

theorem signBit_neg_one_pow : ∀ a : ZMod 2, signBit ((-1 : ℤˣ) ^ a.val) = a := by
  decide

theorem neg_one_pow_signBit : ∀ a : ℤˣ, (-1 : ℤˣ) ^ (signBit a).val = a := by
  decide

def codeVertex (k : ℕ) (p : ZMod 2 × ZMod 2 × ZMod 2) : SignVertex (innerProductSign (k + 1)) :=
  ⟨Pi.single 0 p.1, Pi.single 0 p.2.1, (-1) ^ p.2.2.val, (-1) ^ (p.2.2 + p.1 * p.2.1).val, by
    rw [innerProductSign, single_dotProduct, Pi.single_eq_same]
    revert p
    decide⟩

theorem single_zero_eq_iff (k : ℕ) (x y : ZMod 2) :
    (Pi.single 0 x : Fin (k + 1) → ZMod 2) = Pi.single 0 y ↔ x = y :=
  ⟨fun e => by simpa using congrFun e 0, fun e => e ▸ rfl⟩

theorem codeVertex_conflict_iff (k : ℕ) (p q : ZMod 2 × ZMod 2 × ZMod 2) :
    (codeVertex k p).Conflict (codeVertex k q) ↔ codeConflict p q := by
  simp only [SignVertex.Conflict, codeVertex, codeConflict, single_zero_eq_iff, ne_eq,
    neg_one_pow_val_eq_iff]

theorem codeVertex_injective (k : ℕ) : Function.Injective (codeVertex k) := by
  intro p q hpq
  have h1 : (codeVertex k p).r 0 = (codeVertex k q).r 0 := by rw [hpq]
  have h2 : (codeVertex k p).s 0 = (codeVertex k q).s 0 := by rw [hpq]
  have h3 : (codeVertex k p).a = (codeVertex k q).a := by rw [hpq]
  simp only [codeVertex, Pi.single_eq_same, neg_one_pow_val_eq_iff] at h1 h2 h3
  exact Prod.ext h1 (Prod.ext h2 h3)

def codeWords : Fin 12 → Fin 3 → ZMod 8 :=
  ![![0, 0, 0], ![7, 7, 5], ![7, 4, 7], ![6, 5, 2], ![6, 2, 4], ![3, 6, 1], ![5, 1, 1],
    ![3, 0, 6], ![4, 5, 5], ![2, 3, 0], ![2, 1, 3], ![1, 4, 4]]

theorem codeWords_separated : ∀ u v : Fin 12, u ≠ v → ∃ t : Fin 3,
    codeWords u t - codeWords v t = 3 ∨ codeWords u t - codeWords v t = 4 ∨
      codeWords u t - codeWords v t = 5 := by
  decide

theorem twelve_le_indepNum_strongPow (k : ℕ) :
    12 ≤ (strongPow (conflictGraph (innerProductSign (k + 1)))ᶜ 3).indepNum := by
  classical
  let f : Fin 12 → (Fin 3 → SignVertex (innerProductSign (k + 1))) :=
    fun u t => codeVertex k (codePoint (codeWords u t))
  have hsep : ∀ u v, u ≠ v → ∃ t, (f u t).Conflict (f v t) := by
    intro u v huv
    obtain ⟨t, ht⟩ := codeWords_separated u v huv
    exact ⟨t, (codeVertex_conflict_iff k _ _).mpr ((codeConflict_iff _ _).mpr ht)⟩
  have hinj : Function.Injective f := by
    intro u v huv
    by_contra hne
    obtain ⟨t, ht⟩ := hsep u v hne
    rw [huv] at ht
    exact (conflictGraph (innerProductSign (k + 1))).irrefl ht
  have hind : (strongPow (conflictGraph (innerProductSign (k + 1)))ᶜ 3).IsIndepSet
      ((Finset.univ.image f : Finset _) : Set (Fin 3 → SignVertex (innerProductSign (k + 1)))) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    have huv : u ≠ v := fun e => hxy (by rw [e])
    obtain ⟨t, ht⟩ := hsep u v huv
    rcases hadj.2 t with he | ha
    · exact (conflictGraph (innerProductSign (k + 1))).ne_of_adj ht he
    · exact ((SimpleGraph.compl_adj _ _ _).mp ha).2 ht
  have := hind.card_le_indepNum
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this

theorem capacity_ge_cube_root_twelve {h : ℕ} (hh : 1 ≤ h) :
    (12 : ℝ) ^ ((1 : ℝ) / 3) ≤ shannonCapacity (conflictGraph (innerProductSign h))ᶜ := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have hb : BddAbove (Set.range fun j : ℕ =>
      ((strongPow (conflictGraph (innerProductSign (k + 1)))ᶜ (j + 1)).indepNum : ℝ) ^
        ((1 : ℝ) / (j + 1))) := by
    refine ⟨Fintype.card (SignVertex (innerProductSign (k + 1))), ?_⟩
    rintro _ ⟨j, rfl⟩
    exact shannonCapacity_term_le _ j
  have h12 : (12 : ℝ) ≤
      ((strongPow (conflictGraph (innerProductSign (k + 1)))ᶜ (2 + 1)).indepNum : ℝ) := by
    have := twelve_le_indepNum_strongPow k
    exact_mod_cast this
  have hle : (12 : ℝ) ^ ((1 : ℝ) / 3) ≤
      ((strongPow (conflictGraph (innerProductSign (k + 1)))ᶜ (2 + 1)).indepNum : ℝ) ^
        ((1 : ℝ) / ((2 : ℕ) + 1)) := by
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num]
    exact Real.rpow_le_rpow (by norm_num) h12 (by norm_num)
  refine hle.trans ?_
  unfold shannonCapacity
  exact le_ciSup hb 2

theorem codePoint_codeIndex : ∀ p : ZMod 2 × ZMod 2 × ZMod 2, codePoint (codeIndex p) = p := by
  decide

def codeEquiv : SignVertex (innerProductSign 1) ≃ ZMod 8 where
  toFun v := codeIndex (v.r 0, v.s 0, signBit v.a)
  invFun i := codeVertex 0 (codePoint i)
  left_inv v := by
    change codeVertex 0 (codePoint (codeIndex (v.r 0, v.s 0, signBit v.a))) = v
    rw [codePoint_codeIndex]
    have hr : (Pi.single 0 (v.r 0) : Fin 1 → ZMod 2) = v.r := by
      funext i
      rw [Fin.fin_one_eq_zero i, Pi.single_eq_same]
    have hs : (Pi.single 0 (v.s 0) : Fin 1 → ZMod 2) = v.s := by
      funext i
      rw [Fin.fin_one_eq_zero i, Pi.single_eq_same]
    exact SignVertex.eq_of_r_s_a hr hs (neg_one_pow_signBit v.a)
  right_inv i := by
    simp only [codeVertex, Pi.single_eq_same, signBit_neg_one_pow]
    exact codeIndex_codePoint i

theorem codeEquiv_symm_apply (i : ZMod 8) : codeEquiv.symm i = codeVertex 0 (codePoint i) := rfl

theorem conflictGraph_one_compl_iso :
    Nonempty ((conflictGraph (innerProductSign 1))ᶜ ≃g
      SimpleGraph.circulantGraph ({1, 2} : Set (ZMod 8))) := by
  have hadj : ∀ i j : ZMod 8, (conflictGraph (innerProductSign 1))ᶜ.Adj (codeEquiv.symm i)
      (codeEquiv.symm j) ↔ (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod 8))).Adj i j := by
    intro i j
    rw [SimpleGraph.compl_adj, codeEquiv_symm_apply, codeEquiv_symm_apply]
    change (codeVertex 0 (codePoint i) ≠ codeVertex 0 (codePoint j) ∧
      ¬ (codeVertex 0 (codePoint i)).Conflict (codeVertex 0 (codePoint j))) ↔ _
    rw [codeVertex_conflict_iff, codeConflict_iff, Ne, (codeVertex_injective 0).eq_iff,
      codePoint_inj]
    simp only [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    revert i j
    decide
  refine ⟨{ toEquiv := codeEquiv, map_rel_iff' := ?_ }⟩
  intro v w
  rw [← hadj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end P0043
