module

public import P0041.Theorems
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.LinearAlgebra.Matrix.Notation

public section

namespace P0041

open Module Matrix B0120

theorem heisenbergMul_inv_eq {F : Type*} [CommRing F] (p p' : F × F × F) (s : F) :
    heisenbergMul (heisenbergInv p) p' = (0, 0, s) ↔ p' = p + (0, 0, s) := by
  obtain ⟨x, y, t⟩ := p
  obtain ⟨x', y', t'⟩ := p'
  simp only [heisenbergMul, heisenbergInv, Prod.mk.injEq, Prod.mk_add_mk, add_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have e1 : x' = x := by linear_combination h1
    have e2 : y' = y := by linear_combination h2
    subst e1 e2
    exact ⟨rfl, rfl, by linear_combination h3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩

theorem eq_of_add_invariant {G β : Type*} [AddCommGroup G] (z : G) (v : G → β)
    (hv : ∀ g, v (g + z) = v g) (g h : G) (hgh : -g + h ∈ AddSubgroup.zmultiples z) :
    v g = v h := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hgh
  have key : ∀ k : ℤ, ∀ g, v (g + k • z) = v g := by
    intro k
    induction k with
    | zero => intro g; rw [zero_zsmul, add_zero]
    | succ i ih => intro g; rw [add_zsmul, one_zsmul, ← add_assoc, hv, ih]
    | pred i ih =>
      intro g
      have e : g + (-(i : ℤ) - 1) • z = (g - z) + (-(i : ℤ)) • z := by
        rw [sub_zsmul, one_zsmul]
        abel
      rw [e, ih, ← hv (g - z), sub_add_cancel]
  have e : h = g + k • z := by rw [hk]; abel
  rw [e, key]

section

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]

theorem rank_eq_of_shift {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (z : G)
    (N : Matrix (G × Fin 1) (G × Fin 1) K)
    (hN : ∀ p p', N p p' = (if p'.1 = p.1 + z then 1 else 0) - (if p'.1 = p.1 then 1 else 0)) :
    N.rank = Fintype.card G - Nat.card (G ⧸ AddSubgroup.zmultiples z) := by
  classical
  have hmul : ∀ (v : G × Fin 1 → K) p, (N *ᵥ v) p = v (p.1 + z, 0) - v (p.1, 0) := by
    intro v p
    simp [Matrix.mulVec, dotProduct, hN, sub_mul, ite_mul, Finset.sum_sub_distrib,
      Fintype.sum_prod_type]
  let Φ : (G ⧸ AddSubgroup.zmultiples z → K) →ₗ[K] (G × Fin 1 → K) :=
    LinearMap.funLeft K K fun p : G × Fin 1 => (QuotientAddGroup.mk p.1 :
      G ⧸ AddSubgroup.zmultiples z)
  have hsurj : Function.Surjective fun p : G × Fin 1 => (QuotientAddGroup.mk p.1 :
      G ⧸ AddSubgroup.zmultiples z) := fun q => ⟨(q.out, 0), QuotientAddGroup.out_eq' q⟩
  have hinj : Function.Injective Φ := LinearMap.funLeft_injective_of_surjective _ _ _ hsurj
  have hrange : LinearMap.range Φ = LinearMap.ker N.mulVecLin := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      funext p
      rw [Matrix.mulVecLin_apply, hmul]
      simp only [Φ, LinearMap.funLeft_apply, Pi.zero_apply]
      have e : (QuotientAddGroup.mk p.1 : G ⧸ AddSubgroup.zmultiples z) =
          QuotientAddGroup.mk (p.1 + z) := by
        rw [QuotientAddGroup.eq, neg_add_cancel_left]
        exact AddSubgroup.mem_zmultiples z
      rw [← e, sub_self]
    · intro hv
      rw [LinearMap.mem_ker] at hv
      have hv' : ∀ g, v (g + z, 0) = v (g, 0) := fun g => by
        have := congrFun hv (g, 0)
        rw [Matrix.mulVecLin_apply, hmul, Pi.zero_apply, sub_eq_zero] at this
        exact this
      refine ⟨fun q => v (q.out, 0), ?_⟩
      funext p
      obtain ⟨g, j⟩ := p
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp only [Φ, LinearMap.funLeft_apply]
      exact eq_of_add_invariant z (fun g => v (g, 0)) hv' _ _
        (QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _))
  have h1 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, mul_one] at h1
  rw [Matrix.rank, Nat.card_eq_fintype_card]
  omega

omit [Fintype F] in
theorem heisenbergSum_scalarDifference_apply {c : F} (hc : c ≠ 0) (g : F × F × F) (i j : Fin 1) :
    heisenbergSum (fun _ : Fin 1 => c)
      (fun x => if x = 0 then -1 else (0 : Matrix (Fin 1) (Fin 1) K)) 0 g i j =
      (if g = (0, 0, c) then 1 else 0) - (if g = (0, 0, 0) then 1 else 0) := by
  obtain ⟨x, y, t⟩ := g
  obtain rfl : i = j := Subsingleton.elim i j
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy
      by_cases ht0 : t = 0
      · subst ht0
        simp [heisenbergSum, hc.symm]
      · by_cases ht : t = c
        · subst ht
          simp [heisenbergSum, ht0]
        · simp [heisenbergSum, ht0, ht]
    · simp [heisenbergSum, hy]
  · simp [heisenbergSum, hx]

omit [Fintype F] in
theorem scalarDifference_entry {c : F} (hc : c ≠ 0) (p p' : (F × F × F) × Fin 1) :
    convolutionMatrix (heisenbergSum (fun _ : Fin 1 => c)
      (fun x => if x = 0 then -1 else (0 : Matrix (Fin 1) (Fin 1) K)) 0) p p' =
      (if p'.1 = p.1 + (0, 0, c) then 1 else 0) - (if p'.1 = p.1 then 1 else 0) := by
  simp only [convolutionMatrix, heisenbergSum_scalarDifference_apply hc, heisenbergMul_inv_eq]
  simp only [Prod.mk_zero_zero, add_zero]

theorem scalar_difference_rank {c : F} (hc : c ≠ 0) :
    (convolutionMatrix (heisenbergSum (fun _ : Fin 1 => c)
      (fun x => if x = 0 then -1 else (0 : Matrix (Fin 1) (Fin 1) K)) 0)).rank =
      Fintype.card F ^ 3 - Fintype.card F ^ 3 / ringChar F := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have hz : addOrderOf ((0, 0, c) : F × F × F) = ringChar F := by
    refine addOrderOf_eq_prime ?_ ?_
    · simp [nsmul_eq_mul]
    · intro h
      exact hc (congrArg (fun w : F × F × F => w.2.2) h)
  have hcard : Fintype.card (F × F × F) = Fintype.card F ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod]
    ring
  have hQ : Nat.card ((F × F × F) ⧸ AddSubgroup.zmultiples ((0, 0, c) : F × F × F)) =
      Fintype.card F ^ 3 / ringChar F := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (AddSubgroup.zmultiples ((0, 0, c) : F × F × F))
    rw [Nat.card_zmultiples, hz, Nat.card_eq_fintype_card, hcard] at h
    exact (Nat.div_eq_of_eq_mul_left hp.pos h).symm
  rw [rank_eq_of_shift _ _ (scalarDifference_entry hc), hQ, hcard]

theorem rank_eq_of_pair {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (w : Fin 2 → G)
    (hw : w 1 + w 0 = 0) (N : Matrix (G × Fin 2) (G × Fin 2) K)
    (hN : ∀ p p', N p p' = (if p' = (p.1 + w p.2, p.2) then 1 else 0) -
      (if p' = (p.1, p.2 + 1) then 1 else 0)) :
    N.rank = Fintype.card G := by
  classical
  have hmul : ∀ (v : G × Fin 2 → K) p, (N *ᵥ v) p = v (p.1 + w p.2, p.2) - v (p.1, p.2 + 1) := by
    intro v p
    simp [Matrix.mulVec, dotProduct, hN, sub_mul, ite_mul, Finset.sum_sub_distrib]
  let Φ : (G → K) →ₗ[K] (G × Fin 2 → K) :=
    LinearMap.funLeft K K fun p : G × Fin 2 => p.1 + (if p.2 = 0 then 0 else w 0)
  have hsurj : Function.Surjective fun p : G × Fin 2 => p.1 + (if p.2 = 0 then 0 else w 0) :=
    fun g => ⟨(g, 0), by simp⟩
  have hinj : Function.Injective Φ := LinearMap.funLeft_injective_of_surjective _ _ _ hsurj
  have hrange : LinearMap.range Φ = LinearMap.ker N.mulVecLin := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      funext p
      obtain ⟨g, i⟩ := p
      rw [Matrix.mulVecLin_apply, hmul]
      simp only [Φ, LinearMap.funLeft_apply, Pi.zero_apply]
      fin_cases i
      · simp
      · simp [add_assoc, hw]
    · intro hv
      rw [LinearMap.mem_ker] at hv
      have hv0 : ∀ g, v (g + w 0, 0) = v (g, 1) := fun g => by
        have := congrFun hv (g, 0)
        rw [Matrix.mulVecLin_apply, hmul, Pi.zero_apply, sub_eq_zero] at this
        simpa using this
      refine ⟨fun g => v (g, 0), ?_⟩
      funext p
      obtain ⟨g, i⟩ := p
      simp only [Φ, LinearMap.funLeft_apply]
      fin_cases i
      · simp
      · simpa using hv0 g
  have h1 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h1
  rw [Matrix.rank]
  omega

omit [Fintype F] in
theorem heisenbergSum_oppositePair_apply {c : F} (hc : c ≠ 0) (g : F × F × F) (i j : Fin 2) :
    heisenbergSum ![c, -c]
      (fun x => if x = 0 then -!![0, 1; 1, 0] else (0 : Matrix (Fin 2) (Fin 2) K)) 0 g i j =
      (if g = (0, 0, ![c, -c] i) ∧ j = i then 1 else 0) -
        (if g = (0, 0, 0) ∧ j = i + 1 then 1 else 0) := by
  obtain ⟨x, y, t⟩ := g
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy
      by_cases ht0 : t = 0
      · subst ht0
        fin_cases i <;> fin_cases j <;> simp [heisenbergSum, hc, hc.symm]
      · fin_cases i <;> fin_cases j <;> simp [heisenbergSum, ht0]
        congr 1
    · fin_cases i <;> fin_cases j <;> simp [heisenbergSum, hy]
  · fin_cases i <;> fin_cases j <;> simp [heisenbergSum, hx]

omit [Fintype F] in
theorem oppositePair_entry {c : F} (hc : c ≠ 0) (p p' : (F × F × F) × Fin 2) :
    convolutionMatrix (heisenbergSum ![c, -c]
      (fun x => if x = 0 then -!![0, 1; 1, 0] else (0 : Matrix (Fin 2) (Fin 2) K)) 0) p p' =
      (if p' = (p.1 + (0, 0, ![c, -c] p.2), p.2) then 1 else 0) -
        (if p' = (p.1, p.2 + 1) then 1 else 0) := by
  obtain ⟨g, i⟩ := p
  obtain ⟨g', j⟩ := p'
  simp only [convolutionMatrix, heisenbergSum_oppositePair_apply hc, heisenbergMul_inv_eq,
    Prod.mk.injEq]
  simp only [Prod.mk_zero_zero, add_zero]

theorem opposite_pair_rank {c : F} (hc : c ≠ 0) :
    (convolutionMatrix (heisenbergSum ![c, -c]
      (fun x => if x = 0 then -!![0, 1; 1, 0] else (0 : Matrix (Fin 2) (Fin 2) K)) 0)).rank =
      Fintype.card F ^ 3 := by
  rw [rank_eq_of_pair (fun i => ((0 : F), (0 : F), ![c, -c] i)) (by simp) _
    (oppositePair_entry hc), Fintype.card_prod, Fintype.card_prod]
  ring

end

theorem half_optimal (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    IsLeast {r : ℝ | ∃ (b : ℕ) (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) ℂ), 1 ≤ b ∧
      (∀ i, c i ≠ 0) ∧ r = 2 * ((convolutionMatrix (heisenbergSum c A B)).rank : ℝ) /
        ((Fintype.card F : ℝ) ^ 3 * b)} 1 := by
  have hQ : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  refine ⟨⟨2, ![1, -1], fun x => if x = 0 then -!![0, 1; 1, 0] else 0, 0, by norm_num, ?_, ?_⟩,
    ?_⟩
  · intro i
    fin_cases i <;> simp
  · rw [opposite_pair_rank (F := F) (K := ℂ) (c := 1) one_ne_zero]
    push_cast
    rw [eq_div_iff (mul_pos (pow_pos hQ 3) two_pos).ne']
    ring
  · rintro r ⟨b, c, A, B, hb, hc, rfl⟩
    have h := thm_diagonal.1 F b c A B hc
    have hq : (0 : ℝ) < (Fintype.card F : ℝ) ^ 3 * b := mul_pos (pow_pos hQ 3) (Nat.cast_pos.2 hb)
    rw [le_div_iff₀ hq, one_mul]
    exact_mod_cast h

end P0041
