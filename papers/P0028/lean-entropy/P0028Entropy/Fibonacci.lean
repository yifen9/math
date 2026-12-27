module

public import P0028Entropy.Arithmetic
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section

namespace P0028Entropy

open Finset B0116

noncomputable section

def FibColumn (A B C : ℤ) (v : Fin 3 → ℤ) : Prop :=
  (∀ a, |v a| ≤ A) ∧ (∀ a a', a ≠ a' → |v a| + |v a'| ≤ B) ∧
    ∀ a a' a'', a ≠ a' → a ≠ a'' → a' ≠ a'' → |v a| + |v a'| + |v a''| ≤ C

theorem fibColumn_mono {A B C D : ℤ} {v : Fin 3 → ℤ} (h : FibColumn A B C v) (hAB : A ≤ B)
    (hBC : B ≤ C) (hCD : C ≤ D) : FibColumn B C D v :=
  ⟨fun a => (h.1 a).trans hAB, fun a a' haa => (h.2.1 a a' haa).trans hBC,
    fun a a' a'' h1 h2 h3 => (h.2.2 a a' a'' h1 h2 h3).trans hCD⟩

theorem fibColumn_step {A B C D : ℤ} {v w : Fin 3 → ℤ} (h : FibColumn A B C v) (hAB : A ≤ B)
    (hBC : B + A ≤ C) (hCD : C + A ≤ D) {i j : Fin 3} (hij : i ≠ j)
    (hwi : |w i| ≤ |v i| + |v j|) (hk : ∀ k, k ≠ i → w k = v k) : FibColumn B C D w := by
  obtain ⟨h1, h2, h3⟩ := h
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (h1 0)
  have hpair := h2 i j hij
  have hj1 := h1 j
  refine ⟨fun a => ?_, fun a a' haa => ?_, fun a a' a'' ha1 ha2 ha3 => ?_⟩
  · by_cases hai : a = i
    · rw [hai]
      linarith
    · rw [hk a hai]
      linarith [h1 a]
  · by_cases hai : a = i
    · rw [hai] at haa ⊢
      have ha' : a' ≠ i := fun e => haa e.symm
      rw [hk a' ha']
      by_cases hj : a' = j
      · rw [hj]
        linarith
      · linarith [h3 i j a' hij haa fun e => hj e.symm]
    · by_cases ha'i : a' = i
      · rw [ha'i] at haa ⊢
        rw [hk a hai]
        by_cases hj : a = j
        · rw [hj]
          linarith
        · linarith [h3 i j a hij (fun e => hai e.symm) fun e => hj e.symm]
      · rw [hk a hai, hk a' ha'i]
        linarith [h2 a a' haa]
  · by_cases hai : a = i
    · rw [hai] at ha1 ha2 ⊢
      rw [hk a' (fun e => ha1 e.symm), hk a'' (fun e => ha2 e.symm)]
      linarith [h3 i a' a'' ha1 ha2 ha3]
    · by_cases ha'i : a' = i
      · rw [ha'i] at ha1 ha3 ⊢
        rw [hk a hai, hk a'' (fun e => ha3 e.symm)]
        linarith [h3 a i a'' ha1 ha2 ha3]
      · by_cases ha''i : a'' = i
        · rw [ha''i] at ha2 ha3 ⊢
          rw [hk a hai, hk a' ha'i]
          linarith [h3 a a' i ha1 ha2 ha3]
        · rw [hk a hai, hk a' ha'i, hk a'' ha''i]
          linarith [h3 a a' a'' ha1 ha2 ha3]


theorem abs_unitSign (s : Bool) : |unitSign s| = 1 := by
  cases s <;> simp [unitSign]

theorem intElementary_mul_apply {i j : Fin 3} (hij : i ≠ j) (t : ℤ)
    (M : Matrix (Fin 3) (Fin 3) ℤ) (a b : Fin 3) :
    (intElementary i j t * M) a b = M a b + if a = i then t * M j b else 0 := by
  rw [Matrix.mul_apply]
  have h : ∀ c, intElementary i j t a c * M c b =
      (if a = c then M c b else 0) + if c = j then (if a = i then t * M c b else 0) else 0 := by
    intro c
    simp only [intElementary, Matrix.of_apply]
    by_cases hac : a = c <;> by_cases hai : a = i <;> by_cases hcj : c = j <;> simp_all
  rw [sum_congr rfl fun c _ => h c, sum_add_distrib, sum_ite_eq, sum_ite_eq']
  simp only [mem_univ, ↓reduceIte]

theorem intElementary_self (i : Fin 3) (t : ℤ) : intElementary i i t = 1 := by
  ext a c
  simp only [intElementary, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp_all

theorem fibColumn_intWord (l : List (Fin 3 × Fin 3 × Bool)) (b : Fin 3) :
    FibColumn (Nat.fib (l.length + 1)) (Nat.fib (l.length + 2)) (Nat.fib (l.length + 3))
      fun a => intWord l a b := by
  induction l with
  | nil =>
    show FibColumn ((Nat.fib 1 : ℕ) : ℤ) ((Nat.fib 2 : ℕ) : ℤ) ((Nat.fib 3 : ℕ) : ℤ)
      fun a => (1 : Matrix (Fin 3) (Fin 3) ℤ) a b
    rw [Nat.fib_one, Nat.fib_two, show Nat.fib 3 = 2 by decide, Nat.cast_one, Nat.cast_ofNat]
    refine ⟨fun a => ?_, fun a a' haa => ?_, fun a a' a'' h1 h2 h3 => ?_⟩
    · simp only [Matrix.one_apply]
      split_ifs <;> simp
    · simp only [Matrix.one_apply]
      split_ifs <;> simp_all
    · simp only [Matrix.one_apply]
      split_ifs <;> simp_all
  | cons e l ih =>
    have k3 : Nat.fib (l.length + 3) = Nat.fib (l.length + 1) + Nat.fib (l.length + 2) :=
      Nat.fib_add_two
    have k4 : Nat.fib (l.length + 4) = Nat.fib (l.length + 2) + Nat.fib (l.length + 3) :=
      Nat.fib_add_two
    have m12 : Nat.fib (l.length + 1) ≤ Nat.fib (l.length + 2) := Nat.fib_mono (by omega)
    have z3 : ((Nat.fib (l.length + 3) : ℕ) : ℤ) =
        Nat.fib (l.length + 1) + Nat.fib (l.length + 2) := by
      rw [k3, Nat.cast_add]
    have z4 : ((Nat.fib (l.length + 4) : ℕ) : ℤ) =
        Nat.fib (l.length + 2) + Nat.fib (l.length + 3) := by
      rw [k4, Nat.cast_add]
    have hAB : ((Nat.fib (l.length + 1) : ℕ) : ℤ) ≤ Nat.fib (l.length + 2) := by
      exact_mod_cast m12
    have h0 : (0 : ℤ) ≤ Nat.fib (l.length + 1) := Nat.cast_nonneg _
    have hBC : ((Nat.fib (l.length + 2) : ℕ) : ℤ) + Nat.fib (l.length + 1) ≤
        Nat.fib (l.length + 3) := by
      rw [z3]
      linarith
    have hCD : ((Nat.fib (l.length + 3) : ℕ) : ℤ) + Nat.fib (l.length + 1) ≤
        Nat.fib (l.length + 4) := by
      rw [z4]
      linarith
    rw [intWord_cons, List.length_cons]
    by_cases hij : e.1 = e.2.1
    · rw [hij, intElementary_self, one_mul]
      exact fibColumn_mono ih hAB
        (show ((Nat.fib (l.length + 2) : ℕ) : ℤ) ≤ Nat.fib (l.length + 3) by linarith)
        (show ((Nat.fib (l.length + 3) : ℕ) : ℤ) ≤ Nat.fib (l.length + 4) by linarith)
    · refine fibColumn_step ih hAB hBC hCD hij ?_ ?_
      · show |(intElementary e.1 e.2.1 (unitSign e.2.2) * intWord l) e.1 b| ≤
          |intWord l e.1 b| + |intWord l e.2.1 b|
        rw [intElementary_mul_apply hij, ite_eq_left rfl]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_unitSign, one_mul]
      · intro k hk
        show (intElementary e.1 e.2.1 (unitSign e.2.2) * intWord l) k b = intWord l k b
        rw [intElementary_mul_apply hij, ite_eq_right hk, add_zero]

theorem abs_intWord_apply_le_fib (l : List (Fin 3 × Fin 3 × Bool)) (a b : Fin 3) :
    |intWord l a b| ≤ Nat.fib (l.length + 1) :=
  (fibColumn_intWord l b).1 a

section Escape

variable {p : ℕ} [Fact p.Prime]

local notation "SL₃" => Matrix.SpecialLinearGroup (Fin 3) (ZMod p)

theorem cor_fibonacci_escape (hp2 : p ≠ 2) {N : ℕ} (hN : 2 * Nat.fib (N + 1) + 1 < p) :
    ¬ UnitWordLengthLE N (halfDiagonal hp2) := by
  rintro ⟨l, hl, hprod⟩
  have h2 := two_ne_zero_of_ne_two hp2
  have hmap := map_intWord (p := p) l
  rw [hprod] at hmap
  have h11 := congrFun (congrFun hmap 1) 1
  have hD : ((halfDiagonal hp2 : SL₃) : Matrix (Fin 3) (Fin 3) (ZMod p)) 1 1 = 2⁻¹ := by
    show Matrix.diagonal ![(2 : ZMod p), 2⁻¹, 1] 1 1 = 2⁻¹
    simp
  rw [hD, Matrix.map_apply, eq_intCast] at h11
  have hb := abs_intWord_apply_le_fib l 1 1
  generalize intWord l 1 1 = a at h11 hb
  have hz : ((2 * a - 1 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [h11, mul_inv_cancel₀ h2, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have hne : 2 * a - 1 ≠ 0 := by omega
  have hle := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hz)
  have hm : Nat.fib (l.length + 1) ≤ Nat.fib (N + 1) := Nat.fib_mono (by omega)
  have hb' : ((Nat.fib (l.length + 1) : ℕ) : ℤ) ≤ Nat.fib (N + 1) := by exact_mod_cast hm
  have hcast : ((2 * Nat.fib (N + 1) + 1 : ℕ) : ℤ) < p := by exact_mod_cast hN
  push_cast at hcast
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have h3 : |2 * a - 1| ≤ 2 * Nat.fib (N + 1) + 1 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

end Escape

end

end P0028Entropy
