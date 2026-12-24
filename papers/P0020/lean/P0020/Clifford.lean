module

public import P0020.Costs

@[expose] public section

namespace P0020

open Matrix B0059.Statements

abbrev Qubit : Type := Fin 2 ⊕ Fin 3 × Fin 2

noncomputable def pauli {Q : Type} [Fintype Q] (v z : Q → Fin 2) :
    Matrix (Q → Fin 2) (Q → Fin 2) ℂ :=
  Matrix.of fun x y => if x = y + v then (-1) ^ (∑ q, (z q : ℕ) * (y q : ℕ)) else 0

theorem pauli_apply {Q : Type} [Fintype Q] (v z x y : Q → Fin 2) :
    pauli v z x y = if x = y + v then (-1) ^ (∑ q, (z q : ℕ) * (y q : ℕ)) else 0 :=
  rfl

def IsClifford {Q : Type} [Fintype Q] [DecidableEq Q] (U : Matrix (Q → Fin 2) (Q → Fin 2) ℂ) :
    Prop :=
  Uᴴ * U = 1 ∧ ∀ v z : Q → Fin 2, ∃ (c : ℂ) (v' z' : Q → Fin 2),
    U * pauli v z * Uᴴ = c • pauli v' z'

def bitOf (b : Fin 2) (j : Fin 4) : Fin 2 :=
  if b = 0 then ⟨(j : ℕ) / 2, by have h := j.isLt; omega⟩
  else ⟨(j : ℕ) % 2, by have h := j.isLt; omega⟩

def ofBits (h l : Fin 2) : Fin 4 :=
  ⟨2 * (h : ℕ) + l, by have h1 := h.isLt; have h2 := l.isLt; omega⟩

def encode (p : Fin 4 × Target) : Qubit → Fin 2 :=
  Sum.elim (fun b => bitOf b p.1) fun cb => bitOf cb.2 (p.2 cb.1)

def decode (x : Qubit → Fin 2) : Fin 4 × Target :=
  (ofBits (x (Sum.inl 0)) (x (Sum.inl 1)),
    fun c => ofBits (x (Sum.inr (c, 0))) (x (Sum.inr (c, 1))))

theorem ofBits_bitOf : ∀ j : Fin 4, ofBits (bitOf 0 j) (bitOf 1 j) = j := by
  decide

theorem bitOf_ofBits : ∀ h l : Fin 2, bitOf 0 (ofBits h l) = h ∧ bitOf 1 (ofBits h l) = l := by
  decide

def bitsEquiv : Fin 4 × Target ≃ (Qubit → Fin 2) where
  toFun := encode
  invFun := decode
  left_inv p := Prod.ext (ofBits_bitOf p.1) (funext fun c => ofBits_bitOf (p.2 c))
  right_inv x := by
    funext q
    rcases q with b | ⟨c, b⟩
    · have key := bitOf_ofBits (x (Sum.inl 0)) (x (Sum.inl 1))
      fin_cases b
      · exact key.1
      · exact key.2
    · have key := bitOf_ofBits (x (Sum.inr (c, 0))) (x (Sum.inr (c, 1)))
      fin_cases b
      · exact key.1
      · exact key.2

noncomputable def phaseBits (x : Qubit → Fin 2) : ℂ :=
  phase (bitsEquiv.symm x).2 (bitsEquiv.symm x).1

theorem reindex_controlledPhase :
    reindex bitsEquiv bitsEquiv controlledPhase = diagonal phaseBits := by
  have h : phaseBits = (fun p : Fin 4 × Target => phase p.2 p.1) ∘ bitsEquiv.symm := rfl
  rw [h, reindex_apply, controlledPhase, submatrix_diagonal_equiv]

theorem phaseBits_apply (j : Fin 4) (w : Target) : phaseBits (bitsEquiv (j, w)) = phase w j := by
  simp only [phaseBits, Equiv.symm_apply_apply]


def wZero : Target := fun _ => 0

def wOne : Target := fun c => if c = 0 then 1 else 0

theorem encode_one (w : Target) :
    bitsEquiv (1, w) = bitsEquiv (0, w) + bitsEquiv (1, wZero) := by
  funext q
  rcases q with b | ⟨c, b⟩
  · show bitOf b 1 = bitOf b 0 + bitOf b 1
    revert b
    decide
  · show bitOf b (w c) = bitOf b (w c) + bitOf b (wZero c)
    have h : ∀ b' : Fin 2, bitOf b' 0 = 0 := by decide
    rw [show wZero c = 0 from rfl, h, add_zero]

theorem phase_of_val {w : Target} {j : Fin 4} {n : ℕ}
    (h : ((Fin.cons (0 : Fin 4) w : Fin 4 → Fin 4) j : ℕ) = n) : phase w j = Complex.I ^ n := by
  rw [← h]
  rfl

theorem phase_ne_zero (w : Target) (j : Fin 4) : phase w j ≠ 0 := fun h => by
  have e := B0059.norm_phase w j
  rw [h, norm_zero] at e
  exact zero_ne_one e

theorem not_isClifford_controlledPhase :
    ¬ IsClifford (reindex bitsEquiv bitsEquiv controlledPhase) := by
  rintro ⟨_, h⟩
  obtain ⟨c, v', z', hc⟩ := h (bitsEquiv (1, wZero)) 0
  rw [reindex_controlledPhase] at hc
  have hz : ∀ y : Qubit → Fin 2,
      (-1 : ℂ) ^ (∑ q, (((0 : Qubit → Fin 2) q : Fin 2) : ℕ) * (y q : ℕ)) = 1 :=
    fun y => by simp
  have key : ∀ w : Target, ∃ n : ℕ, phase w 1 * star (phase w 0) = c * (-1) ^ n := by
    intro w
    have e := congr_fun (congr_fun hc (bitsEquiv (1, w))) (bitsEquiv (0, w))
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, pauli_apply, ite_eq_left (encode_one w),
      hz, mul_one, Pi.star_apply, phaseBits_apply, phaseBits_apply, Matrix.smul_apply,
      pauli_apply, smul_eq_mul] at e
    by_cases hv : bitsEquiv (1, w) = bitsEquiv (0, w) + v'
    · rw [ite_eq_left hv] at e
      exact ⟨_, e⟩
    · rw [ite_eq_right hv, mul_zero] at e
      exact absurd e (mul_ne_zero (phase_ne_zero w 1) (star_ne_zero.mpr (phase_ne_zero w 0)))
  have p00 : phase wZero 0 = Complex.I ^ 0 := phase_of_val (by decide)
  have p01 : phase wZero 1 = Complex.I ^ 0 := phase_of_val (by decide)
  have p10 : phase wOne 0 = Complex.I ^ 0 := phase_of_val (by decide)
  have p11 : phase wOne 1 = Complex.I ^ 1 := phase_of_val (by decide)
  obtain ⟨n1, h1⟩ := key wZero
  obtain ⟨n2, h2⟩ := key wOne
  rw [p00, p01, pow_zero, star_one, mul_one] at h1
  rw [p10, p11, pow_zero, pow_one, star_one, mul_one] at h2
  have hs : ∀ n : ℕ, ((-1 : ℂ) ^ n) ^ 2 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have q1 : c ^ 2 = 1 := by
    calc c ^ 2 = (c * (-1) ^ n1) ^ 2 := by rw [mul_pow, hs, mul_one]
      _ = 1 := by rw [← h1, one_pow]
  have q2 : c ^ 2 = -1 := by
    calc c ^ 2 = (c * (-1) ^ n2) ^ 2 := by rw [mul_pow, hs, mul_one]
      _ = -1 := by rw [← h2, Complex.I_sq]
  have h3 : (1 : ℂ) = -1 := q1.symm.trans q2
  norm_num at h3

end P0020
