module

public import P0026.Theorems

@[expose] public section

namespace P0026

open Finset B0056
open scoped BigOperators

noncomputable section

def factorBound (m : ℕ) : ℕ := min (40 * m + 45) (240 * (1 + Nat.log 2 m))

def innerBound (m : ℕ) : ℕ := 40 * largeFiberExponent m + 5

def twoFactorExponent (s m : ℕ) : ℕ := 2 ^ s * factorBound m ^ (s - 2)

def innerTwoFactorExponent (s m : ℕ) : ℕ := 2 ^ s * innerBound m ^ (s - 2)

def productExponent {n : ℕ} (s : ℕ) (m : Fin n → ℕ) : ℕ :=
  2 ^ s * (∏ i, 2 ^ (s + 1) * factorBound (m i) ^ (s - 2)) ^ (2 ^ s - 1)

def innerProductExponent {n : ℕ} (s : ℕ) (m : Fin n → ℕ) : ℕ :=
  2 ^ s * (∏ i, 2 ^ (s + 1) * innerBound (m i) ^ (s - 2)) ^ (2 ^ s - 1)

def piFinTwoAddEquiv (A : Fin 2 → Type) [∀ i, AddCommGroup (A i)] : A 0 × A 1 ≃+ ∀ i, A i :=
  (LinearEquiv.piFinTwo ℕ A).symm.toAddEquiv

theorem factorBound_pos (m : ℕ) : 0 < factorBound m :=
  lt_min (by omega) (by omega)

theorem innerBound_pos (m : ℕ) : 0 < innerBound m := by
  unfold innerBound
  omega

theorem innerBound_le_factorBound (m : ℕ) : innerBound m ≤ factorBound m :=
  forty_mul_largeFiberExponent_add_five_le m

theorem twoFactorExponent_pos (s m : ℕ) : 0 < twoFactorExponent s m := by
  unfold twoFactorExponent
  exact Nat.mul_pos (pow_pos (by norm_num) s) (pow_pos (factorBound_pos m) _)

theorem productExponent_pos {n : ℕ} (s : ℕ) (m : Fin n → ℕ) : 0 < productExponent s m := by
  unfold productExponent
  exact Nat.mul_pos (pow_pos (by norm_num) s) (pow_pos (Finset.prod_pos fun i _ =>
    Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (factorBound_pos (m i)) _)) _)

theorem innerTwoFactorExponent_le (s m : ℕ) :
    innerTwoFactorExponent s m ≤ twoFactorExponent s m := by
  unfold innerTwoFactorExponent twoFactorExponent
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (innerBound_le_factorBound m) _)

theorem innerProductExponent_le {n : ℕ} (s : ℕ) (m : Fin n → ℕ) :
    innerProductExponent s m ≤ productExponent s m := by
  unfold innerProductExponent productExponent
  gcongr with i
  exact innerBound_le_factorBound (m i)

theorem gowersNorm_le_one {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) : gowersNorm s f ≤ 1 := by
  rw [gowersNorm_eq]
  exact Real.rpow_le_one (norm_nonneg _) (norm_gowersAvg_le_one f hf) (by positivity)

theorem injective_nsmul_of_coprime {B : Type*} [AddCommGroup B] {k l : ℕ} (hkl : Nat.Coprime k l)
    (hB : ∀ b : B, l • b = 0) : Function.Injective (fun b : B => k • b) := by
  intro b b' hbb
  have h0 : k • (b - b') = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact hbb
  have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h0)
    (addOrderOf_dvd_of_nsmul_eq_zero (hB (b - b')))
  have hg : Nat.gcd k l = 1 := hkl
  rw [hg, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at hd
  exact sub_eq_zero.mp hd

end

end P0026
