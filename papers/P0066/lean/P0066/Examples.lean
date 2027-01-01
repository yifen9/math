module

public import P0066.Product
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace P0066

open B0182.Statements

theorem cor_prod_primes (p q k : ℕ) [NeZero p] [NeZero q] (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    AbramovProperty ((ℕ →₀ ZMod p) × (ℕ →₀ ZMod q)) k ↔ k ≤ p + 2 ∧ k ≤ q + 2 := by
  have hP : ∀ g : ℕ →₀ ZMod p, p • g = 0 := nsmul_eq_zero_of_module
  have hQ : ∀ g : ℕ →₀ ZMod q, q • g = 0 := nsmul_eq_zero_of_module
  have hΓ : ∃ n : ℕ, 0 < n ∧ ∀ g : (ℕ →₀ ZMod p) × (ℕ →₀ ZMod q), n • g = 0 :=
    ⟨p * q, Nat.mul_pos hp.pos hq.pos, nsmul_prod_of_bounded hP hQ⟩
  have hqp : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm
  have hpq' : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
  have hfin : ∀ r : ℕ, r.Prime → r ≠ p → r ≠ q →
      (primary ((ℕ →₀ ZMod p) × (ℕ →₀ ZMod q)) r).Finite := by
    intro r hr hrp hrq
    rw [primary_prod]
    exact (primary_subsingleton hr (fun h => hrp ((Nat.prime_dvd_prime_iff_eq hr hp).1 h))
      hP).finite.prod
      (primary_subsingleton hr (fun h => hrq ((Nat.prime_dvd_prime_iff_eq hr hq).1 h)) hQ).finite
  have himg_p : ((p • ·) '' primary ((ℕ →₀ ZMod p) × (ℕ →₀ ZMod q)) p).Finite := by
    rw [primary_prod, image_nsmul_prod]
    exact (image_nsmul_subsingleton hP _).finite.prod
      ((primary_subsingleton hp hpq' hQ).image _).finite
  have himg_q : ((q • ·) '' primary ((ℕ →₀ ZMod p) × (ℕ →₀ ZMod q)) q).Finite := by
    rw [primary_prod, image_nsmul_prod]
    exact ((primary_subsingleton hq hqp hP).image _).finite.prod
      (image_nsmul_subsingleton hQ _).finite
  have hinf_p : (primary ((ℕ →₀ ZMod p) × (ℕ →₀ ZMod q)) p).Infinite := by
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    rw [primary_prod, primary_eq_univ hP]
    exact Set.infinite_univ.prod_left ⟨0, zero_mem_primary p⟩
  have hinf_q : (primary ((ℕ →₀ ZMod p) × (ℕ →₀ ZMod q)) q).Infinite := by
    have : Fact (1 < q) := ⟨hq.one_lt⟩
    rw [primary_prod, primary_eq_univ hQ]
    exact Set.infinite_univ.prod_right ⟨0, zero_mem_primary q⟩
  rw [(thm_abramov _ hΓ k).1]
  constructor
  · rintro (hk | h)
    · have := hp.two_le
      have := hq.two_le
      omega
    · exact ⟨(h p hp hinf_p).2, (h q hq hinf_q).2⟩
  · rintro ⟨h1, h2⟩
    refine Or.inr fun r hr hinf => ?_
    by_cases hrp : r = p
    · subst hrp
      exact ⟨himg_p, h1⟩
    · by_cases hrq : r = q
      · subst hrq
        exact ⟨himg_q, h2⟩
      · exact (hinf (hfin r hr hrp hrq)).elim

theorem cor_example_two (k : ℕ) : AbramovProperty (ℕ →₀ ZMod 2) k ↔ k ≤ 4 :=
  (cor_prime_field 2 k Nat.prime_two).1.trans ⟨fun h => by omega, fun h => by omega⟩

theorem cor_example_three (k : ℕ) : AbramovProperty (ℕ →₀ ZMod 3) k ↔ k ≤ 5 :=
  (cor_prime_field 3 k Nat.prime_three).1.trans ⟨fun h => by omega, fun h => by omega⟩

theorem cor_example_two_eight (k : ℕ) :
    AbramovProperty ((ℕ →₀ ZMod 2) × ZMod 8) k ↔ k ≤ 4 :=
  (cor_prod_finite _ _ ⟨2, two_pos, nsmul_eq_zero_of_module⟩ k).trans (cor_example_two k)

theorem cor_example_five (k : ℕ) :
    AbramovProperty ((ℕ →₀ ZMod 5) × (Fin 1000 → ZMod 25)) k ↔ k ≤ 7 :=
  (cor_prod_finite _ _ ⟨5, by norm_num, nsmul_eq_zero_of_module⟩ k).trans
    ((cor_prime_field 5 k Nat.prime_five).1.trans ⟨fun h => by omega, fun h => by omega⟩)

theorem cor_example_four (k : ℕ) : AbramovProperty (ℕ →₀ ZMod 4) k ↔ k ≤ 1 := by
  have h := (thm_torsion 4 k).1
  rwa [admissible_iff_of_sq_dvd (m := 4) Nat.prime_two (dvd_refl 4)] at h

theorem cor_example_nine (k : ℕ) : AbramovProperty (ℕ →₀ ZMod 9) k ↔ k ≤ 1 := by
  have h := (thm_torsion 9 k).1
  rwa [admissible_iff_of_sq_dvd (m := 9) Nat.prime_three (dvd_refl 9)] at h

theorem cor_example_two_seven (k : ℕ) :
    AbramovProperty ((ℕ →₀ ZMod 2) × (ℕ →₀ ZMod 7)) k ↔ k ≤ 4 :=
  (cor_prod_primes 2 7 k Nat.prime_two (by norm_num) (by norm_num)).trans
    ⟨fun h => by omega, fun h => ⟨by omega, by omega⟩⟩

end P0066
