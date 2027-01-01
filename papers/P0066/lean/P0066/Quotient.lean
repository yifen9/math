module

public import P0066.Examples

@[expose] public section

namespace P0066

open B0182 B0182.Statements

theorem hasNonAbramovFactor_empty {Γ : Type} [AddCommGroup Γ] {k : ℕ} {K : Set Γ}
    (h : HasNonAbramovFactor Γ k K) : HasNonAbramovFactor Γ k ∅ := by
  obtain ⟨X, Y, mX, mY, aX, aY, μ, ν, π, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h
  exact ⟨X, Y, mX, mY, aX, aY, μ, ν, π, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun _ hγ => False.elim hγ⟩

theorem not_abramov_iff_primary (Γ : Type) [AddCommGroup Γ] [Countable Γ]
    (hΓ : ∃ m : ℕ, 0 < m ∧ ∀ g : Γ, m • g = 0) (k : ℕ) :
    ¬ AbramovProperty Γ k ↔ ¬ k ≤ 1 ∧ ∃ p : ℕ, p.Prime ∧ (primary Γ p).Infinite ∧
      (((p • ·) '' primary Γ p).Infinite ∨ p + 2 < k) := by
  rw [(thm_abramov Γ hΓ k).1]
  constructor
  · intro h
    refine ⟨fun hk => h (Or.inl hk), ?_⟩
    by_contra hne
    refine h (Or.inr fun p hp hinf => ?_)
    by_cases hfin : ((p • ·) '' primary Γ p).Finite
    · refine ⟨hfin, ?_⟩
      by_contra hlt
      exact hne ⟨p, hp, hinf, Or.inr (by omega)⟩
    · exact (hne ⟨p, hp, hinf, Or.inl hfin⟩).elim
  · rintro ⟨hk, p, hp, hinf, hbad⟩ (hk' | h)
    · exact hk hk'
    · obtain ⟨hfin, hle⟩ := h p hp hinf
      rcases hbad with hbad | hbad
      · exact hbad hfin
      · omega

theorem cor_abramov_fails_iff (Γ : Type) [AddCommGroup Γ] [Countable Γ]
    (hΓ : ∃ m : ℕ, 0 < m ∧ ∀ g : Γ, m • g = 0) (k : ℕ) (hk : 2 ≤ k) :
    ¬ AbramovProperty Γ k ↔ ∃ p : ℕ, p.Prime ∧
      ((∃ ψ : Γ →+ (ℕ →₀ ZMod (p ^ 2)), Function.Surjective ψ) ∨
        (p + 3 ≤ k ∧ ∃ ψ : Γ →+ (ℕ →₀ ZMod p), Function.Surjective ψ)) := by
  constructor
  · intro h
    obtain ⟨-, p, hp, hinf, hbad⟩ := (not_abramov_iff_primary Γ hΓ k).1 h
    obtain ⟨m, hm, hmg⟩ := hΓ
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨p, hp, ?_⟩
    rcases hbad with hbad | hbad
    · exact Or.inl (exists_surjective_finsupp_zmod_prime_sq hm hmg hbad)
    · exact Or.inr ⟨by omega, exists_surjective_finsupp_zmod_prime hm hmg hinf⟩
  · rintro ⟨p, hp, hψ⟩ hA
    have : Fact p.Prime := ⟨hp⟩
    have hnf : ¬ HasNonAbramovFactor Γ k ∅ := (thm_abramov Γ hΓ k).2.1 hA
    rcases hψ with ⟨ψ, hs⟩ | ⟨hk3, ψ, hs⟩
    · exact hnf (hasNonAbramovFactor_empty
        (thm_quotients p 2 k (Or.inr ⟨le_rfl, hk⟩) Γ ψ hs))
    · have h1 : ∀ φ : Γ →+ (ℕ →₀ ZMod (p ^ 1)), Function.Surjective φ → False :=
        fun φ hφ => hnf (hasNonAbramovFactor_empty
          (thm_quotients p 1 k (Or.inl ⟨rfl, hk3⟩) Γ φ hφ))
      rw [pow_one] at h1
      exact h1 ψ hs

theorem cor_family_fails_iff (m k : ℕ) [NeZero m] (hk : 2 ≤ k) {ι : Type} (G : ι → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (hm : ∀ i (g : G i), m • g = 0) :
    ¬ UniformStrongInverse m k G ↔ ∃ p q : ℕ, p.Prime ∧ (q = p ^ 2 ∨ (q = p ∧ p + 3 ≤ k)) ∧
      ∀ N : ℕ, ∃ i, ∃ ψ : G i →+ (Fin N → ZMod q), Function.Surjective ψ := by
  constructor
  · intro h
    rw [thm_family m k G hm] at h
    have hex : ∃ p : ℕ, p.Prime ∧
        (¬ BddAbove (Set.range fun i => Nat.card ((p • ·) '' primary (G i) p)) ∨
          (p + 2 < k ∧ ¬ BddAbove (Set.range fun i => Nat.card (primary (G i) p)))) := by
      by_contra hne
      refine h (Or.inr fun p hp _ => ⟨?_, fun hlt => ?_⟩)
      · by_contra hb
        exact hne ⟨p, hp, Or.inl hb⟩
      · by_contra hb
        exact hne ⟨p, hp, Or.inr ⟨hlt, hb⟩⟩
    obtain ⟨p, hp, hbad⟩ := hex
    have : Fact p.Prime := ⟨hp⟩
    have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    rcases hbad with hb | ⟨hlt, hb⟩
    · refine ⟨p, p ^ 2, hp, Or.inl rfl, fun N => ?_⟩
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.1 hb ((p ^ N) ^ m)
      exact ⟨i, exists_surjective_fun_zmod_prime_sq_of_card_lt hm0 (hm i) hi⟩
    · refine ⟨p, p, hp, Or.inr ⟨rfl, by omega⟩, fun N => ?_⟩
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.1 hb ((p ^ N) ^ m)
      exact ⟨i, exists_surjective_fun_zmod_prime_of_card_lt hm0 (hm i) hi⟩
  · rintro ⟨p, q, hp, hq, hsurj⟩ hU
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hp2 := hp.two_le
    have hSI := uniformStrongInverse_iff.1 hU
    rcases hq with hq | ⟨hq, hk3⟩
    · rw [hq] at hsurj
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
      have hba : t + 2 + 1 ≤ 1 + p * (t + 2 - 1) := by
        rw [show t + 2 - 1 = t + 1 by omega]
        nlinarith
      exact not_strongInverse_of_surjective (q := p ^ 2) (e := 2) rfl (by norm_num) (by omega)
        le_rfl (by omega) (by omega) hba (B0057.PrimeSquare.admissible (t + 2) (by omega)) m
        G hsurj hSI
    · rw [hq] at hsurj
      obtain ⟨t, rfl⟩ : ∃ t, k = p + 3 + t := ⟨k - (p + 3), by omega⟩
      have hba : p + 3 + t + 1 ≤ 2 + p * (p + 3 + t - p - 1) := by
        rw [show p + 3 + t - p - 1 = t + 2 by omega]
        nlinarith
      exact not_strongInverse_of_surjective (q := p) (e := 1) (pow_one p).symm le_rfl (by omega)
        (by norm_num) (by omega) (by omega) hba
        (B0057.PrimeField.admissible (p + 3 + t) (by omega)) m G hsurj hSI

end P0066
