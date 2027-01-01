module

public import P0066.Primary

@[expose] public section

namespace P0066

open B0182.Statements

theorem admissible_prime_iff {p k : ℕ} (hp : p.Prime) : IsAdmissibleOrder p k ↔ k ≤ p + 2 := by
  constructor
  · rintro (h | ⟨-, h⟩)
    · have := hp.two_le
      omega
    · exact h p hp dvd_rfl
  · intro h
    refine Or.inr ⟨hp.prime.squarefree, fun q hq hqp => ?_⟩
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 hqp]
    exact h

theorem admissible_iff_of_sq_dvd {m q k : ℕ} (hq : q.Prime) (hqm : q * q ∣ m) :
    IsAdmissibleOrder m k ↔ k ≤ 1 :=
  ⟨fun h => h.elim id fun h' =>
    ((Nat.squarefree_iff_prime_squarefree.1 h'.1) q hq hqm).elim, Or.inl⟩

theorem cor_prime_field (p k : ℕ) [NeZero p] (hp : p.Prime) :
    (AbramovProperty (ℕ →₀ ZMod p) k ↔ k ≤ p + 2) ∧
      (UniformStrongInverse p k (fun n : ℕ => Fin n → ZMod p) ↔ k ≤ p + 2) := by
  obtain ⟨h1, -, h3⟩ := thm_torsion p k
  rw [admissible_prime_iff hp] at h1 h3
  exact ⟨h1, h3⟩

theorem cor_binary :
    AbramovProperty (ℕ →₀ ZMod 2) 4 ∧ ¬ AbramovProperty (ℕ →₀ ZMod 2) 5 ∧
      UniformStrongInverse 2 4 (fun n : ℕ => Fin n → ZMod 2) ∧
        ¬ UniformStrongInverse 2 5 (fun n : ℕ => Fin n → ZMod 2) := by
  have h4 := cor_prime_field 2 4 Nat.prime_two
  have h5 := cor_prime_field 2 5 Nat.prime_two
  exact ⟨h4.1.2 (by norm_num), fun h => absurd (h5.1.1 h) (by norm_num), h4.2.2 (by norm_num),
    fun h => absurd (h5.2.1 h) (by norm_num)⟩

theorem cor_abramov_mono (Γ : Type) [AddCommGroup Γ] [Countable Γ]
    (hΓ : ∃ m : ℕ, 0 < m ∧ ∀ g : Γ, m • g = 0) {j k : ℕ} (hjk : j ≤ k)
    (h : AbramovProperty Γ k) : AbramovProperty Γ j := by
  rw [(thm_abramov Γ hΓ j).1]
  rcases (thm_abramov Γ hΓ k).1.1 h with hk | hk
  · exact Or.inl (hjk.trans hk)
  · exact Or.inr fun p hp hinf => ⟨(hk p hp hinf).1, hjk.trans (hk p hp hinf).2⟩

theorem cor_factor_mono (Γ : Type) [AddCommGroup Γ] [Countable Γ]
    (hΓ : ∃ m : ℕ, 0 < m ∧ ∀ g : Γ, m • g = 0) {j k : ℕ} (hjk : j ≤ k)
    (h : ¬ HasNonAbramovFactor Γ k ∅) : ¬ HasNonAbramovFactor Γ j ∅ :=
  (thm_abramov Γ hΓ j).2.1
    (cor_abramov_mono Γ hΓ hjk ((thm_abramov Γ hΓ k).2.2 h))

theorem cor_family_mono (m : ℕ) [NeZero m] {ι : Type} (G : ι → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (hm : ∀ i (g : G i), m • g = 0) {j k : ℕ}
    (hjk : j ≤ k) (h : UniformStrongInverse m k G) : UniformStrongInverse m j G := by
  rw [thm_family m j G hm]
  rcases (thm_family m k G hm).1 h with hk | hk
  · exact Or.inl (hjk.trans hk)
  · exact Or.inr fun p hp hpm => ⟨(hk p hp hpm).1, fun hj => (hk p hp hpm).2 (by omega)⟩

theorem bdd_of_not_dvd {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)] {m p : ℕ}
    (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : ∀ i (g : G i), m • g = 0) :
    BddAbove (Set.range fun i => Nat.card ((p • ·) '' primary (G i) p)) ∧
      BddAbove (Set.range fun i => Nat.card (primary (G i) p)) := by
  refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩⟩ <;> rintro _ ⟨i, rfl⟩
  · exact natCard_le_one ((primary_subsingleton hp hpm (hm i)).image _)
  · exact natCard_le_one (primary_subsingleton hp hpm (hm i))

theorem family_condition_iff {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)] {m : ℕ}
    (k : ℕ) (hm : ∀ i (g : G i), m • g = 0) :
    (∀ p : ℕ, p.Prime → p ∣ m →
        BddAbove (Set.range fun i => Nat.card ((p • ·) '' primary (G i) p)) ∧
          (p + 2 < k → BddAbove (Set.range fun i => Nat.card (primary (G i) p)))) ↔
      ∀ p : ℕ, p.Prime →
        BddAbove (Set.range fun i => Nat.card ((p • ·) '' primary (G i) p)) ∧
          (p + 2 < k → BddAbove (Set.range fun i => Nat.card (primary (G i) p))) := by
  refine ⟨fun h p hp => ?_, fun h p hp _ => h p hp⟩
  by_cases hpm : p ∣ m
  · exact h p hp hpm
  · have := bdd_of_not_dvd G hp hpm hm
    exact ⟨this.1, fun _ => this.2⟩

theorem cor_annihilator (m m' k : ℕ) [NeZero m] [NeZero m'] {ι : Type} (G : ι → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (hm : ∀ i (g : G i), m • g = 0)
    (hm' : ∀ i (g : G i), m' • g = 0) :
    UniformStrongInverse m k G ↔ UniformStrongInverse m' k G :=
  (thm_family m k G hm).trans ((or_congr_right (family_condition_iff G k hm)).trans
    ((or_congr_right (family_condition_iff G k hm')).symm.trans (thm_family m' k G hm').symm))

end P0066
