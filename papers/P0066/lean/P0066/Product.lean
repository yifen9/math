module

public import P0066.Finite

@[expose] public section

namespace P0066

open B0182.Statements

theorem nsmul_prod_of_bounded {A B : Type*} [AddCommGroup A] [AddCommGroup B] {m n : ℕ}
    (hA : ∀ a : A, m • a = 0) (hB : ∀ b : B, n • b = 0) (x : A × B) : (m * n) • x = 0 :=
  (nsmul_prod_eq_zero _ x).2
    ⟨by rw [mul_nsmul, hA, nsmul_zero], by rw [mul_nsmul', hB, nsmul_zero]⟩

theorem bddAbove_range_mul_iff {ι : Type*} (a b : ι → ℕ) (hb : ∀ i, 1 ≤ b i)
    (hC : BddAbove (Set.range b)) :
    BddAbove (Set.range fun i => a i * b i) ↔ BddAbove (Set.range a) := by
  obtain ⟨C, hC⟩ := hC
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (le_mul_of_one_le_right (Nat.zero_le _) (hb i)).trans (hD ⟨i, rfl⟩)
  · rintro ⟨D, hD⟩
    refine ⟨D * C, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact Nat.mul_le_mul (hD ⟨i, rfl⟩) (hC ⟨i, rfl⟩)

theorem cor_prod_finite (Γ F : Type) [AddCommGroup Γ] [Countable Γ] [AddCommGroup F] [Finite F]
    (hΓ : ∃ m : ℕ, 0 < m ∧ ∀ g : Γ, m • g = 0) (k : ℕ) :
    AbramovProperty (Γ × F) k ↔ AbramovProperty Γ k := by
  obtain ⟨m, hm, hmg⟩ := hΓ
  have hΓF : ∃ n : ℕ, 0 < n ∧ ∀ g : Γ × F, n • g = 0 :=
    ⟨m * Nat.card F, Nat.mul_pos hm Nat.card_pos,
      nsmul_prod_of_bounded hmg fun _ => card_nsmul_eq_zero'⟩
  rw [(thm_abramov (Γ × F) hΓF k).1, (thm_abramov Γ ⟨m, hm, hmg⟩ k).1]
  refine or_congr_right (forall_congr' fun p => imp_congr_right fun _ => ?_)
  rw [primary_prod, image_nsmul_prod,
    infinite_prod_iff (Set.toFinite (primary F p)) ⟨0, zero_mem_primary (G := F) p⟩,
    finite_prod_iff (Set.toFinite ((p • ·) '' primary F p))
      ⟨_, Set.mem_image_of_mem (p • ·) (zero_mem_primary (G := F) p)⟩]

theorem cor_prod_family (m k : ℕ) [NeZero m] {ι : Type} (G F : ι → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, AddCommGroup (F i)]
    [∀ i, Fintype (F i)] (hG : ∀ i (g : G i), m • g = 0) (hF : ∀ i (g : F i), m • g = 0)
    (hC : BddAbove (Set.range fun i => Fintype.card (F i))) :
    UniformStrongInverse m k (fun i => G i × F i) ↔ UniformStrongInverse m k G := by
  have hGF : ∀ i (g : G i × F i), m • g = 0 := fun i g =>
    (nsmul_prod_eq_zero m g).2 ⟨hG i g.1, hF i g.2⟩
  obtain ⟨C, hC⟩ := hC
  have hle : ∀ i, Fintype.card (F i) ≤ C := fun i => hC ⟨i, rfl⟩
  have key : ∀ (s : ∀ i, Set (G i)) (t : ∀ i, Set (F i)), (∀ i, (0 : F i) ∈ t i) →
      (BddAbove (Set.range fun i => Nat.card (s i ×ˢ t i)) ↔
        BddAbove (Set.range fun i => Nat.card (s i))) := by
    intro s t ht
    simp only [natCard_prod_set]
    refine bddAbove_range_mul_iff (fun i => Nat.card (s i)) (fun i => Nat.card (t i))
      (fun i => ?_) ⟨C, ?_⟩
    · have : Nonempty (t i) := ⟨⟨0, ht i⟩⟩
      exact Nat.one_le_iff_ne_zero.2 (Nat.card_pos (α := t i)).ne'
    · rintro _ ⟨i, rfl⟩
      exact (natCard_set_le _).trans (hle i)
  rw [thm_family m k (fun i => G i × F i) hGF, thm_family m k G hG]
  refine or_congr_right (forall_congr' fun p =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_)
  simp only [primary_prod, image_nsmul_prod]
  exact and_congr
    (key (fun i => (p • ·) '' primary (G i) p) (fun i => (p • ·) '' primary (F i) p)
      (fun i => (Set.mem_image _ _ _).2 ⟨0, zero_mem_primary p, smul_zero p⟩))
    (imp_congr_right fun _ => key (fun i => primary (G i) p) (fun i => primary (F i) p)
      (fun i => zero_mem_primary p))

theorem cor_prime_field_prod (p r d k : ℕ) [NeZero p] (hp : p.Prime) :
    AbramovProperty ((ℕ →₀ ZMod p) × (Fin d → ZMod (p ^ r))) k ↔ k ≤ p + 2 :=
  (cor_prod_finite _ _ ⟨p, hp.pos, nsmul_eq_zero_of_module⟩ k).trans (cor_prime_field p k hp).1

theorem cor_square (p k : ℕ) [NeZero p] (hp : p.Prime) :
    (AbramovProperty (ℕ →₀ ZMod (p ^ 2)) k ↔ k ≤ 1) ∧
      (UniformStrongInverse (p ^ 2) k (fun n : ℕ => Fin n → ZMod (p ^ 2)) ↔ k ≤ 1) := by
  obtain ⟨h1, -, h3⟩ := thm_torsion (p ^ 2) k
  rw [admissible_iff_of_sq_dvd (m := p ^ 2) hp (Dvd.intro 1 (by ring))] at h1 h3
  exact ⟨h1, h3⟩

theorem cor_square_family (p k : ℕ) [NeZero p] (hp : p.Prime) (hk : 2 ≤ k) (hkp : k ≤ p + 2) :
    UniformStrongInverse (p ^ 2) k (fun n : ℕ => Fin n → ZMod p) ∧
      ¬ AbramovProperty (ℕ →₀ ZMod (p ^ 2)) k := by
  refine ⟨(cor_annihilator p (p ^ 2) k (fun n : ℕ => Fin n → ZMod p)
    (fun _ g => nsmul_eq_zero_of_module g) (fun _ g => ?_)).1
    ((cor_prime_field p k hp).2.2 hkp), fun h => ?_⟩
  · rw [pow_two, mul_nsmul, nsmul_eq_zero_of_module (m := p) g, nsmul_zero]
  · have := (cor_square p k hp).1.1 h
    omega

end P0066
