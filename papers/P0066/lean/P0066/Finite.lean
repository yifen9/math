module

public import P0066.Range

@[expose] public section

namespace P0066

open B0182.Statements

theorem cor_finite_group (Γ : Type) [AddCommGroup Γ] [Finite Γ] (k : ℕ) :
    AbramovProperty Γ k :=
  ((thm_abramov Γ ⟨Nat.card Γ, Nat.card_pos, fun _ => card_nsmul_eq_zero'⟩ k).1).2
    (Or.inr fun _ _ hinf => (hinf (Set.toFinite _)).elim)

theorem cor_bounded_family (m k : ℕ) [NeZero m] {ι : Type} (G : ι → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (hm : ∀ i (g : G i), m • g = 0)
    (hG : BddAbove (Set.range fun i => Fintype.card (G i))) : UniformStrongInverse m k G := by
  obtain ⟨C, hC⟩ := hG
  have hle : ∀ i, Fintype.card (G i) ≤ C := fun i => hC ⟨i, rfl⟩
  refine (thm_family m k G hm).2 (Or.inr fun p _ _ => ⟨⟨C, ?_⟩, fun _ => ⟨C, ?_⟩⟩)
  · rintro _ ⟨i, rfl⟩
    exact (natCard_image_le _ _).trans (hle i)
  · rintro _ ⟨i, rfl⟩
    exact (natCard_set_le _).trans (hle i)

theorem cor_finite_index (m k : ℕ) [NeZero m] {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (hm : ∀ i (g : G i), m • g = 0) :
    UniformStrongInverse m k G :=
  cor_bounded_family m k G hm (Set.finite_range _).bddAbove

theorem bddAbove_range_sum {ι κ : Type*} (f : ι ⊕ κ → ℕ) :
    BddAbove (Set.range f) ↔
      BddAbove (Set.range fun i => f (Sum.inl i)) ∧
        BddAbove (Set.range fun j => f (Sum.inr j)) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨⟨C, ?_⟩, ⟨C, ?_⟩⟩
    · rintro _ ⟨i, rfl⟩
      exact hC ⟨_, rfl⟩
    · rintro _ ⟨j, rfl⟩
      exact hC ⟨_, rfl⟩
  · rintro ⟨⟨C, hC⟩, ⟨D, hD⟩⟩
    refine ⟨max C D, ?_⟩
    rintro _ ⟨i | j, rfl⟩
    · exact (hC ⟨i, rfl⟩).trans (le_max_left _ _)
    · exact (hD ⟨j, rfl⟩).trans (le_max_right _ _)

theorem cor_sum_family (m k : ℕ) [NeZero m] {ι κ : Type} (G : ι ⊕ κ → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (hm : ∀ i (g : G i), m • g = 0) :
    UniformStrongInverse m k G ↔
      UniformStrongInverse m k (fun i => G (Sum.inl i)) ∧
        UniformStrongInverse m k (fun j => G (Sum.inr j)) := by
  rw [thm_family m k G hm, thm_family m k (fun i => G (Sum.inl i)) (fun i => hm (Sum.inl i)),
    thm_family m k (fun j => G (Sum.inr j)) (fun j => hm (Sum.inr j))]
  simp only [bddAbove_range_sum]
  by_cases hk : k ≤ 1
  · exact ⟨fun _ => ⟨Or.inl hk, Or.inl hk⟩, fun _ => Or.inl hk⟩
  rw [or_iff_right hk, or_iff_right hk, or_iff_right hk]
  constructor
  · intro h
    exact ⟨fun p hp hpm => ⟨(h p hp hpm).1.1, fun hlt => ((h p hp hpm).2 hlt).1⟩,
      fun p hp hpm => ⟨(h p hp hpm).1.2, fun hlt => ((h p hp hpm).2 hlt).2⟩⟩
  · rintro ⟨h1, h2⟩ p hp hpm
    exact ⟨⟨(h1 p hp hpm).1, (h2 p hp hpm).1⟩,
      fun hlt => ⟨(h1 p hp hpm).2 hlt, (h2 p hp hpm).2 hlt⟩⟩

theorem cor_low_order (k : ℕ) (hk : k ≤ 1) :
    (∀ (Γ : Type) [AddCommGroup Γ] [Countable Γ], (∃ m : ℕ, 0 < m ∧ ∀ g : Γ, m • g = 0) →
      AbramovProperty Γ k) ∧
    ∀ (m : ℕ) [NeZero m] {ι : Type} (G : ι → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Fintype (G i)], (∀ i (g : G i), m • g = 0) → UniformStrongInverse m k G := by
  refine ⟨?_, ?_⟩
  · intro Γ _ _ hΓ
    exact ((thm_abramov Γ hΓ k).1).2 (Or.inl hk)
  · intro m _ _ G _ _ hm
    exact (thm_family m k G hm).2 (Or.inl hk)

theorem cor_trivial_modulus (k : ℕ) :
    AbramovProperty (ℕ →₀ ZMod 1) k ∧
      UniformStrongInverse 1 k (fun G : TorsionGroup 1 => G.carrier) ∧
        UniformStrongInverse 1 k (fun n : ℕ => Fin n → ZMod 1) := by
  have h : IsAdmissibleOrder 1 k :=
    Or.inr ⟨squarefree_one, fun p hp hp1 => (hp.not_dvd_one hp1).elim⟩
  obtain ⟨h1, h2, h3⟩ := thm_torsion 1 k
  exact ⟨h1.2 h, h2.2 h, h3.2 h⟩

end P0066
