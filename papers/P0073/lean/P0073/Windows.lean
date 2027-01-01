module

public import P0073.Theorems

@[expose] public noncomputable section

namespace P0073

open B0194 B0194.Statements Filter Topology

universe u v w

theorem cor_varying_windows {G I : Type u} [Group G] (P : FiniteQuotientFamily G I)
    (ω : Ultrafilter I) (E : Type v) [DivisionRing E] (h : P.Growing ω) :
    ∃ r : SylvesterRank (MonoidAlgebra E G),
      (∀ (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n),
        Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) ω
          (𝓝 (r.rank A))) ∧
      ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
        ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
          ∀ (m n : ℕ) (A : Mat (MonoidAlgebra E H) m n)
            (C : I → Type w) [∀ i, Group (C i)] [∀ i, Fintype (C i)]
            (t : ∀ i, Multiplicative ℤ →* C i),
            Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain
              (((P.π i).comp H.subtype).prod ((t i).comp χ))))) ω
              (𝓝 (r.rank (A.map (MonoidAlgebra.mapDomain H.subtype)))) :=
  P.exists_cyclic_rank_limit ω E h

theorem cor_uniform_coefficient {G I : Type u} [Group G] (P : FiniteQuotientFamily G I)
    {l : Filter I} (h : P.Growing l) (T : Finset G) (ht : T.Nonempty) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ i in l, ∃ g ∈ T, ∀ (E : Type v) [DivisionRing E] (m n : ℕ) (a : G → Mat E m n),
      (rowRank (a g) : ℝ) ≤
        (1 + δ) * regularRank ((groupMatrix a T).map (MonoidAlgebra.mapDomain (P.π i))) :=
  P.eventually_coefficient_le h T ht δ hd

theorem cor_scalar_limit {E : Type v} [DivisionRing E] {G I : Type u} [Group G]
    (P : FiniteQuotientFamily G I) {l : Filter I} (h : P.Growing l) (x : MonoidAlgebra E G)
    (hx : x ≠ 0) :
    Tendsto (fun i => regularRank
      (Matrix.of fun (_ _ : Fin 1) => MonoidAlgebra.mapDomain (P.π i) x)) l (𝓝 1) :=
  P.scalar_limit h x hx

theorem regularRank_le_height {E Q : Type*} [DivisionRing E] [Group Q] [Fintype Q] {m n : ℕ}
    (A : Mat (MonoidAlgebra E Q) m n) : regularRank A ≤ m := by
  have h : rowRank (fun (p : Fin m × Q) (q : Fin n × Q) => (A p.1 q.1).coeff (p.2 * q.2⁻¹)) ≤
      m * Fintype.card Q := by
    have h0 := finrank_range_le_card (R := E)
      (fun (p : Fin m × Q) (q : Fin n × Q) => (A p.1 q.1).coeff (p.2 * q.2⁻¹))
    rw [Fintype.card_prod, Fintype.card_fin] at h0
    exact h0
  unfold regularRank
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card Q)]
  exact_mod_cast h

theorem regularRank_twist_error_min {H Q C E : Type*} [Group H] [Group Q] [Fintype Q] [Group C]
    [Fintype C] [DivisionRing E] {m n : ℕ} (A : Mat (MonoidAlgebra E H) m n) (q : H →* Q)
    (χ : H →* Multiplicative ℤ) (t : Multiplicative ℤ →* C) {δ : ℝ} (hd : 0 < δ)
    (h : HasLocalHeight q χ (inverseSupport A) δ) :
    |regularRank (A.map (MonoidAlgebra.mapDomain (q.prod (t.comp χ)))) -
      regularRank (A.map (MonoidAlgebra.mapDomain q))| ≤ δ / (1 + δ) * min (m : ℝ) n := by
  obtain ⟨hl, hu⟩ := regularRank_twist_bounds A q χ t δ h
  have h1 : regularRank (A.map (MonoidAlgebra.mapDomain q)) ≤ min (m : ℝ) n :=
    le_min (regularRank_le_height _) (regularRank_le _)
  have h2 : regularRank (A.map (MonoidAlgebra.mapDomain (q.prod (t.comp χ)))) ≤
      min (m : ℝ) n :=
    le_min (regularRank_le_height _) (regularRank_le _)
  have hp : 0 < 1 + δ := by linarith
  have k1 : (regularRank (A.map (MonoidAlgebra.mapDomain (q.prod (t.comp χ)))) -
      regularRank (A.map (MonoidAlgebra.mapDomain q))) * (1 + δ) ≤ δ * min (m : ℝ) n := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hd.le]
  have k2 : (regularRank (A.map (MonoidAlgebra.mapDomain q)) -
      regularRank (A.map (MonoidAlgebra.mapDomain (q.prod (t.comp χ))))) * (1 + δ) ≤
        δ * min (m : ℝ) n := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]
  rw [abs_le, div_mul_eq_mul_div]
  exact ⟨by linarith [(le_div_iff₀ hp).mpr k2], (le_div_iff₀ hp).mpr k1⟩

theorem rank_toeplitzSection_mul_min {U : Type*} [Ring U] (p : SylvesterRank U) (x y : ℤ → U)
    (a b : ℕ) (hx : ∀ i : ℤ, i < -(a : ℤ) → x i = 0) (hy : ∀ i : ℤ, i < -(b : ℤ) → y i = 0)
    (n : ℕ) :
    p.rank (toeplitzSection (laurentProduct x y a b) n -
      toeplitzSection x n * toeplitzSection y n) ≤ min (n : ℝ) ((a : ℝ) + b) :=
  le_min (p.rank_le_width _) (rank_toeplitzSection_mul p x y a b hx hy n)

end P0073
