module

public import P0065.Theorems

public section

noncomputable section

namespace P0065

open B0176 B0183 B0183.MatrixRepresentation Filter Topology IsLocalRing

universe u v w z

theorem exists_not_pow_dvd {R : Type w} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {x : R} (hx : x ≠ 0) : ∃ h : ℕ, ¬π ^ h ∣ x := by
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
  refine ⟨n + 1, fun ⟨y, hy⟩ => hπ.not_isUnit ?_⟩
  have h0 : π ^ n ≠ 0 := pow_ne_zero _ hπ.ne_zero
  have he : (u : R) = π * y := mul_right_cancel₀ h0 (by rw [← hu, hy]; ring)
  exact isUnit_of_dvd_unit ⟨y, he⟩ u.isUnit

theorem cor_representation_transfer {S : Type u} [Ring S] {T : Type v} [Ring T] (θ : S →+* T)
    (hθ : Function.Surjective θ) (s : S) (hs : ∀ x, θ x = 0 → s ∣ x) {R : Type w} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) {I : Type z}
    (l : Filter I) [l.NeBot] (m : I → ℕ) (hm : ∀ i, 0 < m i)
    (φ : ∀ i, S →+* Matrix (Fin (m i)) (Fin (m i)) R) (hφ : ∀ i, φ i s = π • 1)
    (ψ : ∀ i, T →+* Matrix (Fin (m i)) (Fin (m i)) (ResidueField R))
    (hψ : ∀ i x, (φ i x).map (residue R) = ψ i (θ x))
    (hconv : ∀ {a c : ℕ} (Y : Mat T a c),
      Tendsto (fun i => ((evaluate (ψ i) Y).rank : ℝ) / m i) l (𝓝 (innerRank Y)))
    {a c : ℕ} (F : Mat S a c) :
    ∃ d : ℕ, Tendsto (fun i =>
        (((evaluate (φ i) F).map (algebraMap R (FractionRing R))).rank : ℝ) / m i) l (𝓝 d) ∧
      IsLUB (Set.range fun i =>
        (((evaluate (φ i) F).map (algebraMap R (FractionRing R))).rank : ℝ) / m i) d := by
  classical
  let ι := algebraMap R (FractionRing R)
  let f : I → ℝ := fun i => (((evaluate (φ i) F).map ι).rank : ℝ) / m i
  have hpos : ∀ i, (0 : ℝ) < m i := fun i => by exact_mod_cast hm i
  have hf0 : ∀ i, 0 ≤ f i := fun i => div_nonneg (Nat.cast_nonneg _) (hpos i).le
  have hfa : ∀ i, f i ≤ a := by
    intro i
    change (((evaluate (φ i) F).map ι).rank : ℝ) / m i ≤ a
    rw [div_le_iff₀ (hpos i)]
    have h := Matrix.rank_le_card_height ((evaluate (φ i) F).map ι)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact_mod_cast h
  have hι : ι π ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)
  have key : ∀ (k : ℕ) (i₀ : I), (k : ℝ) < f i₀ → ∀ y : ℝ, y < k + 1 →
      ∀ᶠ i in l, y < f i := by
    intro k i₀ hk y hy
    have hr : k * m i₀ < ((evaluate (φ i₀) F).map ι).rank := by
      have h := (lt_div_iff₀ (hpos i₀)).mp hk
      exact_mod_cast h
    obtain ⟨r, r', hdet⟩ := exists_det_submatrix_ne_zero ((evaluate (φ i₀) F).map ι)
      (k := k * m i₀ + 1) hr
    have hdet' : ((evaluate (φ i₀) F).submatrix r r').det ≠ 0 := by
      intro h0
      apply hdet
      have h := RingHom.map_det ι ((evaluate (φ i₀) F).submatrix r r')
      rw [h0, map_zero] at h
      exact h.symm
    obtain ⟨h, hh⟩ := exists_not_pow_dvd hπ hdet'
    obtain ⟨d', B, hB, hBF⟩ := exists_rank_lift.{u, v, w, 0, 0} θ hθ s hs (φ i₀) (hφ i₀)
      hπ.ne_zero h k F r r' (by rw [Fintype.card_fin, Fintype.card_fin]; omega) hh
    have hlt : y + d' < innerRank (B.map θ) := by
      have h := Nat.succ_le_of_lt hB
      have h' : (k : ℝ) + d' + 1 ≤ innerRank (B.map θ) := by exact_mod_cast h
      linarith
    filter_upwards [(hconv (B.map θ)).eventually (lt_mem_nhds hlt)] with i hi
    have h₁ : (evaluate (ψ i) (B.map θ)).rank ≤ ((evaluate (φ i) B).map ι).rank := by
      have he : evaluate (ψ i) (B.map θ) = (evaluate (φ i) B).map (residue R) := by
        ext x y
        simp [evaluate, ← hψ]
      rw [he]
      exact rank_map_le_of_injective (residue R) ι (IsFractionRing.injective R _) _
    have hu : (ι.mapMatrix.comp (φ i)) s = ι π • (1 : Matrix (Fin (m i)) (Fin (m i)) _) := by
      rw [RingHom.comp_apply, hφ i]
      ext x y
      by_cases hxy : x = y <;> simp [hxy]
    have h₂ := hBF (ι.mapMatrix.comp (φ i)) (ι π) hu hι
    have e₁ : evaluate (ι.mapMatrix.comp (φ i)) B = (evaluate (φ i) B).map ι :=
      Matrix.ext fun _ _ => rfl
    have e₂ : evaluate (ι.mapMatrix.comp (φ i)) F = (evaluate (φ i) F).map ι :=
      Matrix.ext fun _ _ => rfl
    rw [e₁, e₂, Fintype.card_fin] at h₂
    have h₃ : ((evaluate (ψ i) (B.map θ)).rank : ℝ) ≤
        ((evaluate (φ i) F).map ι).rank + d' * m i := by
      exact_mod_cast h₁.trans h₂
    rw [lt_div_iff₀ (hpos i)] at hi
    change y < (((evaluate (φ i) F).map ι).rank : ℝ) / m i
    rw [lt_div_iff₀ (hpos i)]
    linarith
  have hex : ∃ n : ℕ, ∀ i, f i ≤ n := ⟨a, hfa⟩
  have hub := Nat.find_spec hex
  have hlow : ∀ y : ℝ, y < Nat.find hex → ∀ᶠ i in l, y < f i := by
    intro y hy
    rcases hn : Nat.find hex with _ | n
    · rw [hn, Nat.cast_zero] at hy
      exact Eventually.of_forall fun i => lt_of_lt_of_le hy (hf0 i)
    · have hmin := Nat.find_min hex (show n < Nat.find hex by omega)
      push Not at hmin
      obtain ⟨i₀, hi₀⟩ := hmin
      rw [hn] at hy
      push_cast at hy
      exact key n i₀ hi₀ y hy
  have ht : Tendsto f l (𝓝 (Nat.find hex)) :=
    tendsto_order.2 ⟨hlow, fun y hy => Eventually.of_forall fun i => lt_of_le_of_lt (hub i) hy⟩
  refine ⟨Nat.find hex, ht, ⟨?_, fun z hz => le_of_tendsto' ht fun i => hz ⟨i, rfl⟩⟩⟩
  rintro _ ⟨i, rfl⟩
  exact hub i

end P0065
