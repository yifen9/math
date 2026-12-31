module

public import P0065.Limits

public section

noncomputable section

namespace P0065

open B0176 B0183 Filter Topology IsLocalRing

universe u v w z

theorem index_ne_zero_of_isOpen {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (H : Subgroup G) (ho : IsOpen (H : Set G)) :
    H.index ≠ 0 := by
  have := H.quotient_finite_of_isOpen ho
  exact Subgroup.index_ne_zero_of_finite

theorem cor_open_denominator (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [CharP (ResidueField R) p] (G : Type v) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (H : Subgroup G)
    [CompactSpace H] (ho : IsOpen (H : Set G)) (hH : IsProPGroup p H) (X : Type w)
    (b : FreeProPBasis p H X) (F : Type z) [Group F] [Fintype F] (f : F →* G)
    (hf : Function.Injective f) :
    QuotientRankLimit (subgroupSum R f) (1 / (Fintype.card F : ℝ)) ∧
      Fintype.card F ∣ H.index ∧
      ∀ n : ℕ, (∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) (t : ℝ),
        QuotientRankLimit A t → ∃ m : ℕ, (n : ℝ) * t = m) → Fintype.card F ∣ n := by
  have : Nonempty (OpenNormalSubgroup G) := nonempty_openNormalSubgroup
  obtain ⟨hA, hF⟩ := (thm_R0473.{u, v, w, z}).2.2.2.2 p R G H ho hH X b
  obtain ⟨_, hev⟩ := hF F f hf
  have hl : QuotientRankLimit (subgroupSum R f) (1 / (Fintype.card F : ℝ)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ hU => hU.symm)
  obtain ⟨d, hd, _⟩ := hA (subgroupSum R f)
  have heq : (1 : ℝ) / Fintype.card F = d / H.index := limit_unique hl hd
  have hc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have he : (0 : ℝ) < H.index := by
    exact_mod_cast Nat.pos_of_ne_zero (index_ne_zero_of_isOpen H ho)
  rw [div_eq_div_iff hc.ne' he.ne', one_mul] at heq
  refine ⟨hl, Dvd.intro_left d (by exact_mod_cast heq.symm), fun n hn => ?_⟩
  obtain ⟨m, hm⟩ := hn (subgroupSum R f) _ hl
  have hnm : (n : ℝ) = m * Fintype.card F := by
    rw [← hm]
    field_simp
  exact Dvd.intro_left m (by exact_mod_cast hnm.symm)

theorem cor_open_gcd (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [CharP (ResidueField R) p] (G : Type v) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (H₁ H₂ : Subgroup G) [CompactSpace H₁] [CompactSpace H₂] (ho₁ : IsOpen (H₁ : Set G))
    (ho₂ : IsOpen (H₂ : Set G)) (hH₁ : IsProPGroup p H₁) (hH₂ : IsProPGroup p H₂)
    (X₁ X₂ : Type w) (b₁ : FreeProPBasis p H₁ X₁) (b₂ : FreeProPBasis p H₂ X₂) {a c : ℕ}
    (A : Mat (LocalizedGroupAlgebra G R) a c) :
    ∃ d : ℕ, QuotientRankLimit A ((d : ℝ) / Nat.gcd H₁.index H₂.index) := by
  have : Nonempty (OpenNormalSubgroup G) := nonempty_openNormalSubgroup
  obtain ⟨d₁, hl₁, _⟩ := (thm_R0473.{u, v, w, 0}).2.2.2.2 p R G H₁ ho₁ hH₁ X₁ b₁ |>.1 A
  obtain ⟨d₂, hl₂, _⟩ := (thm_R0473.{u, v, w, 0}).2.2.2.2 p R G H₂ ho₂ hH₂ X₂ b₂ |>.1 A
  have heq : (d₁ : ℝ) / H₁.index = d₂ / H₂.index := limit_unique hl₁ hl₂
  have he₁ : (H₁.index : ℝ) ≠ 0 := by exact_mod_cast index_ne_zero_of_isOpen H₁ ho₁
  have he₂ : (H₂.index : ℝ) ≠ 0 := by exact_mod_cast index_ne_zero_of_isOpen H₂ ho₂
  have hg : (Nat.gcd H₁.index H₂.index : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left _
      (Nat.pos_of_ne_zero (index_ne_zero_of_isOpen H₁ ho₁))).ne'
  have h₁ : (H₁.index : ℝ) * (d₁ / H₁.index) = d₁ := by field_simp
  have h₂ : (H₂.index : ℝ) * (d₁ / H₁.index) = d₂ := by rw [heq]; field_simp
  have hb : ((Nat.gcd H₁.index H₂.index : ℤ) : ℝ) =
      (H₁.index : ℝ) * Nat.gcdA H₁.index H₂.index + H₂.index * Nat.gcdB H₁.index H₂.index := by
    exact_mod_cast Nat.gcd_eq_gcd_ab H₁.index H₂.index
  let k : ℤ := Nat.gcdA H₁.index H₂.index * d₁ + Nat.gcdB H₁.index H₂.index * d₂
  have hk : (Nat.gcd H₁.index H₂.index : ℝ) * (d₁ / H₁.index) = k := by
    push_cast [k] at hb ⊢
    rw [hb]
    linear_combination (Nat.gcdA H₁.index H₂.index : ℝ) * h₁ +
      (Nat.gcdB H₁.index H₂.index : ℝ) * h₂
  have hk₀ : 0 ≤ k := by
    have : (0 : ℝ) ≤ k := by rw [← hk]; positivity
    exact_mod_cast this
  refine ⟨k.toNat, ?_⟩
  have hd : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk₀
  have ht : ((k.toNat : ℕ) : ℝ) / Nat.gcd H₁.index H₂.index = d₁ / H₁.index := by
    rw [hd, ← hk]
    field_simp
  rw [ht]
  exact hl₁

end P0065
