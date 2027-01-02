module

public import P0076.Theorems

public section

namespace P0076

open B0199 B0199.Cyclic B0198.Arithmetic B0198.Twists NumberField Filter Topology

theorem idempotent_eq_one {p n : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (ρ : Representation ℚ_[p] G (SpaceP p n)) (Z : Module.End ℚ_[p] (SpaceP p n))
    (hsimp : ∀ W : Submodule ℚ_[p] (SpaceP p n), (∀ g, ∀ x ∈ W, ρ g x ∈ W) →
      (∀ x ∈ W, Z x ∈ W) → W = ⊥ ∨ W = ⊤)
    (e : SpaceP p n →ₗ[ℚ_[p]] SpaceP p n) (he1 : ∀ g x, e (ρ g x) = ρ g (e x))
    (he2 : ∀ x, e (Z x) = Z (e x)) (he3 : e * e = e) (he4 : e ≠ 0) : e = 1 := by
  rcases hsimp (LinearMap.range e)
      (fun g x hx => by
        obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
        exact LinearMap.mem_range.mpr ⟨ρ g y, he1 g y⟩)
      (fun x hx => by
        obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
        exact LinearMap.mem_range.mpr ⟨Z y, he2 y⟩) with h | h
  · exact absurd (LinearMap.range_eq_bot.mp h) he4
  · refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.mp h x
    rw [one_apply_eq_self, ← mul_apply_eq_comp, he3]

theorem generating_iff_of_simple {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsAlgClosure F L] {n : ℕ}
    (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n)) (Z : Module.End ℚ_[p] (SpaceP p n))
    (S : Finset (PrimeIdeal F)) (C : LocalConditionsP p L ρ Z) (hn : n ≠ 0)
    (hsimp : ∀ W : Submodule ℚ_[p] (SpaceP p n), (∀ g, ∀ x ∈ W, ρ g x ∈ W) →
      (∀ x ∈ W, Z x ∈ W) → W = ⊥ ∨ W = ⊤) (χ : PChar p F L) :
    IsGeneratingP p L ρ Z S C χ ↔ selmerP p L ρ Z S C χ ≠ ⊥ := by
  constructor
  · rintro ⟨u, hu, hne⟩ hbot
    rw [hbot, Submodule.mem_bot, mk_eq_zero_iffP] at hu
    have h1 : (1 : Module.End ℚ_[p] (SpaceP p n)) ≠ 0 := by
      have : NeZero n := ⟨hn⟩
      intro h0
      obtain ⟨x, hx⟩ := exists_ne (0 : SpaceP p n)
      exact hx (by simpa using LinearMap.congr_fun h0 x)
    obtain ⟨x, hx⟩ := hu
    exact hne 1 (fun _ _ => rfl) (fun _ => rfl) (one_mul 1) h1
      ⟨x, fun g => by rw [one_apply_eq_self]; exact hx g⟩
  · intro hne
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (p := _) c
    refine ⟨u, hc, fun e he1 he2 he3 he4 hx => hc0 ?_⟩
    rw [idempotent_eq_one ρ Z hsimp e he1 he2 he3 he4] at hx
    rw [mk_eq_zero_iffP]
    obtain ⟨x, hx⟩ := hx
    exact ⟨x, fun g => by simpa only [one_apply_eq_self] using hx g⟩

open scoped Classical in
theorem cor_generating_count (hB : BrauerInjectivityP) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hcore : CoreInputs p) (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (n : ℕ) (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n))
    (h1 : Continuous (fun x : Gal(L/F) × SpaceP p n => ρ x.1 x.2))
    (h2 : ∀ g, Z * ρ g = ρ g * Z) (h3 : Polynomial.aeval Z (Polynomial.cyclotomic p ℚ_[p]) = 0)
    (h4 : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) (h5 : SemisimpleP p ρ Z)
    (h6 : UnramifiedOutsideP p L ρ S) (h7 : NoRootFrobenius p L ρ Z S) (h8 : StableP p L ρ Z C)
    (h9 : β ≠ 0) (h10 : (∀ x y, β x y = β y x) ∨ ∀ x y, β x y = -β y x)
    (h11 : ∀ x y, β (Z x) (Z y) = β x y) (h12 : IsCyclotomicP p L ρ β)
    (h13 : IsotropicP p L ρ Z S C β) :
    Tendsto (fun H => ({χ | χ ∈ charSample p L S H ∧ IsGeneratingP p L ρ Z S C χ}.ncard : ℝ) /
      scale p F L H) atTop (𝓝 0) ∧
    ((∀ W : Submodule ℚ_[p] (SpaceP p n), (∀ g, ∀ x ∈ W, ρ g x ∈ W) → (∀ x ∈ W, Z x ∈ W) →
        W = ⊥ ∨ W = ⊤) →
      (∀ χ, IsGeneratingP p L ρ Z S C χ ↔ selmerP p L ρ Z S C χ ≠ ⊥) ∧
      Tendsto (fun H => ({χ | χ ∈ charSample p L S H ∧ selmerP p L ρ Z S C χ ≠ ⊥}.ncard : ℝ) /
        scale p F L H) atTop (𝓝 0) ∧
      ∀ h : ℕ, Tendsto (fun H => (∑ᶠ χ ∈ charSample p L S H,
        if selmerP p L ρ Z S C χ ≠ ⊥ then (1 + (selmerRankP p L ρ Z S C χ : ℝ)) ^ h else 0) /
          scale p F L H) atTop (𝓝 0)) := by
  obtain ⟨-, hfin, hmom, -, -⟩ := thm_generating_classes hB p hp2 hcore F L n ρ Z S C β h1 h2 h3
    h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have hcount : Tendsto (fun H => ({χ | χ ∈ charSample p L S H ∧
      IsGeneratingP p L ρ Z S C χ}.ncard : ℝ) / scale p F L H) atTop (𝓝 0) := by
    have hz := hmom 0
    simp only [pow_zero] at hz
    refine hz.congr fun H => ?_
    rw [finsum_mem_indicator (hfin H)]
  have hn : n ≠ 0 := by
    rintro rfl
    exact h9 (LinearMap.ext fun x => LinearMap.ext fun y => by
      simp only [Subsingleton.elim x 0, LinearMap.map_zero₂, LinearMap.zero_apply])
  refine ⟨hcount, fun hsimp => ?_⟩
  have hiff := fun χ => generating_iff_of_simple ρ Z S C hn hsimp χ
  have hset : ∀ H, {χ | χ ∈ charSample p L S H ∧ IsGeneratingP p L ρ Z S C χ} =
      {χ | χ ∈ charSample p L S H ∧ selmerP p L ρ Z S C χ ≠ ⊥} := fun H =>
    Set.ext fun χ => and_congr_right fun _ => hiff χ
  refine ⟨hiff, hcount.congr fun H => by rw [hset H], fun h => (hmom h).congr fun H => ?_⟩
  congr 1
  exact finsum_mem_congr rfl fun χ _ => if_congr (hiff χ) rfl rfl

end P0076
