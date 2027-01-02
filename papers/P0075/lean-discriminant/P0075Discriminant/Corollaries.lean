module

public import P0075Discriminant.Theorems
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

noncomputable section

namespace P0075Discriminant

open B0198.Arithmetic B0198.Twists B0200 NumberField Filter Topology

theorem prop_central_order (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) {F : Type} [Field F] [NumberField F] (E : WeierstrassCurve F)
    [E.IsElliptic] :
    ∀ a : SquareClass F, (∃ Λ, IsHasseWeilLFunction (quadraticTwist E a) Λ) ∧
      (∀ Λ, IsHasseWeilLFunction (quadraticTwist E a) Λ →
        analyticOrderAt Λ 1 = rank (quadraticTwist E a)) ∧
      analyticRank (quadraticTwist E a) = rank (quadraticTwist E a) := by
  intro a
  have := isElliptic_quadraticTwist E a
  have hc := hE.centralOrder F (quadraticTwist E a)
  exact ⟨hc.1, hc.2, analyticRank_eq_rank 𝒜 w hE E a⟩

open scoped Classical

variable {F : Type} [Field F] [NumberField F] {S : Finset (PrimeIdeal F)}

def flipAt (v : InfinitePlace F) (ξ : LocalClasses S) : LocalClasses S :=
  (ξ.1, Function.update ξ.2 v (ξ.2 v * QuotientGroup.mk (-1)))

theorem flipAt_flipAt (v : InfinitePlace F) (ξ : LocalClasses S) :
    flipAt v (flipAt v ξ) = ξ := by
  refine Prod.ext rfl (funext fun u => ?_)
  by_cases hu : u = v
  · subst hu
    simp only [flipAt, Function.update_self]
    exact mul_mul_neg_one _
  · simp only [flipAt, Function.update_of_ne hu]

theorem signAt_flipAt_of_const (w : RootNumbers) (E : WeierstrassCurve F)
    {v : InfinitePlace F} (hv : v.IsReal)
    (harch : ∀ ξ ξ', w.infinite F E v ξ = w.infinite F E v ξ') (ξ : LocalClasses S) :
    signAt w E S (flipAt v ξ) = -signAt w E S ξ := by
  unfold signAt flipAt
  dsimp only
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase Finset.univ
      (fun u => w.infinite F E u (ξ.2 u) * localSign (ξ.2 u)) (Finset.mem_univ v)]
  have hrest : ∏ u ∈ Finset.univ.erase v, w.infinite F E u
      (Function.update ξ.2 v (ξ.2 v * QuotientGroup.mk (-1)) u) *
        localSign (Function.update ξ.2 v (ξ.2 v * QuotientGroup.mk (-1)) u) =
      ∏ u ∈ Finset.univ.erase v, w.infinite F E u (ξ.2 u) * localSign (ξ.2 u) :=
    Finset.prod_congr rfl fun u hu => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  rw [hrest, Function.update_self, harch (ξ.2 v * QuotientGroup.mk (-1)) (ξ.2 v),
    localSign_mul_neg_one hv]
  simp only [mul_neg, neg_mul]

theorem half_signs_of_const (w : RootNumbers) (E : WeierstrassCurve F)
    (Ω : Set (LocalClasses S)) (v : InfinitePlace F) (hv : v.IsReal)
    (harch : ∀ ξ ξ', w.infinite F E v ξ = w.infinite F E v ξ') (hΩ : Ω.Nonempty)
    (hfree : FreeAt Ω v) :
    localProbability S Ω (fun ξ => signAt w E S ξ = -1) = 1 / 2 := by
  have : Finite (LocalClasses S) := finiteLocalClasses F S
  set A := Ω ∩ {ξ | signAt w E S ξ = -1}
  set B := Ω ∩ {ξ | signAt w E S ξ = 1}
  have hmem (ξ : LocalClasses S) (h : ξ ∈ Ω) : flipAt v ξ ∈ Ω :=
    hfree ξ h _ rfl fun u hu => Function.update_of_ne hu _ _
  have hAB : Set.BijOn (flipAt v) A B := by
    refine ⟨fun ξ hξ => ⟨hmem ξ hξ.1, ?_⟩, fun ξ _ η _ h => ?_, fun η hη => ?_⟩
    · change signAt w E S (flipAt v ξ) = 1
      rw [signAt_flipAt_of_const w E hv harch, hξ.2]
      rfl
    · rw [← flipAt_flipAt v ξ, h, flipAt_flipAt]
    · refine ⟨flipAt v η, ⟨hmem η hη.1, ?_⟩, flipAt_flipAt v η⟩
      change signAt w E S (flipAt v η) = -1
      rw [signAt_flipAt_of_const w E hv harch, hη.2]
  have hsum : ∑ᶠ ξ ∈ A, localWeight S ξ = ∑ᶠ ξ ∈ B, localWeight S ξ :=
    finsum_mem_eq_of_bijOn _ hAB fun _ _ => rfl
  have hunion : Ω = A ∪ B := by
    ext ξ
    constructor
    · intro h
      rcases Int.units_eq_one_or (signAt w E S ξ) with h1 | h1
      · exact Or.inr ⟨h, h1⟩
      · exact Or.inl ⟨h, h1⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro ξ ⟨-, h1⟩ ⟨-, h2⟩
    have h : (-1 : ℤˣ) = 1 := (h1 : signAt w E S ξ = -1).symm.trans h2
    exact absurd h (by decide)
  have htot : ∑ᶠ ξ ∈ Ω, localWeight S ξ =
      ∑ᶠ ξ ∈ A, localWeight S ξ + ∑ᶠ ξ ∈ B, localWeight S ξ := by
    rw [hunion, finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _)]
  obtain ⟨ξ₀, h₀⟩ := hΩ
  have hpos : 0 < ∑ᶠ ξ ∈ Ω, localWeight S ξ := by
    have he : Ω = insert ξ₀ (Ω \ {ξ₀}) := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h₀]
    rw [he, finsum_mem_insert _ (show ξ₀ ∉ Ω \ {ξ₀} from fun h => h.2 rfl) (Set.toFinite _)]
    have hnn : 0 ≤ ∑ᶠ ξ ∈ Ω \ {ξ₀}, localWeight S ξ :=
      finsum_nonneg fun ξ => finsum_nonneg fun _ => (localWeight_pos S ξ).le
    linarith [localWeight_pos S ξ₀]
  unfold localProbability
  change (∑ᶠ ξ ∈ A, localWeight S ξ) / (∑ᶠ ξ ∈ Ω, localWeight S ξ) = 1 / 2
  rw [htot, ← hsum] at hpos
  rw [htot, ← hsum, div_eq_iff (by linarith)]
  ring

theorem cor_goldfeld_first_moment_constancy (𝒜 : RealizationClass) (w : RootNumbers)
    (hE : ExternalTheorems 𝒜 w) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (harch : ∀ ξ ξ', w.infinite ℚ E Rat.infinitePlace ξ = w.infinite ℚ E Rat.infinitePlace ξ') :
    Tendsto (fun X =>
      (∑ᶠ a ∈ sampleBy (fun a : SquareClass ℚ => (discr (quadraticExtension a)).natAbs)
          {a : SquareClass ℚ | a ≠ 1} X, ((analyticRank (quadraticTwist E a)).toNat : ℝ)) /
        ((Nat.card (sampleBy (fun a : SquareClass ℚ => (discr (quadraticExtension a)).natAbs)
          {a : SquareClass ℚ | a ≠ 1} X) : ℝ) / 2)) atTop (𝓝 1) ∧
    Tendsto (massBy (fun a : SquareClass ℚ => (discr (quadraticExtension a)).natAbs)
      {a : SquareClass ℚ | a ≠ 1} fun a => rank (quadraticTwist E a) = 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (massBy (fun a : SquareClass ℚ => (discr (quadraticExtension a)).natAbs)
      {a : SquareClass ℚ | a ≠ 1} fun a => rank (quadraticTwist E a) = 1) atTop (𝓝 (1 / 2)) := by
  obtain ⟨S, hS⟩ := exists_covers E
  have hΩ : (Set.univ : Set (LocalClasses S)).Nonempty := ⟨1, Set.mem_univ _⟩
  have hfree : FreeAt (Set.univ : Set (LocalClasses S)) Rat.infinitePlace :=
    fun _ _ _ _ _ => Set.mem_univ _
  have hρ := half_signs_of_const w E Set.univ Rat.infinitePlace Rat.isReal_infinitePlace harch
    hΩ hfree
  have hU : localFamily S (Set.univ : Set (LocalClasses S)) \ {1} =
      {a : SquareClass ℚ | a ≠ 1} := by
    ext a
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨Set.mem_univ _, h⟩⟩
  have key := cor_rank_law_absolute 𝒜 w hE ℚ E S Set.univ hS hΩ
  dsimp only at key
  rw [hU, hρ] at key
  obtain ⟨-, -, h3, h4, h5, -⟩ := key
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h4
  refine ⟨?_, h4, h5⟩
  have hm := ((h3 1 one_pos).2).const_mul 2
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hm
  refine hm.congr fun X => ?_
  simp only [momentBy, averageBy, pow_one]
  ring

end P0075Discriminant
