module

public import P0027.Theorems
public import Mathlib.RingTheory.FiniteType

@[expose] public section

namespace P0027

open B0062 B0062.Statements GroupApproximation GroupApproximation.ElementaryPadding

universe u

abbrev PGroup (K : Type) [CommRing K] : Type := EL 4 (MonoidAlgebra K V)

theorem isSofic_of_injective {H G : Type*} [Group H] [Group G] (j : H →* G)
    (hj : Function.Injective j) (hG : IsSofic G) : IsSofic H := by
  classical
  intro F ε hε
  obtain ⟨m, σ, hm, h1, hmul, hfix⟩ := hG (F.image j) ε hε
  refine ⟨m, fun g => σ (j g), hm, ?_, ?_, ?_⟩
  · show σ (j 1) = 1
    rw [map_one, h1]
  · intro g hg h hh
    have := hmul (j g) (Finset.mem_image_of_mem j hg) (j h) (Finset.mem_image_of_mem j hh)
    simpa only [map_mul] using this
  · intro g hg hg1
    exact hfix (j g) (Finset.mem_image_of_mem j hg) (fun h1 => hg1 (hj (by rw [h1, map_one])))

theorem isLinearSofic_of_injective {H G : Type*} [Group H] [Group G] {k : Type*} [Field k]
    (j : H →* G) (hj : Function.Injective j) (hG : IsLinearSofic k G) : IsLinearSofic k H := by
  classical
  obtain ⟨c, hc, h⟩ := hG
  refine ⟨fun g => c (j g), fun g hg => hc (j g) (fun h1 => hg (hj (by rw [h1, map_one]))), ?_⟩
  intro F ε hε
  obtain ⟨n, θ, hn, h1, hmul, hsep⟩ := h (F.image j) ε hε
  refine ⟨n, fun g => θ (j g), hn, ?_, ?_, ?_⟩
  · show θ (j 1) = 1
    rw [map_one, h1]
  · intro g hg h hh
    have := hmul (j g) (Finset.mem_image_of_mem j hg) (j h) (Finset.mem_image_of_mem j hh)
    simpa only [map_mul] using this
  · intro g hg hg1
    exact hsep (j g) (Finset.mem_image_of_mem j hg) (fun h1 => hg1 (hj (by rw [h1, map_one])))

theorem elementaryPad_injective {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Ring R] (e : ι ↪ κ) : Function.Injective (elementaryPad (R := R) e) := by
  intro g h hgh
  apply Subtype.ext
  apply Units.ext
  ext i j
  have key := congrArg (fun x : elementaryGroup κ R =>
    ((x : (Matrix κ κ R)ˣ) : Matrix κ κ R) (e i) (e j)) hgh
  have hx : ∀ x : elementaryGroup ι R,
      (((elementaryPad e x : elementaryGroup κ R) : (Matrix κ κ R)ˣ) : Matrix κ κ R) =
        padHom e (((x : (Matrix ι ι R)ˣ)) : Matrix ι ι R) := fun _ => rfl
  simp only [hx, padHom_apply_emb] at key
  exact key

theorem countable_PGroup (K : Type) [CommRing K] [Countable K] : Countable (PGroup K) := by
  have := countable_GL (MonoidAlgebra K V) 4
  infer_instance

theorem infinite_PGroup (K : Type) [CommRing K] [Nontrivial K] : Infinite (PGroup K) := by
  show Infinite (EL 4 (MonoidAlgebra K V))
  rw [EL_eq_elementaryGroup]
  exact Infinite.of_injective (fun g : Gam K => (g : EL4 K)) Subtype.val_injective

theorem isFinitelyGeneratedRing_finite (K : Type*) [CommRing K] [Finite K] (G : Type*) [Group G]
    (h : Group.FG G) : IsFinitelyGeneratedRing (MonoidAlgebra K G) := by
  have : Monoid.FG G := Group.fg_iff_monoid_fg.mp h
  rw [isFinitelyGeneratedRing_iff_finiteType_int]
  have h1 : Algebra.FiniteType ℤ K := inferInstance
  have h2 : Algebra.FiniteType K (MonoidAlgebra K G) := MonoidAlgebra.finiteType_of_fg
  convert h1.trans h2
  exact Subsingleton.elim _ _

theorem cor_local_complex : Countable (PGroup ℤ) ∧ Group.FG (PGroup ℤ) ∧
    HasPropertyT (PGroup ℤ) ∧ ¬ IsSofic (PGroup ℤ) ∧
    ∃ δ : PGroup ℤ → ℝ, (∀ g, 0 ≤ δ g ∧ δ g ≤ 1) ∧ (∀ g, δ g = 0 ↔ g = 1) ∧
      ∀ (E : Finset (PGroup ℤ)) (ε : ℝ), 0 < ε →
        ∃ (n : ℕ) (φ : E → GL (Fin n) ℂ), 0 < n ∧
          (∀ g h k : E, (k : PGroup ℤ) = g * h →
            (((φ k : Matrix (Fin n) (Fin n) ℂ) -
              (φ g : Matrix (Fin n) (Fin n) ℂ) * (φ h : Matrix (Fin n) (Fin n) ℂ)).rank : ℝ) / n <
                ε) ∧
          ∀ g : E, δ g - ε < (((φ g : Matrix (Fin n) (Fin n) ℂ) - 1).rank : ℝ) / n := by
  classical
  obtain ⟨-, -, hfg, hT, hlin, hns⟩ := B0062.R0131.{0}
  refine ⟨countable_PGroup ℤ, hfg, hT, hns, ?_⟩
  obtain ⟨c, hc, hmod⟩ := hlin ℂ
  obtain ⟨δ, hδ⟩ : ∃ δ : PGroup ℤ → ℝ, ∀ g, δ g = if g = 1 then 0 else min 1 (c g) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨δ, fun g => ?_, fun g => ?_, fun E ε hε => ?_⟩
  · rw [hδ]
    split_ifs with h
    · exact ⟨le_refl 0, zero_le_one⟩
    · exact ⟨le_min zero_le_one (hc g h).le, min_le_left _ _⟩
  · rw [hδ]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h0 => absurd h0 (lt_min one_pos (hc g h)).ne', fun h1 => absurd h1 h⟩
  obtain ⟨n, θ, hn, -, hmul, hsep⟩ := hmod E (ε / 2) (half_pos hε)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlt : ε / 2 * n < ε * n := mul_lt_mul_of_pos_right (half_lt_self hε) hnR
  refine ⟨n, fun g => θ g, hn, fun g h k hk => ?_, fun g => ?_⟩
  · have h1 := hmul g g.2 h h.2
    rw [← hk] at h1
    exact (div_lt_iff₀ hnR).mpr (lt_of_le_of_lt h1 hlt)
  · rw [hδ]
    split_ifs with hg
    · exact lt_of_lt_of_le (by linarith) (div_nonneg (Nat.cast_nonneg _) hnR.le)
    · have h2 := (le_div_iff₀ hnR).mpr (hsep g g.2 hg)
      calc min 1 (c g) - ε < min 1 (c g) := by linarith
        _ ≤ c g := min_le_right _ _
        _ ≤ _ := h2

theorem cor_field (k : Type u) [Field k] : ∃ (G : Type) (_ : Group G), Countable G ∧
    Infinite G ∧ Group.FG G ∧ HasPropertyT G ∧ IsLinearSofic k G ∧ ¬ IsSofic G := by
  rcases CharP.char_is_prime_or_zero (R := k) (ringChar k) with hp | hp
  · have : Fact (ringChar k).Prime := ⟨hp⟩
    have : NeZero (ringChar k) := ⟨hp.ne_zero⟩
    obtain ⟨h1, h2, h3, h4⟩ := B0062.R0132.{u} (ringChar k) hp
    exact ⟨PGroup (ZMod (ringChar k)), inferInstance, countable_PGroup _, infinite_PGroup _,
      h1, h2, h3 k, h4⟩
  · have : CharP k 0 := by
      rw [← hp]
      infer_instance
    have : CharZero k := CharP.charP_to_charZero (R := k)
    obtain ⟨-, -, h1, h2, h3, h4⟩ := B0062.R0131.{u}
    exact ⟨PGroup ℤ, inferInstance, countable_PGroup ℤ, infinite_PGroup ℤ, h1, h2, h3 k, h4⟩

theorem cor_coefficients {K : Type} [CommRing K] [Nontrivial K] [Countable K]
    (hU : IsFinitelyGeneratedRing (MonoidAlgebra K U))
    (hV : IsFinitelyGeneratedRing (MonoidAlgebra K V)) (k : Type u) [Field k] (f : K →+* k)
    (hf : Function.Injective f) : Group.FG (PGroup K) ∧ HasPropertyT (PGroup K) ∧
      IsLinearSofic k (PGroup K) ∧ ¬ IsSofic (PGroup K) :=
  ⟨fg_EL hV, hasPropertyT_EL hV, isLinearSofic_EL k f hf, not_isSofic hU⟩

theorem cor_finite_coefficients {K : Type} [CommRing K] [Nontrivial K] [Finite K]
    (k : Type u) [Field k] (f : K →+* k) (hf : Function.Injective f) :
    Group.FG (PGroup K) ∧ HasPropertyT (PGroup K) ∧ IsLinearSofic k (PGroup K) ∧
      ¬ IsSofic (PGroup K) :=
  cor_coefficients (isFinitelyGeneratedRing_finite K U fg_U)
    (isFinitelyGeneratedRing_finite K V fg_V) k f hf

theorem cor_size {K : Type} [CommRing K] [Nontrivial K] [Countable K]
    (hU : IsFinitelyGeneratedRing (MonoidAlgebra K U))
    (hV : IsFinitelyGeneratedRing (MonoidAlgebra K V)) {n : ℕ} (hn : 4 ≤ n) :
    Group.FG (EL n (MonoidAlgebra K V)) ∧ HasPropertyT (EL n (MonoidAlgebra K V)) ∧
      ¬ IsSofic (EL n (MonoidAlgebra K V)) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [EL_eq_elementaryGroup]
    exact elementaryGroup_fg hV (by omega)
  · rw [EL_eq_elementaryGroup]
    exact hasPropertyT_elementaryGroup hV (by omega) (MonoidHom.id _) Function.surjective_id
  · rw [EL_eq_elementaryGroup] at h
    apply not_isSofic hU
    rw [EL_eq_elementaryGroup]
    exact isSofic_of_injective (elementaryPad (Fin.castLEEmb hn)) (elementaryPad_injective _) h

theorem cor_size_int {n : ℕ} (hn : 4 ≤ n) :
    Group.FG (EL n (MonoidAlgebra ℤ V)) ∧ HasPropertyT (EL n (MonoidAlgebra ℤ V)) ∧
      ¬ IsSofic (EL n (MonoidAlgebra ℤ V)) :=
  cor_size (isFinitelyGeneratedRing_int U fg_U) (isFinitelyGeneratedRing_int V fg_V) hn

theorem cor_size_zmod {l n : ℕ} (hl : 2 ≤ l) (hn : 4 ≤ n) :
    Group.FG (EL n (MonoidAlgebra (ZMod l) V)) ∧
      HasPropertyT (EL n (MonoidAlgebra (ZMod l) V)) ∧
      ¬ IsSofic (EL n (MonoidAlgebra (ZMod l) V)) := by
  have : Fact (1 < l) := ⟨by omega⟩
  have : NeZero l := ⟨by omega⟩
  exact cor_size (isFinitelyGeneratedRing_zmod l U fg_U) (isFinitelyGeneratedRing_zmod l V fg_V) hn

theorem cor_small {G : Type*} [Group G] (hG : IsSofic G) {K : Type*} [CommRing K] {k : Type*}
    [Field k] (f : K →+* k) (hf : Function.Injective f) {n : ℕ} (hn : n ≤ 4) :
    IsLinearSofic k (EL n (MonoidAlgebra K G)) := by
  classical
  rw [EL_eq_elementaryGroup]
  exact isLinearSofic_of_injective (elementaryPad (Fin.castLEEmb hn)) (elementaryPad_injective _)
    (isLinearSofic_elementaryGroup f hf hG)

end P0027
