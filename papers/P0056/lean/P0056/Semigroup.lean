module

public import P0056.Theorems
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

noncomputable section

namespace P0056

open B0166 Module

def SpanPowersNonzeroFinite (F : Type) [Field F] (n : ℕ) : Prop :=
  ∀ (S : Type) [SemigroupWithZero S] [IsMulCommutative S] (X : Finset S),
    InjectivePowers n (X : Set S) →
    ∀ f ∈ Submodule.span F (contractedOf F '' (X : Set S)), f ≠ 0 → contractedPow n f ≠ 0

def SpanPowersNonzeroFiniteNilpotent (F : Type) [Field F] (n : ℕ) : Prop :=
  ∀ (S : Type) [SemigroupWithZero S] [IsMulCommutative S], Finite S →
    ProductsVanish (fun x y : S => x * y) (n + 1) →
    ∀ X : Finset S, 0 ∉ X → InjectivePowers n (X : Set S) →
    ∀ f ∈ Submodule.span F (contractedOf F '' (X : Set S)), f ≠ 0 → contractedPow n f ≠ 0

theorem spanPowersNonzero_iff_finite (F : Type) [Field F] (n : ℕ) :
    SpanPowersNonzero F n ↔ SpanPowersNonzeroFinite F n := by
  constructor
  · intro h S _ _ X hX f hf hf0
    exact h S (X : Set S) hX f hf hf0
  · intro h S _ _ X hX f hf hf0
    obtain ⟨s, c, hsX, -, rfl⟩ := span_contractedOf_finset X hf
    refine h S s ⟨hX.1.mono hsX, fun x hx => hX.2 x (hsX hx)⟩ _ ?_ hf0
    exact Submodule.sum_mem _ fun x hx =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

theorem spanPowersNonzero_iff_finiteNilpotent (F : Type) [Field F] (n : ℕ) (hn : 0 < n) :
    SpanPowersNonzero F n ↔ SpanPowersNonzeroFiniteNilpotent F n := by
  constructor
  · intro h S _ _ _ _ X _ hX f hf hf0
    exact h S (X : Set S) hX f hf hf0
  · intro h
    rcases CharP.exists' F with _ | ⟨p, hp, _⟩
    · rw [spanPowersNonzero_iff_charZero F n hn]
      by_contra hnp
      have h1 : n ≠ 1 := fun e => hnp (Or.inl e)
      obtain ⟨S, _, _, hfin, hvan, X, ε, -, h0, hX, -, hK⟩ :=
        signedExample_of_not_isPrimePow n (by omega) fun e => hnp (Or.inr e)
      obtain ⟨hne, hzero⟩ := hK F
      exact h S hfin hvan X h0 hX _ (signedSum_mem_span X ε) hne hzero
    · rw [(thm_char_p_classification F p hp.out n hn).1]
      by_contra hnp
      obtain ⟨S, _, _, hfin, hvan, X, -, h0, hX, hne, hzero⟩ :=
        (thm_char_p_classification F p hp.out n hn).2 hnp
      exact h S hfin hvan X h0 hX _
        (Submodule.sum_mem _ fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) hne hzero

theorem cor_finite_tests (F : Type) [Field F] (n : ℕ) (hn : 0 < n) :
    (SpanPowersNonzero F n ↔ SpanPowersNonzeroFinite F n) ∧
    (SpanPowersNonzero F n ↔ SpanPowersNonzeroFiniteNilpotent F n) :=
  ⟨spanPowersNonzero_iff_finite F n, spanPowersNonzero_iff_finiteNilpotent F n hn⟩

theorem cor_signed_minimum (F : Type) [Field F] [CharZero F] :
    IsLeast {d : ℕ | ∃ (S : Type) (_ : SemigroupWithZero S), IsMulCommutative S ∧
      ∃ (X : Finset S) (ε : S → ℤ), X.card = d ∧ 0 ∉ X ∧ InjectivePowers 6 (X : Set S) ∧
        (∀ x ∈ X, ε x = 1 ∨ ε x = -1) ∧
        signedSum F X ε ≠ 0 ∧ contractedPow 6 (signedSum F X ε) = 0} 4 ∧
    IsLeast {d : ℕ | ∃ (S : Type) (_ : SemigroupWithZero S), IsMulCommutative S ∧ Finite S ∧
      ProductsVanish (fun x y : S => x * y) 7 ∧
      ∃ (X : Finset S) (ε : S → ℤ), X.card = d ∧ 0 ∉ X ∧ InjectivePowers 6 (X : Set S) ∧
        (∀ x ∈ X, ε x = 1 ∨ ε x = -1) ∧
        signedSum F X ε ≠ 0 ∧ contractedPow 6 (signedSum F X ε) = 0} 4 ∧
    IsLeast {d : ℕ | SignedZeroPowerExample 6 d} 4 := by
  obtain ⟨S, _, hc, hfin, hvan, X, ε, hcard, h0, hX, hs, hK⟩ := thm_signed_four
  refine ⟨⟨⟨S, inferInstance, hc, X, ε, hcard, h0, hX, hs, (hK F).1, (hK F).2⟩, ?_⟩,
    ⟨⟨S, inferInstance, hc, hfin, hvan, X, ε, hcard, h0, hX, hs, (hK F).1, (hK F).2⟩, ?_⟩,
    ⟨thm_signed_four, ?_⟩⟩
  · rintro d ⟨T, _, _, Y, η, rfl, hY0, hY, hη, hne, hz⟩
    exact thm_signed_lower F T Y η hY0 hY hη hne hz
  · rintro d ⟨T, _, _, -, -, Y, η, rfl, hY0, hY, hη, hne, hz⟩
    exact thm_signed_lower F T Y η hY0 hY hη hne hz
  · rintro d ⟨T, _, _, -, -, Y, η, rfl, hY0, hY, hη, hK'⟩
    exact thm_signed_lower ℚ T Y η hY0 hY hη (hK' ℚ).1 (hK' ℚ).2

def productSet {S : Type*} [Mul S] [DecidableEq S] (X : Finset S) : ℕ → Finset S
  | 0 => ∅
  | 1 => X
  | k + 2 => (X ×ˢ productSet X (k + 1)).image fun q => q.1 * q.2

theorem mem_productSet_succ {S : Type*} [Mul S] [DecidableEq S] (X : Finset S) (k : ℕ)
    (z : S) : z ∈ productSet X (k + 2) ↔ ∃ x ∈ X, ∃ y ∈ productSet X (k + 1), x * y = z := by
  simp only [productSet, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, y, ⟨hx, hy⟩, rfl⟩

theorem power_mem_span_productSet (K : Type*) [Field K] {S : Type*} [SemigroupWithZero S]
    [DecidableEq S] (X : Finset S) (k : ℕ) (hk : 1 ≤ k) (v : ContractedSemigroupAlgebra K S)
    (hv : v ∈ Submodule.span K (contractedOf K '' (X : Set S))) :
    power (contractedProduct K S) k v ∈
      Submodule.span K (contractedOf K '' ((productSet X k).erase 0 : Set S)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [productSet]
    rw [power_one]
    refine Submodule.span_le.mpr ?_ hv
    rintro _ ⟨x, hx, rfl⟩
    by_cases h0 : x = 0
    · rw [h0, contractedOf_zero]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨x, Finset.mem_erase.mpr ⟨h0, hx⟩, rfl⟩
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [power_succ _ hk]
    have hmem := Submodule.apply_mem_map₂ (contractedProduct K S) hv ih
    rw [Submodule.map₂_span_span] at hmem
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    show contractedProduct K S (contractedOf K x) (contractedOf K y) ∈ _
    rw [contractedProduct_of]
    by_cases h0 : x * y = 0
    · rw [h0, contractedOf_zero]
      exact Submodule.zero_mem _
    · refine Submodule.subset_span ⟨x * y, Finset.mem_erase.mpr ⟨h0, ?_⟩, rfl⟩
      exact (mem_productSet_succ X j (x * y)).mpr
        ⟨x, hx, y, Finset.mem_of_mem_erase hy, rfl⟩

theorem card_le_productSet (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p]
    (hp : p.Prime) (S : Type) [SemigroupWithZero S] [IsMulCommutative S] [DecidableEq S]
    (X : Finset S) (a : ℕ) (hX : InjectivePowers (p ^ a) (X : Set S)) (m : ℕ)
    (hmq : m + 1 ≤ p ^ a) : (X.erase 0).card ≤ ((productSet X (m + 1)).erase 0).card := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset (ContractedSemigroupAlgebra K S),
      s = X.image (contractedOf K) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Finset (ContractedSemigroupAlgebra K S),
      t = ((productSet X (m + 1)).erase 0).image (contractedOf K) := ⟨_, rfl⟩
  have hV : ∀ v ∈ Submodule.span K (s : Set (ContractedSemigroupAlgebra K S)),
      v ∈ Submodule.span K (contractedOf K '' (X : Set S)) := by
    intro v hv
    rwa [hs, Finset.coe_image] at hv
  have hW : ∀ v ∈ Submodule.span K (s : Set (ContractedSemigroupAlgebra K S)),
      power (contractedProduct K S) (m + 1) v ∈
        Submodule.span K (t : Set (ContractedSemigroupAlgebra K S)) := by
    intro v hv
    rw [ht, Finset.coe_image]
    exact power_mem_span_productSet K X (m + 1) (by omega) v (hV v hv)
  have H : ∀ v ∈ Submodule.span K (s : Set (ContractedSemigroupAlgebra K S)),
      power (contractedProduct K S) (m + 1) v = 0 → v = 0 := by
    intro v hv h
    by_contra hv0
    have hne := spanPowersNonzero_char K p hp a S (X : Set S) hX v (hV v hv) hv0
    rw [contractedPow_eq] at hne
    apply hne
    rcases (show m + 1 = p ^ a ∨ m + 1 < p ^ a by omega) with he | hlt
    · rw [← he]
      exact h
    · have e : p ^ a = (m + 1) + (p ^ a - (m + 1)) := by omega
      rw [e, power_add_assoc (contractedProduct K S)
        (contractedProduct_commAssoc (K := K) (S := S)).1
        (by omega) (by omega), h, map_zero, LinearMap.zero_apply]
  have hVW := finrank_le_of_power_map_submodule (contractedProduct K S)
    (Submodule.span K (s : Set (ContractedSemigroupAlgebra K S)))
    (Submodule.span K (t : Set (ContractedSemigroupAlgebra K S))) LinearMap.id m hW H
  have hli : LinearIndependent K fun x : (X.erase 0) => contractedOf K (x : S) := by
    have := (Finsupp.basisSingleOne (R := K) (ι := {s : S // s ≠ 0})).linearIndependent
    have hinj : Function.Injective fun x : (X.erase 0) =>
        (⟨x.1, (Finset.mem_erase.mp x.2).1⟩ : {s : S // s ≠ 0}) := by
      intro x y h
      have hxy := congrArg Subtype.val h
      exact Subtype.ext hxy
    convert this.comp _ hinj using 1
    funext x
    simp only [Function.comp_apply, Finsupp.coe_basisSingleOne]
    exact contractedOf_val ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
  have hsub : Submodule.span K (Set.range fun x : (X.erase 0) => contractedOf K (x : S)) ≤
      Submodule.span K (s : Set (ContractedSemigroupAlgebra K S)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    refine Submodule.subset_span ?_
    rw [hs, Finset.coe_image]
    exact ⟨x.1, Finset.mem_of_mem_erase x.2, rfl⟩
  have h1 := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hli, Fintype.card_coe] at h1
  have h2 : finrank K (Submodule.span K (t : Set (ContractedSemigroupAlgebra K S))) ≤ t.card :=
    finrank_span_finset_le_card t
  have h3 : t.card ≤ ((productSet X (m + 1)).erase 0).card := by
    rw [ht]
    exact Finset.card_image_le
  exact h1.trans (hVW.trans (h2.trans h3))

theorem cor_product_sets (S : Type) [SemigroupWithZero S] [IsMulCommutative S] [DecidableEq S]
    (X : Finset S) (p a : ℕ) (hp : p.Prime) (hX : InjectivePowers (p ^ a) (X : Set S)) (i : ℕ)
    (hi : 1 ≤ i) (hiq : i ≤ p ^ a) : (X.erase 0).card ≤ ((productSet X i).erase 0).card := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  exact card_le_productSet (AlgebraicClosure (ZMod p)) p hp S X a hX m hiq

end P0056
