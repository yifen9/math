module

public import P0065Elementary.Theorems

@[expose] public section

noncomputable section

namespace P0065Elementary

open B0176 B0183 B0188 Filter Topology

universe v u w z

theorem lem_sylvester_le_innerRank {S : Type*} [Ring S] (r : ∀ {a b : ℕ}, Mat S a b → ℝ)
    (hr : IsSylvesterMatrixRank @r) {a b : ℕ} (A : Mat S a b) : r A ≤ innerRank A := by
  have hne : {n : ℕ | ∃ (P : Mat S a n) (Q : Mat S n b), A = P * Q}.Nonempty :=
    ⟨b, A, 1, (Matrix.mul_one A).symm⟩
  obtain ⟨P, Q, hPQ⟩ : ∃ (P : Mat S a (innerRank A)) (Q : Mat S (innerRank A) b), A = P * Q :=
    Nat.sInf_mem hne
  obtain ⟨-, -, h1, hmul, -, -⟩ := hr
  calc r A = r (P * Q) := by rw [← hPQ]
    _ ≤ r P := (hmul P Q).trans (min_le_left _ _)
    _ = r (P * (1 : Mat S (innerRank A) (innerRank A))) := by rw [Matrix.mul_one]
    _ ≤ r (1 : Mat S (innerRank A) (innerRank A)) := (hmul P 1).trans (min_le_right _ _)
    _ = innerRank A := h1 _

theorem cor_sylvester_le_limit (p : ℕ) [Fact p.Prime] (G : Type v) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hg : IsProPGroup p G)
    (hG : (∃ f : G →* Multiplicative ℤ_[p], Continuous f ∧ Function.Surjective f ∧
      ∃ X : Type w, Nonempty (FreeProPBasis p f.ker X)) ∨ TorsionFreeVirtualExtension p G)
    (k : Type u) [Field k] [CharP k p]
    (r : ∀ {a c : ℕ}, Mat (completedGroupAlgebra G k) a c → ℝ) (hr : IsSylvesterMatrixRank @r)
    {a c : ℕ} (M : Mat (completedGroupAlgebra G k) a c) :
    r M ≤ innerRank M ∧ Tendsto (integralRank M) atBot (𝓝 (innerRank M : ℝ)) :=
  ⟨lem_sylvester_le_innerRank @r hr M,
    ((thm_field_approximation.{v, u, w, 0} p G hg hG k).1.2 M).1⟩

theorem lem_subgroupSum_eventually (p : ℕ) (R : Type u) [CommRing R] [IsDomain R]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (H : Subgroup G) [CompactSpace H] (ho : IsOpen (H : Set G))
    (hH : IsProPGroup p H) (F : Type z) [Group F] [Fintype F] (f : F →* G)
    (hf : Function.Injective f) :
    ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)),
      normalizedRank (subgroupSum R f) U = 1 / (Fintype.card F : ℝ) := by
  have hev : ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)), ∀ x : F, f x ∈ U → x = 1 := by
    obtain ⟨W₀, _⟩ := hH.basis Set.univ Filter.univ_mem
    rw [eventually_all]
    intro x
    by_cases hx : x = 1
    · exact Eventually.of_forall fun _ _ => hx
    by_cases hmem : f x ∈ H
    · let y : H := ⟨f x, hmem⟩
      have hn : (1 : H) ≠ y := by
        intro he
        have he' : f x = 1 := congrArg Subtype.val he.symm
        exact hx (hf (he'.trans (map_one f).symm))
      obtain ⟨W, hw⟩ := hH.basis {y}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds hn)
      obtain ⟨U, _, hu⟩ := exists_subgroupIntersection_le H ho W
      exact (eventually_le_atBot U).mono fun _ hv hV =>
        False.elim (hw (show y ∈ W from hu (hv hV)) rfl)
    · obtain ⟨U, hu, _⟩ := exists_subgroupIntersection_le H ho W₀
      exact (eventually_le_atBot U).mono fun _ hv hV => False.elim (hmem (hu (hv hV)))
  refine hev.mono fun U hU => normalizedRank_subgroupSum R f U ?_
  intro x y he
  apply inv_mul_eq_one.mp
  apply hU
  rw [map_mul, map_inv]
  exact QuotientGroup.eq.mp he

theorem cor_overgroup_denominator (p : ℕ) (R : Type u) [CommRing R] [IsDomain R]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (H : Subgroup G) [CompactSpace H] (ho : IsOpen (H : Set G))
    (hH : IsProPGroup p H) (F : Type z) [Group F] [Fintype F] (f : F →* G)
    (hf : Function.Injective f) :
    QuotientRankLimit (subgroupSum R f) (1 / (Fintype.card F : ℝ)) ∧
      ∀ n : ℕ, (∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) (t : ℝ),
        QuotientRankLimit A t → ∃ m : ℕ, (n : ℝ) * t = m) → Fintype.card F ∣ n := by
  have hev := lem_subgroupSum_eventually p R G H ho hH F f hf
  have hl : QuotientRankLimit (subgroupSum R f) (1 / (Fintype.card F : ℝ)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  refine ⟨hl, fun n hn => ?_⟩
  obtain ⟨m, hm⟩ := hn (subgroupSum R f) _ hl
  have hF : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨m, ?_⟩
  have he : (n : ℝ) = (Fintype.card F : ℝ) * m := by
    rw [← hm]
    field_simp
  exact_mod_cast he

end P0065Elementary
