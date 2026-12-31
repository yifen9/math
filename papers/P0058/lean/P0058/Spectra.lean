module

public import P0058.Theorems

@[expose] public section

noncomputable section

namespace P0058

open B0178

section Ground

variable {α : Type} [Fintype α] [DecidableEq α] {M : Matroid α}

theorem cor_constraints (hE : M.E = Set.univ) :
    linearCharacteristicSet M ⊆
        algebraicCharacteristicSet M ∩ algebraicCharacteristicSet M.dual ∧
      algebraicCharacteristicSet M \ {0} ⊆ flockCharacteristicSet M ∧
      flockCharacteristicSet M ⊆ primes ∧
      (0 ∈ linearCharacteristicSet M ↔ 0 ∈ algebraicCharacteristicSet M) ∧
      (0 ∈ algebraicCharacteristicSet M ↔ 0 ∈ algebraicCharacteristicSet M.dual) ∧
      (0 ∉ linearCharacteristicSet M → (linearCharacteristicSet M).Finite) ∧
      (0 ∈ linearCharacteristicSet M → (insert 0 primes \ linearCharacteristicSet M).Finite) :=
  hasCharacteristicSets_constraints hE ⟨rfl, rfl, rfl, rfl⟩

theorem cor_two_spectra (hE : M.E = Set.univ)
    (h : linearCharacteristicSet M = flockCharacteristicSet M) :
    (linearCharacteristicSet M).Finite ∧ linearCharacteristicSet M ⊆ primes := by
  have hsub : linearCharacteristicSet M ⊆ primes := h ▸ flockCharacteristicSet_subset M
  exact ⟨linearCharacteristicSet_finite hE fun h0 => Nat.not_prime_zero (hsub h0), hsub⟩

theorem cor_outside_prime (hE : M.E = Set.univ) {c : Set ℕ}
    (hν : ∀ ν : Finset α → ℤ, IsMatroidValuation M ν →
      ∃ a, linearCharacteristicSetOfBases (initialBases M ν a) ⊆ c)
    {p : ℕ} (hp : p.Prime) (hpc : p ∉ c) :
    p ∉ flockCharacteristicSet M ∧ p ∉ algebraicCharacteristicSet M ∧
      p ∉ algebraicCharacteristicSet M.dual := by
  have hF : p ∉ flockCharacteristicSet M := by
    intro h
    obtain ⟨ν, hνM, hall⟩ := exists_initialBases_of_mem_flockCharacteristicSet h
    obtain ⟨a, ha⟩ := hν ν hνM
    exact hpc (ha (hall a))
  refine ⟨hF, fun h => hF (mem_flockCharacteristicSet_of_mem_algebraicCharacteristicSet hp h),
    fun h => ?_⟩
  obtain ⟨ν, hνM, hall⟩ := exists_initialBases_of_mem_algebraicCharacteristicSet_dual hE hp h
  obtain ⟨a, ha⟩ := hν ν hνM
  exact hpc (ha (hall a))

theorem cor_fixed_family (hE : M.E = Set.univ) {c : Set ℕ} (hc : c ⊆ primes)
    (hL : linearCharacteristicSet M = c) (D : Set (Finset α))
    (hD : ∀ ν : Finset α → ℤ, IsMatroidValuation M ν → ∃ a, D ⊆ initialBases M ν a)
    (hS : ∀ S : Set (Finset α), D ⊆ S → (∀ s ∈ S, M.IsBase ↑s) →
      linearCharacteristicSetOfBases S ⊆ c) :
    HasCharacteristicSets M c c c c := by
  refine hasCharacteristicSets_of_initialBases hE hc hL fun ν hν => ?_
  obtain ⟨a, ha⟩ := hD ν hν
  exact ⟨a, hS _ ha fun _ hs => hs.1⟩

theorem cor_finite_field (hE : M.E = Set.univ) (p : ℕ) [Fact p.Prime]
    (h : p ∈ linearCharacteristicSet M) :
    (∃ (m : ℕ) (v : α → Fin m → AlgebraicClosure (ZMod p)),
      ∀ I : Set α, M.Indep I ↔ LinearIndependent (AlgebraicClosure (ZMod p)) (fun i : I => v i)) ∧
    ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod p) K) (_ : Module.Finite (ZMod p) K)
      (m : ℕ) (v : α → Fin m → K),
      ∀ I : Set α, M.Indep I ↔ LinearIndependent K (fun i : I => v i) := by
  refine ⟨exists_linear_algebraicClosure_zmod hE p h, ?_⟩
  rw [linearCharacteristicSet_eq_iUnion hE] at h
  obtain ⟨m, ch, K, _, hK, hs⟩ := Set.mem_iUnion₂.1 h
  have : CharP K p := hK ▸ ringChar.charP K
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  obtain ⟨S, _, _, _, y, hy⟩ := exists_finite_solution_of_algebra (k := ZMod p) hs
  exact ⟨S, inferInstance, inferInstance, inferInstance, m, fun e j => y (.inl (e, j)),
    indep_iff_of_isSolvableIn y hy⟩

omit [DecidableEq α] in
theorem cor_additive {R : Type} [AddCommGroup R] [LinearOrder R] (hE : M.E = Set.univ)
    {ν : Finset α → R} {h : α → R} {c : R}
    (hν : ∀ B : Finset α, M.IsBase ↑B → ν B = ∑ i ∈ B, h i + c) :
    linearCharacteristicSetOfBases (initialBases M ν h) = linearCharacteristicSet M := by
  rw [initialBases_eq_of_eq_sum hν]
  exact linearCharacteristicSetOfBases_isBase hE

omit [DecidableEq α] in
theorem cor_additive_zero {R : Type} [AddCommGroup R] [LinearOrder R] (hE : M.E = Set.univ) :
    linearCharacteristicSetOfBases (initialBases M (fun _ => (0 : R)) 0) =
      linearCharacteristicSet M :=
  cor_additive (h := 0) (c := 0) hE fun _ _ => by simp

end Ground

section Initial

variable {α R : Type} [Fintype α] [DecidableEq α] [AddCommGroup R] [LinearOrder R]
  [IsOrderedAddMonoid R] {M : Matroid α} {ν : Finset α → R}

omit [DecidableEq α] [IsOrderedAddMonoid R] in
theorem initialBases_nonempty (a : α → R) : (initialBases M ν a).Nonempty := by
  classical
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  obtain ⟨C, hC, hmin⟩ := (Finset.univ.filter fun C : Finset α => M.IsBase ↑C).exists_min_image
    (fun C => ν C - ∑ i ∈ C, a i) ⟨(Set.toFinite B₀).toFinset, by simpa using hB₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC hmin
  exact ⟨C, hC, hmin⟩

omit [Fintype α] in
theorem initialBases_exchange (hν : IsMatroidValuation M ν) (a : α → R) {U V : Finset α}
    (hU : U ∈ initialBases M ν a) (hV : V ∈ initialBases M ν a) {i : α} (hi : i ∈ U \ V) :
    ∃ j ∈ V \ U, insert j (U.erase i) ∈ initialBases M ν a ∧
      insert i (V.erase j) ∈ initialBases M ν a := by
  obtain ⟨j, hj, h1, h2, h3⟩ := isMatroidValuation_sub hν a U V hU.1 hV.1 i hi
  beta_reduce at h3
  have k1 := hU.2 _ h2
  have k2 := hV.2 _ h1
  have e1 : ν (insert j (U.erase i)) - ∑ k ∈ insert j (U.erase i), a k ≤
      ν V - ∑ k ∈ V, a k := by
    refine le_of_add_le_add_right
      (a := ν (insert i (V.erase j)) - ∑ k ∈ insert i (V.erase j), a k) (h3.trans ?_)
    rw [add_comm (ν U - _)]
    exact add_le_add le_rfl k1
  have e2 : ν (insert i (V.erase j)) - ∑ k ∈ insert i (V.erase j), a k ≤
      ν U - ∑ k ∈ U, a k := by
    refine le_of_add_le_add_left
      (a := ν (insert j (U.erase i)) - ∑ k ∈ insert j (U.erase i), a k) (h3.trans ?_)
    rw [add_comm (ν (insert j (U.erase i)) - _)]
    exact add_le_add le_rfl k2
  exact ⟨j, hj, ⟨h1, fun C hC => e1.trans (hV.2 C hC)⟩, ⟨h2, fun C hC => e2.trans (hU.2 C hC)⟩⟩

theorem cor_initial_matroid (hν : IsMatroidValuation M ν) (a : α → R) :
    (initialBases M ν a).Nonempty ∧ ∃ M' : Matroid α, M'.E = Set.univ ∧
      (∀ B : Finset α, M'.IsBase ↑B ↔ B ∈ initialBases M ν a) ∧
      linearCharacteristicSet M' = linearCharacteristicSetOfBases (initialBases M ν a) := by
  classical
  obtain ⟨C, hC⟩ := initialBases_nonempty (M := M) (ν := ν) a
  let P : Set α → Prop := fun X => ∃ B : Finset α, (B : Set α) = X ∧ B ∈ initialBases M ν a
  have hex : Matroid.ExchangeProperty P := by
    rintro _ _ ⟨U, rfl, hU⟩ ⟨V, rfl, hV⟩ i hi
    have hi' : i ∈ U \ V := by simpa using hi
    obtain ⟨j, hj, hU', -⟩ := initialBases_exchange hν a hU hV hi'
    refine ⟨j, by simpa using hj, insert j (U.erase i), ?_, hU'⟩
    simp [Finset.coe_insert, Finset.coe_erase]
  let M' := Matroid.ofIsBaseOfFinite Set.finite_univ P ⟨_, C, rfl, hC⟩ hex
    fun _ _ => Set.subset_univ _
  have hB : ∀ B : Finset α, M'.IsBase ↑B ↔ B ∈ initialBases M ν a := by
    intro B
    change P ↑B ↔ _
    exact ⟨fun ⟨B', h, hB'⟩ => Finset.coe_inj.1 h ▸ hB', fun h => ⟨B, rfl, h⟩⟩
  have hE' : M'.E = Set.univ := rfl
  refine ⟨⟨C, hC⟩, M', hE', hB, ?_⟩
  rw [← linearCharacteristicSetOfBases_isBase hE']
  congr 1
  ext B
  exact hB B

end Initial

section Joint

theorem cor_flock (c : Set ℕ) (hc : c.Finite) :
    (c ⊆ primes ↔ ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ IsSimpleRankThree M ∧
      flockCharacteristicSet M = c) ∧
    (c ⊆ primes ↔ ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ IsSimpleRankThree M ∧
      linearCharacteristicSet M = c ∧ flockCharacteristicSet M = c) := by
  constructor
  · refine ⟨fun hp => ?_, fun ⟨n, M, _, _, hF⟩ => hF ▸ flockCharacteristicSet_subset M⟩
    obtain ⟨n, M, -, hE, hM, hs, -⟩ := thm_existence c hc hp
    exact ⟨n, M, hE, hM, hs.2.2.2⟩
  · refine ⟨fun hp => ?_, fun ⟨n, M, _, _, _, hF⟩ => hF ▸ flockCharacteristicSet_subset M⟩
    obtain ⟨n, M, -, hE, hM, hs, -⟩ := thm_existence c hc hp
    exact ⟨n, M, hE, hM, hs.1, hs.2.2.2⟩

theorem cor_two_spectra_iff (c : Set ℕ) :
    c.Finite ∧ c ⊆ primes ↔ ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧
      linearCharacteristicSet M = c ∧ flockCharacteristicSet M = c := by
  refine ⟨fun ⟨hc, hp⟩ => ?_, fun ⟨n, M, hE, hL, hF⟩ => ?_⟩
  · obtain ⟨n, M, -, hE, -, hs, -⟩ := thm_existence c hc hp
    exact ⟨n, M, hE, hs.1, hs.2.2.2⟩
  · exact hL ▸ cor_two_spectra hE (hL.trans hF.symm)

theorem cor_four (c : Set ℕ) :
    (c.Finite ∧ c ⊆ primes ↔ ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧
      HasCharacteristicSets M c c c c) ∧
    (c.Finite ∧ c ⊆ primes ↔ ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧
      IsSimpleRankThree M ∧ HasCharacteristicSets M c c c c) := by
  constructor
  · refine ⟨fun ⟨hc, hp⟩ => ?_, fun ⟨n, M, hE, hs⟩ => thm_necessity c n M hE hs⟩
    obtain ⟨n, M, -, hE, -, hs, -⟩ := thm_existence c hc hp
    exact ⟨n, M, hE, hs⟩
  · refine ⟨fun ⟨hc, hp⟩ => ?_, fun ⟨n, M, hE, _, hs⟩ => thm_necessity c n M hE hs⟩
    obtain ⟨n, M, -, hE, hM, hs, -⟩ := thm_existence c hc hp
    exact ⟨n, M, hE, hM, hs⟩

end Joint

end P0058
