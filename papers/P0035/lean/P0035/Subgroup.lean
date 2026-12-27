module

public import P0035.Schreier
public import P0035.QuantumCut
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.GroupTheory.Perm.ClosureSwap
public import Mathlib.GroupTheory.Perm.DomMulAct

@[expose] public section

namespace P0035

open Finset Matrix B0088
open scoped ComplexOrder

theorem isNegativeType_comp_subtype {G : Type*} [Group G] [Fintype G] (K : Subgroup G)
    [Fintype K] {d : G → ℝ} (hd : IsNegativeType d) : IsNegativeType fun g : K => d g := by
  refine ⟨by simpa using hd.1, fun g => by simpa using hd.2.1 g, fun t ht => ?_⟩
  convert (hd.2.2 t ht).submatrix (fun g : K => (g : G)) using 1
  ext a b
  simp [gaussianKernel]

theorem exists_sparsifier_subgroup {G : Type} [Group G] [Fintype G] (K : Subgroup G)
    (hK2 : 2 ≤ Nat.card K) {m : ℕ} (s : Fin m → G) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hK : ∀ i, 0 < w i → s i ∈ K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Fin m → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      ((univ.filter fun i => w' i ≠ 0).card : ℝ) ≤ 2 ^ 76 * Real.log (Nat.card K) / ε ^ 2 ∧
      ∀ d : G → ℝ, IsNegativeType d →
        (1 - ε) * ∑ i, w i * d (s i) ≤ ∑ i, w' i * d (s i) ∧
        ∑ i, w' i * d (s i) ≤ (1 + ε) * ∑ i, w i * d (s i) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨t, ht⟩ : ∃ t : Fin m → K, ∀ i, 0 < w i → (t i : G) = s i :=
    ⟨fun i => if h : 0 < w i then ⟨s i, hK i h⟩ else 1, fun i h => by simp [h]⟩
  have hN : 1 < Fintype.card K := by
    rw [← Nat.card_eq_fintype_card]
    omega
  obtain ⟨u, hu0, hus, huc, hud⟩ := exists_sparsifier hN hε0 hε1 t w hw
  have hterm : ∀ z : Fin m → ℝ, (∀ i, w i = 0 → z i = 0) → ∀ d : G → ℝ,
      ∑ i, z i * d (s i) = ∑ i, z i * (fun g : K => d g) (t i) := by
    intro z hz d
    refine sum_congr rfl fun i _ => ?_
    by_cases h : 0 < w i
    · show z i * d (s i) = z i * d (t i : G)
      rw [ht i h]
    · rw [hz i (le_antisymm (not_lt.mp h) (hw i)), zero_mul, zero_mul]
  refine ⟨u, hu0, hus, ?_, fun d hd => ?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact huc
  · rw [hterm u hus d, hterm w (fun _ h => h) d]
    exact hud _ (isNegativeType_comp_subtype K hd)

theorem cor_cayley_subgroup {G : Type} [Group G] [Fintype G] {m : ℕ} (s : Fin m → G)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hN : 2 ≤ Nat.card (Subgroup.closure {g | ∃ i, 0 < w i ∧ s i = g})) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Fin m → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      ((univ.filter fun i => w' i ≠ 0).card : ℝ) ≤
        2 ^ 76 * Real.log (Nat.card (Subgroup.closure {g | ∃ i, 0 < w i ∧ s i = g})) / ε ^ 2 ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : G →* H ≃ₗᵢ[ℂ] H)
        (v : H),
        (1 - ε) * ∑ i, w i * ‖π (s i) v - v‖ ^ 2 ≤ ∑ i, w' i * ‖π (s i) v - v‖ ^ 2 ∧
        ∑ i, w' i * ‖π (s i) v - v‖ ^ 2 ≤ (1 + ε) * ∑ i, w i * ‖π (s i) v - v‖ ^ 2 := by
  obtain ⟨w', h0, hs, hc, hd⟩ := exists_sparsifier_subgroup _ hN s w hw
    (fun i h => Subgroup.subset_closure ⟨i, h, rfl⟩) hε0 hε1
  refine ⟨w', h0, hs, hc, ?_⟩
  intro H _ _ π v
  exact hd _ (isNegativeType_representation π v)

theorem cor_tensor_permutations_subgroup {n : ℕ} {k : ℕ} (g : Fin k → Equiv.Perm (Fin n))
    (w : Fin k → ℝ) (hw : ∀ l, 0 ≤ w l)
    (hN : 2 ≤ Nat.card (Subgroup.closure {x | ∃ l, 0 < w l ∧ g l = x})) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Fin k → ℝ, (∀ l, 0 ≤ w' l) ∧ (∀ l, w l = 0 → w' l = 0) ∧
      ((univ.filter fun l => w' l ≠ 0).card : ℝ) ≤
        2 ^ 76 * Real.log (Nat.card (Subgroup.closure {x | ∃ l, 0 < w l ∧ g l = x})) / ε ^ 2 ∧
      ∀ d : ℕ,
        ((permutationSum g w' : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) -
          (1 - ε) • permutationSum g w).PosSemidef ∧
        ((1 + ε) • (permutationSum g w : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) -
          permutationSum g w').PosSemidef := by
  obtain ⟨w', h0, hs, hc, hd⟩ := exists_sparsifier_subgroup _ hN (fun l => (g l)⁻¹) w hw
    (fun l h => (Subgroup.closure _).inv_mem (Subgroup.subset_closure ⟨l, h, rfl⟩)) hε0 hε1
  refine ⟨w', h0, hs, hc, fun d => ?_⟩
  have e : ∀ z : Fin k → ℝ,
      (permutationSum g z : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) =
        schreierLaplacian (tensorAction n d) (fun l => (g l)⁻¹) z :=
    fun z => by simp only [permutationSum, schreierLaplacian, permutationLaplacian_eq]
  simp only [e]
  have hH := isHermitian_schreierLaplacian (tensorAction n d) (fun l => (g l)⁻¹)
  constructor
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      ((hH w').sub ((hH w).smul (star_trivial (1 - ε)))) fun f => ?_
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, quadratic_schreierLaplacian,
      quadratic_schreierLaplacian, Complex.real_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.zero_le_real]
    have := (hd _ (isNegativeType_actionEnergy (tensorAction n d) f)).1
    beta_reduce at this
    linarith
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      (((hH w).smul (star_trivial (1 + ε))).sub (hH w')) fun f => ?_
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, quadratic_schreierLaplacian,
      quadratic_schreierLaplacian, Complex.real_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.zero_le_real]
    have := (hd _ (isNegativeType_actionEnergy (tensorAction n d) f)).2
    beta_reduce at this
    linarith

theorem cor_quantum_cut_subgroup (n : ℕ) (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hN : 2 ≤ Nat.card (Subgroup.closure
      {x : Equiv.Perm (Fin n) | ∃ i j, i < j ∧ 0 < w i j ∧ Equiv.swap i j = x}))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ w' i j) ∧ (∀ i j, w i j = 0 → w' i j = 0) ∧
      ((univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w' p.1 p.2 ≠ 0).card : ℝ) ≤
        2 ^ 76 * Real.log (Nat.card (Subgroup.closure
          {x : Equiv.Perm (Fin n) | ∃ i j, i < j ∧ 0 < w i j ∧ Equiv.swap i j = x})) / ε ^ 2 ∧
      ∀ d : ℕ,
        (quantumCutHamiltonian n d w' - (1 - ε) • quantumCutHamiltonian n d w).PosSemidef ∧
        ((1 + ε) • quantumCutHamiltonian n d w - quantumCutHamiltonian n d w').PosSemidef := by
  classical
  set P : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2 with hP
  have hPmem : ∀ p : Fin n × Fin n, p ∈ P ↔ p.1 < p.2 := fun p => by
    rw [hP]
    simp
  set e : Fin P.card ≃ P := P.equivFin.symm
  obtain ⟨u, hu0, hus, huc, hud⟩ := exists_sparsifier_subgroup _ hN
    (fun l => Equiv.swap (e l).1.1 (e l).1.2) (fun l => w (e l).1.1 (e l).1.2) (fun l => hw _ _)
    (fun l h => Subgroup.subset_closure
      ⟨(e l).1.1, (e l).1.2, (hPmem _).mp (e l).2, h, rfl⟩) hε0 hε1
  set w' : Fin n → Fin n → ℝ := fun i j =>
    if h : (i, j) ∈ P then u (e.symm ⟨(i, j), h⟩) else 0 with hw'
  have hw'P : ∀ p (hp : p ∈ P), w' p.1 p.2 = u (e.symm ⟨p, hp⟩) := fun p hp => by
    simp only [hw']
    simp [hp]
  have hw'e : ∀ l, w' (e l).1.1 (e l).1.2 = u l := fun l => by
    rw [hw'P _ (e l).2]
    simp
  have hre : ∀ f : Fin n × Fin n → ℝ, ∑ p ∈ P, f p = ∑ l, f (e l).1 :=
    sum_finset_eq_sum_equivFin P
  refine ⟨w', fun i j => ?_, fun i j hij => ?_, ?_, fun dd => ?_⟩
  · simp only [hw']
    split_ifs
    exacts [hu0 _, le_rfl]
  · simp only [hw']
    split_ifs with h
    · apply hus
      simp [hij]
    · rfl
  · have hsub : (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w' p.1 p.2 ≠ 0) ⊆
        (univ.filter fun l => u l ≠ 0).image (fun l => (e l).1) := by
      intro p hp
      obtain ⟨hlt, hne⟩ := (mem_filter.mp hp).2
      have hpP : p ∈ P := mem_filter.mpr ⟨mem_univ _, hlt⟩
      refine mem_image.mpr ⟨e.symm ⟨p, hpP⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      rwa [← hw'P p hpP]
    have hc : ((univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w' p.1 p.2 ≠ 0).card : ℝ) ≤
        ((univ.filter fun l => u l ≠ 0).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_image_le
    exact hc.trans huc
  · have hform : ∀ (c : ℝ) (v : (Fin n → Fin dd) → ℂ),
        star v ⬝ᵥ ((quantumCutHamiltonian n dd w' - c • quantumCutHamiltonian n dd w) *ᵥ v) =
          ((2⁻¹ * (∑ l, u l * ∑ x, ‖v (x ∘ ⇑(Equiv.swap (e l).1.1 (e l).1.2)) - v x‖ ^ 2) -
            c * (2⁻¹ * ∑ l, w (e l).1.1 (e l).1.2 *
              ∑ x, ‖v (x ∘ ⇑(Equiv.swap (e l).1.1 (e l).1.2)) - v x‖ ^ 2) : ℝ) : ℂ) := by
      intro c v
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
        quadratic_quantumCutHamiltonian, quadratic_quantumCutHamiltonian, ← hP, hre, hre,
        Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_inj]
      simp only [hw'e, mul_left_comm _ (2⁻¹ : ℝ), ← mul_sum]
    have hform' : ∀ (c : ℝ) (v : (Fin n → Fin dd) → ℂ),
        star v ⬝ᵥ ((c • quantumCutHamiltonian n dd w - quantumCutHamiltonian n dd w') *ᵥ v) =
          ((c * (2⁻¹ * ∑ l, w (e l).1.1 (e l).1.2 *
              ∑ x, ‖v (x ∘ ⇑(Equiv.swap (e l).1.1 (e l).1.2)) - v x‖ ^ 2) -
            2⁻¹ * (∑ l, u l * ∑ x, ‖v (x ∘ ⇑(Equiv.swap (e l).1.1 (e l).1.2)) - v x‖ ^ 2) :
              ℝ) : ℂ) := by
      intro c v
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
        quadratic_quantumCutHamiltonian, quadratic_quantumCutHamiltonian, ← hP, hre, hre,
        Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_inj]
      simp only [hw'e, mul_left_comm _ (2⁻¹ : ℝ), ← mul_sum]
    have hH := isHermitian_quantumCutHamiltonian n dd
    constructor
    · refine PosSemidef.of_dotProduct_mulVec_nonneg
        ((hH w').sub ((hH w).smul (star_trivial (1 - ε)))) fun v => ?_
      rw [hform, Complex.zero_le_real]
      have := (hud _ (isNegativeType_permutation v)).1
      beta_reduce at this
      linarith
    · refine PosSemidef.of_dotProduct_mulVec_nonneg
        (((hH w).smul (star_trivial (1 + ε))).sub (hH w')) fun v => ?_
      rw [hform', Complex.zero_le_real]
      have := (hud _ (isNegativeType_permutation v)).2
      beta_reduce at this
      linarith

def swapGraph (n : ℕ) (w : Fin n → Fin n → ℝ) : SimpleGraph (Fin n) where
  Adj i j := i < j ∧ 0 < w i j ∨ j < i ∧ 0 < w j i
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => Or.elim h (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.1)⟩

theorem swapGraph_adj (n : ℕ) (w : Fin n → Fin n → ℝ) (i j : Fin n) :
    (swapGraph n w).Adj i j ↔ i < j ∧ 0 < w i j ∨ j < i ∧ 0 < w j i :=
  Iff.rfl

noncomputable instance (n : ℕ) (w : Fin n → Fin n → ℝ) : DecidableRel (swapGraph n w).Adj :=
  fun i j => decidable_of_iff _ (swapGraph_adj n w i j).symm

theorem reachable_of_mem_closure_swap (n : ℕ) (w : Fin n → Fin n → ℝ)
    {g : Equiv.Perm (Fin n)}
    (hg : g ∈ Subgroup.closure
      {x : Equiv.Perm (Fin n) | ∃ i j, i < j ∧ 0 < w i j ∧ Equiv.swap i j = x})
    (x : Fin n) : (swapGraph n w).Reachable x (g x) := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem g hg =>
    obtain ⟨i, j, hij, hw, rfl⟩ := hg
    by_cases hi : x = i
    · subst hi
      rw [Equiv.swap_apply_left]
      exact SimpleGraph.Adj.reachable ((swapGraph_adj n w _ _).mpr (Or.inl ⟨hij, hw⟩))
    · by_cases hj : x = j
      · subst hj
        rw [Equiv.swap_apply_right]
        exact SimpleGraph.Adj.reachable ((swapGraph_adj n w _ _).mpr (Or.inr ⟨hij, hw⟩))
      · simp only [Equiv.swap_apply_of_ne_of_ne hi hj, SimpleGraph.Reachable.rfl]
  | one => simp only [Equiv.Perm.one_apply, SimpleGraph.Reachable.rfl]
  | mul a b _ _ ha hb =>
    rw [Equiv.Perm.mul_apply]
    exact (hb x).trans (ha (b x))
  | inv a _ ha =>
    have h := ha (a⁻¹ x)
    have e : a (a⁻¹ x) = x := a.apply_symm_apply x
    rw [e] at h
    exact h.symm

theorem mem_orbit_closure_swap_iff (n : ℕ) (w : Fin n → Fin n → ℝ) (x y : Fin n) :
    y ∈ MulAction.orbit (Subgroup.closure
      {x : Equiv.Perm (Fin n) | ∃ i j, i < j ∧ 0 < w i j ∧ Equiv.swap i j = x}) x ↔
      (swapGraph n w).Reachable x y := by
  constructor
  · rintro ⟨g, rfl⟩
    exact reachable_of_mem_closure_swap n w g.2 x
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact MulAction.mem_orbit_self x
    | @tail b c _ hbc ih =>
      have hc : c ∈ MulAction.orbit (Subgroup.closure
          {x : Equiv.Perm (Fin n) | ∃ i j, i < j ∧ 0 < w i j ∧ Equiv.swap i j = x}) b := by
        rcases (swapGraph_adj n w b c).mp hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨⟨Equiv.swap b c, Subgroup.subset_closure ⟨b, c, h1, h2, rfl⟩⟩,
            Equiv.swap_apply_left b c⟩
        · exact ⟨⟨Equiv.swap c b, Subgroup.subset_closure ⟨c, b, h1, h2, rfl⟩⟩,
            Equiv.swap_apply_right c b⟩
      rw [← MulAction.orbit_eq_iff.mpr ih]
      exact hc

theorem card_closure_swap (n : ℕ) (w : Fin n → Fin n → ℝ) :
    Nat.card (Subgroup.closure
      {x : Equiv.Perm (Fin n) | ∃ i j, i < j ∧ 0 < w i j ∧ Equiv.swap i j = x}) =
      ∏ c : (swapGraph n w).ConnectedComponent, (Nat.card c.supp).factorial := by
  have hS : ∀ f ∈ {x : Equiv.Perm (Fin n) | ∃ i j, i < j ∧ 0 < w i j ∧ Equiv.swap i j = x},
      f.IsSwap := by
    rintro _ ⟨i, j, hij, -, rfl⟩
    exact ⟨i, j, hij.ne, rfl⟩
  have hmem : ∀ g : Equiv.Perm (Fin n), g ∈ Subgroup.closure
      {x : Equiv.Perm (Fin n) | ∃ i j, i < j ∧ 0 < w i j ∧ Equiv.swap i j = x} ↔
      (swapGraph n w).connectedComponentMk ∘ g = (swapGraph n w).connectedComponentMk := by
    intro g
    rw [mem_closure_isSwap hS]
    constructor
    · rintro ⟨-, h⟩
      funext x
      exact SimpleGraph.ConnectedComponent.sound
        ((mem_orbit_closure_swap_iff n w x (g x)).mp (h x)).symm
    · intro h
      exact ⟨Set.toFinite _, fun x => (mem_orbit_closure_swap_iff n w x (g x)).mpr
        (SimpleGraph.ConnectedComponent.exact (v := g x) (w := x) (congrFun h x)).symm⟩
  have : DecidableEq (swapGraph n w).ConnectedComponent := Classical.decEq _
  have hst := DomMulAct.stabilizer_card (swapGraph n w).connectedComponentMk
  simp only [Fintype.card_eq_nat_card] at hst
  exact (Nat.card_congr (Equiv.subtypeEquivRight hmem)).trans hst

theorem cor_quantum_cut_components (n : ℕ) (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hpos : ∃ i j, i < j ∧ 0 < w i j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ w' i j) ∧ (∀ i j, w i j = 0 → w' i j = 0) ∧
      ((univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w' p.1 p.2 ≠ 0).card : ℝ) ≤
        2 ^ 76 * (∑ c : (swapGraph n w).ConnectedComponent,
          Real.log ((Nat.card c.supp).factorial : ℝ)) / ε ^ 2 ∧
      ∀ d : ℕ,
        (quantumCutHamiltonian n d w' - (1 - ε) • quantumCutHamiltonian n d w).PosSemidef ∧
        ((1 + ε) • quantumCutHamiltonian n d w - quantumCutHamiltonian n d w').PosSemidef := by
  obtain ⟨i, j, hij, hwij⟩ := hpos
  have hne : Subgroup.closure
      {x : Equiv.Perm (Fin n) | ∃ i j, i < j ∧ 0 < w i j ∧ Equiv.swap i j = x} ≠ ⊥ := by
    intro h
    have hm : Equiv.swap i j ∈ Subgroup.closure
        {x : Equiv.Perm (Fin n) | ∃ i j, i < j ∧ 0 < w i j ∧ Equiv.swap i j = x} :=
      Subgroup.subset_closure ⟨i, j, hij, hwij, rfl⟩
    rw [h, Subgroup.mem_bot] at hm
    have h2 := congrArg (fun σ : Equiv.Perm (Fin n) => σ i) hm
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h2
    exact hij.ne' h2
  have hN : 2 ≤ Nat.card (Subgroup.closure
      {x : Equiv.Perm (Fin n) | ∃ i j, i < j ∧ 0 < w i j ∧ Equiv.swap i j = x}) := by
    have h1 := (Subgroup.one_lt_card_iff_ne_bot (H := Subgroup.closure
      {x : Equiv.Perm (Fin n) | ∃ i j, i < j ∧ 0 < w i j ∧ Equiv.swap i j = x})).mpr hne
    omega
  obtain ⟨w', h0, hs, hc, hd⟩ := cor_quantum_cut_subgroup n w hw hN hε0 hε1
  refine ⟨w', h0, hs, ?_, hd⟩
  rw [card_closure_swap, Nat.cast_prod, Real.log_prod] at hc
  · exact hc
  · intro c _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

end P0035
