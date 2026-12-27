module

public import B0096

@[expose] public section

namespace P0037

noncomputable section

open B0096 Module

section Complexes

variable {k : Type*} [Field k] {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]

theorem finrank_range_sub_le {B B' : ∀ n, C (n + 1) →ₗ[k] C n} [∀ n, FiniteDimensional k (C n)]
    (D : ∀ n, C n →ₗ[k] C n) (n : ℕ) (hD : (D n).comp (B n) = (B' n).comp (D (n + 1))) :
    (finrank k (LinearMap.range (B n)) : ℤ) - finrank k (LinearMap.range (B' n)) ≤
        finrank k (LinearMap.ker (D n)) ∧
      (finrank k (LinearMap.range (B' n)) : ℤ) - finrank k (LinearMap.range (B n)) ≤
        finrank k (LinearMap.ker (D (n + 1))) := by
  have h1 := finrank_range_le_finrank_range_comp_add (D n) (B n)
  have h3 := finrank_range_le_finrank_range_comp_add (B' n) (D (n + 1))
  have h4 := LinearMap.finrank_range_add_finrank_ker (D (n + 1))
  have h5 := LinearMap.finrank_range_add_finrank_ker (B' n)
  have h6 : finrank k (LinearMap.range ((D n).comp (B n))) ≤ finrank k (LinearMap.range (B n)) := by
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  have h7 : finrank k (LinearMap.range ((B' n).comp (D (n + 1)))) ≤
      finrank k (LinearMap.range (B' n)) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  rw [hD] at h1 h6
  constructor <;> omega

theorem betti_succ_sub_le {B B' : ∀ n, C (n + 1) →ₗ[k] C n} [∀ n, FiniteDimensional k (C n)]
    (hB : IsComplex B) (hB' : IsComplex B') (D : ∀ n, C n →ₗ[k] C n)
    (hD : ∀ n, (D n).comp (B n) = (B' n).comp (D (n + 1))) (m : ℕ) :
    (betti B (m + 1) : ℤ) - betti B' (m + 1) ≤
        finrank k (LinearMap.ker (D (m + 1))) + finrank k (LinearMap.ker (D (m + 2))) ∧
      -((finrank k (LinearMap.ker (D m)) : ℤ) + finrank k (LinearMap.ker (D (m + 1)))) ≤
        (betti B (m + 1) : ℤ) - betti B' (m + 1) := by
  rw [betti_succ_eq hB, betti_succ_eq hB']
  obtain ⟨h1, h2⟩ := finrank_range_sub_le D m (hD m)
  obtain ⟨h3, h4⟩ := finrank_range_sub_le D (m + 1) (hD (m + 1))
  have h4' : (finrank k (LinearMap.range (B' (m + 1))) : ℤ) -
      finrank k (LinearMap.range (B (m + 1))) ≤ finrank k (LinearMap.ker (D (m + 2))) := h4
  constructor <;> omega

theorem abs_betti_succ_sub_le_max {B B' : ∀ n, C (n + 1) →ₗ[k] C n}
    [∀ n, FiniteDimensional k (C n)] (hB : IsComplex B) (hB' : IsComplex B')
    (D : ∀ n, C n →ₗ[k] C n) (hD : ∀ n, (D n).comp (B n) = (B' n).comp (D (n + 1))) (m : ℕ) :
    |(betti B (m + 1) : ℤ) - betti B' (m + 1)| ≤
      finrank k (LinearMap.ker (D (m + 1))) +
        max (finrank k (LinearMap.ker (D m))) (finrank k (LinearMap.ker (D (m + 2)))) := by
  obtain ⟨h1, h2⟩ := betti_succ_sub_le hB hB' D hD m
  have h3 := le_max_left (finrank k (LinearMap.ker (D m))) (finrank k (LinearMap.ker (D (m + 2))))
  have h4 := le_max_right (finrank k (LinearMap.ker (D m))) (finrank k (LinearMap.ker (D (m + 2))))
  generalize max (finrank k (LinearMap.ker (D m))) (finrank k (LinearMap.ker (D (m + 2)))) = x
    at h3 h4 ⊢
  rw [abs_le]
  constructor <;> omega

end Complexes

theorem nat_bound {N k₂ k₃ k₄ I a₂ a₃ a₄ m : ℕ} (e₂ : N * k₂ ≤ (m + 2) * (I * a₂))
    (e₃ : N * k₃ ≤ (m + 3) * (I * a₃)) (e₄ : N * k₄ ≤ (m + 4) * (I * a₄)) :
    N * (k₃ + max k₂ k₄) ≤ I * ((m + 3) * a₃ + max ((m + 2) * a₂) ((m + 4) * a₄)) := by
  have hM : N * max k₂ k₄ ≤ I * max ((m + 2) * a₂) ((m + 4) * a₄) := by
    rcases le_total k₂ k₄ with h | h
    · rw [max_eq_right h]
      calc N * k₄ ≤ (m + 4) * (I * a₄) := e₄
        _ = I * ((m + 4) * a₄) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right _ _)
    · rw [max_eq_left h]
      calc N * k₂ ≤ (m + 2) * (I * a₂) := e₂
        _ = I * ((m + 2) * a₂) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (le_max_left _ _)
  have h3 : N * k₃ ≤ I * ((m + 3) * a₃) := e₃.trans_eq (by ring)
  rw [mul_add, mul_add]
  exact Nat.add_le_add h3 hM

section Growth

open Finsupp PrecubicalSet Pointwise

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V}

local notation "𝒴" => salvettiComplex (subdivisionGraph L) (subdivisionGraph_adj_iff L)

theorem abs_groupBetti_sub_le_max (hL : IsInvariant (FreeGroup (Fin r)) L)
    {Γ' : Subgroup (FreeGroup (Fin r))}
    [hf : Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)]
    [hLf : Fact (IsInvariant (FreeGroup (Fin r)) L)]
    (Λ : Subgroup (SemidirectGroup hL Γ')) [Λ.Normal] (k : Type) [Field k] (R : ℕ) {R₀ : ℕ}
    (hR₀ : ∀ s ∈ L.faces, ∀ u ∈ s, ∀ w ∈ s,
      ((orbitCoordinate (Γ := FreeGroup (Fin r)) u)⁻¹ * orbitCoordinate w).norm ≤ R₀)
    (hR : R₀ ≤ R) (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) [Γ'.FiniteIndex] [Λ.FiniteIndex]
    (N : ℕ)
    (hN : ∀ (s : L.faces) (m : ℕ), 0 < m → m < N →
      (SemidirectProduct.inl (PresentedGroup.of s ^ m) : SemidirectGroup hL Γ') ∉ Λ) (m : ℕ) :
    (N : ℝ) * |(groupBetti k Λ (m + 3) : ℝ) / Λ.index -
      (quotientBetti k L (chainSubgroup hL Λ) (m + 2) : ℝ) /
        (Λ.comap SemidirectProduct.inr).index| ≤
      ((m + 3) * Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (m + 3))) +
        max ((m + 2) *
          Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (m + 2))))
        ((m + 4) *
          Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (m + 4)))) :
        ℕ) := by
  have hG : ∀ n, Finite (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube n)) :=
    fun n => finite_salvetti_orbits hL Γ' horb hloc n
  have hQ : ∀ n, Finite (MulAction.orbitRel.Quotient Λ ((𝒴).cube n)) := fun n => by
    have := hG n
    exact finite_orbitRel_subgroup Λ
  have hS : ∀ n, Finite (MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n)) :=
    finite_chain_orbits hL Λ
  have hcard : ∀ n, Nat.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube (n + 1))) =
      Λ.index * Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (n + 1))) :=
    fun n => card_orbitRel_subgroup Λ (fun g y h => salvetti_free hL g y h)
  have hqB := quotientBetti_eq_betti_chain (Γ := FreeGroup (Fin r)) k (L := L)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hf.out (chainSubgroup hL Λ) (m + 2)
  have hβ : groupBetti k Λ (m + 3) =
      betti (C := fun n => MulAction.orbitRel.Quotient Λ ((𝒴).cube n) →₀ k)
        (fun n => descend Λ (cubicalBoundary k 𝒴 n)) (m + 3) := by
    rw [groupBetti_eq_betti R k hL Γ' hR₀ hR Λ (m + 3)]
    exact betti_descend_collapse R k hL Γ' hR₀ hR horb hloc Λ m
  have hβ0 := betti_faceBoundary_descend hL Λ k (m + 1)
  have hD : ∀ n, (descend Λ (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k n)).comp
      (descend Λ (cubicalBoundary k 𝒴 n)) =
      (descend Λ (faceBoundary k 𝒴 false n)).comp
        (descend Λ (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (n + 1))) :=
    fun n => by
      rw [← descend_comp Λ (isEquivariant_twistMap k hL Γ' n),
        ← descend_comp Λ (isEquivariant_faceBoundary k hL Γ' n),
        twistMap_comp_cubicalBoundary]
  have hdiff := abs_betti_succ_sub_le_max
    (isComplex_descend Λ (isEquivariant_salvettiBoundary k hL Γ')
      (isComplex_cubicalBoundary (k := k) (X := 𝒴)))
    (isComplex_descend Λ (isEquivariant_faceBoundary k hL Γ')
      (faceBoundary_comp (k := k) (X := 𝒴) (b := false)))
    (fun n => descend Λ (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k n)) hD (m + 2)
  have hk : ∀ n, N * Module.finrank k (LinearMap.ker (descend Λ
      (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (n + 1)))) ≤
      (n + 1) * (Λ.index *
        Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (n + 1)))) :=
    fun n => by
      rw [← hcard]
      exact finrank_ker_descend_twistMap_le k hL Λ N hN
  have hidx : (0 : ℝ) < Λ.index := by
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hidx' : (0 : ℝ) < (Λ.comap SemidirectProduct.inr).index := by
    have : (Λ.comap SemidirectProduct.inr).FiniteIndex := inferInstance
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hratio : ((Nat.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0)) *
      quotientBetti k L (chainSubgroup hL Λ) (m + 2) : ℕ) : ℝ) / Λ.index =
      (quotientBetti k L (chainSubgroup hL Λ) (m + 2) : ℝ) /
        (Λ.comap SemidirectProduct.inr).index := by
    by_cases hc : Nat.card (MulAction.orbitRel.Quotient Γ' (chainSet L 0)) = 0
    · have hcE : IsEmpty (chainSet L 0) := ⟨fun σ => by
        have := hG 1
        have : Nonempty (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube 1)) :=
          ⟨Quotient.mk _ ⟨(1, σ.1), σ.2⟩⟩
        have hpos := Nat.card_pos (α := MulAction.orbitRel.Quotient (SemidirectGroup hL Γ')
          ((𝒴).cube 1))
        rw [card_salvetti_orbits_one hL] at hpos
        omega⟩
      rw [hqB, betti_chain_eq_zero hL Λ hcE k]
      simp
    · have h := card_vertex_orbits_mul_index hL Λ
      have h' : Nat.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0)) *
          (Λ.comap SemidirectProduct.inr).index = Λ.index := Nat.eq_of_mul_eq_mul_right
        (Nat.pos_of_ne_zero hc) h
      rw [div_eq_div_iff hidx.ne' hidx'.ne']
      rw [← h']
      push_cast
      ring
  have hK : N * (Module.finrank k (LinearMap.ker (descend Λ
      (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2 + 1)))) +
      max (Module.finrank k (LinearMap.ker (descend Λ
        (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2)))))
      (Module.finrank k (LinearMap.ker (descend Λ
        (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2 + 2)))))) ≤
      Λ.index * ((m + 3) * Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ')
        ((𝒴).cube (m + 3))) + max ((m + 2) * Nat.card (MulAction.orbitRel.Quotient
        (SemidirectGroup hL Γ') ((𝒴).cube (m + 2)))) ((m + 4) * Nat.card
        (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (m + 4))))) :=
    nat_bound (hk (m + 1)) (hk (m + 2)) (hk (m + 3))
  have h1 : |(betti (C := fun n => MulAction.orbitRel.Quotient Λ ((𝒴).cube n) →₀ k)
      (fun n => descend Λ (cubicalBoundary k 𝒴 n)) (m + 3) : ℝ) -
      (betti (C := fun n => MulAction.orbitRel.Quotient Λ ((𝒴).cube n) →₀ k)
      (fun n => descend Λ (faceBoundary k 𝒴 false n)) (m + 3) : ℝ)| ≤
      (Module.finrank k (LinearMap.ker (descend Λ
      (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2 + 1)))) +
      max (Module.finrank k (LinearMap.ker (descend Λ
        (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2)))))
      (Module.finrank k (LinearMap.ker (descend Λ
        (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2 + 2))))) : ℕ) := by
    push_cast
    exact_mod_cast hdiff
  rw [← hratio, ← sub_div, abs_div, abs_of_pos hidx, ← mul_div_assoc, div_le_iff₀ hidx, hβ,
    hqB, ← hβ0]
  calc (N : ℝ) * |_ - _| ≤ N * _ := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
    _ ≤ _ := by
      rw [mul_comm _ (Λ.index : ℝ)]
      exact_mod_cast hK

end Growth

end

end P0037
