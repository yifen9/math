module

public import B0096

@[expose] public section

namespace P0037

noncomputable section

open B0096 Lueck Filter Topology

theorem tendsto_sub_of_lift {p r a b : ℕ} [Fact p.Prime] {V : Type} [DecidableEq V]
    [MulAction (FreeGroup (Fin r)) V]
    (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r))))
    {L : AbstractSimplicialComplex V} (hL : IsInvariant (FreeGroup (Fin r)) L) (χ : ℤ)
    (hβ : ∀ (N : Subgroup (FreeGroup (Fin r))) [N.Normal] [N.FiniteIndex],
      quotientBetti (ZMod p) L N 3 = nullity M N ∧
        (quotientBetti (ZMod p) L N 2 : ℤ) = nullity M N + χ * N.index)
    (Γ' : Subgroup (FreeGroup (Fin r))) [Γ'.FiniteIndex]
    (hformula : ∀ c : ℕ → Subgroup (SemidirectGroup hL Γ'), IsResidualChain c →
      ∀ (k : Type) [Field k] (q : ℕ), 3 ≤ q →
        Tendsto (fun j => (groupBetti k (c j) q : ℝ) / (c j).index -
          (quotientBetti k L (((c j).comap SemidirectProduct.inr).map Γ'.subtype) (q - 1) : ℝ) /
            ((c j).comap SemidirectProduct.inr).index) atTop (𝓝 0))
    (Y : ℕ → Subgroup (SemidirectGroup hL Γ')) (Ξ : ℕ → Subgroup (FreeGroup (Fin r)))
    (_ : ∀ j, (Ξ j).Normal) (hY : IsResidualChain Y) (hΞ : IsResidualChain Ξ)
    (hle : ∀ j, Ξ j ≤ Γ')
    (hcomap : ∀ j, (Y j).comap SemidirectProduct.inr = (Ξ j).subgroupOf Γ') :
    Tendsto (fun j => (groupBetti (ZMod p) (Y j) 4 : ℝ) / (Y j).index -
        Γ'.index * normalizedNullity M (Ξ j)) atTop (𝓝 0) ∧
      Tendsto (fun j => (groupBetti (ZMod p) (Y j) 3 : ℝ) / (Y j).index -
        Γ'.index * (normalizedNullity M (Ξ j) + χ)) atTop (𝓝 0) := by
  have hmap : ∀ j, ((Y j).comap SemidirectProduct.inr).map Γ'.subtype = Ξ j := fun j => by
    rw [hcomap, Subgroup.subgroupOf_map_subtype, inf_of_le_left (hle j)]
  have hidx : ∀ j, ((Y j).comap SemidirectProduct.inr).index = (Ξ j).relIndex Γ' := fun j => by
    rw [hcomap]; rfl
  have q4 : ∀ j, (quotientBetti (ZMod p) L (((Y j).comap SemidirectProduct.inr).map
      Γ'.subtype) (4 - 1) : ℝ) / ((Y j).comap SemidirectProduct.inr).index =
        Γ'.index * normalizedNullity M (Ξ j) := fun j => by
    have := hΞ.1 j
    have := hΞ.2.1 j
    rw [hmap, hidx, show 4 - 1 = 3 from rfl, (hβ (Ξ j)).1,
      B0096.index_mul_normalizedNullity M (hle j)]
  have q3 : ∀ j, (quotientBetti (ZMod p) L (((Y j).comap SemidirectProduct.inr).map
      Γ'.subtype) (3 - 1) : ℝ) / ((Y j).comap SemidirectProduct.inr).index =
        Γ'.index * (normalizedNullity M (Ξ j) + χ) := fun j => by
    have := hΞ.1 j
    have := hΞ.2.1 j
    have h2 : (quotientBetti (ZMod p) L (Ξ j) 2 : ℝ) = nullity M (Ξ j) + χ * (Ξ j).index := by
      exact_mod_cast (hβ (Ξ j)).2
    have hK : (0 : ℝ) < Γ'.index := Nat.cast_pos.2 Subgroup.index_pos
    have hN : (0 : ℝ) < (Ξ j).index := Nat.cast_pos.2 Subgroup.index_pos
    have hrel : ((Ξ j).index : ℝ) = (Ξ j).relIndex Γ' * Γ'.index := by
      rw [← Subgroup.relIndex_mul_index (hle j), Nat.cast_mul]
    have hR : (0 : ℝ) < (Ξ j).relIndex Γ' := by
      rw [hrel] at hN; exact pos_of_mul_pos_left hN hK.le
    rw [hmap, hidx, show 3 - 1 = 2 from rfl, h2, normalizedNullity, hrel]
    field_simp
  refine ⟨(hformula Y hY (ZMod p) 4 (by norm_num)).congr fun j => ?_,
    (hformula Y hY (ZMod p) 3 (by norm_num)).congr fun j => ?_⟩
  · rw [q4]
  · rw [q3]

theorem tendsto_of_lift {p r a b : ℕ} [Fact p.Prime] {V : Type} [DecidableEq V]
    [MulAction (FreeGroup (Fin r)) V]
    (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r))))
    {L : AbstractSimplicialComplex V} (hL : IsInvariant (FreeGroup (Fin r)) L) (χ : ℤ)
    (hβ : ∀ (N : Subgroup (FreeGroup (Fin r))) [N.Normal] [N.FiniteIndex],
      quotientBetti (ZMod p) L N 3 = nullity M N ∧
        (quotientBetti (ZMod p) L N 2 : ℤ) = nullity M N + χ * N.index)
    (Γ' : Subgroup (FreeGroup (Fin r))) [Γ'.FiniteIndex]
    (hformula : ∀ c : ℕ → Subgroup (SemidirectGroup hL Γ'), IsResidualChain c →
      ∀ (k : Type) [Field k] (q : ℕ), 3 ≤ q →
        Tendsto (fun j => (groupBetti k (c j) q : ℝ) / (c j).index -
          (quotientBetti k L (((c j).comap SemidirectProduct.inr).map Γ'.subtype) (q - 1) : ℝ) /
            ((c j).comap SemidirectProduct.inr).index) atTop (𝓝 0))
    (Y : ℕ → Subgroup (SemidirectGroup hL Γ')) (Ξ : ℕ → Subgroup (FreeGroup (Fin r)))
    (_ : ∀ j, (Ξ j).Normal) (hY : IsResidualChain Y) (hΞ : IsResidualChain Ξ)
    (hle : ∀ j, Ξ j ≤ Γ')
    (hcomap : ∀ j, (Y j).comap SemidirectProduct.inr = (Ξ j).subgroupOf Γ') (ν₀ : ℝ)
    (hν : Tendsto (fun j => normalizedNullity M (Ξ j)) atTop (𝓝 ν₀)) :
    Tendsto (fun j => (groupBetti (ZMod p) (Y j) 4 : ℝ) / (Y j).index) atTop
        (𝓝 (Γ'.index * ν₀)) ∧
      Tendsto (fun j => (groupBetti (ZMod p) (Y j) 3 : ℝ) / (Y j).index) atTop
        (𝓝 (Γ'.index * (ν₀ + χ))) := by
  obtain ⟨h4, h3⟩ := tendsto_sub_of_lift M hL χ hβ Γ' hformula Y Ξ hΞ.1 hY hΞ hle hcomap
  refine ⟨?_, ?_⟩
  · have := h4.add ((tendsto_const_nhds (x := (Γ'.index : ℝ))).mul hν)
    rw [zero_add] at this
    exact this.congr fun j => sub_add_cancel _ _
  · have := h3.add ((tendsto_const_nhds (x := (Γ'.index : ℝ))).mul
      (hν.add (tendsto_const_nhds (x := (χ : ℝ)))))
    rw [zero_add] at this
    exact this.congr fun j => sub_add_cancel _ _

theorem cor_transfer (p : ℕ) [Fact p.Prime] (r a b : ℕ) (hb : 1 ≤ b)
    (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r)))) :
    ∃ (V : Type) (_ : DecidableEq V) (_ : MulAction (FreeGroup (Fin r)) V)
      (L : AbstractSimplicialComplex V) (hL : IsInvariant (FreeGroup (Fin r)) L) (χ : ℤ)
      (S : Finset (FreeGroup (Fin r))), 1 ∉ S ∧
      ∀ (Γ' : Subgroup (FreeGroup (Fin r))) [Γ'.Normal] [Γ'.FiniteIndex], (∀ s ∈ S, s ∉ Γ') →
        (∃ (X : PrecubicalSet) (v : X.cube 0), X.IsSpecial ∧ X.IsCompact ∧ X.IsConnected ∧
          (0 < r → X.HasDimension 5) ∧
          Nonempty (SemidirectGroup hL Γ' ≃* X.FundamentalGroup v)) ∧
        ∀ (Ξ : ℕ → Subgroup (FreeGroup (Fin r))) (_ : ∀ j, (Ξ j).Normal), IsResidualChain Ξ →
          (∀ j, Ξ j ≤ Γ') →
          (∀ j, ∃ e, (Ξ j).index = p ^ e) →
          ∃ Y : ℕ → Subgroup (SemidirectGroup hL Γ'), IsResidualChain Y ∧
            (∀ j, (Y j).comap SemidirectProduct.inr = (Ξ j).subgroupOf Γ') ∧
            (∀ j, ∃ e, (Y j).index = p ^ e) ∧
            Tendsto (fun j => (groupBetti (ZMod p) (Y j) 4 : ℝ) / (Y j).index -
              Γ'.index * normalizedNullity M (Ξ j)) atTop (𝓝 0) ∧
            Tendsto (fun j => (groupBetti (ZMod p) (Y j) 3 : ℝ) / (Y j).index -
              Γ'.index * (normalizedNullity M (Ξ j) + χ)) atTop (𝓝 0) := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  obtain ⟨V, _, _, L, hL, hfree, horb, hloc, hdim, χ, hβ⟩ := exists_realisation (p := p) M
  obtain ⟨S, hS1, hS⟩ := specialRealisation r V L hL hfree horb hloc
  refine ⟨V, inferInstance, inferInstance, L, hL, χ, S, hS1, fun Γ' _ _ hΓ' => ?_⟩
  obtain ⟨⟨X, v, -, hcpt, hconn, hdimX, he, hspec⟩, -, hlift, hformula⟩ := hS Γ'
  refine ⟨⟨X, v, hspec hΓ', hcpt, hconn, fun hr => hdimX hr 3 hdim, he⟩,
    fun Ξ hn hΞ hle hp => ?_⟩
  obtain ⟨Y, hY, hcomap, hYp⟩ := hlift p Fact.out Ξ hΞ hle hp
  exact ⟨Y, hY, hcomap, hYp, tendsto_sub_of_lift M hL χ hβ Γ' hformula Y Ξ hn hY hΞ hle hcomap⟩

end

end P0037
