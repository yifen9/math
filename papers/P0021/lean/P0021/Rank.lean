module

public import P0021.Chains

@[expose] public section

namespace P0021

open Filter Topology B0080 B0080.Statements

theorem cor_chain_dependence : ∀ (p : ℕ) [Fact p.Prime], ∃ (G : Type) (_ : Group G) (a b : ℕ)
    (A : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) G)), Group.FG G ∧ HasPropertyT G ∧
      ¬ ∃ L : ℝ, ∀ c : ℕ → Subgroup G, IsResidualChain c → (∀ j, ∃ e, (c j).index = p ^ e) →
        Tendsto (fun j => normalizedRank A (c j)) atTop (𝓝 L) := by
  intro p _
  obtain ⟨G, _, a, b, A, c, c', hfg, hT, hc, hc', hi, hi', hlim, hb, -⟩ := thm_rank p
  refine ⟨G, inferInstance, a, b, A, hfg, hT, fun ⟨L, hL⟩ => ?_⟩
  have h1 : L = b := tendsto_nhds_unique (hL c hc hi) hlim
  have h2 : L ≤ b - 1 := le_of_tendsto' (hL c' hc' hi') hb
  linarith

theorem cor_rank_nested : ∀ (p : ℕ) [Fact p.Prime], ∃ (G : Type) (_ : Group G) (a b : ℕ)
    (A : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) G)) (c c' : ℕ → Subgroup G) (L : ℝ),
    Group.FG G ∧ HasPropertyT G ∧ Infinite G ∧ IsResidualChain c ∧ IsResidualChain c' ∧
    (∀ j, ∃ e, (c j).index = p ^ e) ∧ (∀ j, ∃ e, (c' j).index = p ^ e) ∧ (∀ j, c j ≤ c' j) ∧
    Tendsto (fun j => normalizedRank A (c j)) atTop (𝓝 (b : ℝ)) ∧
    (∀ j, normalizedRank A (c' j) ≤ (b : ℝ) - 1) ∧
    Tendsto (fun j => normalizedRank A (c' j)) atTop (𝓝 L) ∧ L ≤ (b : ℝ) - 1 ∧
    ∀ ε > 0, ∃ c'' : ℕ → Subgroup G, IsResidualChain c'' ∧ (∀ j, ∃ e, (c'' j).index = p ^ e) ∧
      ∃ L'' : ℝ, Tendsto (fun j => normalizedRank A (c'' j)) atTop (𝓝 L'') ∧
        (b : ℝ) - ε < L'' ∧ L'' < b := by
  intro p _
  have hp : p.Prime := Fact.out
  have : CharP (ZMod p) (Lueck.Setting.ofPrime p).p := ZMod.charP p
  obtain ⟨r, a, b, M, ⟨c₁, L₁, h₁, p₁, hL₁, terms⟩, ⟨c₂, h₂, p₂⟩, small⟩ :=
    (Lueck.Setting.ofPrime p).exists_counterexample (ZMod p)
  obtain ⟨G, _, ι, hfg, hT, -, hchain⟩ := thm_embedding p hp (FreeGroup (Fin r))
  obtain ⟨d₁, hd₁, hi₁, hc₁, -⟩ := hchain c₁.term (isResidualChain_term c₁) p₁
  obtain ⟨d₂, hd₂, hi₂, hc₂, -⟩ := hchain c₂.term (isResidualChain_term c₂) p₂
  have hnrk₂ : ∀ j, normalizedRank (M.map fun x => x.mapDomain ι) (d₁ j ⊓ d₂ j) =
      b - Lueck.normalizedNullity M (c₁.term j ⊓ c₂.term j) := by
    intro j
    have := hd₁.1 j
    have := hd₂.1 j
    have := hd₁.2.1 j
    have := hd₂.2.1 j
    rw [normalizedRank_map, Subgroup.comap_inf, hc₁, hc₂, normalizedRank_eq_sub, Fintype.card_fin]
  have hν : Tendsto (fun j => Lueck.normalizedNullity M (c₁.term j ⊓ c₂.term j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
      (fun j => Lueck.normalizedNullity_nonneg _ _) fun j => ?_
    exact Lueck.normalizedNullity_le M inf_le_right
      (exists_relIndex_of_le hp inf_le_right (exists_index_inf hp (p₁ j) (p₂ j)))
  have hlim : Tendsto (fun j => normalizedRank (M.map fun x => x.mapDomain ι) (d₁ j ⊓ d₂ j))
      atTop (𝓝 (b : ℝ)) := by
    rw [funext hnrk₂]
    simpa using hν.const_sub (b : ℝ)
  have hbd : ∀ j, normalizedRank (M.map fun x => x.mapDomain ι) (d₁ j) ≤ (b : ℝ) - 1 := by
    intro j
    rw [normalizedRank_map_chain ι M c₁ d₁ hd₁ hc₁]
    linarith [terms j]
  have hlim' : Tendsto (fun j => normalizedRank (M.map fun x => x.mapDomain ι) (d₁ j)) atTop
      (𝓝 ((b : ℝ) - L₁)) := by
    rw [funext (normalizedRank_map_chain ι M c₁ d₁ hd₁ hc₁)]
    exact h₁.const_sub (b : ℝ)
  have he₂ : IsResidualChain fun j => d₁ j ⊓ d₂ j := hd₁.inf hd₂
  have hi₂' : ∀ j, ∃ e, (d₁ j ⊓ d₂ j).index = p ^ e := by
    intro j
    have := hd₁.1 j
    exact exists_index_inf hp (hi₁ j) (hi₂ j)
  have hle : ∀ j, d₁ j ⊓ d₂ j ≤ d₁ j := fun j => inf_le_left
  have hinf : Infinite G :=
    infinite_of_gap (fun N => normalizedRank (M.map fun x => x.mapDomain ι) N) he₂ hd₁ one_pos
      hlim hbd
  have hsmall : ∀ ε > 0, ∃ c'' : ℕ → Subgroup G, IsResidualChain c'' ∧
      (∀ j, ∃ e, (c'' j).index = p ^ e) ∧
      ∃ L'' : ℝ, Tendsto (fun j => normalizedRank (M.map fun x => x.mapDomain ι) (c'' j)) atTop
        (𝓝 L'') ∧ (b : ℝ) - ε < L'' ∧ L'' < b := by
    intro ε hε
    obtain ⟨c₃, L₃, h₃, p₃, hL₃, hL₃'⟩ := small ε hε
    obtain ⟨d₃, hd₃, hi₃, hc₃, -⟩ := hchain c₃.term (isResidualChain_term c₃) p₃
    refine ⟨d₃, hd₃, hi₃, b - L₃, ?_, by linarith, by linarith⟩
    rw [funext (normalizedRank_map_chain ι M c₃ d₃ hd₃ hc₃)]
    exact h₃.const_sub (b : ℝ)
  exact ⟨G, inferInstance, a, b, M.map fun x => x.mapDomain ι, fun j => d₁ j ⊓ d₂ j, d₁,
    b - L₁, hfg, hT, hinf, he₂, hd₁, hi₂', hi₁, hle, hlim, hbd, hlim', by linarith, hsmall⟩

theorem explicit_counterexample (p : ℕ) [Fact p.Prime] :
    ∃ (r : ℕ) (M : Matrix (Fin (6 * p ^ 12)) (Fin (12 * p ^ 6 * (2 * p ^ 3 + 1)))
      (MonoidAlgebra (ZMod p) (FreeGroup (Fin r))))
      (c₁ c₂ : Lueck.ResidualChain (FreeGroup (Fin r))) (L₁ : ℝ),
      Lueck.HasLimit M c₁ L₁ ∧ c₁.IsPChain p ∧ 6 ≤ L₁ ∧
      (∀ n, 6 ≤ Lueck.normalizedNullity M (c₁.term n)) ∧ Lueck.HasLimit M c₂ 0 ∧
      c₂.IsPChain p := by
  have : CharP (ZMod p) (Lueck.Setting.ofPrime p).p := ZMod.charP p
  obtain ⟨e⟩ := (Lueck.Setting.ofPrime p).nonempty_mulEquiv_freeGroup
  have hfr : Module.finrank (ZMod (Lueck.Setting.ofPrime p).p) (Lueck.Setting.ofPrime p).F = 6 :=
    GaloisField.finrank p (by decide : (6 : ℕ) ≠ 0)
  have hF : Fintype.card (Lueck.Setting.ofPrime p).F = p ^ 6 := by
    rw [(Lueck.Setting.ofPrime p).card_F]
    change (p ^ 3) ^ 2 = p ^ 6
    ring
  have hI : Fintype.card ((Lueck.Setting.ofPrime p).Equation ×
      Fin (Module.finrank (ZMod (Lueck.Setting.ofPrime p).p) (Lueck.Setting.ofPrime p).F)) =
      6 * p ^ 12 := by
    simp only [Lueck.Setting.Equation, Fintype.card_prod, Fintype.card_fin, hF, hfr]
    ring
  have hJ : Fintype.card ((Lueck.Setting.ofPrime p).Unknown ×
      Fin (Module.finrank (ZMod (Lueck.Setting.ofPrime p).p) (Lueck.Setting.ofPrime p).F)) =
      12 * p ^ 6 * (2 * p ^ 3 + 1) := by
    simp only [Lueck.Setting.Unknown, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, hF,
      hfr]
    change (p ^ 6 + p ^ 6) * (2 * p ^ 3 + 1) * 6 = 12 * p ^ 6 * (2 * p ^ 3 + 1)
    ring
  let basis := Module.finBasis (ZMod (Lueck.Setting.ofPrime p).p) (Lueck.Setting.ofPrime p).F
  let M := ((Lueck.inCoordinates basis (Lueck.Setting.ofPrime p).M).submatrix
    (Fintype.equivFinOfCardEq hI).symm (Fintype.equivFinOfCardEq hJ).symm).map fun x =>
      (x.map (ZMod.castHom dvd_rfl (ZMod p)).toAddMonoidHom).mapDomain e
  have same : ∀ (N : Subgroup (FreeGroup (Fin (((Lueck.Setting.ofPrime p).q - 1) ^ 2))))
      [N.Normal] [N.FiniteIndex], Lueck.nullity M N =
        6 * Lueck.nullity (Lueck.Setting.ofPrime p).M (N.comap e.toMonoidHom) := by
    intro N _ _
    exact ((Lueck.nullity_transport (Lueck.inCoordinates basis (Lueck.Setting.ofPrime p).M)
      (ZMod.castHom dvd_rfl (ZMod p)) e (Fintype.equivFinOfCardEq hI).symm
      (Fintype.equivFinOfCardEq hJ).symm N).trans
        (Lueck.nullity_inCoordinates basis (Lueck.Setting.ofPrime p).M _)).trans (by rw [hfr])
  let move (c : Lueck.ResidualChain (Lueck.Setting.ofPrime p).H) :=
    c.comap e.symm.toMonoidHom e.symm.injective
  have scale : ∀ c n, Lueck.normalizedNullity M ((move c).term n) =
      6 * Lueck.normalizedNullity (Lueck.Setting.ofPrime p).M (c.term n) := by
    intro c n
    have back : ((move c).term n).comap e.toMonoidHom = c.term n :=
      Subgroup.ext fun g => by simp [move, Lueck.ResidualChain.comap]
    rw [Lueck.normalizedNullity, same,
      ← Subgroup.index_comap_of_surjective _ (f := e.toMonoidHom) e.surjective]
    simp only [back, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, Lueck.normalizedNullity]
  obtain ⟨L, h, large⟩ := (Lueck.Setting.ofPrime p).large_limit
  refine ⟨_, M, move (Lueck.Setting.ofPrime p).congruenceChain, move
    ((Lueck.Setting.ofPrime p).unwoundChain ⟨(· + 2), fun _ _ h => Nat.add_le_add_right h 2⟩),
    6 * L, ?_, fun n => ((Lueck.Setting.ofPrime p).isPChain_congruenceChain n).comap _, by linarith,
    fun n => ?_, ?_, fun n => ((Lueck.Setting.ofPrime p).isPChain_unwoundChain _ n).comap _⟩
  · exact (h.const_mul (6 : ℝ)).congr fun n => (scale _ n).symm
  · rw [scale]
    linarith [(Lueck.Setting.ofPrime p).one_le_congruenceChain n]
  · have h0 : Lueck.HasLimit M (move ((Lueck.Setting.ofPrime p).unwoundChain
        ⟨(· + 2), fun _ _ h => Nat.add_le_add_right h 2⟩)) (6 * 0) :=
      ((Lueck.Setting.ofPrime p).zero_limit.const_mul (6 : ℝ)).congr fun n => (scale _ n).symm
    rwa [mul_zero] at h0

theorem thm_rank_explicit : ∀ (p : ℕ) [Fact p.Prime], ∃ (G : Type) (_ : Group G)
    (A : Matrix (Fin (6 * p ^ 12)) (Fin (12 * p ^ 6 * (2 * p ^ 3 + 1))) (MonoidAlgebra (ZMod p) G))
    (c c' : ℕ → Subgroup G),
    Group.FG G ∧ HasPropertyT G ∧ IsResidualChain c ∧ IsResidualChain c' ∧
    (∀ j, ∃ e, (c j).index = p ^ e) ∧ (∀ j, ∃ e, (c' j).index = p ^ e) ∧
    Tendsto (fun j => normalizedRank A (c j)) atTop
      (𝓝 ((12 * p ^ 6 * (2 * p ^ 3 + 1) : ℕ) : ℝ)) ∧
    (∀ j, normalizedRank A (c' j) ≤ ((12 * p ^ 6 * (2 * p ^ 3 + 1) : ℕ) : ℝ) - 6) ∧
    ∃ L : ℝ, Tendsto (fun j => normalizedRank A (c' j)) atTop (𝓝 L) := by
  intro p _
  obtain ⟨r, M, c₁, c₂, L₁, h₁, p₁, -, terms, h₂, p₂⟩ := explicit_counterexample p
  obtain ⟨G, _, ι, hfg, hT, -, hchain⟩ := thm_embedding p Fact.out (FreeGroup (Fin r))
  obtain ⟨d₁, hd₁, hi₁, hc₁, -⟩ := hchain c₁.term (isResidualChain_term c₁) p₁
  obtain ⟨d₂, hd₂, hi₂, hc₂, -⟩ := hchain c₂.term (isResidualChain_term c₂) p₂
  refine ⟨G, inferInstance, M.map fun x => x.mapDomain ι, d₂, d₁, hfg, hT, hd₂, hd₁, hi₂, hi₁,
    ?_, fun j => ?_, ((12 * p ^ 6 * (2 * p ^ 3 + 1) : ℕ) : ℝ) - L₁, ?_⟩
  · rw [funext (normalizedRank_map_chain ι M c₂ d₂ hd₂ hc₂)]
    have h := h₂.const_sub ((12 * p ^ 6 * (2 * p ^ 3 + 1) : ℕ) : ℝ)
    rw [sub_zero] at h
    exact h
  · rw [normalizedRank_map_chain ι M c₁ d₁ hd₁ hc₁]
    linarith [terms j]
  · rw [funext (normalizedRank_map_chain ι M c₁ d₁ hd₁ hc₁)]
    exact h₁.const_sub ((12 * p ^ 6 * (2 * p ^ 3 + 1) : ℕ) : ℝ)

end P0021
