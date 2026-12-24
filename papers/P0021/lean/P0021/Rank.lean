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

end P0021
