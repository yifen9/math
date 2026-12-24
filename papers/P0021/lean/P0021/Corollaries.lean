module

public import P0021.Cayley

@[expose] public section

namespace P0021

open Filter Topology B0080 B0080.Statements

theorem cor_rank_field (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    ∃ (G : Type) (_ : Group G) (a b : ℕ) (A : Matrix (Fin a) (Fin b) (MonoidAlgebra k G))
      (c c' : ℕ → Subgroup G), Group.FG G ∧ HasPropertyT G ∧ IsResidualChain c ∧
      IsResidualChain c' ∧ (∀ j, ∃ e, (c j).index = p ^ e) ∧
      (∀ j, ∃ e, (c' j).index = p ^ e) ∧
      Tendsto (fun j => normalizedRank A (c j)) atTop (𝓝 (b : ℝ)) ∧
      (∀ j, normalizedRank A (c' j) ≤ (b : ℝ) - 1) ∧
      ∃ L : ℝ, Tendsto (fun j => normalizedRank A (c' j)) atTop (𝓝 L) := by
  have : CharP k (Lueck.Setting.ofPrime p).p := inferInstanceAs (CharP k p)
  obtain ⟨r, a, b, M, ⟨c₁, L, h₁, p₁, -, terms⟩, ⟨c₂, h₂, p₂⟩, -⟩ :=
    (Lueck.Setting.ofPrime p).exists_counterexample k
  obtain ⟨G, _, ι, hfg, hT, -, hchain⟩ := thm_embedding p Fact.out (FreeGroup (Fin r))
  obtain ⟨d₁, hd₁, hi₁, hc₁, -⟩ := hchain c₁.term (isResidualChain_term c₁) p₁
  obtain ⟨d₂, hd₂, hi₂, hc₂, -⟩ := hchain c₂.term (isResidualChain_term c₂) p₂
  have key : ∀ (c : Lueck.ResidualChain (FreeGroup (Fin r))) (d : ℕ → Subgroup G),
      IsResidualChain d → (∀ j, (d j).comap ι = c.term j) → ∀ j,
        normalizedRank (M.map fun x => x.mapDomain ι) (d j) =
          b - Lueck.normalizedNullity M (c.term j) := by
    intro c d hd hc j
    have := hd.1 j
    have := hd.2.1 j
    rw [normalizedRank_map, hc j, normalizedRank_eq_sub, Fintype.card_fin]
  refine ⟨G, inferInstance, a, b, M.map fun x => x.mapDomain ι, d₂, d₁, hfg, hT, hd₂, hd₁, hi₂,
    hi₁, ?_, fun j => ?_, b - L, ?_⟩
  · rw [funext (key c₂ d₂ hd₂ hc₂)]
    simpa using h₂.const_sub (b : ℝ)
  · rw [key c₁ d₁ hd₁ hc₁]
    linarith [terms j]
  · rw [funext (key c₁ d₁ hd₁ hc₁)]
    exact h₁.const_sub (b : ℝ)

theorem card_cayleyGeneratingSet {G : Type*} [Group G] {r : ℕ} {I J : Type*} [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (ι : FreeGroup (Fin (r + 1)) →* G)
    (D : MonomialDecomposition (FreeGroup (Fin (r + 1))) I J) (Λ : Finset G) (p : ℕ)
    (hι : Function.Injective ι) :
    (cayleyGeneratingSet D Λ p hι).card = 2 * Λ.card +
      6 * Fintype.card D.index *
        2 ^ (1 + Fintype.card I + Fintype.card J + 2 * Fintype.card D.index) +
      4 * 2 ^ (1 + Fintype.card I + Fintype.card J + 2 * Fintype.card D.index) *
        (3 * Fintype.card D.index * ((p - 1) / 2) +
          p * (2 ^ (1 + Fintype.card I + Fintype.card J + 2 * Fintype.card D.index) - 1)) := by
  have eI : Nat.card I = Fintype.card I := Nat.card_eq_fintype_card
  have eJ : Nat.card J = Fintype.card J := Nat.card_eq_fintype_card
  have eE : Nat.card D.index = Fintype.card D.index := Nat.card_eq_fintype_card
  have eB : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  have eF : ∀ n, Nat.card (Fin n) = n := fun n => by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hV : Nat.card (Coordinate I J D.index → ZMod 2) =
      2 ^ (1 + Fintype.card I + Fintype.card J + 2 * Fintype.card D.index) := by
    simp only [Nat.card_fun, Nat.card_zmod, Finite.card_option, Nat.card_sum, eI, eJ, eE]
    congr 1
    omega
  have hsub : Nat.card {u : Coordinate I J D.index → ZMod 2 // u ≠ 0} =
      2 ^ (1 + Fintype.card I + Fintype.card J + 2 * Fintype.card D.index) - 1 := by
    have h := Nat.card_congr (Equiv.optionSubtypeNe (0 : Coordinate I J D.index → ZMod 2))
    rw [Finite.card_option, hV] at h
    omega
  have hcard : (cayleyGeneratingSet D Λ p hι).card = Nat.card (CayleyIndex D Λ p) := by
    rw [cayleyGeneratingSet, Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [hcard]
  simp only [Nat.card_sum, Nat.card_prod, hV, hsub, eB, eF, Nat.card_zmod,
    Nat.card_eq_finsetCard, eE]
  generalize (p - 1) / 2 = m
  generalize 2 ^ (1 + Fintype.card I + Fintype.card J + 2 * Fintype.card D.index) - 1 = w
  generalize 2 ^ (1 + Fintype.card I + Fintype.card J + 2 * Fintype.card D.index) = V
  ring

theorem ball_isomorphic {Γ : Type*} [Group Γ] (S : Finset Γ) (K : Subgroup Γ) [K.Normal]
    (r : ℕ) (hinj : Set.InjOn (fun g : Γ => (g : Γ ⧸ K)) (wordBall S (2 * r + 1))) (a : Γ) :
    Set.InjOn (fun g : Γ => ((g * a : Γ) : Γ ⧸ K)) (wordBall S r) ∧
      (fun g : Γ => ((g * a : Γ) : Γ ⧸ K)) '' wordBall S r =
        {x | ∃ l : List Γ, l.length ≤ r ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod • ((a : Γ) : Γ ⧸ K) = x} ∧
      ∀ g ∈ wordBall S r, ∀ h ∈ wordBall S r, ∀ s ∈ S,
        (((h * a : Γ) : Γ ⧸ K) = s • ((g * a : Γ) : Γ ⧸ K) ↔ h = s * g) := by
  have mono : ∀ {m m' : ℕ}, m ≤ m' → wordBall S m ⊆ wordBall S m' := by
    rintro m m' hm g ⟨l, hl, hS, hp⟩
    exact ⟨l, hl.trans hm, hS, hp⟩
  have cons : ∀ {m : ℕ} {s g : Γ}, s ∈ S → g ∈ wordBall S m → s * g ∈ wordBall S (m + 1) := by
    rintro m s g hs ⟨l, hl, hS, rfl⟩
    refine ⟨s :: l, by rw [List.length_cons]; omega, fun t ht => ?_, List.prod_cons⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hs
    · exact hS t ht
  have key : ∀ g h : Γ, ((g * a : Γ) : Γ ⧸ K) = ((h * a : Γ) : Γ ⧸ K) ↔ (g : Γ ⧸ K) = h := by
    intro g h
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, mul_left_inj]
  have hsm : ∀ s x : Γ, s • ((x : Γ) : Γ ⧸ K) = ((s * x : Γ) : Γ ⧸ K) := fun _ _ => rfl
  refine ⟨fun g hg h hh he =>
    hinj (mono (by omega) hg) (mono (by omega) hh) ((key g h).mp he), ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨g, ⟨l, hl, hS, rfl⟩, rfl⟩
      exact ⟨l, hl, hS, rfl⟩
    · rintro ⟨l, hl, hS, rfl⟩
      exact ⟨l.prod, ⟨l, hl, hS, rfl⟩, rfl⟩
  · intro g hg h hh s hs
    constructor
    · intro he
      have h2 : ((h * a : Γ) : Γ ⧸ K) = ((s * g * a : Γ) : Γ ⧸ K) := by
        rw [he, hsm, ← mul_assoc]
      exact hinj (mono (by omega) hh) (mono (by omega) (cons hs hg)) ((key h (s * g)).mp h2)
    · rintro rfl
      rw [hsm, ← mul_assoc]

theorem eventually_ball_isomorphic {Γ : Type*} [Group Γ] (S : Finset Γ) (N : ℕ → Subgroup Γ)
    (hN : ∀ j, (N j).Normal)
    (hloc : ∀ r, ∀ᶠ j in atTop, Set.InjOn (fun g : Γ => (g : Γ ⧸ N j)) (wordBall S r))
    (r : ℕ) :
    ∀ᶠ j in atTop, ∀ a : Γ,
      Set.InjOn (fun g : Γ => ((g * a : Γ) : Γ ⧸ N j)) (wordBall S r) ∧
      (fun g : Γ => ((g * a : Γ) : Γ ⧸ N j)) '' wordBall S r =
        {x | ∃ l : List Γ, l.length ≤ r ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod • ((a : Γ) : Γ ⧸ N j) = x} ∧
      ∀ g ∈ wordBall S r, ∀ h ∈ wordBall S r, ∀ s ∈ S,
        (((h * a : Γ) : Γ ⧸ N j) = s • ((g * a : Γ) : Γ ⧸ N j) ↔ h = s * g) := by
  filter_upwards [hloc (2 * r + 1)] with j hj a
  have := hN j
  exact ball_isomorphic S (N j) r hj a

theorem eventually_ball_isomorphic_of_residualChain {Γ : Type*} [Group Γ] (S : Finset Γ)
    {N : ℕ → Subgroup Γ} (hN : IsResidualChain N) (r : ℕ) :
    ∀ᶠ j in atTop, ∀ a : Γ,
      Set.InjOn (fun g : Γ => ((g * a : Γ) : Γ ⧸ N j)) (wordBall S r) ∧
      (fun g : Γ => ((g * a : Γ) : Γ ⧸ N j)) '' wordBall S r =
        {x | ∃ l : List Γ, l.length ≤ r ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod • ((a : Γ) : Γ ⧸ N j) = x} ∧
      ∀ g ∈ wordBall S r, ∀ h ∈ wordBall S r, ∀ s ∈ S,
        (((h * a : Γ) : Γ ⧸ N j) = s • ((g * a : Γ) : Γ ⧸ N j) ↔ h = s * g) :=
  eventually_ball_isomorphic S N hN.1 (fun r => hN.eventually_injOn (wordBall_finite S r)) r

end P0021
