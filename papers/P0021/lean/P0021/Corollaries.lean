module

public import P0021.Cayley

@[expose] public section

universe u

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

theorem card_cayleyGeneratingSet_odd {G : Type*} [Group G] {r : ℕ} {I J : Type*} [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (ι : FreeGroup (Fin (r + 1)) →* G)
    (D : MonomialDecomposition (FreeGroup (Fin (r + 1))) I J) (Λ : Finset G) (p : ℕ)
    (hι : Function.Injective ι) (hp : p.Prime) (hp2 : p ≠ 2) :
    (cayleyGeneratingSet D Λ p hι).card = 2 * Λ.card +
      6 * p * Fintype.card D.index *
        2 ^ (1 + Fintype.card I + Fintype.card J + 2 * Fintype.card D.index) +
      4 * p * 2 ^ (1 + Fintype.card I + Fintype.card J + 2 * Fintype.card D.index) *
        (2 ^ (1 + Fintype.card I + Fintype.card J + 2 * Fintype.card D.index) - 1) := by
  rw [card_cayleyGeneratingSet]
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two hp2
  have hk : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hk]
  have hV : 1 ≤ 2 ^ (1 + Fintype.card I + Fintype.card J + 2 * Fintype.card D.index) :=
    Nat.one_le_two_pow
  generalize 2 ^ (1 + Fintype.card I + Fintype.card J + 2 * Fintype.card D.index) = V at hV ⊢
  obtain ⟨w, rfl⟩ : ∃ w, V = w + 1 := ⟨V - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

theorem normalizedRank_extendScalars {k₀ K G I J : Type*} [Field k₀] [Field K] [Group G]
    [Fintype I] [Fintype J] (f : k₀ →+* K) (A : Matrix I J (MonoidAlgebra k₀ G))
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] :
    normalizedRank (A.map fun x => x.map f.toAddMonoidHom) N = normalizedRank A N := by
  have h := Lueck.nullity_transport A f (MulEquiv.refl G) (Equiv.refl I) (Equiv.refl J) N
  have hA : (A.submatrix (Equiv.refl I) (Equiv.refl J)).map
      (fun x => (x.map f.toAddMonoidHom).mapDomain (MulEquiv.refl G)) =
      A.map fun x => x.map f.toAddMonoidHom := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Equiv.refl_apply]
    ext g
    simp
  rw [hA] at h
  have h' : Lueck.nullity (A.map fun x => x.map f.toAddMonoidHom) N = Lueck.nullity A N := h
  rw [normalizedRank_eq_sub, normalizedRank_eq_sub, Lueck.normalizedNullity,
    Lueck.normalizedNullity, h']

theorem thm_rank_all_fields : ∀ (p : ℕ) [Fact p.Prime], ∃ (G : Type) (_ : Group G) (a b : ℕ)
    (A : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) G)) (c c' : ℕ → Subgroup G),
    Group.FG G ∧ HasPropertyT G ∧ IsResidualChain c ∧ IsResidualChain c' ∧
    (∀ j, ∃ e, (c j).index = p ^ e) ∧ (∀ j, ∃ e, (c' j).index = p ^ e) ∧
    ∀ (k : Type u) [Field k] [CharP k p],
      Tendsto (fun j => normalizedRank
        (A.map fun x => x.map (ZMod.castHom (dvd_refl p) k).toAddMonoidHom) (c j)) atTop
        (𝓝 (b : ℝ)) ∧
      (∀ j, normalizedRank
        (A.map fun x => x.map (ZMod.castHom (dvd_refl p) k).toAddMonoidHom) (c' j) ≤
          (b : ℝ) - 1) ∧
      ∃ L : ℝ, Tendsto (fun j => normalizedRank
        (A.map fun x => x.map (ZMod.castHom (dvd_refl p) k).toAddMonoidHom) (c' j)) atTop
        (𝓝 L) := by
  intro p _
  obtain ⟨G, _, a, b, A, c, c', hfg, hT, hc, hc', hi, hi', hlim, hb, L, hL⟩ := thm_rank p
  have key : ∀ (k : Type u) [Field k] [CharP k p] (d : ℕ → Subgroup G), IsResidualChain d →
      ∀ j, normalizedRank (A.map fun x => x.map (ZMod.castHom (dvd_refl p) k).toAddMonoidHom)
        (d j) = normalizedRank A (d j) := by
    intro k _ _ d hd j
    have := hd.1 j
    have := hd.2.1 j
    exact normalizedRank_extendScalars _ A (d j)
  refine ⟨G, inferInstance, a, b, A, c, c', hfg, hT, hc, hc', hi, hi',
    fun k => ⟨?_, fun j => ?_, L, ?_⟩⟩
  · rw [funext (key k c hc)]
    exact hlim
  · rw [key k c' hc' j]
    exact hb j
  · rw [funext (key k c' hc')]
    exact hL

theorem cor_cayley_matrix : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∃ (Γ : Type) (_ : Group Γ) (S : Finset Γ) (N N' : ℕ → Subgroup Γ) (L : ℝ),
      HasPropertyT Γ ∧ Subgroup.closure (S : Set Γ) = ⊤ ∧ S.Nonempty ∧ IsResidualChain N ∧
      IsResidualChain N' ∧
      Tendsto (fun j => normalizedRank
        (Matrix.of fun (_ : Unit) (_ : Unit) => ∑ s ∈ S, MonoidAlgebra.single s (1 : ZMod p))
          (N j)) atTop (𝓝 L) ∧
      ∀ j, normalizedRank
        (Matrix.of fun (_ : Unit) (_ : Unit) => ∑ s ∈ S, MonoidAlgebra.single s (1 : ZMod p))
          (N' j) ≤ L - 1 / (S.card : ℝ) := by
  intro p _ hp2
  obtain ⟨Γ, _, S, N, N', L, hT, hgen, -, -, hne, hN, hN', -, -, -, -, -, -, hL, hbd⟩ :=
    thm_cayley p hp2
  refine ⟨Γ, inferInstance, S, N, N', L, hT, hgen, hne, hN, hN', ?_, fun j => ?_⟩
  · refine hL.congr fun j => ?_
    have := hN.2.1 j
    exact normalizedAdjacencyRank_eq_normalizedRank (ZMod p) (N j) S
  · have := hN'.2.1 j
    rw [← normalizedAdjacencyRank_eq_normalizedRank]
    exact hbd j

end P0021
