module

public import P0021.Theorems
public import Mathlib.SetTheory.Cardinal.Free

@[expose] public section

namespace P0021

open Filter Topology B0080

theorem eventually_eq_bot {G : Type*} [Group G] [Finite G] {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) : ∀ᶠ j in atTop, c j = ⊥ := by
  have h : ∀ g : G, ∀ᶠ j in atTop, g ≠ 1 → g ∉ c j := by
    intro g
    by_cases hg : g = 1
    · exact Eventually.of_forall fun _ h => (h hg).elim
    · obtain ⟨j₀, hj₀⟩ := hc.exists_notMem hg
      exact eventually_atTop.mpr ⟨j₀, fun j hj _ hm => hj₀ (hc.2.2.1 hj hm)⟩
  filter_upwards [eventually_all.mpr h] with j hj
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
  by_contra h1
  exact hj g h1 hg

theorem cor_finite_chain {p : ℕ} {F : Type*} [Group F] [Finite F] {c : ℕ → Subgroup F}
    (hc : IsResidualChain c) (hp : ∀ j, ∃ e, (c j).index = p ^ e) :
    ∃ e, Nat.card F = p ^ e := by
  obtain ⟨j, hj⟩ := (eventually_eq_bot hc).exists
  obtain ⟨e, he⟩ := hp j
  exact ⟨e, by rw [← he, hj, Subgroup.index_bot]⟩

theorem infinite_of_gap {Γ : Type*} [Group Γ] (f : Subgroup Γ → ℝ) {N N' : ℕ → Subgroup Γ}
    (hN : IsResidualChain N) (hN' : IsResidualChain N') {L δ : ℝ} (hδ : 0 < δ)
    (hL : Tendsto (fun j => f (N j)) atTop (𝓝 L)) (h' : ∀ j, f (N' j) ≤ L - δ) :
    Infinite Γ := by
  by_contra hfin
  have : Finite Γ := not_infinite_iff_finite.mp hfin
  obtain ⟨j, hj⟩ := (eventually_eq_bot hN').exists
  have hc : Tendsto (fun j => f (N j)) atTop (𝓝 (f ⊥)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_eq_bot hN] with i hi
      rw [hi])
  have hLf : L = f ⊥ := tendsto_nhds_unique hL hc
  have hj' : f (N' j) ≤ L - δ := h' j
  rw [hj] at hj'
  linarith

theorem isResidualChain_shift {G : Type*} [Group G] {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) (k : ℕ) : IsResidualChain fun j => c (j + k) := by
  refine ⟨fun j => hc.1 _, fun j => hc.2.1 _, fun i j h => hc.2.2.1 (by omega), ?_⟩
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
  by_contra h
  obtain ⟨j, hj⟩ := hc.exists_notMem h
  exact hj (hc.2.2.1 (Nat.le_add_right j k) (Subgroup.mem_iInf.mp hg j))

theorem half_add_div_le {b m x V : ℝ} (hx : 1 ≤ x) (hV : 0 < V) :
    1 / 2 + (b - x + m) / V ≤ 1 / 2 + (b + m) / V - 1 / V := by
  have h : (b - x + m) / V ≤ (b + m - 1) / V := div_le_div_of_nonneg_right (by linarith) hV.le
  rw [sub_div] at h
  linarith

theorem tendsto_index_of_infinite {G : Type*} [Group G] [Infinite G] {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) : Tendsto (fun j => (c j).index) atTop atTop :=
  Lueck.ResidualChain.tendsto_index
    { term := c, normal := hc.1, finiteIndex := hc.2.1, antitone := hc.2.2.1,
      iInf_eq_bot := hc.2.2.2 }

def IsResiduallyP (p : ℕ) (F : Type*) [Group F] : Prop :=
  ∀ g : F, g ≠ 1 → ∃ N : Subgroup F, N.Normal ∧ (∃ e, N.index = p ^ e) ∧ g ∉ N

def infPrefix {F : Type*} [Group F] (K : ℕ → Subgroup F) : ℕ → Subgroup F
  | 0 => K 0
  | j + 1 => infPrefix K j ⊓ K (j + 1)

theorem infPrefix_succ {F : Type*} [Group F] (K : ℕ → Subgroup F) (j : ℕ) :
    infPrefix K (j + 1) = infPrefix K j ⊓ K (j + 1) := rfl

theorem infPrefix_normal {F : Type*} [Group F] {K : ℕ → Subgroup F}
    (hK : ∀ j, (K j).Normal) : ∀ j, (infPrefix K j).Normal
  | 0 => hK 0
  | j + 1 => by
    rw [infPrefix_succ]
    have := infPrefix_normal hK j
    have := hK (j + 1)
    infer_instance

theorem infPrefix_index {p : ℕ} (hp : p.Prime) {F : Type*} [Group F] {K : ℕ → Subgroup F}
    (hK : ∀ j, (K j).Normal) (hi : ∀ j, ∃ e, (K j).index = p ^ e) :
    ∀ j, ∃ e, (infPrefix K j).index = p ^ e
  | 0 => hi 0
  | j + 1 => by
    rw [infPrefix_succ]
    have := infPrefix_normal hK j
    exact exists_index_inf hp (infPrefix_index hp hK hi j) (hi (j + 1))

theorem infPrefix_le {F : Type*} [Group F] (K : ℕ → Subgroup F) : ∀ j, infPrefix K j ≤ K j
  | 0 => le_rfl
  | j + 1 => (infPrefix_succ K j).trans_le inf_le_right

theorem exists_residualChain_of_isResiduallyP {p : ℕ} (hp : p.Prime) {F : Type} [Group F]
    [Group.FG F] (hF : IsResiduallyP p F) :
    ∃ c : ℕ → Subgroup F, IsResidualChain c ∧ ∀ j, ∃ e, (c j).index = p ^ e := by
  obtain ⟨α, _, φ, hφ⟩ :=
    Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp (inferInstance : Group.FG F)
  have : Countable F := hφ.countable
  obtain ⟨u, hu⟩ := exists_surjective_nat F
  have hK : ∀ k, ∃ K : Subgroup F, K.Normal ∧ (∃ e, K.index = p ^ e) ∧ (u k ≠ 1 → u k ∉ K) := by
    intro k
    by_cases h : u k = 1
    · exact ⟨⊤, inferInstance, ⟨0, by rw [Subgroup.index_top, pow_zero]⟩, fun h' => (h' h).elim⟩
    · obtain ⟨K, hKn, hKi, hKm⟩ := hF (u k) h
      exact ⟨K, hKn, hKi, fun _ => hKm⟩
  choose K hKn hKi hKm using hK
  have hi := infPrefix_index hp hKn hKi
  refine ⟨infPrefix K, ⟨infPrefix_normal hKn, fun j => ⟨?_⟩,
    antitone_nat_of_succ_le fun j => (infPrefix_succ K j).trans_le inf_le_left, ?_⟩, hi⟩
  · obtain ⟨e, he⟩ := hi j
    rw [he]
    exact pow_ne_zero _ hp.ne_zero
  · refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
    by_contra h
    obtain ⟨k, rfl⟩ := hu g
    exact hKm k h (infPrefix_le K k (Subgroup.mem_iInf.mp hg k))

theorem thm_embedding_freeGroup : ∀ p : ℕ, p.Prime → ∀ r : ℕ,
    ∃ (G : Type) (_ : Group G) (ι : FreeGroup (Fin r) →* G), Group.FG G ∧ HasPropertyT G ∧
      Function.Injective ι ∧
      ∀ c : ℕ → Subgroup (FreeGroup (Fin r)), IsResidualChain c →
        (∀ j, ∃ e, (c j).index = p ^ e) →
        ∃ c' : ℕ → Subgroup G, IsResidualChain c' ∧ (∀ j, ∃ e, (c' j).index = p ^ e) ∧
          (∀ j, (c' j).comap ι = c j) ∧ ⨅ j, (ι.range ⊔ c' j) = ι.range :=
  fun p hp r => thm_embedding p hp (FreeGroup (Fin r))

theorem cor_residually_p : ∀ p : ℕ, p.Prime → ∀ (F : Type) [Group F] [Group.FG F],
    IsResiduallyP p F →
    (∃ c : ℕ → Subgroup F, IsResidualChain c ∧ ∀ j, ∃ e, (c j).index = p ^ e) ∧
    ∃ (G : Type) (_ : Group G) (ι : F →* G), Group.FG G ∧ HasPropertyT G ∧
      Function.Injective ι ∧ IsResiduallyP p G ∧
      ∀ c : ℕ → Subgroup F, IsResidualChain c → (∀ j, ∃ e, (c j).index = p ^ e) →
        ∃ c' : ℕ → Subgroup G, IsResidualChain c' ∧ (∀ j, ∃ e, (c' j).index = p ^ e) ∧
          (∀ j, (c' j).comap ι = c j) ∧ ⨅ j, (ι.range ⊔ c' j) = ι.range := by
  intro p hp F _ _ hF
  obtain ⟨c, hc, hci⟩ := exists_residualChain_of_isResiduallyP hp hF
  obtain ⟨G, _, ι, hfg, hT, hι, hch⟩ := thm_embedding p hp F
  obtain ⟨c', hc', hc'i, -, -⟩ := hch c hc hci
  refine ⟨⟨c, hc, hci⟩, G, inferInstance, ι, hfg, hT, hι, fun g hg => ?_, hch⟩
  obtain ⟨j, hj⟩ := hc'.exists_notMem hg
  exact ⟨c' j, hc'.1 j, hc'i j, hj⟩

end P0021
