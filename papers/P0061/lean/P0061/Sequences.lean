module

public import P0061.Theorems
public import B0175.Chains.Automorphism

@[expose] public section

namespace P0061

open B0080 B0175 MeasureTheory

def SequencesAlong (p : ℕ) {G : Type} [Group G] (τ : MulAut G) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (n : ℕ) (X : Set (G → Fin n)) (μ : Measure (G → Fin n)),
    IsClosed X ∧ (∀ g : G, ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X) ∧
    IsProbabilityMeasure μ ∧ μ X = 1 ∧ (∀ g : G, μ.map (fun x h => x (g⁻¹ * h)) = μ) ∧
    ∀ a : ℕ → ℝ, (∀ b, 0 ≤ a b ∧ a b ≤ L) → ∃ c : ℕ → Subgroup G, IsResidualChain c ∧
      (∀ j, ∃ e, (c j).index = p ^ e) ∧ ∀ b : ℕ,
        soficMeasureEntropy μ (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ p ^ b))) = a b ∧
        soficTopologicalEntropy X (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ p ^ b))) = a b

def ShiftedSequencesAlong (p : ℕ) {G : Type} [Group G] (τ : MulAut G) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (n : ℕ) (X : Set (G → Fin n)) (μ : Measure (G → Fin n)),
    IsClosed X ∧ (∀ g : G, ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X) ∧
    IsProbabilityMeasure μ ∧ μ X = 1 ∧ (∀ g : G, μ.map (fun x h => x (g⁻¹ * h)) = μ) ∧
    ∀ a : ℕ → ℝ, (∀ b, 0 ≤ a b ∧ a b ≤ L) → ∃ c : ℕ → Subgroup G, IsResidualChain c ∧
      (∀ j, ∃ e, (c j).index = p ^ e) ∧ ∀ b : ℕ,
        soficMeasureEntropy μ
          (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ (p ^ b - 1)))) = a b ∧
        soficTopologicalEntropy X
          (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ (p ^ b - 1)))) = a b

def IntervalAndLists (p : ℕ) {G : Type} [Group G] (τ : MulAut G) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (n : ℕ) (X : Set (G → Fin n)) (μ : Measure (G → Fin n)),
    IsClosed X ∧ (∀ g : G, ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X) ∧
    IsProbabilityMeasure μ ∧ μ X = 1 ∧ (∀ g : G, μ.map (fun x h => x (g⁻¹ * h)) = μ) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ L → ∃ c : ℕ → Subgroup G, IsResidualChain c ∧
      (∀ j, ∃ e, (c j).index = p ^ e) ∧
        soficMeasureEntropy μ c = t ∧ soficTopologicalEntropy X c = t) ∧
    ∀ (k : ℕ) (a : Fin k → ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ L) → ∃ c : ℕ → Subgroup G,
      IsResidualChain c ∧ (∀ j, ∃ e, (c j).index = p ^ e) ∧ ∀ i : Fin k,
        soficMeasureEntropy μ
          (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ p ^ (i : ℕ)))) = a i ∧
        soficTopologicalEntropy X
          (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ p ^ (i : ℕ)))) = a i

theorem realizesEntropySequences_iff (p : ℕ) (G : Type) [Group G] :
    RealizesEntropySequences p G ↔ ∃ τ : MulAut G, SequencesAlong p τ :=
  Iff.rfl

theorem comap_comap_mulAut_pow {G : Type} [Group G] (τ : MulAut G) (N : Subgroup G) (n : ℕ) :
    (N.comap τ.toMonoidHom).comap (MulEquiv.toMonoidHom (τ ^ n)) =
      N.comap (MulEquiv.toMonoidHom (τ ^ (n + 1))) := by
  ext x
  simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, pow_succ', MulAut.mul_apply]

theorem intervalAndLists_of_sequencesAlong {p : ℕ} {G : Type} [Group G] {τ : MulAut G}
    (h : SequencesAlong p τ) : IntervalAndLists p τ := by
  intro L hL
  obtain ⟨n, X, μ, hXc, hXs, hμ, hμX, hμs, hval⟩ := h L hL
  refine ⟨n, X, μ, hXc, hXs, hμ, hμX, hμs, fun t ht0 htL => ?_, fun k a ha => ?_⟩
  · obtain ⟨c, hc, hcp, hcb⟩ := hval (fun _ => t) (fun _ => ⟨ht0, htL⟩)
    obtain ⟨h1, h2⟩ := hcb 0
    simp only [pow_zero, pow_one] at h1 h2
    refine ⟨fun j => (c j).comap τ.toMonoidHom, isResidualChain_comap_mulEquiv hc τ,
      fun j => ?_, h1, h2⟩
    rw [index_comap_mulEquiv]
    exact hcp j
  · obtain ⟨c, hc, hcp, hcb⟩ := hval (fun b => if hb : b < k then a ⟨b, hb⟩ else 0)
      (fun b => by
        by_cases hb : b < k
        · simpa only [dite_eq_left hb] using ha ⟨b, hb⟩
        · exact ⟨by simp [hb], by simp [hb, hL.le]⟩)
    refine ⟨c, hc, hcp, fun i => ?_⟩
    have hi := hcb i
    simp only [dite_eq_left i.isLt, Fin.eta] at hi
    exact hi

theorem shiftedSequencesAlong_of_sequencesAlong {p : ℕ} (hp : 0 < p) {G : Type} [Group G]
    {τ : MulAut G} (h : SequencesAlong p τ) : ShiftedSequencesAlong p τ := by
  intro L hL
  obtain ⟨n, X, μ, hXc, hXs, hμ, hμX, hμs, hval⟩ := h L hL
  refine ⟨n, X, μ, hXc, hXs, hμ, hμX, hμs, fun a ha => ?_⟩
  obtain ⟨c, hc, hcp, hcb⟩ := hval a ha
  refine ⟨fun j => (c j).comap τ.toMonoidHom, isResidualChain_comap_mulEquiv hc τ,
    fun j => ?_, fun b => ?_⟩
  · rw [index_comap_mulEquiv]
    exact hcp j
  · have e : ∀ j, ((c j).comap τ.toMonoidHom).comap (MulEquiv.toMonoidHom (τ ^ (p ^ b - 1))) =
        (c j).comap (MulEquiv.toMonoidHom (τ ^ p ^ b)) := fun j => by
      rw [comap_comap_mulAut_pow,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp.ne'))]
    simp only [e]
    exact hcb b

theorem not_isOfFinOrder_of_sequencesAlong {p : ℕ} {G : Type} [Group G] {τ : MulAut G}
    (h : SequencesAlong p τ) : ¬ IsOfFinOrder τ := by
  intro hfin
  obtain ⟨n, X, μ, -, -, -, -, -, hval⟩ := h 1 one_pos
  have hN : 0 < orderOf τ := hfin.orderOf_pos
  obtain ⟨b₁, b₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun b : Fin (orderOf τ + 1) =>
      (⟨p ^ (b : ℕ) % orderOf τ, Nat.mod_lt _ hN⟩ : Fin (orderOf τ)))
    (by simp)
  have hmod : p ^ (b₁ : ℕ) % orderOf τ = p ^ (b₂ : ℕ) % orderOf τ := congrArg Fin.val heq
  have hpow : τ ^ p ^ (b₁ : ℕ) = τ ^ p ^ (b₂ : ℕ) := by
    rw [← pow_mod_orderOf τ (p ^ (b₁ : ℕ)), ← pow_mod_orderOf τ (p ^ (b₂ : ℕ)), hmod]
  have hne' : (b₂ : ℕ) ≠ b₁ := fun e => hne (Fin.ext e.symm)
  obtain ⟨c, -, -, hc⟩ := hval (fun b => if b = (b₁ : ℕ) then 1 else 0)
    (fun b => by split_ifs <;> norm_num)
  have h1 := (hc b₁).1
  have h2 := (hc b₂).1
  rw [hpow, h2] at h1
  norm_num [hne'] at h1

theorem cor_interval_lists : ∀ p : ℕ, p.Prime →
    (∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧
      ∃ τ : MulAut G, IntervalAndLists p τ) ∧
    ∃ r : ℕ, ∃ τ : MulAut (FreeGroup (Fin r)), IntervalAndLists p τ := by
  intro p hp
  obtain ⟨⟨G, _, hFG, hT, τ, hτ⟩, r, τ', hτ'⟩ := thm_sequences p hp
  exact ⟨⟨G, inferInstance, hFG, hT, τ, intervalAndLists_of_sequencesAlong hτ⟩,
    r, τ', intervalAndLists_of_sequencesAlong hτ'⟩

theorem cor_unchanged_start : ∀ p : ℕ, p.Prime →
    (∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧
      ∃ τ : MulAut G, ShiftedSequencesAlong p τ ∧ ¬ IsOfFinOrder τ) ∧
    ∃ r : ℕ, ∃ τ : MulAut (FreeGroup (Fin r)), ShiftedSequencesAlong p τ ∧ ¬ IsOfFinOrder τ := by
  intro p hp
  obtain ⟨⟨G, _, hFG, hT, τ, hτ⟩, r, τ', hτ'⟩ := thm_sequences p hp
  exact ⟨⟨G, inferInstance, hFG, hT, τ,
      shiftedSequencesAlong_of_sequencesAlong hp.pos hτ, not_isOfFinOrder_of_sequencesAlong hτ⟩,
    r, τ', shiftedSequencesAlong_of_sequencesAlong hp.pos hτ',
      not_isOfFinOrder_of_sequencesAlong hτ'⟩

theorem cor_infinite_order (p : ℕ) {G : Type} [Group G] (τ : MulAut G)
    (h : SequencesAlong p τ) : orderOf τ = 0 :=
  orderOf_eq_zero_iff.2 (not_isOfFinOrder_of_sequencesAlong h)

end P0061
