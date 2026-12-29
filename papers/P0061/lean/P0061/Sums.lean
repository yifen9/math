module

public import P0061.Theorems
public import B0175.Entropy.FiniteSums

@[expose] public section

namespace P0061

open B0080 B0175 MeasureTheory Filter Topology

def IsFreeHaarSystem {G : Type*} [Group G] {B : Type*} [AddCommGroup B] [TopologicalSpace B]
    [MeasurableSpace B] (X : AddSubgroup (G → B)) (μ : Measure (G → B)) : Prop :=
  IsClosed (X : Set (G → B)) ∧ (∀ g : G, ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X) ∧
    IsProbabilityMeasure μ ∧ μ (X : Set (G → B)) = 1 ∧ (∀ y ∈ X, μ.map (fun x => x + y) = μ) ∧
    (∀ g : G, g ≠ 1 → μ {x | ∀ h, x (g⁻¹ * h) = x h} = 0)

def RealizesPrefixValues (p : ℕ) (G : Type) [Group G] : Prop :=
  ∃ (d : ℕ) (w : ℕ → ℝ), 0 < d ∧ (∀ k, 0 < w k) ∧ Tendsto w atTop (𝓝 0) ∧ ¬ Summable w ∧
    ∀ m : ℕ, 0 < m → ∃ (X : AddSubgroup (G → Fin (m * d) → ZMod p))
      (μ : Measure (G → Fin (m * d) → ZMod p)), IsFreeHaarSystem X μ ∧
      ∀ i ≤ m, ∃ c : ℕ → Subgroup G, IsResidualChain c ∧ (∀ j, ∃ e, (c j).index = p ^ e) ∧
        soficMeasureEntropy μ c = ((∑ k ∈ Finset.range i, w k : ℝ) : EReal) ∧
        soficTopologicalEntropy (X : Set (G → Fin (m * d) → ZMod p)) c =
          ((∑ k ∈ Finset.range i, w k : ℝ) : EReal)

def ApproximatesIntervals (p : ℕ) (G : Type) [Group G] : Prop :=
  ∀ L : ℝ, 0 < L → ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (X : AddSubgroup (G → Fin n → ZMod p))
    (μ : Measure (G → Fin n → ZMod p)), IsFreeHaarSystem X μ ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ L → ∃ v : ℝ, x ≤ v ∧ v < x + ε ∧ ∃ c : ℕ → Subgroup G,
      IsResidualChain c ∧ (∀ j, ∃ e, (c j).index = p ^ e) ∧
      soficMeasureEntropy μ c = (v : EReal) ∧
      soficTopologicalEntropy (X : Set (G → Fin n → ZMod p)) c = (v : EReal)

open Classical in
theorem sum_selection {m : ℕ} (w : ℕ → ℝ) (T : Set ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range m) (hT : ∀ k < m, k ∈ T ↔ k ∈ s) :
    (∑ k : Fin m, if (k : ℕ) ∈ T then w k else 0) = ∑ k ∈ s, w k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k ∈ T then w k else 0) m]
  have h0 : ∀ k ∈ Finset.range m, k ∉ s → (if k ∈ T then w k else 0) = 0 :=
    fun k hk hks => ite_eq_right fun h => hks ((hT k (Finset.mem_range.1 hk)).1 h)
  rw [← Finset.sum_subset hs h0]
  exact Finset.sum_congr rfl fun k hk => ite_eq_left ((hT k (Finset.mem_range.1 (hs hk))).2 hk)

theorem strictMono_prefix_sums {w : ℕ → ℝ} (hw : ∀ k, 0 < w k) :
    StrictMono fun i => ∑ k ∈ Finset.range i, w k :=
  strictMono_nat_of_lt_succ fun i => by
    rw [Finset.sum_range_succ]
    linarith [hw i]

theorem realizesPrefixValues_of_sums {p : ℕ} {G : Type} [Group G]
    (h : RealizesHaarEntropySums p G) : RealizesPrefixValues p G := by
  obtain ⟨d, w, hd, hw, hw0, hns, hC⟩ := h
  refine ⟨d, w, hd, hw, hw0, hns, fun m hm => ?_⟩
  obtain ⟨X, μ, h1, h2, h3, h4, h5, h6, hT⟩ := hC m hm
  refine ⟨X, μ, ⟨h1, h2, h3, h4, h5, h6⟩, fun i hi => ?_⟩
  obtain ⟨c, hc, hcp, hμ, hX⟩ := hT {k | k < i}
  have e := sum_selection w {k | k < i} (Finset.range i) (Finset.range_subset_range.2 hi)
    (fun k _ => by simp)
  rw [e] at hμ hX
  exact ⟨c, hc, hcp, hμ, hX⟩

theorem approximatesIntervals_of_sums {p : ℕ} {G : Type} [Group G]
    (h : RealizesHaarEntropySums p G) : ApproximatesIntervals p G := by
  obtain ⟨d, w, -, hw, hw0, hns, hC⟩ := h
  intro L hL ε hε
  obtain ⟨k₀, hk₀⟩ := Filter.mem_atTop_sets.1 (hw0 (Iio_mem_nhds hε))
  have hgns : ¬ Summable fun k => w (k + k₀) := fun hs => hns ((summable_nat_add_iff k₀).1 hs)
  have hM : ∃ M, L ≤ ∑ k ∈ Finset.range M, w (k + k₀) := by
    by_contra hcon
    exact hgns (summable_of_sum_range_le (fun k => (hw _).le)
      fun n => (not_le.1 fun h => hcon ⟨n, h⟩).le)
  obtain ⟨M, hM⟩ := hM
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0, Finset.sum_range_zero] at hM
      linarith
    · exact h0
  obtain ⟨X, μ, h1, h2, h3, h4, h5, h6, hT⟩ := hC (k₀ + M) (by omega)
  refine ⟨_, X, μ, ⟨h1, h2, h3, h4, h5, h6⟩, fun x hx0 hxL => ?_⟩
  classical
  have hex : ∃ i, x ≤ ∑ k ∈ Finset.range i, w (k + k₀) := ⟨M, hxL.trans hM⟩
  obtain ⟨i, hix, hmin⟩ : ∃ i, x ≤ ∑ k ∈ Finset.range i, w (k + k₀) ∧
      ∀ j < i, ¬ x ≤ ∑ k ∈ Finset.range j, w (k + k₀) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hiM : i ≤ M := by
    by_contra hcon
    exact hmin M (by omega) (hxL.trans hM)
  have hlt : ∑ k ∈ Finset.range i, w (k + k₀) < x + ε := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, Finset.sum_range_zero]
      linarith
    · have hnot := hmin (i - 1) (by omega)
      have hi1 : i = i - 1 + 1 := by omega
      have hwε : w (i - 1 + k₀) < ε := hk₀ (i - 1 + k₀) (by omega)
      rw [hi1, Finset.sum_range_succ]
      have hnot' := not_le.1 hnot
      linarith
  have hsum : ∑ k ∈ Finset.Ico k₀ (k₀ + i), w k = ∑ k ∈ Finset.range i, w (k + k₀) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
  obtain ⟨c, hc, hcp, hμ, hX⟩ := hT {k | k₀ ≤ k ∧ k < k₀ + i}
  have e := sum_selection (m := k₀ + M) w {k | k₀ ≤ k ∧ k < k₀ + i} (Finset.Ico k₀ (k₀ + i))
    (fun k hk => by
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      omega)
    (fun k _ => by
      rw [Finset.mem_Ico, Set.mem_ofPred_eq])
  rw [e, hsum] at hμ hX
  exact ⟨_, hix, hlt, c, hc, hcp, hμ, hX⟩

theorem cor_prefix_values : ∀ p : ℕ, p.Prime →
    (∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧ RealizesPrefixValues p G) ∧
    ∃ r : ℕ, RealizesPrefixValues p (FreeGroup (Fin r)) := by
  intro p hp
  obtain ⟨⟨G, _, hFG, hT, hG⟩, r, hr⟩ := thm_finite_sums p hp
  exact ⟨⟨G, inferInstance, hFG, hT, realizesPrefixValues_of_sums hG⟩, r,
    realizesPrefixValues_of_sums hr⟩

theorem cor_approximate_intervals : ∀ p : ℕ, p.Prime →
    (∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧ ApproximatesIntervals p G) ∧
    ∃ r : ℕ, ApproximatesIntervals p (FreeGroup (Fin r)) := by
  intro p hp
  obtain ⟨⟨G, _, hFG, hT, hG⟩, r, hr⟩ := thm_finite_sums p hp
  exact ⟨⟨G, inferInstance, hFG, hT, approximatesIntervals_of_sums hG⟩, r,
    approximatesIntervals_of_sums hr⟩

theorem cor_three_values : ∀ p : ℕ, p.Prime →
    (∃ (G : Type) (_ : Group G) (n : ℕ) (X : AddSubgroup (G → Fin n → ZMod p))
      (μ : Measure (G → Fin n → ZMod p)) (a₁ a₂ : ℝ), Group.FG G ∧ HasPropertyT G ∧
      IsFreeHaarSystem X μ ∧ 0 < a₁ ∧ a₁ < a₂ ∧
      ∀ a ∈ ({0, a₁, a₂} : Set ℝ), ∃ c : ℕ → Subgroup G, IsResidualChain c ∧
        (∀ j, ∃ e, (c j).index = p ^ e) ∧ soficMeasureEntropy μ c = a ∧
        soficTopologicalEntropy (X : Set (G → Fin n → ZMod p)) c = a) ∧
    ∃ (r n : ℕ) (X : AddSubgroup (FreeGroup (Fin r) → Fin n → ZMod p))
      (μ : Measure (FreeGroup (Fin r) → Fin n → ZMod p)) (a₁ a₂ : ℝ),
      IsFreeHaarSystem X μ ∧ 0 < a₁ ∧ a₁ < a₂ ∧
      ∀ a ∈ ({0, a₁, a₂} : Set ℝ), ∃ c : ℕ → Subgroup (FreeGroup (Fin r)), IsResidualChain c ∧
        (∀ j, ∃ e, (c j).index = p ^ e) ∧ soficMeasureEntropy μ c = a ∧
        soficTopologicalEntropy (X : Set (FreeGroup (Fin r) → Fin n → ZMod p)) c = a := by
  intro p hp
  obtain ⟨G, _, n, X, μ, a₁, a₂, hFG, hT, h1, h2, h3, h4, h5, h6, ha₁, ha₁₂, hval⟩ :=
    haar_entropy_three_values p hp
  obtain ⟨r, n', X', μ', b₁, b₂, h1', h2', h3', h4', h5', h6', hb₁, hb₁₂, hval'⟩ :=
    haar_entropy_three_values_free_group p hp
  exact ⟨⟨G, inferInstance, n, X, μ, a₁, a₂, hFG, hT, ⟨h1, h2, h3, h4, h5, h6⟩, ha₁, ha₁₂, hval⟩,
    r, n', X', μ', b₁, b₂, ⟨h1', h2', h3', h4', h5', h6'⟩, hb₁, hb₁₂, hval'⟩

def RealizesDistinctSubsums (p : ℕ) (G : Type) [Group G] : Prop :=
  ∀ m : ℕ, ∃ (n : ℕ) (X : AddSubgroup (G → Fin n → ZMod p)) (μ : Measure (G → Fin n → ZMod p))
    (v : Finset (Fin m) → ℝ), IsFreeHaarSystem X μ ∧ Function.Injective v ∧
    ∀ U : Finset (Fin m), ∃ c : ℕ → Subgroup G, IsResidualChain c ∧
      (∀ j, ∃ e, (c j).index = p ^ e) ∧ soficMeasureEntropy μ c = (v U : EReal) ∧
      soficTopologicalEntropy (X : Set (G → Fin n → ZMod p)) c = (v U : EReal)

theorem exists_thirds {w : ℕ → ℝ} (hw : ∀ k, 0 < w k) (hw0 : Tendsto w atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i, w (k (i + 1)) ≤ w (k i) / 3 := by
  have h : ∀ n, ∃ k, n < k ∧ w k ≤ w n / 3 := by
    intro n
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1
      (hw0 (Iio_mem_nhds (show (0 : ℝ) < w n / 3 by linarith [hw n])))
    exact ⟨max N (n + 1), by omega, le_of_lt (hN _ (le_max_left _ _))⟩
  choose f hf using h
  obtain ⟨k, -, hk⟩ : ∃ k : ℕ → ℕ, k 0 = 0 ∧ ∀ i, k (i + 1) = f (k i) :=
    ⟨fun i => Nat.rec (motive := fun _ => ℕ) 0 (fun _ k => f k) i, rfl, fun _ => rfl⟩
  refine ⟨k, strictMono_nat_of_lt_succ fun i => ?_, fun i => ?_⟩
  · rw [hk i]
    exact (hf (k i)).1
  · rw [hk i]
    exact (hf (k i)).2

theorem sum_Ioc_le_half {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (h3 : ∀ i, s (i + 1) ≤ s i / 3) :
    ∀ N j, ∑ i ∈ Finset.Ioc j (j + N), s i ≤ s j / 2 := by
  intro N
  induction N with
  | zero =>
    intro j
    simp only [add_zero, Finset.Ioc_self, Finset.sum_empty]
    linarith [hs j]
  | succ N ih =>
    intro j
    have e : Finset.Ioc j (j + (N + 1)) = insert (j + 1) (Finset.Ioc (j + 1) (j + 1 + N)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [e, Finset.sum_insert (by simp)]
    linarith [ih (j + 1), h3 j]

theorem sum_lt_of_lt {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (h3 : ∀ i, s (i + 1) ≤ s i / 3) (j : ℕ)
    (A : Finset ℕ) (hA : ∀ i ∈ A, j < i) : ∑ i ∈ A, s i < s j := by
  have hsub : A ⊆ Finset.Ioc j (j + A.sup id) := fun i hi =>
    Finset.mem_Ioc.2 ⟨hA i hi, (Finset.le_sup (f := id) hi).trans (Nat.le_add_left _ _)⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (hs i).le)
  linarith [sum_Ioc_le_half hs h3 (A.sup id) j, hs j]

theorem sum_ne_of_min {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (h3 : ∀ i, s (i + 1) ≤ s i / 3)
    {A B : Finset ℕ} {j : ℕ} (hjA : j ∈ A \ B) (hmB : ∀ i ∈ B \ A, j ≤ i) :
    ∑ i ∈ A, s i ≠ ∑ i ∈ B, s i := by
  intro heq
  have e := Finset.sum_sdiff_eq_sum_sdiff_iff.2 heq
  have h1 : s j ≤ ∑ i ∈ A \ B, s i := Finset.single_le_sum (fun i _ => (hs i).le) hjA
  have h2 : ∑ i ∈ B \ A, s i < s j := by
    refine sum_lt_of_lt hs h3 j _ fun i hi => lt_of_le_of_ne (hmB i hi) fun h => ?_
    subst h
    exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_sdiff.1 hjA).1
  linarith

theorem sum_injective {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (h3 : ∀ i, s (i + 1) ≤ s i / 3) :
    Function.Injective fun A : Finset ℕ => ∑ i ∈ A, s i := by
  intro A B hAB
  by_contra hne
  have hD : (A \ B ∪ B \ A).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset]
    exact fun h => hne (Finset.Subset.antisymm h.1 h.2)
  obtain ⟨j, hj, hmin⟩ : ∃ j ∈ A \ B ∪ B \ A, ∀ i ∈ A \ B ∪ B \ A, j ≤ i :=
    ⟨_, Finset.min'_mem _ hD, fun i hi => Finset.min'_le _ i hi⟩
  rcases Finset.mem_union.1 hj with h | h
  · exact sum_ne_of_min hs h3 h (fun i hi => hmin i (Finset.mem_union_right _ hi)) hAB
  · exact sum_ne_of_min hs h3 h (fun i hi => hmin i (Finset.mem_union_left _ hi)) hAB.symm

theorem distinctSubsums_of_sums {p : ℕ} {G : Type} [Group G]
    (h : RealizesHaarEntropySums p G) : RealizesDistinctSubsums p G := by
  obtain ⟨d, w, -, hw, hw0, -, hC⟩ := h
  obtain ⟨k, hk, h3⟩ := exists_thirds hw hw0
  intro m
  obtain ⟨X, μ, h1, h2, h3', h4, h5, h6, hT⟩ := hC (k m + 1) (Nat.succ_pos _)
  refine ⟨_, X, μ, fun U => ∑ i ∈ U.map Fin.valEmbedding, w (k i), ⟨h1, h2, h3', h4, h5, h6⟩,
    fun U V hUV => Finset.map_injective Fin.valEmbedding
      (sum_injective (s := fun i => w (k i)) (fun i => hw _) h3 hUV), fun U => ?_⟩
  obtain ⟨c, hc, hcp, hμ, hX⟩ := hT ↑((U.map Fin.valEmbedding).image k)
  have hsub : (U.map Fin.valEmbedding).image k ⊆ Finset.range (k m + 1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_lt (hk i'.2))
  have e := sum_selection w ↑((U.map Fin.valEmbedding).image k) _ hsub fun _ _ => Iff.rfl
  rw [e, Finset.sum_image fun _ _ _ _ hxy => hk.injective hxy] at hμ hX
  exact ⟨c, hc, hcp, hμ, hX⟩

end P0061
