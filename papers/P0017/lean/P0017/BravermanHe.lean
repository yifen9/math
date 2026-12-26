module

public import P0017.Girth

public section

universe u

namespace P0017

open B0073 B0073.BravermanHe
open scoped ENNReal NNReal

theorem cor_braverman_he_vertices : Fintype.card BravermanHe.network.V = 182 :=
  Fintype.card_fin 182

theorem cor_braverman_he_edges : Fintype.card BravermanHe.network.E = 735 :=
  card_edges

theorem cor_braverman_he_sessions : Fintype.card BravermanHe.network.S = 157 :=
  card_sessions

theorem cor_braverman_he_cap (e : BravermanHe.network.E) : BravermanHe.network.cap e = 1 :=
  rfl

theorem cor_braverman_he_cap_sum : ∑ e, BravermanHe.network.cap e = 735 := by
  calc ∑ e, BravermanHe.network.cap e = ∑ _e : BravermanHe.network.E, 1 := rfl
    _ = 735 := by rw [Finset.sum_const, Finset.card_univ, card_edges, smul_eq_mul, mul_one]

theorem cor_braverman_he_girth_ge :
    ∀ (n : ℕ) (c : Fin (n + 1) → BravermanHe.network.E ⊕ BravermanHe.network.S)
      (v : Fin (n + 1) → BravermanHe.network.V),
      B0073.IsCycle BravermanHe.network.augmentedEnds c v → 6 ≤ n + 1 :=
  cycle_length_ge_six

def hexagonArcs : Fin (5 + 1) → BravermanHe.network.E ⊕ BravermanHe.network.S :=
  ![Sum.inl (⟨0, by decide⟩ : {q : Fin 910 // q.val ∉ deleted}),
    Sum.inl (⟨101, by decide⟩ : {q : Fin 910 // q.val ∉ deleted}),
    Sum.inl (⟨100, by decide⟩ : {q : Fin 910 // q.val ∉ deleted}),
    Sum.inl (⟨10, by decide⟩ : {q : Fin 910 // q.val ∉ deleted}),
    Sum.inl (⟨11, by decide⟩ : {q : Fin 910 // q.val ∉ deleted}),
    Sum.inl (⟨1, by decide⟩ : {q : Fin 910 // q.val ∉ deleted})]

def hexagonVertices : Fin (5 + 1) → BravermanHe.network.V :=
  (![0, 92, 10, 91, 1, 101] : Fin 6 → Fin 182)

theorem isCycle_hexagon :
    B0073.IsCycle BravermanHe.network.augmentedEnds hexagonArcs hexagonVertices := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem cor_braverman_he_girth :
    (∀ (n : ℕ) (c : Fin (n + 1) → BravermanHe.network.E ⊕ BravermanHe.network.S)
      (v : Fin (n + 1) → BravermanHe.network.V),
      B0073.IsCycle BravermanHe.network.augmentedEnds c v → 6 ≤ n + 1) ∧
    ∃ (c : Fin (5 + 1) → BravermanHe.network.E ⊕ BravermanHe.network.S)
      (v : Fin (5 + 1) → BravermanHe.network.V),
      B0073.IsCycle BravermanHe.network.augmentedEnds c v :=
  ⟨cycle_length_ge_six, hexagonArcs, hexagonVertices, isCycle_hexagon⟩

theorem ratio_eq_coe : (147 / 157 : ℝ≥0∞) = (((147 : ℝ≥0) / 157 : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num)]
  simp

theorem cor_braverman_he_capacity (K : Type u) [Field K] [CharZero K] :
    BravermanHe.network.linearCodingCapacity K ≤ 147 / 157 := by
  unfold Network.linearCodingCapacity
  refine iSup_le fun k => iSup_le fun n => iSup_le fun hn => iSup_le fun h => ?_
  have h1 := cor_girth_rate BravermanHe.network K 6 cycle_length_ge_six h
  rw [cor_braverman_he_cap_sum, card_sessions] at h1
  have h2 : k * 157 ≤ 147 * n := by omega
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : (k : ℝ≥0∞) / n = (((k : ℝ≥0) / n : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div hn']
    simp
  rw [e1, ratio_eq_coe, ENNReal.coe_le_coe, div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast h2

theorem cor_braverman_he_char_three (K : Type*) [Field K] [CharP K 3] :
    BravermanHe.network.AchievesRate K 2 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact BravermanHe.network.achievesRate_of_basis
    (Module.finBasisOfFinrankEq (ZMod 3) (GaloisField 3 2) (GaloisField.finrank 3 (by norm_num)))
    thm_braverman_he_code K

theorem cor_braverman_he_capacity_char_three (K : Type*) [Field K] [CharP K 3] :
    1 ≤ BravermanHe.network.linearCodingCapacity K := by
  unfold Network.linearCodingCapacity
  refine le_iSup₂_of_le 2 2 (le_iSup₂_of_le (by norm_num) (cor_braverman_he_char_three K) ?_)
  rw [ENNReal.div_self (Nat.cast_ne_zero.mpr (by norm_num)) (ENNReal.natCast_ne_top 2)]

theorem cor_braverman_he_separation (K L : Type u) [Field K] [CharP K 3] [Field L]
    [CharZero L] :
    BravermanHe.network.linearCodingCapacity L ≤ 147 / 157 ∧
      (147 / 157 : ℝ≥0∞) < 1 ∧ 1 ≤ BravermanHe.network.linearCodingCapacity K := by
  refine ⟨cor_braverman_he_capacity L, ?_, cor_braverman_he_capacity_char_three K⟩
  rw [ratio_eq_coe, ENNReal.coe_lt_one_iff, div_lt_one (by norm_num)]
  norm_num


theorem cor_source_cut_rate (N : Network) {K : Type*} [Field K] (v₀ : N.V) (I : Finset N.S)
    (E₀ : Finset N.E) (hI : ∀ i ∈ I, N.src i = v₀ ∧ N.snk i ≠ v₀)
    (hE : ∀ e, (N.ends e).1 = v₀ ∨ (N.ends e).2 = v₀ → e ∈ E₀)
    {k n : ℕ} (h : N.AchievesRate K k n) : I.card * k ≤ (∑ e ∈ E₀, N.cap e) * n := by
  classical
  obtain ⟨C, ⟨henc, hdec⟩, hload⟩ := h
  obtain ⟨T, hTdef⟩ : ∃ T : Finset (N.S × Fin k → K), T = E₀.biUnion fun e =>
      ((C.filter fun t => decide (t.edge = e)).map (·.codingVector)).toFinset := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Submodule K (N.S × Fin k → K), W = Submodule.span K
      ({x | ∃ j : N.S × Fin k, N.src j.1 ≠ v₀ ∧ x = Pi.single j 1} ∪
        (T : Set (N.S × Fin k → K))) := ⟨_, rfl⟩
  have hT : ∀ t ∈ C, t.edge ∈ E₀ → t.codingVector ∈ W := by
    intro t ht he
    rw [hW]
    refine Submodule.subset_span (Or.inr (Finset.mem_coe.mpr ?_))
    rw [hTdef]
    exact Finset.mem_biUnion.mpr ⟨t.edge, he,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, by simp⟩, rfl⟩)⟩
  have key : ∀ (m : ℕ) (l₁ l₂ : List (N.Transmission K (N.S × Fin k))), l₁.length = m →
      C = l₁ ++ l₂ → ∀ w, w ≠ v₀ → N.knowledge Prod.fst l₁ w ≤ W := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro l₁ l₂ hlen hC w hw
      apply Submodule.span_le.mpr
      rintro x (⟨j, hj, rfl⟩ | ⟨t, ht, -, rfl⟩)
      · rw [hW]
        exact Submodule.subset_span (Or.inl ⟨j, by rw [hj]; exact hw, rfl⟩)
      · by_cases he : t.edge ∈ E₀
        · exact hT t (by rw [hC]; exact List.mem_append_left l₂ ht) he
        · obtain ⟨l', l'', rfl⟩ := List.append_of_mem ht
          have hs : N.sender t ≠ v₀ := by
            intro hs
            apply he
            apply hE
            unfold Network.sender at hs
            split_ifs at hs
            exacts [Or.inl hs, Or.inr hs]
          have hc := henc l' t (l'' ++ l₂) (by rw [hC]; simp)
          exact ih l'.length (by rw [← hlen, List.length_append, List.length_cons]; omega) l'
            (t :: (l'' ++ l₂)) rfl (by rw [hC]; simp) _ hs hc
  have hsingle : ∀ i ∈ I, ∀ a : Fin k, (Pi.single (i, a) 1 : N.S × Fin k → K) ∈ W :=
    fun i hi a => key C.length C [] rfl (by simp) (N.snk i) (hI i hi).2 (hdec (i, a))
  obtain ⟨P, hP⟩ : ∃ P : (N.S × Fin k → K) →ₗ[K] (↥I × Fin k → K),
      ∀ g y, P g y = g ((y.1 : N.S), y.2) :=
    ⟨{ toFun := fun g y => g ((y.1 : N.S), y.2)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl }, fun _ _ => rfl⟩
  have hP0 : ∀ j : N.S × Fin k, N.src j.1 ≠ v₀ → P (Pi.single j 1) = 0 := by
    intro j hj
    funext y
    rw [hP, Pi.zero_apply, Pi.single_apply, ite_eq_right]
    intro hy
    apply hj
    rw [← hy]
    exact (hI _ y.1.2).1
  have hP1 : ∀ y : ↥I × Fin k, P (Pi.single ((y.1 : N.S), y.2) 1) = Pi.single y 1 := by
    intro y
    funext z
    rw [hP, Pi.single_apply, Pi.single_apply]
    by_cases hzy : z = y
    · subst hzy
      simp
    · rw [ite_eq_right hzy, ite_eq_right]
      intro h'
      exact hzy (Prod.ext (Subtype.ext (Prod.mk.inj h').1) (Prod.mk.inj h').2)
  have hWP : W.map P ≤ Submodule.span K ((T.image P : Finset (↥I × Fin k → K)) :
      Set (↥I × Fin k → K)) := by
    rw [hW, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨j, hj, rfl⟩ | hx
    · rw [hP0 j hj]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx)))
  have hmem : ∀ y : ↥I × Fin k, (Pi.single y 1 : ↥I × Fin k → K) ∈
      Submodule.span K ((T.image P : Finset (↥I × Fin k → K)) : Set (↥I × Fin k → K)) := by
    intro y
    rw [← hP1 y]
    exact hWP (Submodule.mem_map_of_mem (hsingle y.1 y.1.2 y.2))
  have hli : LinearIndependent K fun y : ↥I × Fin k => (Pi.single y 1 : ↥I × Fin k → K) := by
    have := (Pi.basisFun K (↥I × Fin k)).linearIndependent
    convert this using 1
    funext y
    simp [Pi.basisFun_apply]
  have hli' : LinearIndependent K fun y : ↥I × Fin k =>
      (⟨_, hmem y⟩ : Submodule.span K ((T.image P : Finset (↥I × Fin k → K)) :
        Set (↥I × Fin k → K))) :=
    LinearIndependent.of_comp (Submodule.subtype _) hli
  have h1 := hli'.fintype_card_le_finrank
  have h2 := finrank_span_finset_le_card (R := K) (T.image P)
  have h3 : (T.image P).card ≤ T.card := Finset.card_image_le
  have h4 : T.card ≤ ∑ e ∈ E₀, N.load C e := by
    rw [hTdef]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => ?_)
    calc _ ≤ ((C.filter fun t => decide (t.edge = e)).map (·.codingVector)).length :=
          List.toFinset_card_le _
      _ = N.load C e := by simp [Network.load, List.countP_eq_length_filter]
  have h5 : ∑ e ∈ E₀, N.load C e ≤ (∑ e ∈ E₀, N.cap e) * n := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun e _ => hload e
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h1
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

theorem cut_edges_check : ∀ q : Fin 910, q.val ∉ deleted →
    ((endpointsOf incidenceTable q.val).1 = 23 ∨ (endpointsOf incidenceTable q.val).2 = 23) →
      q.val ∈ [230, 232, 233, 235, 239] := by
  decide +kernel

theorem cut_sessions_check : ∀ q ∈ [231, 234, 236, 237, 238],
    (endpointsOf incidenceTable q).1 = 23 ∧ (endpointsOf incidenceTable q).2 ≠ 23 := by
  decide +kernel

theorem cut_edges_card :
    (Finset.univ.filter fun e : BravermanHe.network.E =>
      e.1.1 ∈ [230, 232, 233, 235, 239]).card = 5 := by
  decide +kernel

theorem cut_sessions_card :
    (Finset.univ.filter fun i : BravermanHe.network.S =>
      i.1.1 ∈ [231, 234, 236, 237, 238]).card = 5 := by
  decide +kernel

theorem cor_braverman_he_rate_le (K : Type*) [Field K] {k n : ℕ}
    (h : BravermanHe.network.AchievesRate K k n) : k ≤ n := by
  have hcut := cor_source_cut_rate BravermanHe.network ((23 : Fin 182) : BravermanHe.network.V)
    (Finset.univ.filter fun i : BravermanHe.network.S => i.1.1 ∈ [231, 234, 236, 237, 238])
    (Finset.univ.filter fun e : BravermanHe.network.E => e.1.1 ∈ [230, 232, 233, 235, 239])
    (fun i hi => by
      have hc := cut_sessions_check _ (Finset.mem_filter.mp hi).2
      rw [← endpoints_eq] at hc
      exact hc)
    (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      cut_edges_check e.1 e.2 (by rw [← endpoints_eq]; exact he)⟩) h
  have hsum : ∑ e ∈ Finset.univ.filter (fun e : BravermanHe.network.E =>
      e.1.1 ∈ [230, 232, 233, 235, 239]), BravermanHe.network.cap e = 5 := by
    rw [← cut_edges_card, Finset.card_eq_sum_ones]
    rfl
  rw [cut_sessions_card, hsum] at hcut
  omega

theorem cor_braverman_he_capacity_le_one (K : Type*) [Field K] :
    BravermanHe.network.linearCodingCapacity K ≤ 1 := by
  unfold Network.linearCodingCapacity
  refine iSup₂_le fun k n => iSup₂_le fun _ h => ?_
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact_mod_cast cor_braverman_he_rate_le K h

theorem cor_braverman_he_capacity_char_three_eq (K : Type*) [Field K] [CharP K 3] :
    BravermanHe.network.linearCodingCapacity K = 1 :=
  le_antisymm (cor_braverman_he_capacity_le_one K) (cor_braverman_he_capacity_char_three K)

end P0017
