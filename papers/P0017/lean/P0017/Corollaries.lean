module

public import P0017.Girth

public section

universe u

namespace P0017

open B0073

theorem cor_potential_loop {V A : Type*} (ends : A → V × V) (l γ : A → ℝ)
    (hcyc : ∀ (n : ℕ) (c : Fin (n + 1) → A) (v : Fin (n + 1) → V),
      B0073.IsCycle ends c v → ∀ i, γ (c i) ≤ ∑ k, l (c k))
    (e : A) (w : V) (he : ends e = (w, w)) : γ e ≤ l e := by
  have h := hcyc 0 (fun _ => e) (fun _ => w)
    ⟨fun i j _ => Subsingleton.elim (α := Fin 1) i j,
      fun i j _ => Subsingleton.elim (α := Fin 1) i j, fun _ => Or.inl he⟩ 0
  simpa using h

theorem cor_potential_not_loop {V A : Type*} (ends : A → V × V) (l γ : A → ℝ)
    (hcyc : ∀ (n : ℕ) (c : Fin (n + 1) → A) (v : Fin (n + 1) → V),
      B0073.IsCycle ends c v → ∀ i, γ (c i) ≤ ∑ k, l (c k))
    (e : A) (hle : l e < γ e) : (ends e).1 ≠ (ends e).2 := fun h =>
  absurd (cor_potential_loop ends l γ hcyc e (ends e).1 (Prod.ext rfl h.symm)) (not_le.mpr hle)

theorem cor_multigraph_loop {V A : Type*} (ends : A → V × V) (g : ℕ)
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → A) (v : Fin (m + 1) → V),
      B0073.IsCycle ends c v → g ≤ m + 1)
    (a : A) (w : V) (ha : ends a = (w, w)) : g ≤ 1 :=
  hcyc 0 (fun _ => a) (fun _ => w)
    ⟨fun i j _ => Subsingleton.elim (α := Fin 1) i j,
      fun i j _ => Subsingleton.elim (α := Fin 1) i j, fun _ => Or.inl ha⟩

theorem cor_multigraph_parallel {V A : Type*} (ends : A → V × V) (g : ℕ)
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → A) (v : Fin (m + 1) → V),
      B0073.IsCycle ends c v → g ≤ m + 1)
    (a b : A) (hab : a ≠ b) (u w : V) (huw : u ≠ w)
    (ha : ends a = (u, w) ∨ ends a = (w, u)) (hb : ends b = (u, w) ∨ ends b = (w, u)) :
    g ≤ 2 :=
  hcyc 1 ![a, b] ![u, w]
    ⟨injective_pair hab, injective_pair huw, Fin.forall_fin_two.mpr ⟨ha, hb.symm⟩⟩

theorem cor_lazebnikUstimenko_complete (F : Type*) [Field F] {k : ℕ} (hk : k ≤ 1)
    (l : {l : Fin (k + 1) → F // coordinate l 1 = coordinate l 2})
    (r : {r : Fin (k + 1) → F // coordinate r 1 = 0}) :
    (lazebnikUstimenko F k).Adj (.inl l) (.inr r) :=
  (lazebnikUstimenko_adj_inl_inr l r).2 fun _ hi hik => absurd (hi.trans hik) (by omega)

theorem cor_leaf_cut_rate (N : Network) {K : Type*} [Field K] (hcap : ∀ e, N.cap e = 1)
    (hsrc : ∀ j j', N.src j ≠ N.snk j') (i : N.S) (hleaf : N.IsLeaf (N.snk i))
    {k n : ℕ} (h : N.AchievesRate K k n) : k ≤ n := by
  classical
  obtain ⟨C, ⟨-, hdec⟩, hload⟩ := h
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hleaf
  let T : Finset (N.S × Fin k → K) :=
    ((C.filter fun t => decide (t.edge = e₀)).map (·.codingVector)).toFinset
  have hsub : N.knowledge Prod.fst C (N.snk i) ≤
      Submodule.span K (T : Set (N.S × Fin k → K)) := by
    apply Submodule.span_le.mpr
    rintro x (⟨j, hj, rfl⟩ | ⟨t, ht, hrt, rfl⟩)
    · exact absurd hj (hsrc j.1 i)
    · apply Submodule.subset_span
      have hmem : t.edge ∈ Finset.univ.filter
          fun e => (N.ends e).1 = N.snk i ∨ (N.ends e).2 = N.snk i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold Network.receiver at hrt
        split_ifs at hrt
        · exact Or.inr hrt
        · exact Or.inl hrt
      rw [he₀, Finset.mem_singleton] at hmem
      simp only [T, Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨t, ⟨ht, hmem⟩, rfl⟩
  have hT : T.card ≤ n := by
    calc T.card ≤ ((C.filter fun t => decide (t.edge = e₀)).map (·.codingVector)).length :=
          List.toFinset_card_le _
      _ = N.load C e₀ := by simp [Network.load, List.countP_eq_length_filter]
      _ ≤ n := by simpa [hcap] using hload e₀
  have hmem : ∀ a, (Pi.single (i, a) 1 : N.S × Fin k → K) ∈
      Submodule.span K (T : Set (N.S × Fin k → K)) := fun a => hsub (hdec (i, a))
  have hli : LinearIndependent K fun a : Fin k => (Pi.single (i, a) 1 : N.S × Fin k → K) := by
    have := (Pi.basisFun K (N.S × Fin k)).linearIndependent.comp (fun a : Fin k => (i, a))
      fun a b hab => (Prod.ext_iff.mp hab).2
    convert this using 1
    funext a
    simp [Pi.basisFun_apply]
  have hli' : LinearIndependent K fun a : Fin k =>
      (⟨_, hmem a⟩ : Submodule.span K (T : Set (N.S × Fin k → K))) :=
    LinearIndependent.of_comp (Submodule.subtype _) hli
  have h1 := hli'.fintype_card_le_finrank
  have h2 := finrank_span_finset_le_card (R := K) T
  rw [Fintype.card_fin] at h1
  exact h1.trans (h2.trans hT)

theorem cor_leaf_cut_capacity (N : Network) {K : Type*} [Field K] (hcap : ∀ e, N.cap e = 1)
    (hsrc : ∀ j j', N.src j ≠ N.snk j') (i : N.S) (hleaf : N.IsLeaf (N.snk i)) :
    N.linearCodingCapacity K ≤ 1 := by
  unfold Network.linearCodingCapacity
  refine iSup₂_le fun k n => iSup₂_le fun _ h => ?_
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact_mod_cast cor_leaf_cut_rate N hcap hsrc i hleaf h

theorem le_of_forall_pos_add_mul {x A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ δ : ℝ, 0 < δ → x ≤ A + δ * B) : x ≤ A := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hB1 : 0 < B + 1 := by linarith
  have h1 := h ((x - A) / (B + 1)) (div_pos (by linarith) hB1)
  have h2 : (x - A) / (B + 1) * B < x - A := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hB1]
    nlinarith
  linarith

theorem cor_cycle_cover (N : Network) (K : Type u) [Field K] [CharZero K] (J : Type)
    [Fintype J] [DecidableEq J] (owner : J → N.S) (C : List (N.Transmission K J))
    (hC : N.IsLinearCode owner C) (w : N.E ⊕ N.S → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hcyc : ∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
      B0073.IsCycle N.augmentedEnds c v → 1 ≤ ∑ k, w (c k)) :
    (Fintype.card J : ℝ) ≤ ∑ e, w (.inl e) * N.load C e +
      ∑ i, w (.inr i) * (Finset.univ.filter fun j => owner j = i).card := by
  refine le_of_forall_pos_add_mul (B := ∑ e, (N.load C e : ℝ) +
      ∑ i, ((Finset.univ.filter fun j => owner j = i).card : ℝ))
    (add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) fun δ hδ => ?_
  have hcyc' : ∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
      B0073.IsCycle N.augmentedEnds c v → ∀ _i : Fin (n + 1),
        (1 : ℝ) ≤ ∑ k, (w (c k) + δ) := by
    intro n c v hcv _
    have h1 := hcyc n c v hcv
    have h2 : ∑ k, w (c k) ≤ ∑ k, (w (c k) + δ) :=
      Finset.sum_le_sum fun _ _ => by linarith
    linarith
  have h := thm_weighted_girth_bound.{u} N K J owner C hC (fun a => w a + δ) (fun _ => 1)
    (fun a => add_pos_of_nonneg_of_pos (hw a) hδ) (fun _ => one_pos) hcyc'
  refine h.trans (le_of_eq ?_)
  simp only [div_one, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring

theorem cor_cycle_cover_trivial (N : Network) {F J : Type*} [Fintype J] [DecidableEq J]
    (owner : J → N.S) (C : List (N.Transmission F J)) (w : N.E ⊕ N.S → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hS : ∀ i, 1 ≤ w (.inr i)) :
    (Fintype.card J : ℝ) ≤ ∑ e, w (.inl e) * N.load C e +
      ∑ i, w (.inr i) * (Finset.univ.filter fun j => owner j = i).card := by
  have hsum : ∑ i : N.S, ((Finset.univ.filter fun j => owner j = i).card : ℝ) =
      Fintype.card J := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_univ _)]
    rfl
  have h1 : 0 ≤ ∑ e, w (.inl e) * N.load C e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hw _) (Nat.cast_nonneg _)
  have h2 : ∑ i : N.S, ((Finset.univ.filter fun j => owner j = i).card : ℝ) ≤
      ∑ i, w (.inr i) * (Finset.univ.filter fun j => owner j = i).card :=
    Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (Nat.cast_nonneg _) (hS i)
  linarith

theorem cor_baseOrder_zero (k : ℕ) : Construction.baseOrder 0 k = 0 := by
  unfold Construction.baseOrder
  exact zero_pow (Construction.exponent_pos (p := 0) (k := k)).ne'

theorem cor_degreeBound_one (k : ℕ) : Construction.degreeBound 1 k = 0 := by
  simp [Construction.degreeBound, Construction.baseOrder]

theorem cor_degreeBound_of_le_one {p k : ℕ} (hk : k ≤ 1) : Construction.degreeBound p k = 0 := by
  simp [Construction.degreeBound, Nat.sub_eq_zero_of_le hk]

theorem cor_column_zero_isEmpty {k : ℕ} (hk : 2 ≤ k) : IsEmpty (Construction.Column 0 k) := by
  refine ⟨fun col => ?_⟩
  have h0 := cor_baseOrder_zero k
  have h1 := (col ⟨0, by omega⟩).1.isLt
  omega

theorem cor_column_sums_eq_zero {p k : ℕ} (h : p = 1 ∨ k ≤ 1) (col : Construction.Column p k) :
    ∑ t, (col t).1.val = 0 ∧ ∑ t, (col t).2.val = 0 := by
  have hD : Construction.degreeBound p k = 0 := by
    rcases h with rfl | hk
    · exact cor_degreeBound_one k
    · exact cor_degreeBound_of_le_one hk
  have h1 := Construction.sum_fst_le col
  have h2 := Construction.sum_snd_le col
  omega

theorem cor_achievesRate_zero (N : Network) (F : Type*) [Field F] (n : ℕ) :
    N.AchievesRate F 0 n :=
  ⟨[], ⟨fun _ _ _ h => by simp at h, fun j => j.2.elim0⟩, fun _ => by simp [Network.load]⟩

theorem cor_achievesRate_of_isEmpty (N : Network) [IsEmpty N.S] (F : Type*) [Field F]
    (k n : ℕ) : N.AchievesRate F k n :=
  ⟨[], ⟨fun _ _ _ h => by simp at h, fun j => (IsEmpty.false j.1).elim⟩,
    fun _ => by simp [Network.load]⟩

theorem cor_change_field_zero_single (N : Network) {F F' : Type*} [Field F] [Field F']
    {k k' : ℕ} (Φ : Fin 0 → (N.S × Fin k → F) → N.S × Fin k' → F')
    (hdec : ∀ i a', (Pi.single (i, a') 1 : N.S × Fin k' → F') ∈
      Submodule.span F' (Set.range fun p : Fin k × Fin 0 => Φ p.2 (Pi.single (i, p.1) 1))) :
    k' = 0 ∨ IsEmpty N.S := by
  by_contra h
  rw [not_or, not_isEmpty_iff] at h
  obtain ⟨hk, ⟨i⟩⟩ := h
  have hbot : Submodule.span F' (Set.range fun p : Fin k × Fin 0 =>
      Φ p.2 (Pi.single (i, p.1) 1)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨⟨_, b⟩, _⟩
    exact b.elim0
  have h0 := hdec i ⟨0, Nat.pos_of_ne_zero hk⟩
  rw [hbot, Submodule.mem_bot] at h0
  have h1 := congrFun h0 (i, ⟨0, Nat.pos_of_ne_zero hk⟩)
  simp at h1

theorem cor_basis_fin_zero {F F' : Type*} [Field F] [Field F'] [Algebra F' F]
    (b : Module.Basis (Fin 0) F' F) : False := by
  obtain ⟨i⟩ := b.index_nonempty
  exact i.elim0

theorem cor_core_rate_trivial (p k : ℕ) [Fact p.Prime] (K : Type*) [Field K] (m n : ℕ) :
    ((m = 0 ∨ IsEmpty (Construction.Demand p k)) →
      (Construction.coreNetwork p k).AchievesRate K m n) ∧
    ((Construction.network p k).AchievesRate K m 0 →
      m = 0 ∨ IsEmpty (Construction.Demand p k)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with rfl | h
    · exact cor_achievesRate_zero _ K n
    · have : IsEmpty (Construction.coreNetwork p k).S := h
      exact cor_achievesRate_of_isEmpty _ K m n
  · by_contra hc
    rw [not_or, not_isEmpty_iff] at hc
    obtain ⟨hm, ⟨d⟩⟩ := hc
    obtain ⟨C, ⟨-, hdec⟩, hload⟩ := h
    have hC : C = [] := by
      rcases C with _ | ⟨t, C⟩
      · rfl
      · have := hload t.edge
        simp [Network.load] at this
    subst hC
    obtain ⟨-, -, hne, -⟩ := Construction.network_hasLeafTerminals (p := p) (k := k)
    have h1 : (Pi.single (d, ⟨0, Nat.pos_of_ne_zero hm⟩) 1 :
        (Construction.network p k).S × Fin m → K) ∈
        (Construction.network p k).knowledge Prod.fst []
          ((Construction.network p k).snk d) :=
      hdec (d, ⟨0, Nat.pos_of_ne_zero hm⟩)
    have hbot : (Construction.network p k).knowledge (F := K)
        (J := (Construction.network p k).S × Fin m) Prod.fst []
        ((Construction.network p k).snk d) = ⊥ := by
      rw [Network.knowledge, Submodule.span_eq_bot]
      rintro _ (⟨_, hj, -⟩ | ⟨_, ht, -⟩)
      · exact absurd hj (hne _ _)
      · simp at ht
    rw [hbot, Submodule.mem_bot] at h1
    have h2 := congrFun h1 (d, ⟨0, Nat.pos_of_ne_zero hm⟩)
    simp at h2

theorem cor_cycle_cover_iff (N : Network) (F : Type*) [Field F] (J : Type) [Fintype J]
    [DecidableEq J] (owner : J → N.S) (C : List (N.Transmission F J)) :
    (∀ w : N.E ⊕ N.S → ℝ, (∀ a, 0 ≤ w a) →
      (∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
        B0073.IsCycle N.augmentedEnds c v → 1 ≤ ∑ k, w (c k)) →
      (Fintype.card J : ℝ) ≤ ∑ e, w (.inl e) * N.load C e +
        ∑ i, w (.inr i) * (Finset.univ.filter fun j => owner j = i).card) ↔
    (∀ l γ : N.E ⊕ N.S → ℝ, (∀ a, 0 < l a) → (∀ a, 0 < γ a) →
      (∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
        B0073.IsCycle N.augmentedEnds c v → ∀ i, γ (c i) ≤ ∑ k, l (c k)) →
      (Fintype.card J : ℝ) ≤ ∑ e, l (.inl e) * N.load C e / γ (.inl e) +
        ∑ i, l (.inr i) * (Finset.univ.filter fun j => owner j = i).card / γ (.inr i)) := by
  constructor
  · intro H l γ hl hγ hcyc
    have h := H (fun a => l a / γ a) (fun a => div_nonneg (hl a).le (hγ a).le) (by
      intro n c v hcv
      have hL : 0 < ∑ k, l (c k) := Finset.sum_pos (fun k _ => hl (c k)) Finset.univ_nonempty
      calc (1 : ℝ) = ∑ k, l (c k) / ∑ k, l (c k) := by
            rw [← Finset.sum_div, div_self hL.ne']
        _ ≤ ∑ k, l (c k) / γ (c k) := Finset.sum_le_sum fun k _ =>
          div_le_div_of_nonneg_left (hl (c k)).le (hγ (c k)) (hcyc n c v hcv k))
    refine h.trans (le_of_eq ?_)
    simp only [div_mul_eq_mul_div]
  · intro H w hw hcyc
    refine le_of_forall_pos_add_mul (B := ∑ e, (N.load C e : ℝ) +
        ∑ i, ((Finset.univ.filter fun j => owner j = i).card : ℝ))
      (add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) fun δ hδ => ?_
    have hcyc' : ∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
        B0073.IsCycle N.augmentedEnds c v → ∀ _i : Fin (n + 1),
          (1 : ℝ) ≤ ∑ k, (w (c k) + δ) := by
      intro n c v hcv _
      have h1 := hcyc n c v hcv
      have h2 : ∑ k, w (c k) ≤ ∑ k, (w (c k) + δ) :=
        Finset.sum_le_sum fun _ _ => by linarith
      linarith
    have h := H (fun a => w a + δ) (fun _ => 1)
      (fun a => add_pos_of_nonneg_of_pos (hw a) hδ) (fun _ => one_pos) hcyc'
    refine h.trans (le_of_eq ?_)
    simp only [div_one, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    ring

theorem cor_fractionalFlowRate_of_isEmpty (N : Network) [IsEmpty N.S] :
    N.fractionalFlowRate = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  unfold Network.fractionalFlowRate
  refine le_iSup_of_le (r : ℝ) (le_iSup_of_le r.2 (le_iSup_of_le
    ⟨fun _ _ _ => 0, fun i => (IsEmpty.false i).elim, fun e => by simp,
      fun i => (IsEmpty.false i).elim⟩ ?_))
  simp

theorem cor_isEmpty_of_isEmpty_vertex (N : Network) [IsEmpty N.V] :
    IsEmpty N.E ∧ IsEmpty N.S :=
  ⟨⟨fun e => IsEmpty.false (N.ends e).1⟩, ⟨fun i => IsEmpty.false (N.src i)⟩⟩

theorem single_mem_span_singles {F J : Type*} [Field F] [DecidableEq J] (T : Set J) (j₀ : J)
    (h : (Pi.single j₀ 1 : J → F) ∈ Submodule.span F {x | ∃ j ∈ T, x = Pi.single j 1}) :
    j₀ ∈ T := by
  by_contra hj
  have hle : Submodule.span F {x : J → F | ∃ j ∈ T, x = Pi.single j 1} ≤
      LinearMap.ker (LinearMap.proj j₀ : (J → F) →ₗ[F] F) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hjT, rfl⟩
    have hne : j₀ ≠ j := fun h => hj (h ▸ hjT)
    simp [hne]
  have h1 := hle h
  simp at h1

theorem cor_achievesRate_zero_iff (N : Network) (F : Type*) [Field F] (k : ℕ) :
    N.AchievesRate F k 0 ↔ k = 0 ∨ ∀ i, N.src i = N.snk i := by
  constructor
  · rintro ⟨C, ⟨-, hdec⟩, hload⟩
    have hC : C = [] := by
      rcases C with _ | ⟨t, C⟩
      · rfl
      · have := hload t.edge
        simp [Network.load] at this
    subst hC
    by_contra hc
    rw [not_or] at hc
    obtain ⟨hk, hi⟩ := hc
    push Not at hi
    obtain ⟨i, hi⟩ := hi
    have h1 := hdec (i, ⟨0, Nat.pos_of_ne_zero hk⟩)
    have hset : N.knowledge (F := F) Prod.fst [] (N.snk i) = Submodule.span F
        {x | ∃ j ∈ {j : N.S × Fin k | N.src j.1 = N.snk i}, x = Pi.single j 1} := by
      unfold Network.knowledge
      congr 1
      ext x
      simp
    rw [hset] at h1
    exact hi (single_mem_span_singles _ _ h1)
  · rintro (rfl | h)
    · exact cor_achievesRate_zero N F 0
    · refine ⟨[], ⟨fun _ _ _ h => by simp at h, fun j => ?_⟩, fun _ => by simp [Network.load]⟩
      exact Submodule.subset_span (Or.inl ⟨j, h j.1, rfl⟩)

theorem cor_achievesRate_of_local (N : Network) (hN : ∀ i, N.src i = N.snk i) (F : Type*)
    [Field F] (k n : ℕ) : N.AchievesRate F k n :=
  ⟨[], ⟨fun l₁ t l₂ h => by simp at h,
    fun j => Submodule.subset_span (Or.inl ⟨j, hN _, rfl⟩)⟩, fun e => Nat.zero_le _⟩

theorem cor_capacity_of_local (N : Network) (hN : ∀ i, N.src i = N.snk i) (F : Type*)
    [Field F] : N.linearCodingCapacity F = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  calc (r : ENNReal) ≤ (⌈r⌉₊ : ENNReal) := by exact_mod_cast Nat.le_ceil r
    _ = (⌈r⌉₊ : ENNReal) / ((1 : ℕ) : ENNReal) := by simp
    _ ≤ N.linearCodingCapacity F := by
      unfold Network.linearCodingCapacity
      exact le_iSup₂_of_le ⌈r⌉₊ 1
        (le_iSup₂_of_le one_pos (cor_achievesRate_of_local N hN F _ _) le_rfl)

theorem cor_fractionalFlowRate_of_local (N : Network) (hN : ∀ i, N.src i = N.snk i) :
    N.fractionalFlowRate = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  unfold Network.fractionalFlowRate
  refine le_iSup_of_le (r : ℝ) (le_iSup_of_le r.2 (le_iSup_of_le
    ⟨fun _ _ _ => 0, fun _ _ _ => le_rfl, fun e => by simp,
      fun i v => by simp [Network.netOutflow, hN i]⟩ ?_))
  simp

theorem cor_single_mem_span_of_recovers {F J ι : Type*} [Field F] [Fintype J] [DecidableEq J]
    (c : ι → J → F) (j : J) (g : (ι → F) → F)
    (hg : ∀ x : J → F, g (fun i => ∑ l, c i l * x l) = x j) :
    (Pi.single j 1 : J → F) ∈ Submodule.span F (Set.range c) := by
  by_contra h
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem h
  have hsum : ∀ i, ∑ l, c i l * f (Pi.single l 1) = 0 := fun i => by
    have h1 : f (c i) = 0 := hle (Submodule.subset_span ⟨i, rfl⟩)
    rw [pi_eq_sum_univ' (c i), map_sum] at h1
    simpa only [map_smul, smul_eq_mul] using h1
  have h1 := hg fun l => f (Pi.single l 1)
  have h0 := hg 0
  simp only [hsum] at h1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h0
  exact hf (h1.symm.trans h0)

end P0017
