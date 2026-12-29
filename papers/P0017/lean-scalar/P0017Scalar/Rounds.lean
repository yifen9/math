module

public import P0017Scalar.Theorems

public section

universe u

namespace P0017Scalar

open B0073 B0073.Network B0126.Network

section

variable {N : Network} {F J : Type*} [Field F] [DecidableEq J]

theorem knowledge_filter_eq (owner : J → N.S) (q : N.Transmission F J → Bool)
    (l : List (N.Transmission F J)) (hq : ∀ t ∈ l, q t = false → t.codingVector = 0)
    (v : N.V) : N.knowledge owner (l.filter q) v = N.knowledge owner l v := by
  unfold Network.knowledge
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro x (hx | ⟨t, ht, hv, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨t, List.mem_of_mem_filter ht, hv, rfl⟩
  · rintro x (hx | ⟨t, ht, hv, rfl⟩)
    · exact Submodule.subset_span (Or.inl hx)
    · by_cases h : q t = true
      · exact Submodule.subset_span (Or.inr ⟨t, List.mem_filter.mpr ⟨ht, h⟩, hv, rfl⟩)
      · rw [hq t ht (by simpa using h)]
        exact Submodule.zero_mem _

theorem isLinearCode_filter {owner : J → N.S} {C : List (N.Transmission F J)}
    (hC : N.IsLinearCode owner C) (q : N.Transmission F J → Bool)
    (hq : ∀ t ∈ C, q t = false → t.codingVector = 0) : N.IsLinearCode owner (C.filter q) := by
  refine ⟨fun l₁ t l₂ h => ?_, fun j => ?_⟩
  · obtain ⟨c₁, c₂, rfl, rfl, h2⟩ := List.filter_eq_append_iff.mp h
    obtain ⟨d₁, d₂, rfl, hd₁, -, -⟩ := List.filter_eq_cons_iff.mp h2
    have hk := hC.1 (c₁ ++ d₁) t d₂ (by simp)
    rw [← knowledge_filter_eq owner q (c₁ ++ d₁) (fun s hs => hq s ?_) _,
      List.filter_append, List.filter_eq_nil_iff.mpr hd₁, List.append_nil] at hk
    · exact hk
    · rcases List.mem_append.mp hs with hs | hs
      · exact List.mem_append_left _ hs
      · exact List.mem_append_right _ (List.mem_append_left _ hs)
  · rw [knowledge_filter_eq owner q C hq]
    exact hC.2 j

end

theorem sum_range_le_one {f : ℕ → ℕ} {T : ℕ} (h : ∀ τ < T, f τ ≤ 1) :
    ((List.range T).map f).sum ≤ T := by
  calc ((List.range T).map f).sum ≤ ((List.range T).map f).length • 1 :=
        List.sum_le_length_nsmul _ _ fun x hx => by
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
          exact h τ (List.mem_range.mp hτ)
    _ = T := by rw [List.length_map, List.length_range, smul_eq_mul, mul_one]

theorem sum_range_add_one_le {f : ℕ → ℕ} {T : ℕ} (hT : 0 < T) (h0 : f 0 = 0)
    (h : ∀ τ < T, f τ ≤ 1) : ((List.range T).map f).sum + 1 ≤ T := by
  obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, h0, List.map_map, zero_add]
  have := sum_range_le_one (f := f ∘ Nat.succ) (T := T) fun τ hτ => h (τ + 1) (by omega)
  omega

section

open Classical

theorem round_girth_le {N : Network} {F : Type u} [Field F] [CharZero F] {m T : ℕ} (g : ℕ)
    (hcap : ∀ e, N.cap e = 1) (Z : Finset N.E)
    (hZ : ∀ e ∈ Z, ∀ i, N.src i ≠ (N.ends e).1 ∧ N.src i ≠ (N.ends e).2)
    (hg : ∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ n + 1)
    (hT : 0 < T) (h : B0126.Network.RoundAchievesRate N F m T) :
    (g - 1) * (Fintype.card N.S * m) + Z.card ≤ Fintype.card N.E * T := by
  obtain ⟨R, hRcap, hcaus, hdec⟩ := h
  have hC : N.IsLinearCode Prod.fst ((List.range T).flatMap R) := by
    refine ⟨fun l₁ t l₂ hC => ?_, hdec⟩
    obtain ⟨a₁, a, a₂, u₁, u₂, hr, hgR, rfl⟩ :=
      exists_of_flatMap_eq_append_cons R (List.range T) l₁ l₂ t hC
    have haT : a < T := by
      have : a ∈ List.range T := by
        rw [hr]
        exact List.mem_append_right _ List.mem_cons_self
      exact List.mem_range.mp this
    have ht : t ∈ R a := by
      rw [hgR]
      exact List.mem_append_right _ List.mem_cons_self
    refine N.knowledge_mono _ (fun x hx => ?_) _ (hcaus a haT t ht)
    obtain ⟨τ, hτ, hxτ⟩ := List.mem_flatMap.mp hx
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨τ, mem_of_range_eq_append_cons hr (List.mem_range.mp hτ), hxτ⟩)
  have hzero : ∀ t ∈ R 0, t.edge ∈ Z → t.codingVector = 0 := by
    intro t ht he
    have hk := hcaus 0 hT t ht
    have h0 : (List.range 0).flatMap R = [] := by simp
    rw [h0] at hk
    have hbot : N.knowledge Prod.fst ([] : List (N.Transmission F (N.S × Fin m))) (N.sender t) ≤
        ⊥ := by
      unfold Network.knowledge
      refine Submodule.span_le.mpr ?_
      rintro x (⟨j, hj, -⟩ | ⟨s, hs, -⟩)
      · exfalso
        obtain ⟨h1, h2⟩ := hZ _ he j.1
        unfold Network.sender at hj
        split_ifs at hj
        · exact h1 hj
        · exact h2 hj
      · simp at hs
    exact (Submodule.mem_bot F).mp (hbot hk)
  let q : N.Transmission F (N.S × Fin m) → Bool := fun t =>
    !decide (t.edge ∈ Z ∧ t.codingVector = 0)
  have hD := isLinearCode_filter hC q fun t _ ht => by
    simp [q] at ht
    exact ht.2
  have hload : ∀ e, N.load (((List.range T).flatMap R).filter q) e +
      (if e ∈ Z then 1 else 0) ≤ T := by
    intro e
    simp only [List.filter_flatMap, load_flatMap]
    have hsub : ∀ l : List (N.Transmission F (N.S × Fin m)), N.load (l.filter q) e ≤ N.load l e :=
      fun _ => List.filter_sublist.countP_le
    have hle : ∀ τ < T, N.load ((R τ).filter q) e ≤ 1 := fun τ hτ =>
      (hsub (R τ)).trans ((hRcap τ hτ e).trans (hcap e).le)
    split_ifs with he
    · refine sum_range_add_one_le hT ?_ hle
      show N.load ((R 0).filter q) e = 0
      unfold Network.load
      refine List.countP_eq_zero.mpr fun t ht hte => ?_
      obtain ⟨ht0, hqt⟩ := List.mem_filter.mp ht
      have hte' : t.edge = e := by simpa using hte
      have hZt : t.edge ∈ Z := hte' ▸ he
      have hv := hzero t ht0 hZt
      simp [q, hZt, hv] at hqt
    · rw [add_zero]
      exact sum_range_le_one hle
  have hgirth := B0073.girth_bound.{u} N F (N.S × Fin m) Prod.fst _ hD g hg
  rw [Fintype.card_prod, Fintype.card_fin] at hgirth
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hload e
  have hZsum : ∑ e : N.E, (if e ∈ Z then 1 else 0) = Z.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib, hZsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

theorem round_girth_lt {N : Network} {F : Type u} [Field F] [CharZero F] {m T : ℕ} (g : ℕ)
    (hcap : ∀ e, N.cap e = 1) (Z : Finset N.E) (hZ0 : Z.Nonempty)
    (hZ : ∀ e ∈ Z, ∀ i, N.src i ≠ (N.ends e).1 ∧ N.src i ≠ (N.ends e).2)
    (hg : ∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ n + 1)
    (hT : 0 < T) (h : B0126.Network.RoundAchievesRate N F m T) :
    (g - 1) * (Fintype.card N.S * m) < Fintype.card N.E * T := by
  have h1 := round_girth_le g hcap Z hZ hg hT h
  have h2 := hZ0.card_pos
  omega

end

theorem cor_path_round_attain (F : Type*) [Field F] (T : ℕ) :
    B0126.Network.RoundAchievesRate B0126.Network.pathNetwork F (T - 1) T := by
  classical
  let t0 : Fin (T - 1) →
      B0126.Network.pathNetwork.Transmission F (B0126.Network.pathNetwork.S × Fin (T - 1)) :=
    fun a => ⟨(0 : Fin 2), true, Pi.single ((), a) 1⟩
  let t1 : Fin (T - 1) →
      B0126.Network.pathNetwork.Transmission F (B0126.Network.pathNetwork.S × Fin (T - 1)) :=
    fun a => ⟨(1 : Fin 2), true, Pi.single ((), a) 1⟩
  let R : ℕ →
      List (B0126.Network.pathNetwork.Transmission F (B0126.Network.pathNetwork.S × Fin (T - 1))) :=
    fun τ => (if h : τ < T - 1 then [t0 ⟨τ, h⟩] else []) ++
      (if h : 0 < τ ∧ τ - 1 < T - 1 then [t1 ⟨τ - 1, h.2⟩] else [])
  have hfin : ∀ e : Fin 2, e = 0 ∨ e = 1 := by decide
  refine ⟨R, fun τ _ e => ?_, fun τ _ t ht => ?_, ?_⟩
  · show List.countP (fun t => decide (t.edge = e)) (R τ) ≤ 1
    rcases hfin e with rfl | rfl <;> simp only [R] <;> split_ifs <;>
      exact Nat.le_of_ble_eq_true rfl
  · rcases List.mem_append.mp ht with ht | ht
    · split_ifs at ht with h1
      · rw [List.mem_singleton] at ht
        subst ht
        exact Submodule.subset_span (Or.inl ⟨((), ⟨τ, h1⟩), rfl, rfl⟩)
      · simp at ht
    · split_ifs at ht with h2
      · rw [List.mem_singleton] at ht
        subst ht
        refine Submodule.subset_span (Or.inr ⟨t0 ⟨τ - 1, h2.2⟩, ?_, rfl, rfl⟩)
        refine List.mem_flatMap.mpr ⟨τ - 1, List.mem_range.mpr (by omega), ?_⟩
        simp only [R, h2.2, ↓reduceDIte]
        exact List.mem_append_left _ (List.mem_singleton_self _)
      · simp at ht
  · rintro ⟨⟨⟩, a⟩
    have ha := a.isLt
    have h2 : 0 < a.val + 1 ∧ a.val + 1 - 1 < T - 1 := ⟨by omega, by omega⟩
    refine Submodule.subset_span (Or.inr ⟨t1 a, ?_, rfl, rfl⟩)
    refine List.mem_flatMap.mpr ⟨a.val + 1, List.mem_range.mpr (by omega), ?_⟩
    simp only [R, h2]
    exact List.mem_append_right _
      (List.mem_singleton.mpr (congrArg t1 (Fin.ext (by simp))))

end P0017Scalar
