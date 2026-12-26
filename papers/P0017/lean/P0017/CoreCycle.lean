module

public import B0073

public section

namespace P0017

open B0073 B0073.Construction

section

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

theorem cor_core_cycle_ge (hk : 2 ≤ k) {n : ℕ}
    {c : Fin (n + 1) → (coreNetwork p k).E ⊕ (coreNetwork p k).S}
    {v : Fin (n + 1) → Vertex p k} (h : IsCycle (coreNetwork p k).augmentedEnds c v) :
    2 * pathLength k ≤ n + 1 := by
  have hPL : pathLength k = (k + 5) / 2 := rfl
  have hL := three_le_pathLength hk
  have hF : ∀ t, AugmentedAdj p k (cyclicVertex v t) (cyclicVertex v (t + 1)) := fun t => by
    obtain ⟨a, ha⟩ := exists_ends_cyclicVertex h t
    exact augmentedAdj_of_ends ha
  have hF' : ∀ t, AugmentedAdj p k (cyclicVertex v (t + 1)) (cyclicVertex v t) := fun t => by
    obtain ⟨a, ha⟩ := exists_ends_cyclicVertex h t
    exact augmentedAdj_of_ends ha.symm
  have h3 : 3 ≤ n + 1 := by
    by_contra hlt
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact (hF 0).1 (congrArg v (Fin.ext rfl))
    · have e0 := h.2.2 0
      have e1 := h.2.2 1
      rw [show (0 + 1 : Fin (1 + 1)) = 1 from rfl] at e0
      rw [show (1 + 1 : Fin (1 + 1)) = 0 from rfl] at e1
      have hs : s(((coreNetwork p k).augmentedEnds (c 0)).1,
          ((coreNetwork p k).augmentedEnds (c 0)).2) =
          s(((coreNetwork p k).augmentedEnds (c 1)).1,
            ((coreNetwork p k).augmentedEnds (c 1)).2) := by
        rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rw [e0, e1] <;>
          exact Sym2.eq_swap
      exact absurd (h.1 (eq_of_augmentedEnds hk hs)) (by decide)
  by_cases hall : ∀ t, height p k (cyclicVertex v t) = 0
  · have hbase : ∀ t, ∃ a, cyclicVertex v t = .inl a := fun t => by
      obtain ⟨a, b, ha, -, -⟩ := (hF t).2.2.1 (hall t) (hall (t + 1))
      exact ⟨a, ha⟩
    obtain ⟨x₀, -⟩ := hbase 0
    let u : ℕ → BaseVertex p k := fun t => Sum.elim id (fun _ => x₀) (cyclicVertex v t)
    have hu : ∀ t, cyclicVertex v t = .inl (u t) := fun t => by
      obtain ⟨a, ha⟩ := hbase t
      show cyclicVertex v t = .inl (Sum.elim id (fun _ => x₀) (cyclicVertex v t))
      rw [ha]
      rfl
    have hadj : ∀ t, (lazebnikUstimenko (codingField p k) k).Adj (u t) (u (t + 1)) := by
      intro t
      obtain ⟨a, b, ha, hb, hab⟩ := (hF t).2.2.1 (hall t) (hall (t + 1))
      rw [hu t] at ha
      rw [hu (t + 1)] at hb
      rw [Sum.inl_injective ha, Sum.inl_injective hb]
      exact hab
    have hper : ∀ t, u (t + (n + 1)) = u t := by
      intro t
      have := cyclicVertex_add v t
      rw [hu, hu] at this
      exact Sum.inl_injective this
    have hnb : ∀ t, u t ≠ u (t + 2) := by
      intro t he
      have he' : cyclicVertex v t = cyclicVertex v (t + 2) := by
        rw [hu t, hu (t + 2), he]
      exact cyclicVertex_ne h (s := t) (t := t + 2) (by omega) (by omega) he'
    have key := le_of_periodic hk (n := n + 1) (by omega) u hadj hper hnb
    omega
  · simp only [not_forall] at hall
    obtain ⟨t₀, ht₀⟩ := hall
    have hadd : ∀ t, height p k (cyclicVertex v (t + (n + 1))) =
        height p k (cyclicVertex v t) := fun t => by rw [cyclicVertex_add]
    have hlip : ∀ a d, height p k (cyclicVertex v a) ≤
        height p k (cyclicVertex v (a + d)) + d ∧
        height p k (cyclicVertex v (a + d)) ≤ height p k (cyclicVertex v a) + d := by
      intro a d
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := (hF (a + d)).2.1
        have h2 := (hF' (a + d)).2.1
        rw [show a + (d + 1) = a + d + 1 by omega]
        constructor <;> omega
    obtain ⟨t₁, ht₁, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1))
      (fun t => height p k (cyclicVertex v t)) ⟨0, by simp⟩
    have hmax' : ∀ t, height p k (cyclicVertex v t) ≤ height p k (cyclicVertex v t₁) := by
      intro t
      rw [← cyclicVertex_mod v t]
      exact hmax _ (Finset.mem_range.mpr (Nat.mod_lt _ n.succ_pos))
    obtain ⟨t₂, ht₂, hmin⟩ := Finset.exists_min_image (Finset.range (n + 1))
      (fun t => height p k (cyclicVertex v t)) ⟨0, by simp⟩
    have hmin' : ∀ t, height p k (cyclicVertex v t₂) ≤ height p k (cyclicVertex v t) := by
      intro t
      rw [← cyclicVertex_mod v t]
      exact hmin _ (Finset.mem_range.mpr (Nat.mod_lt _ n.succ_pos))
    have hneighbor : ∀ t π s, cyclicVertex v t = .inr (.inr (.inl (π, s))) →
        ∃ t', cyclicVertex v t' = pathVertex p k π s.val ∧
          ∃ t'', cyclicVertex v t'' = pathVertex p k π (s.val + 2) := by
      intro t π s hs
      have hc : cyclicVertex v (t + n + 1) = .inr (.inr (.inl (π, s))) := by
        rw [show t + n + 1 = t + (n + 1) by omega, cyclicVertex_add]
        exact hs
      have h1 := (hF (t + n + 1)).2.2.2 π s hc
      have h2 := (hF' (t + n)).2.2.2 π s hc
      have hne : cyclicVertex v (t + n) ≠ cyclicVertex v (t + n + 1 + 1) :=
        cyclicVertex_ne h (by omega) (by omega)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h2.trans h1.symm) hne
      · exact ⟨_, h1, _, h2⟩
      · exact ⟨_, h2, _, h1⟩
      · exact absurd (h2.trans h1.symm) hne
    have hM : height p k (cyclicVertex v t₁) = pathLength k := by
      by_contra hne
      have hlt := lt_of_le_of_ne (height_le _) hne
      have hpos : 0 < height p k (cyclicVertex v t₁) :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero ht₀) (hmax' t₀)
      obtain ⟨π, s, hs, hhs⟩ := eq_interior_of_height _ hpos hlt
      obtain ⟨-, -, t'', ht''⟩ := hneighbor t₁ π s hs
      have := hmax' t''
      rw [ht'', height_pathVertex π (by omega), hhs] at this
      omega
    have hm : height p k (cyclicVertex v t₂) = 0 := by
      by_contra hne
      by_cases hlt : height p k (cyclicVertex v t₂) < pathLength k
      · obtain ⟨π, s, hs, hhs⟩ := eq_interior_of_height _ (Nat.pos_of_ne_zero hne) hlt
        obtain ⟨t', ht', -⟩ := hneighbor t₂ π s hs
        have := hmin' t'
        rw [ht', height_pathVertex π (by omega), hhs] at this
        omega
      · have hall : ∀ t, cyclicVertex v t = hub p k := fun t =>
          eq_hub_of_height hk _ (le_antisymm (height_le _) (by
            have := hmin' t
            omega))
        exact cyclicVertex_ne h (s := 0) (t := 1) (by omega) (by omega) ((hall 0).trans
          (hall 1).symm)
    have ht12 : t₁ ≠ t₂ := by
      intro he
      rw [he, hm] at hM
      omega
    have ht₁' := Finset.mem_range.mp ht₁
    have ht₂' := Finset.mem_range.mp ht₂
    rcases lt_or_gt_of_ne ht12 with hlt | hgt
    · have e1 := (hlip t₁ (t₂ - t₁)).1
      rw [Nat.add_sub_cancel' hlt.le] at e1
      have e2 := (hlip t₂ (t₁ + (n + 1) - t₂)).2
      rw [Nat.add_sub_cancel' (by omega), hadd] at e2
      omega
    · have e1 := (hlip t₁ (t₂ + (n + 1) - t₁)).1
      rw [Nat.add_sub_cancel' (by omega), hadd] at e1
      have e2 := (hlip (t₂ + (n + 1)) (t₁ + (n + 1) - (t₂ + (n + 1)))).2
      rw [Nat.add_sub_cancel' (by omega), hadd, hadd] at e2
      omega

def coreLoopVertex (π π' : PathIndex p k) (t : ℕ) : Vertex p k :=
  if t ≤ pathLength k then pathVertex p k π t else pathVertex p k π' (2 * pathLength k - t)

def coreLoopEdge (π π' : PathIndex p k) (t : ℕ) : CoreEdge p k ⊕ Demand p k :=
  if h : t < pathLength k then Sum.inl (Sum.inr (π, ⟨t, h⟩))
  else Sum.inl (Sum.inr (π', ⟨2 * pathLength k - 1 - t, by unfold pathLength at h ⊢; omega⟩))

def coreLoopIndex : Vertex p k → ℕ
  | .inl _ => 0
  | .inr (.inl _) => pathLength k
  | .inr (.inr (.inl (ρ, s))) => if ρ.2.1 then 2 * pathLength k - 1 - s.val else s.val + 1
  | .inr (.inr (.inr _)) => 0

def coreLoopEdgeIndex : CoreEdge p k ⊕ Demand p k → ℕ
  | .inl (.inr (ρ, t)) => if ρ.2.1 then 2 * pathLength k - 1 - t.val else t.val
  | _ => 0

theorem coreLoop_pathVertex_zero (ρ : PathIndex p k) : pathVertex p k ρ 0 = .inl ρ.1.1 := by
  simp [pathVertex]

theorem coreLoopIndex_vertex (hk : 2 ≤ k) {π π' : PathIndex p k} (hπ : π.2.1 = false)
    (hπ' : π'.2.1 = true) {t : ℕ} (ht : t < 2 * pathLength k) :
    coreLoopIndex (coreLoopVertex π π' t) = t := by
  have hL := three_le_pathLength hk
  unfold coreLoopVertex
  split_ifs with h
  · rcases Nat.eq_zero_or_pos t with rfl | h0
    · rw [coreLoop_pathVertex_zero]
      rfl
    · rcases lt_or_eq_of_le h with h1 | h1
      · rw [pathVertex_of_pos π h0 h1]
        simp [coreLoopIndex, hπ]
        omega
      · rw [h1, pathVertex_pathLength]
        rfl
  · rw [pathVertex_of_pos π' (by omega) (by omega)]
    simp [coreLoopIndex, hπ']
    omega

theorem coreLoopEdgeIndex_edge (hk : 2 ≤ k) {π π' : PathIndex p k} (hπ : π.2.1 = false)
    (hπ' : π'.2.1 = true) {t : ℕ} (ht : t < 2 * pathLength k) :
    coreLoopEdgeIndex (coreLoopEdge π π' t) = t := by
  have hL := three_le_pathLength hk
  unfold coreLoopEdge
  split_ifs with h
  · simp [coreLoopEdgeIndex, hπ]
  · simp [coreLoopEdgeIndex, hπ']
    omega

theorem coreLoopVertex_wrap {π π' : PathIndex p k} (hx : π.1 = π'.1) :
    coreLoopVertex π π' (2 * pathLength k) = coreLoopVertex π π' 0 := by
  have hL : 0 < pathLength k := by unfold pathLength; omega
  unfold coreLoopVertex
  rw [ite_eq_right (show ¬2 * pathLength k ≤ pathLength k by omega), ite_eq_left (Nat.zero_le _),
    Nat.sub_self, coreLoop_pathVertex_zero, coreLoop_pathVertex_zero, hx]

theorem coreLoop_ends (hk : 2 ≤ k) {π π' : PathIndex p k} {t : ℕ} (ht : t < 2 * pathLength k) :
    (coreNetwork p k).augmentedEnds (coreLoopEdge π π' t) =
        (coreLoopVertex π π' t, coreLoopVertex π π' (t + 1)) ∨
      (coreNetwork p k).augmentedEnds (coreLoopEdge π π' t) =
        (coreLoopVertex π π' (t + 1), coreLoopVertex π π' t) := by
  have hL := three_le_pathLength hk
  unfold coreLoopEdge
  split_ifs with h
  · left
    show (pathVertex p k π t, pathVertex p k π (t + 1)) = _
    unfold coreLoopVertex
    rw [ite_eq_left (show t ≤ pathLength k by omega),
      ite_eq_left (show t + 1 ≤ pathLength k by omega)]
  · right
    show (pathVertex p k π' (2 * pathLength k - 1 - t),
      pathVertex p k π' (2 * pathLength k - 1 - t + 1)) = _
    unfold coreLoopVertex
    rw [ite_eq_right (show ¬t + 1 ≤ pathLength k by omega)]
    split_ifs with h2
    · have ht' : t = pathLength k := by omega
      rw [show 2 * pathLength k - (t + 1) = 2 * pathLength k - 1 - t by omega,
        show 2 * pathLength k - 1 - t + 1 = pathLength k by omega, ht', pathVertex_pathLength,
        pathVertex_pathLength]
    · rw [show 2 * pathLength k - (t + 1) = 2 * pathLength k - 1 - t by omega,
        show 2 * pathLength k - 1 - t + 1 = 2 * pathLength k - t by omega]

theorem cor_core_cycle_eq (hk : 2 ≤ k) :
    ∃ (n : ℕ) (c : Fin (n + 1) → (coreNetwork p k).E ⊕ (coreNetwork p k).S)
      (v : Fin (n + 1) → Vertex p k),
      IsCycle (coreNetwork p k).augmentedEnds c v ∧ n + 1 = 2 * pathLength k := by
  have hp := (Fact.out : p.Prime).one_lt
  have hL := three_le_pathLength hk
  obtain ⟨x⟩ : Nonempty (MiddleVertex p k) := by
    rw [← Fintype.card_pos_iff, card_middleVertex hk]
    have h1 := earlyCount_lt_lateStart hp hk
    have h2 : 0 < middleCount p k := by unfold middleCount; omega
    have h3 : 0 < fiberSize p k :=
      lt_of_lt_of_le (pow_pos fieldOrder_pos _) (pow_le_fiberSize hk)
    exact Nat.mul_pos h2 (by omega)
  have hA : 0 < earlyCount p k := by have := eight_mul_earlyCount hp hk; omega
  let π : PathIndex p k := (x, false, ⟨0, hA⟩)
  let π' : PathIndex p k := (x, true, ⟨0, hA⟩)
  have hπ : π.2.1 = false := rfl
  have hπ' : π'.2.1 = true := rfl
  have hx : π.1 = π'.1 := rfl
  refine ⟨2 * pathLength k - 1, fun i => coreLoopEdge π π' i.val,
    fun i => coreLoopVertex π π' i.val, ⟨?_, ?_, ?_⟩, by omega⟩
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    have := congrArg coreLoopEdgeIndex hij
    rwa [coreLoopEdgeIndex_edge hk hπ hπ' (by omega),
      coreLoopEdgeIndex_edge hk hπ hπ' (by omega)] at this
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    have := congrArg coreLoopIndex hij
    rwa [coreLoopIndex_vertex hk hπ hπ' (by omega),
      coreLoopIndex_vertex hk hπ hπ' (by omega)] at this
  · intro i
    have hi := i.isLt
    have hv : coreLoopVertex π π' (i + 1 : Fin (2 * pathLength k - 1 + 1)).val =
        coreLoopVertex π π' (i.val + 1) := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 * pathLength k - 1 + 1 by omega)]
      rcases Nat.lt_or_ge (i.val + 1) (2 * pathLength k - 1 + 1) with h | h
      · rw [Nat.mod_eq_of_lt h]
      · have he : i.val + 1 = 2 * pathLength k - 1 + 1 := by omega
        rw [he, Nat.mod_self, show 2 * pathLength k - 1 + 1 = 2 * pathLength k by omega,
          coreLoopVertex_wrap hx]
    show (coreNetwork p k).augmentedEnds (coreLoopEdge π π' i.val) =
        (coreLoopVertex π π' i.val, coreLoopVertex π π' (i + 1 : Fin _).val) ∨
      (coreNetwork p k).augmentedEnds (coreLoopEdge π π' i.val) =
        (coreLoopVertex π π' (i + 1 : Fin _).val, coreLoopVertex π π' i.val)
    rw [hv]
    exact coreLoop_ends hk (by omega)

end

end

end P0017
