module

public import P0017Primes.Theorems
public import Mathlib.Data.Nat.Prime.Nth

public section

namespace P0017Primes

open B0073 B0079
open scoped ENNReal

universe u

theorem separation_of_primes (n : ℕ) (hn : 1 ≤ n) (q : Fin n → ℕ) (hq : ∀ t, (q t).Prime)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : Network, N.IsSimple ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
      ∀ (K : Type u) [Field K],
        ((∃ t, CharP K (q t)) →
          N.linearCodingCapacity K = 1 ∧ ∃ m, 0 < m ∧ N.AchievesRate K m m) ∧
        (CharZero K → N.linearCodingCapacity K ≤ ENNReal.ofReal δ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨δ', hδ'⟩ : ∃ x : ℝ, x = min δ (1 / 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ' := by
    rw [hδ']
    exact lt_min hδ (by norm_num)
  have hδ1 : δ' < 1 := by
    rw [hδ']
    exact (min_le_right _ _).trans_lt (by norm_num)
  have hδδ : δ' ≤ δ := by
    rw [hδ']
    exact min_le_left _ _
  have h2n : (0 : ℝ) < 2 * n := mul_pos two_pos hn'
  have hε : (0 : ℝ) < δ' / (2 * n) := div_pos hδ0 h2n
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈4 * (n : ℝ) / δ'⌉₊ := ⟨_, rfl⟩
  have hcle : 4 * (n : ℝ) / δ' ≤ c := by
    rw [hc]
    exact Nat.le_ceil _
  have hcpos : (0 : ℝ) < c :=
    lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hn') hδ0) hcle
  obtain ⟨g, hgc⟩ : ∃ g : ℕ, g = c + 1 := ⟨_, rfl⟩
  have hg : 2 ≤ g := by
    have : 0 < c := by exact_mod_cast hcpos
    omega
  have hconst : (n : ℝ) * (δ' / (2 * n)) + 2 * n / ((g : ℝ) - 1) ≤ δ' := by
    have hg1 : (g : ℝ) - 1 = c := by
      rw [hgc]
      push_cast
      ring
    have h1 : (n : ℝ) * (δ' / (2 * n)) = δ' / 2 := by
      rw [mul_div_assoc', div_eq_iff h2n.ne']
      ring
    have h2 : 2 * (n : ℝ) / ((g : ℝ) - 1) ≤ δ' / 2 := by
      rw [hg1, div_le_iff₀ hcpos]
      have h4 := (div_le_iff₀ hδ0).mp hcle
      linarith
    linarith
  choose D hDs hDc hDn hDf hDcode using fun t : Fin n => amplification (q t) (hq t) _ hε
  let X : Type := Gluing.Assignment D × Fin n
  let W := Gluing.cover (Equiv.Perm (WordBall X g)) (ballAction X g)
  have hcyc : ∀ (m : ℕ) (c' : Fin (m + 1) → W.L × Fin n)
      (v : Fin (m + 1) → W.L ⊕ Σ t, W.R t), IsCycle W.gluingEnds c' v → g ≤ m + 1 :=
    fun _ _ _ hcv => Gluing.cover_cycle (fun w hw hred hlen =>
      ballAction_ne_one w hw hred hlen.le) hcv
  let u : W.L := (fun t => Classical.choice (hDn t), 1)
  have : Nonempty W.join.S := ⟨u⟩
  refine ⟨W.join, W.isSimple_join hDs, fun _ => rfl, W.hasLeafTerminals_join,
    fun F _ => ⟨?_, fun _ => ?_⟩⟩
  · rintro ⟨t, hF⟩
    obtain ⟨b, hb, ⟨C⟩⟩ := hDcode t F hF
    obtain ⟨C'⟩ := W.nonempty_joinCode t C hDs le_rfl
    have hC : W.join.AchievesRate F b b := Underlying.achievesRate_listCode C' fun _ => rfl
    exact ⟨W.join.linearCodingCapacity_eq_one W.hasLeafTerminals_join (fun _ => rfl) u hb hC,
      b, hb, hC⟩
  · have hJ : FlowBound W.join δ' := (W.flowBound_join hg hcyc hDf).mono hconst
    exact (capacity_le_of_flowBound W.join (fun _ => rfl) hδ0.le hδ1 Fintype.card_pos hJ
      F).trans (ENNReal.ofReal_le_ofReal hδδ)

theorem cor_primes_separation (P : Finset ℕ) (hP : P.Nonempty) (hPp : ∀ p ∈ P, p.Prime)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : Network, N.IsSimple ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
      ∀ (K : Type u) [Field K],
        ((∃ p ∈ P, CharP K p) →
          N.linearCodingCapacity K = 1 ∧ ∃ m, 0 < m ∧ N.AchievesRate K m m) ∧
        (CharZero K → N.linearCodingCapacity K ≤ ENNReal.ofReal δ) := by
  obtain ⟨N, hs, hc, hl, h⟩ := separation_of_primes.{u} P.card (Finset.card_pos.mpr hP)
    (fun t => (P.equivFin.symm t : ℕ)) (fun t => hPp _ (P.equivFin.symm t).2) δ hδ
  refine ⟨N, hs, hc, hl, fun K _ => ⟨fun hK => ?_, (h K).2⟩⟩
  obtain ⟨p, hp, hKp⟩ := hK
  refine (h K).1 ⟨P.equivFin ⟨p, hp⟩, ?_⟩
  simpa using hKp

theorem cor_ratio : ∀ n : ℕ, 1 ≤ n → ∃ N : Network, N.IsSimple ∧ (∀ e, N.cap e = 1) ∧
    N.HasLeafTerminals ∧ ∀ (K L : Type u) [Field K] [Field L],
      (∃ i < n, CharP K (Nat.nth Nat.Prime i)) → CharZero L →
        (2 : ℝ≥0∞) ^ n ≤ N.linearCodingCapacity K / N.linearCodingCapacity L := by
  intro n hn
  obtain ⟨N, hs, hc, hl, h⟩ := thm_first_primes_separation.{u} n hn
  refine ⟨N, hs, hc, hl, fun K L _ _ hK hL => ?_⟩
  have hle := (h L).2 hL
  rw [((h K).1 hK).1, ENNReal.le_div_iff_mul_le (Or.inr one_ne_zero) (Or.inr ENNReal.one_ne_top)]
  calc (2 : ℝ≥0∞) ^ n * N.linearCodingCapacity L ≤ 2 ^ n * (2 ^ n)⁻¹ := by gcongr
    _ = 1 := ENNReal.mul_inv_cancel (pow_ne_zero n two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

theorem cor_girth_rank_inequality {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]
    {ends : A → V × V} {g : ℕ}
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → A) (v : Fin (m + 1) → V), IsCycle ends c v → g ≤ m + 1)
    {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] [AddCommGroup Y]
    [Module ℂ Y] [FiniteDimensional ℂ Y] (M : A → X →ₗ[ℂ] Y) (hM : IsCirculation ends M) :
    (g - 1) * ncRank M ≤ ∑ a, Module.finrank ℂ (LinearMap.range (M a)) :=
  girth_rank_inequality hcyc M hM

theorem cor_flowBound_of_girth (N : Network) {g : ℕ} (hg : 2 ≤ g) (hS : 0 < Fintype.card N.S)
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ m + 1) :
    FlowBound N (((Fintype.card N.E : ℝ) + Fintype.card N.S) /
      (((g : ℝ) - 1) * Fintype.card N.S)) := by
  intro X Y _ _ _ _ _ _ b M hM hb
  have h1 : ncRank (fun i : N.S => M (.inr i)) ≤ ncRank M :=
    ncRank_le_of_members M _ fun i => ⟨.inr i, Or.inl rfl⟩
  have h2 := girth_rank_inequality hcyc M hM
  have h3 : ∑ a, Module.finrank ℂ (LinearMap.range (M a)) ≤
      (Fintype.card N.E + Fintype.card N.S) * b := by
    calc ∑ a, Module.finrank ℂ (LinearMap.range (M a)) ≤ ∑ _a : N.E ⊕ N.S, b :=
          Finset.sum_le_sum fun a _ => hb a
      _ = (Fintype.card N.E + Fintype.card N.S) * b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, smul_eq_mul]
  have h4 : (g - 1) * ncRank (fun i : N.S => M (.inr i)) ≤
      (Fintype.card N.E + Fintype.card N.S) * b :=
    (Nat.mul_le_mul le_rfl h1).trans (h2.trans h3)
  have key : ((g : ℝ) - 1) * (ncRank (fun i : N.S => M (.inr i)) : ℝ) ≤
      ((Fintype.card N.E : ℝ) + Fintype.card N.S) * b := by
    have h5 := (Nat.cast_le (α := ℝ)).mpr h4
    push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at h5
    exact h5
  have hg1 : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hSr : (0 : ℝ) < Fintype.card N.S := by exact_mod_cast hS
  have key' := mul_le_mul_of_nonneg_right key hSr.le
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hg1 hSr)]
  linarith

theorem cor_capacity_eq_top_of_isEmpty (N : Network) [IsEmpty N.S] (K : Type u) [Field K] :
    N.linearCodingCapacity K = ⊤ := by
  have hrate : ∀ k : ℕ, N.AchievesRate K k 1 := fun k =>
    ⟨[], ⟨fun _ _ _ h => by simp at h, fun j => (IsEmpty.false j.1).elim⟩,
      fun _ => by simp [Network.load]⟩
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  unfold Network.linearCodingCapacity
  refine le_iSup₂_of_le ⌈r⌉₊ 1 (le_iSup₂_of_le one_pos (hrate ⌈r⌉₊) ?_)
  rw [Nat.cast_one, div_one]
  exact_mod_cast Nat.le_ceil r

theorem cor_flowBound_of_one_le (N : Network) {ρ : ℝ} (hρ : 1 ≤ ρ) : FlowBound N ρ :=
  (flowBound_one N).mono hρ

theorem cor_flowBound_of_isEmpty (N : Network) [IsEmpty N.S] (ρ : ℝ) : FlowBound N ρ := by
  intro X Y _ _ _ _ _ _ _ M _ _
  have h := ncRank_le_sum_finrank_range (fun i : N.S => M (.inr i))
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h
  rw [Fintype.card_eq_zero, Nat.cast_zero, mul_zero]
  exact_mod_cast h

theorem cor_ncRank_eq_zero_of_not_finite {K X Y ι : Type*} [Field K] [AddCommGroup X]
    [Module K X] [AddCommGroup Y] [Module K Y] (M : ι → X →ₗ[K] Y)
    (hX : ¬ Module.Finite K X) : ncRank M = 0 := by
  have h := ncRank_le M ⊥
  have hb : imageSum M ⊥ = ⊥ := by
    simp [imageSum]
  rw [hb, Module.finrank_of_not_finite hX] at h
  simpa using h

theorem cor_polyLE_eq_top {K E : Type*} [Field K] [Fintype K] [AddCommGroup E] [Module K E]
    {d : ℕ} (hd : Fintype.card K - 1 ≤ d) : polyLE K E d = ⊤ := by
  classical
  refine Submodule.eq_top_iff'.2 fun f => ?_
  have hv : Set.InjOn (id : K → K) (Finset.univ : Finset K) := Set.injOn_id _
  have hf : interp Finset.univ id f = f := funext fun y => interp_node hv f (Finset.mem_univ y)
  have h := interp_mem_polyLE hv f
  rw [Finset.card_univ, hf] at h
  exact polyLE_mono hd h

theorem cor_augmentedGirthAtLeast_iff (N : GraphNetwork) {g : ℕ} (hg : g ≤ 3) :
    N.AugmentedGirthAtLeast g ↔
      (∀ i, N.source i ≠ N.terminal i ∧ ¬ N.graph.Adj (N.source i) (N.terminal i)) ∧
        ∀ i j, s(N.source i, N.terminal i) = s(N.source j, N.terminal j) → i = j := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  have h3 : (g : ENat) ≤ 3 := by exact_mod_cast hg
  exact h3.trans (SimpleGraph.three_le_egirth (G := N.graph ⊔ N.demandGraph))

theorem cor_one_le_of_basis {k K : Type*} [Field k] [Field K] [Algebra k K] {d : ℕ}
    (β : Module.Basis (Fin d) k K) : 1 ≤ d := by
  obtain ⟨i⟩ := β.index_nonempty
  have := i.isLt
  omega

theorem cor_card_segment (N : Network) (L : ℕ) :
    Fintype.card (Subdivision.Segment N L) = (Fintype.card N.E + Fintype.card N.S) * (L + 1) := by
  show Fintype.card ((N.E ⊕ N.S) × Fin (L + 1)) = _
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]

theorem cor_potentialProperty_loop {V A : Type*} (ends : A → V × V) {d : ℝ}
    (h : HasPotentialProperty ends d) (e : A) (w : V) (he : ends e = (w, w)) : d = 1 := by
  obtain ⟨π, hπ, -⟩ := h e
  have h' : π w - π w = d - 1 := by rw [he] at hπ; exact hπ
  linarith

theorem cor_potentialProperty_parallel {V A : Type*} (ends : A → V × V) {d : ℝ}
    (h : HasPotentialProperty ends d) (a b : A) (hab : a ≠ b) (u w : V)
    (ha : ends a = (u, w) ∨ ends a = (w, u)) (hb : ends b = (u, w) ∨ ends b = (w, u)) :
    d ≤ 2 := by
  obtain ⟨π, hπ, hle⟩ := h a
  have h1 := hle b (Ne.symm hab)
  have h2 : |π (ends a).1 - π (ends a).2| = |π u - π w| := by
    rcases ha with ha | ha
    · rw [ha]
    · rw [ha]
      exact abs_sub_comm _ _
  have h3 : |π (ends b).2 - π (ends b).1| = |π u - π w| := by
    rcases hb with hb | hb
    · rw [hb]
      exact abs_sub_comm _ _
    · rw [hb]
  rw [hπ] at h2
  have h4 := le_abs_self (d - 1)
  linarith

theorem cor_not_flowBound_of_neg (N : Network) (hS : 0 < Fintype.card N.S) {ρ : ℝ}
    (hρ : ρ < 0) : ¬ FlowBound N ρ := by
  intro h
  have h0 := h ℂ ℂ 1 0 (fun _ => by simp [divergence])
    (fun _ => (Submodule.finrank_le _).trans (Module.finrank_self ℂ).le)
  have hSr : (0 : ℝ) < Fintype.card N.S := by exact_mod_cast hS
  have hneg : ρ * ((1 : ℕ) : ℝ) * Fintype.card N.S < 0 := by
    rw [Nat.cast_one, mul_one]
    exact mul_neg_of_neg_of_pos hρ hSr
  exact absurd (h0.trans_lt hneg) (not_lt.mpr (Nat.cast_nonneg _))

theorem cor_girth_rank_small {A : Type} [Fintype A] {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (M : A → X →ₗ[ℂ] Y) {g : ℕ} (hg : g ≤ 1) :
    (g - 1) * ncRank M ≤ ∑ a, Module.finrank ℂ (LinearMap.range (M a)) := by
  rw [Nat.sub_eq_zero_of_le hg, zero_mul]
  exact Nat.zero_le _

theorem cor_cycle_length_ge_of_le_one {V A : Type*} (ends : A → V × V) {g : ℕ} (hg : g ≤ 1)
    {n : ℕ} (c : Fin (n + 1) → A) (v : Fin (n + 1) → V) (_hc : B0073.IsCycle ends c v) :
    g ≤ n + 1 := by
  omega

theorem cor_length_pos_of_ne_nil {X : Type*} (w : List (X × Bool)) (hw : w ≠ []) :
    1 ≤ w.length := by
  cases w with
  | nil => exact absurd rfl hw
  | cons _ l => exact Nat.le_add_left 1 l.length

theorem cor_segTail_eq_segHead_of_loop (N : Network) (e : N.E)
    (h : (N.ends e).1 = (N.ends e).2) :
    Subdivision.segTail N 0 (.inl e, 0) = Subdivision.segHead N 0 (.inl e, 0) := by
  simp [Subdivision.segTail, Subdivision.segHead, Subdivision.start, Subdivision.finish, h]

theorem cor_wordBall_zero {X : Type} [Fintype X] [DecidableEq X] (y : WordBall X 0) :
    y = WordBall.one X 0 := by
  apply Subtype.ext
  have h : y.1.toWord = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp y.2)
  exact FreeGroup.toWord_eq_nil_iff.mp h

theorem cor_not_mem_wordBall_zero {X : Type} [Fintype X] [DecidableEq X] (x : X)
    (y : WordBall X 0) : ¬ (FreeGroup.of x * y.1).toWord.length ≤ 0 := by
  intro h
  have h1 : FreeGroup.of x * y.1 = 1 :=
    congrArg Subtype.val (cor_wordBall_zero (⟨FreeGroup.of x * y.1, h⟩ : WordBall X 0))
  have h2 : y.1 = 1 := congrArg Subtype.val (cor_wordBall_zero y)
  rw [h2, mul_one] at h1
  exact FreeGroup.of_ne_one x h1

theorem cor_nil_code_of_isEmpty (N : Network) [IsEmpty N.S] (F : Type*) [Field F] :
    N.IsLinearCode Prod.fst ([] : List (N.Transmission F (N.S × Fin 1))) ∧
      (∀ t ∈ ([] : List (N.Transmission F (N.S × Fin 1))), t.forward = true) ∧
      (([] : List (N.Transmission F (N.S × Fin 1))).map Network.Transmission.edge).Nodup :=
  ⟨⟨fun _ _ _ h => by simp at h, fun j => (IsEmpty.false j.1).elim⟩, by simp, List.nodup_nil⟩

theorem cor_amplified_sessions_isEmpty {N₀ Nin : Network} {L : ℕ} {Q : Type} [Group Q]
    [Fintype Q] [DecidableEq Q] (g : Nin.S × Subdivision.Segment N₀ L → Q)
    (h : IsEmpty Nin.S ∨ IsEmpty N₀.S) : IsEmpty (Amplification.network g).S := by
  rcases h with h | h <;> exact inferInstanceAs (IsEmpty ((Nin.S × Q) × N₀.S))

theorem cor_scheduledCode_zero (F : Type*) [Field F] (N : GraphNetwork) (b : ℕ) :
    Nonempty (ScheduledCode F N b 0) :=
  ⟨{ ι := Empty, sender := Empty.elim, receiver := Empty.elim, time := Empty.elim,
     coeff := Empty.elim, adj := fun t => t.elim, causal := fun t => t.elim,
     decodes := fun _ j => j.elim0, usage := fun _ _ => by simp }⟩

theorem cor_scheduledCode_of_isEmpty (F : Type*) [Field F] (N : GraphNetwork) [IsEmpty N.S]
    (b h : ℕ) : Nonempty (ScheduledCode F N b h) :=
  ⟨{ ι := Empty, sender := Empty.elim, receiver := Empty.elim, time := Empty.elim,
     coeff := Empty.elim, adj := fun t => t.elim, causal := fun t => t.elim,
     decodes := fun i _ => (IsEmpty.false i).elim, usage := fun _ _ => by simp }⟩

theorem cor_session_isEmpty_two (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    blockSize 2 = 1 ∧ IsEmpty (Session K 2) := by
  have h : blockSize 2 = 1 := by decide
  refine ⟨h, ⟨fun x => ?_⟩⟩
  have ha := x.2.1.1.2
  have hl := x.2.1.2.2
  omega

theorem cor_chain_hypothesis_of_eq (N₀ : Network) (hk₀ : 0 < Fintype.card N₀.S)
    (G : ℕ → ℕ) (hG : ∀ j, 6 ≤ G j) (θ : ℝ)
    (_hθ : θ = Fintype.card (Subdivision.Segment N₀ 1) / (Fintype.card N₀.S * 11)) :
    ¬ ∀ j, 2 * (Fintype.card (Subdivision.Segment N₀ 1) : ℝ) /
      (Fintype.card N₀.S * ((G j : ℝ) - 1)) ≤ (θ - θ) * θ ^ j := by
  intro h
  have h0 := h 0
  rw [sub_self, zero_mul] at h0
  have hseg : 0 < Fintype.card (Subdivision.Segment N₀ 1) := by
    rw [cor_card_segment]
    exact Nat.mul_pos (by omega) (by omega)
  have hseg' : (0 : ℝ) < Fintype.card (Subdivision.Segment N₀ 1) := by exact_mod_cast hseg
  have hk : (0 : ℝ) < Fintype.card N₀.S := by exact_mod_cast hk₀
  have hG6 : (6 : ℝ) ≤ G 0 := by exact_mod_cast hG 0
  have hG' : (0 : ℝ) < (G 0 : ℝ) - 1 := by linarith
  have hpos : 0 < 2 * (Fintype.card (Subdivision.Segment N₀ 1) : ℝ) /
      (Fintype.card N₀.S * ((G 0 : ℝ) - 1)) :=
    div_pos (by linarith) (mul_pos hk hG')
  linarith

theorem cor_capacity_le_of_one_le (N : Network) (hleaf : N.HasLeafTerminals)
    (hcap : ∀ e, N.cap e = 1) (hS : Nonempty N.S) (K : Type u) [Field K] {δ : ℝ} (hδ : 1 ≤ δ) :
    N.linearCodingCapacity K ≤ ENNReal.ofReal δ := by
  obtain ⟨i⟩ := hS
  refine (N.linearCodingCapacity_le_one (K := K) hleaf hcap i).trans ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hδ

theorem cor_nonempty_sessions_of_capacity_eq_one (N : Network) (K : Type u) [Field K]
    (h : N.linearCodingCapacity K = 1) : Nonempty N.S := by
  by_contra hS
  have : IsEmpty N.S := not_nonempty_iff.mp hS
  rw [cor_capacity_eq_top_of_isEmpty N K] at h
  exact ENNReal.top_ne_one h

end P0017Primes
