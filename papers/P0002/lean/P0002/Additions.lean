import P0002.Theorems
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Ring

namespace P0002

section Pebbling

open B0006.Statements

noncomputable def bwPrice (g : Graph) : ℕ∞ :=
  ⨅ (s : ℕ) (_ : ∃ t, Complete g s t), (s : ℕ∞)

theorem bwPrice_le {g : Graph} {s t : ℕ} (h : Complete g s t) : bwPrice g ≤ s :=
  iInf₂_le s ⟨t, h⟩

inductive Step (g : Graph) (s : ℕ) : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ → Prop
  | white {O B v} (vertex : v ∈ g.vertices) (free : v ∉ O) (room : (insert v O).card ≤ s) :
      Step g s (O, B) (insert v O, B)
  | black {O B v} (vertex : v ∈ g.vertices) (free : v ∉ O) (ready : g.parents v ⊆ O)
      (room : (insert v O).card ≤ s) : Step g s (O, B) (insert v O, insert v B)
  | removeWhite {O B v} (there : v ∈ O) (white : v ∉ B) (ready : g.parents v ⊆ O) :
      Step g s (O, B) (O.erase v, B)
  | removeBlack {O B v} (there : v ∈ B) : Step g s (O, B) (O.erase v, B.erase v)

theorem extend_seq {g : Graph} {s t : ℕ} {x y : Finset ℕ × Finset ℕ}
    (ih : ∃ c : ℕ → Finset ℕ × Finset ℕ, c 0 = (∅, ∅) ∧ c t = x ∧
      ∀ i < t, Step g s (c i) (c (i + 1)))
    (step : Step g s x y) :
    ∃ c : ℕ → Finset ℕ × Finset ℕ, c 0 = (∅, ∅) ∧ c t = x ∧ c (t + 1) = y ∧
      ∀ i < t + 1, Step g s (c i) (c (i + 1)) := by
  obtain ⟨c, h0, ht, hs⟩ := ih
  refine ⟨fun i => if i ≤ t then c i else y, by simpa using h0, by simpa using ht, by simp,
    fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · have h1 : i ≤ t := hi.le
    have h2 : i + 1 ≤ t := hi
    simpa [h1, h2] using hs i hi
  · simpa [ht] using step

theorem play_seq {g : Graph} {s : ℕ} {O B : Finset ℕ} {t : ℕ} (h : Play g s O B t) :
    ∃ c : ℕ → Finset ℕ × Finset ℕ, c 0 = (∅, ∅) ∧ c t = (O, B) ∧
      ∀ i < t, Step g s (c i) (c (i + 1)) := by
  induction h with
  | start => exact ⟨fun _ => (∅, ∅), rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | white _ vertex free room ih =>
    obtain ⟨c, h0, -, ht, hs⟩ := extend_seq ih (Step.white vertex free room)
    exact ⟨c, h0, ht, hs⟩
  | black _ vertex free ready room ih =>
    obtain ⟨c, h0, -, ht, hs⟩ := extend_seq ih (Step.black vertex free ready room)
    exact ⟨c, h0, ht, hs⟩
  | removeWhite _ there white ready ih =>
    obtain ⟨c, h0, -, ht, hs⟩ := extend_seq ih (Step.removeWhite there white ready)
    exact ⟨c, h0, ht, hs⟩
  | removeBlack _ there ih =>
    obtain ⟨c, h0, -, ht, hs⟩ := extend_seq ih (Step.removeBlack there)
    exact ⟨c, h0, ht, hs⟩

theorem note_bwpeb {g : Graph} {s t : ℕ} (h : Complete g s t) :
    ∃ c : ℕ → Finset ℕ × Finset ℕ, c 0 = (∅, ∅) ∧ c (t + 1) = (∅, ∅) ∧
      (∀ i < t + 1, Step g s (c i) (c (i + 1))) ∧ ∃ i ≤ t + 1, g.target ∈ (c i).1 := by
  have last : Step g s ({g.target}, {g.target}) (∅, ∅) := by
    have := Step.removeBlack (g := g) (s := s) (O := {g.target})
      (Finset.mem_singleton_self g.target)
    rwa [Finset.erase_singleton] at this
  obtain ⟨c, h0, ht, hl, hs⟩ := extend_seq (play_seq h) last
  exact ⟨c, h0, hl, hs, t, Nat.le_succ t, by simp [ht]⟩

theorem refutes_space_pos {Q : BlockCNF} {k s d l : ℕ} {rule : Family → Formula → Prop}
    (h : Refutes Q k s rule d l) : 0 < s := by
  obtain ⟨D, path, mem⟩ := h
  exact (Finset.card_pos.mpr ⟨_, mem⟩).trans_le (B0006.Statements.Trace.last path).1

theorem cor_bwpeb (k s d l : ℕ) (g : Graph) (B : Blocks) (hk : 0 < k)
    (disjoint : (blocks (formula g) : Set ℕ).PairwiseDisjoint B)
    (size : ∀ i ∈ blocks (formula g), (B i).card = k + 1)
    (h : Refutes (xorSubstitute (formula g) B) k s Semantic d l) :
    bwPrice g ≤ ((2 * ((1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * s ^ k) + 1 : ℕ) : ℕ∞) := by
  obtain ⟨t, run, -, -⟩ := B0006.R0020 k s d l g B hk disjoint size h
  exact bwPrice_le run

theorem cor_bwpeb_root (k : ℕ) (hk : 0 < k) : ∃ c : ℝ, 0 < c ∧
    ∀ (s d l : ℕ) (g : Graph) (B : Blocks),
      (blocks (formula g) : Set ℕ).PairwiseDisjoint B →
      (∀ i ∈ blocks (formula g), (B i).card = k + 1) →
      Refutes (xorSubstitute (formula g) B) k s Semantic d l →
      ∃ p : ℕ, bwPrice g = p ∧ c * (p : ℝ) ^ ((k : ℝ)⁻¹) ≤ s := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 * (1 + k + k * 2 ^ (k + 1)) ^ (k - 1) + 1 := ⟨_, rfl⟩
  have Apos : (0 : ℝ) < A := Nat.cast_pos.mpr (by omega)
  refine ⟨((A : ℝ)⁻¹) ^ ((k : ℝ)⁻¹), Real.rpow_pos_of_pos (inv_pos.mpr Apos) _, ?_⟩
  intro s d l g B disjoint size h
  have hs := refutes_space_pos h
  have le := cor_bwpeb k s d l g B hk disjoint size h
  have fin : bwPrice g ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) le
  refine ⟨(bwPrice g).toNat, (ENat.natCast_toNat fin).symm, ?_⟩
  have h1 : (bwPrice g).toNat ≤ 2 * ((1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * s ^ k) + 1 := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat fin]
    exact le
  have h2 : 1 ≤ s ^ k := Nat.one_le_pow _ _ hs
  have hp : (bwPrice g).toNat ≤ A * s ^ k := by
    calc (bwPrice g).toNat ≤ 2 * ((1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * s ^ k) + 1 := h1
      _ ≤ 2 * ((1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * s ^ k) + s ^ k := by omega
      _ = A * s ^ k := by rw [hA]; ring
  have hpR : (A : ℝ)⁻¹ * ((bwPrice g).toNat : ℝ) ≤ (s : ℝ) ^ k := by
    rw [inv_mul_le_iff₀ Apos]
    exact_mod_cast hp
  calc ((A : ℝ)⁻¹) ^ ((k : ℝ)⁻¹) * ((bwPrice g).toNat : ℝ) ^ ((k : ℝ)⁻¹)
      = ((A : ℝ)⁻¹ * ((bwPrice g).toNat : ℝ)) ^ ((k : ℝ)⁻¹) :=
        (Real.mul_rpow (inv_nonneg.mpr Apos.le) (Nat.cast_nonneg _)).symm
    _ ≤ ((s : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr Apos.le) (Nat.cast_nonneg _)) hpR
          (by positivity)
    _ = s := Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hk.ne'

theorem rem_hierarchy (k : ℕ) (hk : 0 < k) (G : ℕ → Graph) (B : ℕ → Blocks)
    (substituted : ∀ n, (blocks (formula (G n)) : Set ℕ).PairwiseDisjoint (B n) ∧
      ∀ i ∈ blocks (formula (G n)), (B n i).card = k + 1)
    (price : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ p : ℕ, bwPrice (G n) = p →
      c * ((n : ℝ) / Real.log n) ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s d l : ℕ,
      Refutes (xorSubstitute (formula (G n)) (B n)) k s Semantic d l →
      c * ((n : ℝ) / Real.log n) ^ ((k : ℝ)⁻¹) ≤ s := by
  obtain ⟨c, cpos, n₀, hn⟩ := price
  obtain ⟨c₁, c₁pos, root⟩ := cor_bwpeb_root k hk
  refine ⟨c₁ * c ^ ((k : ℝ)⁻¹), mul_pos c₁pos (Real.rpow_pos_of_pos cpos _), n₀, ?_⟩
  intro n hn' s d l h
  obtain ⟨p, hp, bound⟩ := root s d l (G n) (B n) (substituted n).1 (substituted n).2 h
  have x0 : (0 : ℝ) ≤ (n : ℝ) / Real.log n :=
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  calc c₁ * c ^ ((k : ℝ)⁻¹) * ((n : ℝ) / Real.log n) ^ ((k : ℝ)⁻¹)
      = c₁ * (c * ((n : ℝ) / Real.log n)) ^ ((k : ℝ)⁻¹) := by
        rw [Real.mul_rpow cpos.le x0, mul_assoc]
    _ ≤ c₁ * (p : ℝ) ^ ((k : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg cpos.le x0) (hn n hn' p hp) (by positivity)) c₁pos.le
    _ ≤ s := bound

theorem syntactic_sound {D : Family} {A : Formula} (h : Syntactic D A) : Semantic D A := by
  intro a ha
  cases h with
  | cut left right =>
    obtain ⟨t, ht, fit⟩ := ha _ left
    rcases Finset.mem_insert.mp ht with rfl | hb
    · obtain ⟨u, hu, fu⟩ := ha _ right
      rcases Finset.mem_union.mp hu with hu | hc
      · exfalso
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
        have h1 : a l.1 = !l.2 := fu _ (Finset.mem_singleton_self _)
        rw [fit l hl] at h1
        simp at h1
      · exact ⟨u, Finset.mem_union_right _ hc, fu⟩
    · exact ⟨t, Finset.mem_union_left _ hb, fit⟩
  | introAnd left right =>
    obtain ⟨t, ht, ft⟩ := ha _ left
    rcases Finset.mem_insert.mp ht with rfl | ht
    · obtain ⟨u, hu, fu⟩ := ha _ right
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ⟨_, Finset.mem_insert_self _ _,
          fun x hx => (Finset.mem_union.mp hx).elim (ft x) (fu x)⟩
      · exact ⟨u, Finset.mem_insert_of_mem hu, fu⟩
    · exact ⟨t, Finset.mem_insert_of_mem ht, ft⟩
  | elimAnd src sub =>
    obtain ⟨t, ht, ft⟩ := ha _ src
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨_, Finset.mem_insert_self _ _, fun x hx => ft x (sub hx)⟩
    · exact ⟨t, Finset.mem_insert_of_mem ht, ft⟩
  | weaken src sub =>
    obtain ⟨t, ht, ft⟩ := ha _ src
    exact ⟨t, sub ht, ft⟩

theorem move_mono {α : Type} [DecidableEq α] {F : Finset α} {rule rule' : Finset α → α → Prop}
    (hr : ∀ D A, rule D A → rule' D A) {D E : Finset α} {a b : ℕ}
    (h : Move F rule D E a b) : Move F rule' D E a b := by
  cases h with
  | load source => exact Move.load source
  | infer reason => exact Move.infer (hr _ _ reason)
  | drop present => exact Move.drop present

theorem trace_mono {α : Type} [DecidableEq α] {F : Finset α} {rule rule' : Finset α → α → Prop}
    {ok ok' : Finset α → Prop} (hr : ∀ D A, rule D A → rule' D A) (ho : ∀ D, ok D → ok' D)
    {D E : Finset α} {d l : ℕ} (h : Trace F rule ok D E d l) : Trace F rule' ok' D E d l := by
  induction h with
  | idle space => exact Trace.idle (ho _ space)
  | next _ step space ih => exact Trace.next ih (move_mono hr step) (ho _ space)

theorem syntactic_semantic {Q : BlockCNF} {k s d l : ℕ} (hk : 0 < k)
    (h : Refutes Q 1 s Syntactic d l) : Refutes Q k s Semantic d l := by
  obtain ⟨D, path, mem⟩ := h
  refine ⟨D, trace_mono (fun _ _ => syntactic_sound) (fun _ w => ⟨w.1, fun e he t ht => ?_⟩)
    path, mem⟩
  exact (w.2 e he t ht).trans (Nat.succ_le_of_lt hk)

theorem thm_gap_tight : ∀ k : ℕ, 0 < k →
    ∃ threshold : ℕ, ∀ s ≥ threshold, ∃ large a b c : ℕ, s < large ∧
      ∀ n : ℕ, ∃ Q : BlockCNF,
        (n + 1 ≤ Q.card * (3 * (k + 1)) ∧ Q.card ≤ a * (n + 1)) ∧
        (∀ C ∈ Q, ProperClause C ∧ C.card ≤ 3 * (k + 1)) ∧
        (∀ d l, Refutes Q k s Semantic d l → n * n < 4 * d ∧ d ≤ l) ∧
        (∃ d l, Refutes Q 1 s Syntactic d l ∧ l ≤ b * (n + 1) ^ 2) ∧
        (∀ t d l, Refutes Q k t Semantic d l → n + 1 ≤ 4 * d ∧ d ≤ l) ∧
        (∃ d l, Refutes Q 1 large Syntactic d l ∧ l ≤ c * (n + 1)) ∧
        (∃ d l, Refutes Q k s Semantic d l ∧ l ≤ b * (n + 1) ^ 2) := by
  intro k hk
  obtain ⟨threshold, h⟩ := B0006.R0021 k hk
  refine ⟨threshold, fun s hs => ?_⟩
  obtain ⟨large, a, b, c, lt, h⟩ := h s hs
  refine ⟨large, a, b, c, lt, fun n => ?_⟩
  obtain ⟨Q, i1, i2, i3, ⟨d, l, ref, len⟩, i5, i6⟩ := h n
  exact ⟨Q, i1, i2, i3, ⟨d, l, ref, len⟩, i5, i6, d, l, syntactic_semantic hk ref, len⟩

end Pebbling

section Curve

open B0009.Statements B0009.Pebbling B0009.Pebbling.Repeated

theorem lem_cumlower_range : ∃ C K : ℕ, 0 < C ∧ ∀ r n : ℕ, 0 < r → r ≤ n → 3 ≤ r * n →
    ∃ Q : BlockCNF,
      (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1) * 64) ∧
      (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
      (∀ s d l, Refutes Q 1 s Semantic d l → 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
      (∀ s, C ≤ s → 12*s ≤ r →
        (∀ d l, Refutes Q 1 s Semantic d l → r*n*n ≤ 192*s*d ∧ d ≤ l) ∧
        (∃ d l, Refutes Q 1 s Syntax d l ∧ s*l ≤ K * (r*n*n))) ∧
      (∃ d l, Refutes Q 1 (C*r) Syntax d l ∧ l ≤ K * (2*r*n+1)) ∧
      (∀ s d l z, Cumulative Q 1 s Semantic d l z →
        r*r*n ≤ 32*z ∧ 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
      (∀ s, C ≤ s → 4*s ≤ r →
        (∀ d l z, Cumulative Q 1 s Semantic d l z →
          r*n*n ≤ 8*z ∧ r*n*n ≤ 8*(s*d) ∧ d ≤ l) ∧
        (∃ d l z, Cumulative Q 1 s Syntax d l z ∧
          s*l ≤ K * (r*n*n) ∧ z ≤ K * (r*n*n))) ∧
      (∃ d l z, Cumulative Q 1 (C*r) Syntax d l z ∧
        l ≤ K * (r*n) ∧ z ≤ K * (r*r*n)) ∧
      (∀ s, 4*s ≤ r →
        (∀ d l z, Cumulative Q 1 s Semantic d l z → r*n*n ≤ 8*(s*d) ∧ d ≤ l) ∧
        (∀ d l, Refutes Q 1 s Semantic d l → r*n*n ≤ 8*(s*d) ∧ d ≤ l)) := by
  let K := 2 * Bounds.factor 1 + 3 * Batch.charge 1 + 6 * Bounds.threshold 1 * Batch.charge 1
  refine ⟨Bounds.threshold 1, K, Bounds.threshold_pos 1, ?_⟩
  intro r n hr tall large
  have hn := hr.trans_le tall
  obtain ⟨lo, hi, width⟩ := Bounds.dimensions (by decide : 0 < 1) hr hn
  refine ⟨Replay.problem (Bounds.shape r n hr hn).graph 1, ⟨lo, hi⟩, width,
    fun _ _ _ => Bounds.baseline (by decide), ?_, ?_,
    fun _ _ _ _ => Cost.any_budget tall large, ?_, ?_, ?_⟩
  · intro s room wide
    have pos := (Bounds.threshold_pos 1).trans_le room
    obtain ⟨d, l, path, bound⟩ := Bounds.upper (hr := hr) (hn := hn) (by omega) room
    exact ⟨fun _ _ => Bounds.resolution_lower pos wide tall, d, l, path,
      bound.trans (Nat.mul_le_mul_right _ (by unfold K; omega))⟩
  · obtain ⟨d, l, h, bound⟩ := Bounds.fast 1 hr hn
    rw [Nat.mul_comm r] at h
    rw [Nat.mul_comm] at bound
    exact ⟨d, l, h, bound.trans (Nat.mul_le_mul_right _ (by unfold K; omega))⟩
  · intro s room small
    obtain ⟨d, l, path, bound⟩ := Bounds.upper (hr := hr) (hn := hn) (by omega) room
    obtain ⟨z, bill⟩ := path.cumulative
    refine ⟨fun _ _ _ => Cost.low_budget tall large small, d, l, z, bill,
      bound.trans (Nat.mul_le_mul_right _ (by unfold K; omega)), ?_⟩
    have le := bill.bound.trans (Nat.mul_le_mul_left 2 bound)
    rw [← Nat.mul_assoc] at le
    exact le.trans (Nat.mul_le_mul_right _ (by unfold K; omega))
  · obtain ⟨d, l, z, bill, len, vol⟩ := Cost.cheap hr hn
    exact ⟨d, l, z, bill, len.trans (Nat.mul_le_mul_right _ (by unfold K; omega)),
      vol.trans (Nat.mul_le_mul_right _ (by unfold K; omega))⟩
  · intro s small
    refine ⟨fun _ _ _ h => (Cost.low_budget tall large small h).2, fun _ _ h => ?_⟩
    obtain ⟨z, h'⟩ := h.cumulative
    exact (Cost.low_budget tall large small h').2

theorem cor_gain_refutation : ∃ C K : ℕ, 0 < C ∧ ∀ s ≥ C, ∀ gain floor : ℕ,
    ∃ n : ℕ, ∃ Q : BlockCNF,
      floor < Q.card ∧ (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
      (∃ d l z, Cumulative Q 1 s Syntax d l z ∧
        s*l ≤ K * (4*s*n*n) ∧ z ≤ K * (4*s*n*n)) ∧
      (∃ d l z, Cumulative Q 1 (4*C*s) Syntax d l z ∧
        ∀ d' l' z', Cumulative Q 1 s Semantic d' l' z' →
          gain*l < d' ∧ d' ≤ l' ∧ gain*z < z') := by
  obtain ⟨C, K, pos, family⟩ := Cost.curve
  refine ⟨C, K, pos, ?_⟩
  intro s room gain floor
  let r := 4*s
  let n := 8*gain*K*r + r + 6*floor + 3
  have hr : 0 < r := by unfold r; omega
  have tall : r ≤ n := by unfold n; omega
  have many : n ≤ r*n := Nat.le_mul_of_pos_left _ hr
  have large : 3 ≤ r*n := by unfold n at *; omega
  obtain ⟨Q, ⟨size, _⟩, width, _, small, d, l, z, fast, len, vol⟩ := family r n hr tall large
  have count : floor < Q.card := by
    rw [Nat.mul_assoc 2] at size
    unfold n at *
    omega
  obtain ⟨lower, ds, ls, zs, slow, sl, sz⟩ := small s room le_rfl
  rw [show C*r = 4*C*s by unfold r; ring] at fast
  refine ⟨n, Q, count, width, ⟨ds, ls, zs, slow, sl, sz⟩, d, l, z, fast, ?_⟩
  intro d' l' z' h
  obtain ⟨v, t, dl⟩ := lower d' l' z' h
  have win : 8*gain*K*r * (r*n) < r*n*n := by
    rw [Nat.mul_comm (r*n) n]
    exact Nat.mul_lt_mul_of_pos_right (by unfold n; omega) (by omega)
  have save : 8*(gain*z) < 8*z' := by
    calc
      _ ≤ 8*(gain*(K*(r*r*n))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ vol)
      _ = 8*gain*K*r * (r*n) := by ring
      _ < _ := win.trans_le v
  have speed : 8*(s*(gain*l)) < 8*(s*d') := by
    calc
      _ ≤ 8*(s*(gain*(K*(r*n)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ len))
      _ = 8*gain*K*s * (r*n) := by ring
      _ ≤ 8*gain*K*r * (r*n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold r; omega))
      _ < _ := win.trans_le t
  exact ⟨Nat.lt_of_mul_lt_mul_left (by omega : s*(gain*l) < s*d'), dl, by omega⟩

end Curve

end P0002
