module

public import P0002.Theorems
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Tactic.Ring

@[expose] public section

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
    (mv : Step g s x y) :
    ∃ c : ℕ → Finset ℕ × Finset ℕ, c 0 = (∅, ∅) ∧ c t = x ∧ c (t + 1) = y ∧
      ∀ i < t + 1, Step g s (c i) (c (i + 1)) := by
  obtain ⟨c, h0, ht, hs⟩ := ih
  refine ⟨fun i => if i ≤ t then c i else y, by simpa using h0, by simpa using ht, by simp,
    fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · have h1 : i ≤ t := hi.le
    have h2 : i + 1 ≤ t := hi
    simpa [h1, h2] using hs i hi
  · simpa [ht] using mv

theorem play_seq {g : Graph} {s : ℕ} {O B : Finset ℕ} {t : ℕ} (h : Play g s O B t) :
    ∃ c : ℕ → Finset ℕ × Finset ℕ, c 0 = (∅, ∅) ∧ c t = (O, B) ∧
      ∀ i < t, Step g s (c i) (c (i + 1)) := by
  induction h with
  | start => exact ⟨fun _ => (∅, ∅), rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | white _ v f r ih =>
    have ⟨c, h0, _, ht, hs⟩ := extend_seq ih (Step.white v f r); exact ⟨c, h0, ht, hs⟩
  | black _ v f p r ih =>
    have ⟨c, h0, _, ht, hs⟩ := extend_seq ih (Step.black v f p r); exact ⟨c, h0, ht, hs⟩
  | removeWhite _ a w p ih =>
    have ⟨c, h0, _, ht, hs⟩ := extend_seq ih (Step.removeWhite a w p); exact ⟨c, h0, ht, hs⟩
  | removeBlack _ a ih =>
    have ⟨c, h0, _, ht, hs⟩ := extend_seq ih (Step.removeBlack a); exact ⟨c, h0, ht, hs⟩

theorem exists_step_seq_of_complete {g : Graph} {s t : ℕ} (h : Complete g s t) :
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

theorem cor_transfer1 {g : Graph} {B : Blocks} {s d l : ℕ}
    (disj : (blocks (formula g) : Set ℕ).PairwiseDisjoint B)
    (size : ∀ i ∈ blocks (formula g), (B i).card = 2)
    (h : Refutes (xorSubstitute (formula g) B) 1 s Semantic d l) :
    ∃ t, Complete g (2 * s + 1) t ∧ t + 1 ≤ 4 * d ∧ t + 1 ≤ 4 * l := by
  simpa using B0006.R0020 1 s d l g B one_pos disj size h

end Pebbling

section Soundness

open B0006.Statements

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
  | next _ mv space ih => exact Trace.next ih (move_mono hr mv) (ho _ space)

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

end Soundness

section Curve

open B0009.Statements B0009.Pebbling B0009.Pebbling.Repeated

theorem cor_gain_refutation (s : ℕ) (hs : 549 ≤ s) (g N : ℕ) :
    let n := 32*g*626430080640*s + 4*s + 6*N + 3
    let Q := Replay.problem (Bounds.shape (4*s) n (by omega) (Nat.succ_pos _)).graph 1
    N < Q.card ∧ (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
    (∃ d l z, Cumulative Q 1 s Syntax d l z ∧
      s*l ≤ 4*626430080640*s*n^2 ∧ z ≤ 4*626430080640*s*n^2) ∧
    (∃ d l z, Cumulative Q 1 (4*549*s) Syntax d l z ∧
      ∀ d' l' z', Cumulative Q 1 s Semantic d' l' z' →
        g*l < d' ∧ d' ≤ l' ∧ g*z < z') := by
  intro n Q
  have hC : Bounds.threshold 1 = 549 := by decide
  have hK : 2 * Bounds.factor 1 + 3 * Batch.charge 1 +
      6 * Bounds.threshold 1 * Batch.charge 1 = 626430080640 := by decide
  have hr : 0 < 4*s := by omega
  have hn : 0 < n := Nat.succ_pos _
  have hn0 : n = 32*g*626430080640*s + 4*s + 6*N + 3 := rfl
  have tall : 4*s ≤ n := by omega
  have large : 3 ≤ 4*s*n := le_trans (by omega) (Nat.le_mul_of_pos_left n hr)
  have dims : 2*(4*s)*n ≤ Q.card * 6 ∧ Q.card ≤ (2*(4*s)*n+1) * 64 ∧
      ∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6 := Bounds.dimensions (by decide : 0 < 1) hr hn
  obtain ⟨lo, -, width⟩ := dims
  have many : n ≤ 2*(4*s)*n := Nat.le_mul_of_pos_left n (by omega)
  have up : ∃ d l, Refutes Q 1 s Syntax d l ∧ s*l ≤ Bounds.factor 1 * (4*s*n*n) :=
    Bounds.upper (by omega) (by omega)
  obtain ⟨ds, ls, path, bound⟩ := up
  obtain ⟨zs, bill⟩ := path.cumulative
  have hM : 4*626430080640*s*n^2 = 626430080640 * (4*s*n*n) := by ring
  have sl : s*ls ≤ 626430080640 * (4*s*n*n) :=
    bound.trans (Nat.mul_le_mul_right _ (by omega))
  have sz : zs ≤ 626430080640 * (4*s*n*n) := by
    have le := bill.bound.trans (Nat.mul_le_mul_left 2 bound)
    rw [← Nat.mul_assoc] at le
    exact le.trans (Nat.mul_le_mul_right _ (by omega))
  have cheap : ∃ d l z, Cumulative Q 1 (Bounds.threshold 1 * (4*s)) Syntax d l z ∧
      l ≤ 3 * Batch.charge 1 * (4*s*n) ∧
      z ≤ 6 * Bounds.threshold 1 * Batch.charge 1 * (4*s*(4*s)*n) := Cost.cheap hr hn
  obtain ⟨d, l, z, fast, len, vol⟩ := cheap
  rw [show Bounds.threshold 1 * (4*s) = 4*549*s by rw [hC]; ring] at fast
  have len' : l ≤ 626430080640 * (4*s*n) := len.trans (Nat.mul_le_mul_right _ (by omega))
  have vol' : z ≤ 626430080640 * (4*s*(4*s)*n) :=
    vol.trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨by omega, width, ⟨ds, ls, zs, bill, hM ▸ sl, hM ▸ sz⟩, d, l, z, fast, ?_⟩
  intro d' l' z' h
  obtain ⟨v, t, dl⟩ := Cost.low_budget (hr := hr) (hn := hn) tall large le_rfl h
  have key : 8*g*626430080640*(4*s) < n := by
    rw [show 8*g*626430080640*(4*s) = 32*g*626430080640*s by ring]
    omega
  have win : 8*g*626430080640*(4*s) * (4*s*n) < 4*s*n*n := by
    rw [Nat.mul_comm (4*s*n) n]
    exact Nat.mul_lt_mul_of_pos_right key (Nat.mul_pos hr hn)
  have save : 8*(g*z) < 8*z' := by
    calc
      _ ≤ 8*(g*(626430080640*(4*s*(4*s)*n))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ vol')
      _ = 8*g*626430080640*(4*s) * (4*s*n) := by ring
      _ < _ := win.trans_le v
  have speed : 8*(s*(g*l)) < 8*(s*d') := by
    calc
      _ ≤ 8*(s*(g*(626430080640*(4*s*n)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ len'))
      _ = 8*g*626430080640*s * (4*s*n) := by ring
      _ ≤ 8*g*626430080640*(4*s) * (4*s*n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ < _ := win.trans_le t
  exact ⟨Nat.lt_of_mul_lt_mul_left (by omega : s*(g*l) < s*d'), dl, by omega⟩

end Curve

end P0002
