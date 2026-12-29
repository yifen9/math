module

public import P0036Cayley.Corollaries

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open scoped ENNReal

def pathEnds (n : ℕ) : Fin n ⊕ Unit → Fin (n + 1) × Fin (n + 1)
  | .inl e => (e.castSucc, e.succ)
  | .inr _ => (0, Fin.last n)

theorem pathNetwork_augmentedEnds (n : ℕ) : (pathNetwork n).augmentedEnds = pathEnds n := by
  funext a
  rcases a with e | i
  · rfl
  · rfl

theorem pathEnds_ne {n : ℕ} (hn : 0 < n) (a : Fin n ⊕ Unit) :
    (pathEnds n a).1 ≠ (pathEnds n a).2 := by
  rcases a with e | i
  · exact (show Fin.castSucc e < Fin.succ e from Fin.castSucc_lt_succ).ne
  · exact Fin.ne_of_val_ne (by simp only [pathEnds, Fin.val_zero, Fin.val_last]; omega)

theorem pathEnds_up {n : ℕ} (w : ℕ) (hw : w < n) (a b : Fin n ⊕ Unit) (hab : a ≠ b)
    (ha : (pathEnds n a).1.val = w ∨ (pathEnds n a).2.val = w)
    (hb : (pathEnds n b).1.val = w ∨ (pathEnds n b).2.val = w) :
    a = .inl ⟨w, hw⟩ ∨ b = .inl ⟨w, hw⟩ := by
  rcases a with e | ⟨⟩ <;> rcases b with f | ⟨⟩ <;>
    simp only [pathEnds, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last] at ha hb
  · rcases ha with ha | ha
    · exact Or.inl (congrArg Sum.inl (Fin.ext ha))
    rcases hb with hb | hb
    · exact Or.inr (congrArg Sum.inl (Fin.ext hb))
    exact absurd (congrArg Sum.inl (Fin.ext (by omega))) hab
  · rcases ha with ha | ha
    · exact Or.inl (congrArg Sum.inl (Fin.ext ha))
    · exfalso
      omega
  · rcases hb with hb | hb
    · exact Or.inr (congrArg Sum.inl (Fin.ext hb))
    · exfalso
      omega
  · exact absurd rfl hab

theorem pathEnds_down {n : ℕ} (w : ℕ) (hw0 : 0 < w) (hw : w ≤ n) (a b : Fin n ⊕ Unit)
    (hab : a ≠ b) (ha : (pathEnds n a).1.val = w ∨ (pathEnds n a).2.val = w)
    (hb : (pathEnds n b).1.val = w ∨ (pathEnds n b).2.val = w) :
    a = .inl ⟨w - 1, by omega⟩ ∨ b = .inl ⟨w - 1, by omega⟩ := by
  rcases a with e | ⟨⟩ <;> rcases b with f | ⟨⟩ <;>
    simp only [pathEnds, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last] at ha hb
  · rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact absurd (congrArg Sum.inl (Fin.ext (by omega))) hab
      · exact Or.inr (congrArg Sum.inl (Fin.ext (show _ = w - 1 by omega)))
    · exact Or.inl (congrArg Sum.inl (Fin.ext (show _ = w - 1 by omega)))
  · have := e.isLt
    rcases ha with ha | ha
    · exfalso
      omega
    · exact Or.inl (congrArg Sum.inl (Fin.ext (show _ = w - 1 by omega)))
  · have := f.isLt
    rcases hb with hb | hb
    · exfalso
      omega
    · exact Or.inr (congrArg Sum.inl (Fin.ext (show _ = w - 1 by omega)))
  · exact absurd rfl hab

theorem pathEnds_cycle_length {n : ℕ} (hn : 0 < n) {m : ℕ} (c : Fin (m + 1) → Fin n ⊕ Unit)
    (v : Fin (m + 1) → Fin (n + 1)) (hc : IsCycle (pathEnds n) c v) : n + 1 ≤ m + 1 := by
  obtain ⟨hcinj, hvinj, hends⟩ := hc
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      have h01 : (0 : Fin 1) + 1 = 0 := Subsingleton.elim _ _
      have hl := pathEnds_ne hn (c 0)
      rcases hends 0 with h0 | h0 <;> rw [h01] at h0 <;> rw [h0] at hl <;> exact absurd rfl hl
    · exact h
  have hk1 : ∀ k : Fin (m + 1), k - 1 + 1 = k := fun k => sub_add_cancel k 1
  have hne : ∀ k : Fin (m + 1), c (k - 1) ≠ c k := fun k h =>
    B0082.fin_ne_add_one hm (k - 1) ((hcinj h).trans (hk1 k).symm)
  have hinc : ∀ k : Fin (m + 1),
      ((pathEnds n (c (k - 1))).1.val = (v k).val ∨ (pathEnds n (c (k - 1))).2.val = (v k).val) ∧
      ((pathEnds n (c k)).1.val = (v k).val ∨ (pathEnds n (c k)).2.val = (v k).val) := by
    intro k
    constructor
    · rcases hends (k - 1) with h | h <;> rw [hk1 k] at h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rcases hends k with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hup : ∀ k : Fin (m + 1), (v k).val < n → ∃ k', (v k').val = (v k).val + 1 := by
    intro k hk
    rcases pathEnds_up (v k).val hk _ _ (hne k) (hinc k).1 (hinc k).2 with h | h
    · have h' := hends (k - 1)
      rw [hk1 k, h] at h'
      simp only [pathEnds, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h'
      exact ⟨k - 1, by omega⟩
    · have h' := hends k
      rw [h] at h'
      simp only [pathEnds, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h'
      exact ⟨k + 1, by omega⟩
  have hdown : ∀ k : Fin (m + 1), 0 < (v k).val → ∃ k', (v k').val + 1 = (v k).val := by
    intro k hk
    rcases pathEnds_down (v k).val hk (Nat.lt_succ_iff.1 (v k).isLt) _ _ (hne k) (hinc k).1
      (hinc k).2 with h | h
    · have h' := hends (k - 1)
      rw [hk1 k, h] at h'
      simp only [pathEnds, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h'
      exact ⟨k - 1, by omega⟩
    · have h' := hends k
      rw [h] at h'
      simp only [pathEnds, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h'
      exact ⟨k + 1, by omega⟩
  have hzero : ∀ d, d ≤ (v 0).val → ∃ k, (v k).val = (v 0).val - d := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨0, rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨k, hk⟩ := ih (by omega)
      obtain ⟨k', hk'⟩ := hdown k (by omega)
      exact ⟨k', by omega⟩
  have hall : ∀ x, x ≤ n → ∃ k, (v k).val = x := by
    intro x
    induction x with
    | zero =>
      intro _
      obtain ⟨k, hk⟩ := hzero (v 0).val le_rfl
      exact ⟨k, by omega⟩
    | succ x ih =>
      intro hx
      obtain ⟨k, hk⟩ := ih (by omega)
      obtain ⟨k', hk'⟩ := hup k (by omega)
      exact ⟨k', by omega⟩
  have hsurj : Function.Surjective v := fun w => by
    obtain ⟨k, hk⟩ := hall w.val (Nat.lt_succ_iff.1 w.isLt)
    exact ⟨k, Fin.ext hk⟩
  have := Fintype.card_le_of_surjective v hsurj
  simpa using this

def pathTail (n : ℕ) (a : Fin n × Bool) : Fin (n + 1) := if a.2 then a.1.castSucc else a.1.succ

def pathHead (n : ℕ) (a : Fin n × Bool) : Fin (n + 1) := if a.2 then a.1.succ else a.1.castSucc

theorem path_isArcWalk (n : ℕ) : ∀ (m s : ℕ) (hs : s + m = n),
    IsArcWalk (pathTail n) (pathHead n) (⟨s, by omega⟩ : Fin (n + 1)) (Fin.last n)
      (List.ofFn fun i : Fin m => ((⟨i + s, by omega⟩ : Fin n), true))
  | 0, s, hs => by
    rw [List.ofFn_zero]
    exact Fin.ext (by simp only [Fin.val_last]; omega)
  | m + 1, s, hs => by
    rw [List.ofFn_succ]
    refine ⟨Fin.ext (by simp [pathTail]), ?_⟩
    have h := path_isArcWalk n m (s + 1) (by omega)
    have e1 : pathHead n ((⟨((0 : Fin (m + 1)) : ℕ) + s, by omega⟩ : Fin n), true) =
        ⟨s + 1, by omega⟩ := Fin.ext (by simp [pathHead])
    have e2 : List.ofFn (fun i : Fin m =>
        ((⟨((Fin.succ i : Fin (m + 1)) : ℕ) + s, by omega⟩ : Fin n), true)) =
        List.ofFn fun i : Fin m => ((⟨i + (s + 1), by omega⟩ : Fin n), true) := by
      congr 1
      funext i
      exact Prod.ext (Fin.ext (by simp only [Fin.val_succ]; omega)) rfl
    show IsArcWalk (pathTail n) (pathHead n) (pathHead n _) (Fin.last n) _
    rw [e1, e2]
    exact h

theorem pathNetwork_certifiesRate (n : ℕ) (K : Type*) [Field K] :
    (pathNetwork n).CertifiesRate K 1 1 := by
  have hw := path_isArcWalk n n 0 (by omega)
  rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext (by simp)] at hw
  refine B0128.Network.certifiesRate_of_routes
    (W := fun _ => List.ofFn fun i : Fin n => ((⟨i + 0, by omega⟩ : Fin n), true))
    (fun _ _ => hw) fun e => Fintype.card_le_one_iff.2 fun a b => ?_
  obtain ⟨⟨⟨i, t⟩, k⟩, ha⟩ := a
  obtain ⟨⟨⟨i', t'⟩, k'⟩, hb⟩ := b
  obtain rfl : i = i' := Subsingleton.elim (α := Unit) i i'
  obtain rfl : t = t' := Subsingleton.elim (α := Fin 1) t t'
  have hk : ∀ k : Fin (List.ofFn fun i : Fin n => ((⟨i + 0, by omega⟩ : Fin n), true)).length,
      (((List.ofFn fun i : Fin n => ((⟨i + 0, by omega⟩ : Fin n), true)).get k).1 : ℕ) = k :=
    fun k => by rw [List.get_eq_getElem, List.getElem_ofFn]; rfl
  obtain rfl : k = k' :=
    Fin.ext ((hk k).symm.trans ((congrArg Fin.val (ha.trans hb.symm)).trans (hk k')))
  rfl

theorem cor_path_girth (g : ℕ) (hg : 2 ≤ g) (K : Type u) [Field K] [CharZero K] :
    (pathNetwork (g - 1)).CertifiesRate K 1 1 ∧
    (∀ (m : ℕ) (c : Fin (m + 1) → (pathNetwork (g - 1)).E ⊕ (pathNetwork (g - 1)).S)
      (v : Fin (m + 1) → (pathNetwork (g - 1)).V),
      IsCycle (pathNetwork (g - 1)).augmentedEnds c v → g ≤ m + 1) ∧
    (g - 1) * (1 * Fintype.card (pathNetwork (g - 1)).S) = g - 1 ∧
    1 * ∑ e, (pathNetwork (g - 1)).cap e = g - 1 ∧
    (pathNetwork (g - 1)).linearCertificateRate K = 1 := by
  have hn : 0 < g - 1 := by omega
  have hC := pathNetwork_certifiesRate (g - 1) K
  have hL := pathNetwork_hasLeafTerminals hn
  refine ⟨hC, fun m c v hc => ?_, ?_, ?_,
    le_antisymm (rate_le_one K hL (fun _ => rfl) ()) (one_le_rate_of_certifies hC)⟩
  · rw [pathNetwork_augmentedEnds] at hc
    have := pathEnds_cycle_length hn c v hc
    omega
  · show (g - 1) * (1 * Fintype.card Unit) = g - 1
    simp
  · show 1 * ∑ _e : Fin (g - 1), 1 = g - 1
    simp

end P0036Cayley
