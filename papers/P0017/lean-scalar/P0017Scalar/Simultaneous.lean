module

public import P0017Scalar.Theorems

public section

universe u

namespace P0017Scalar

open B0073
open B0083.Network (degreeReduction tail tail_true tail_false IsTerminal Dart NonterminalDart
  dartCount DegreeReductionVertex)
open scoped ENNReal

section

open Classical

theorem card_terminal_eq {N : Network} (hleaf : N.HasLeafTerminals) :
    Fintype.card {v : N.V // IsTerminal N v} = Fintype.card N.S * 2 := by
  let φ : N.S × Bool → {v : N.V // IsTerminal N v} := fun x =>
    match x with
    | (i, true) => ⟨N.src i, i, Or.inl rfl⟩
    | (i, false) => ⟨N.snk i, i, Or.inr rfl⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨i, b⟩ ⟨j, c⟩ h
      cases b <;> cases c
      · have h' : N.snk i = N.snk j := congrArg Subtype.val h
        rw [hleaf.2.1 h']
      · have h' : N.snk i = N.src j := congrArg Subtype.val h
        exact absurd h'.symm (hleaf.2.2.1 j i)
      · have h' : N.src i = N.snk j := congrArg Subtype.val h
        exact absurd h' (hleaf.2.2.1 i j)
      · have h' : N.src i = N.src j := congrArg Subtype.val h
        rw [hleaf.1 h']
    · rintro ⟨v, i, h | h⟩
      · exact ⟨(i, true), Subtype.ext h⟩
      · exact ⟨(i, false), Subtype.ext h⟩
  rw [← Fintype.card_of_bijective hφ, Fintype.card_prod, Fintype.card_bool]

theorem card_terminalDart_eq {N : Network} (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2)
    (hleaf : N.HasLeafTerminals) :
    Fintype.card {π : Dart N // IsTerminal N (tail N π)} =
      Fintype.card {v : N.V // IsTerminal N v} := by
  have hL : ∀ v, IsTerminal N v → N.IsLeaf v := by
    rintro v ⟨i, h | h⟩
    · rw [← h]
      exact (hleaf.2.2.2 i).1
    · rw [← h]
      exact (hleaf.2.2.2 i).2
  let ψ : {π : Dart N // IsTerminal N (tail N π)} → {v : N.V // IsTerminal N v} :=
    fun π => ⟨tail N π.1, π.2⟩
  refine Fintype.card_of_bijective (f := ψ) ⟨?_, ?_⟩
  · rintro ⟨⟨e, b⟩, hπ⟩ ⟨⟨f, c⟩, hσ⟩ h
    have h' : tail N (e, b) = tail N (f, c) := congrArg Subtype.val h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hL _ hπ)
    have hmem : ∀ (g : N.E) (s : Bool), tail N (g, s) = tail N (e, b) → g = a := by
      intro g s hs
      have hg : g ∈ ({a} : Finset N.E) := by
        rw [← ha, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        cases s
        · exact Or.inr ((tail_false g).symm.trans hs)
        · exact Or.inl ((tail_true g).symm.trans hs)
      exact Finset.mem_singleton.mp hg
    have hef : e = f := (hmem e b rfl).trans (hmem f c h'.symm).symm
    rw [← hef] at h'
    have hbc : b = c := by
      cases b <;> cases c
      · rfl
      · exact absurd ((tail_true e).symm.trans (h'.symm.trans (tail_false e))) (hloop e)
      · exact absurd ((tail_true e).symm.trans (h'.trans (tail_false e))) (hloop e)
      · rfl
    exact Subtype.ext (Prod.ext hef hbc)
  · rintro ⟨v, hv⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hL v hv)
    have hm := Finset.mem_singleton_self a
    rw [← ha, Finset.mem_filter] at hm
    rcases hm.2 with h | h
    · have h' : tail N (a, true) = v := (tail_true a).trans h
      exact ⟨⟨(a, true), by rw [h']; exact hv⟩, Subtype.ext h'⟩
    · have h' : tail N (a, false) = v := (tail_false a).trans h
      exact ⟨⟨(a, false), by rw [h']; exact hv⟩, Subtype.ext h'⟩

theorem card_degreeReduction_eq {N : Network} (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2)
    (hleaf : N.HasLeafTerminals) :
    Fintype.card N.S ≤ Fintype.card N.E ∧
      Fintype.card (degreeReduction N).V = 2 * Fintype.card N.S +
        (1 + 4 * Fintype.card N.E) * (2 * Fintype.card N.E - 2 * Fintype.card N.S) := by
  have hT := card_terminal_eq hleaf
  have hD := card_terminalDart_eq hloop hleaf
  have hDart : Fintype.card (Dart N) = Fintype.card N.E * 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]
  have hDc : dartCount N = Fintype.card N.E * 2 := hDart
  have hle : Fintype.card N.S * 2 ≤ Fintype.card N.E * 2 := by
    have h := Fintype.card_subtype_le fun π : Dart N => IsTerminal N (tail N π)
    rwa [hD, hT, hDart] at h
  have hN : Fintype.card (NonterminalDart N) =
      Fintype.card N.E * 2 - Fintype.card N.S * 2 := by
    have h := Fintype.card_subtype_compl fun π : Dart N => IsTerminal N (tail N π)
    rwa [hD, hT, hDart] at h
  have h1 : Fintype.card (degreeReduction N).V = Fintype.card N.S * 2 +
      ((Fintype.card N.E * 2 - Fintype.card N.S * 2) +
        (Fintype.card N.E * 2 - Fintype.card N.S * 2) * (Fintype.card N.E * 2 * 2)) := by
    show Fintype.card (DegreeReductionVertex N) = _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, hDc, hT, hN]
  refine ⟨by omega, ?_⟩
  rw [h1, mul_comm 2 (Fintype.card N.E), mul_comm 2 (Fintype.card N.S)]
  ring

open B0126.Network

theorem card_splitNetwork_edge (N : Network) (k n : ℕ) :
    Fintype.card (splitNetwork N k n).E =
      2 * n * Fintype.card N.E + 2 * k * Fintype.card N.S := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem card_degreeReduction_splitNetwork (N : Network) (b : ℕ)
    (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2) :
    Fintype.card (degreeReduction (splitNetwork N b b)).V =
      2 * (b * Fintype.card N.S) + (1 + 4 * (2 * b * (Fintype.card N.E + Fintype.card N.S))) *
        (2 * (2 * b * (Fintype.card N.E + Fintype.card N.S)) - 2 * (b * Fintype.card N.S)) := by
  have h := (card_degreeReduction_eq (splitNetwork_isSimple (k := b) (n := b) hloop).1
    splitNetwork_hasLeafTerminals).2
  rw [card_splitNetwork_edge, card_splitNetwork_session] at h
  rw [h, mul_add (2 * b)]

theorem card_bounds_of_eq {s e V : ℕ} (hs : 2 * s ≤ e)
    (hV : V = 2 * s + (1 + 4 * e) * (2 * e - 2 * s)) :
    4 * (e * e) ≤ V ∧ V ≤ 12 * (e * e) := by
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * e - 2 * s := ⟨_, rfl⟩
  have hd1 : e ≤ d := by omega
  have hd2 : d ≤ 2 * e := by omega
  rw [← hd] at hV
  have h1 : 4 * e * e ≤ (1 + 4 * e) * d := Nat.mul_le_mul (by omega) hd1
  have h2 : (1 + 4 * e) * d ≤ (1 + 4 * e) * (2 * e) := Nat.mul_le_mul_left _ hd2
  have h3 : e ≤ e * e := Nat.le_mul_self e
  constructor
  · rw [hV]
    have : 4 * (e * e) = 4 * e * e := by ring
    omega
  · have h4 : (1 + 4 * e) * (2 * e) = 2 * e + 8 * (e * e) := by ring
    omega

theorem cor_simultaneous_degree_three (N : Network) (P : Finset ℕ) (b : ℕ) (hb : 0 < b)
    (hcap : ∀ e, N.cap e = 1) (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2) (hS : Nonempty N.S)
    (hrate : ∀ (K : Type u) [Field K], (∃ p ∈ P, CharP K p) →
      ∃ n, 0 < n ∧ n ∣ b ∧ N.AchievesRate K n n) :
    ∃ X : Network, X.IsSimple ∧ (∀ e, X.cap e = 1) ∧ X.HasLeafTerminals ∧
      (∀ v, (Finset.univ.filter fun e => (X.ends e).1 = v ∨ (X.ends e).2 = v).card ≤ 3) ∧
      (N.underlyingGraph.Connected → X.underlyingGraph.Connected) ∧
      Fintype.card X.S = b * Fintype.card N.S ∧
      ((∀ v, ∃ e, (N.ends e).1 = v ∨ (N.ends e).2 = v) → Fintype.card N.V ≤ Fintype.card X.V) ∧
      Fintype.card X.V ≤
        11 * (Fintype.card N.V + b * Fintype.card N.E + 2 * b * Fintype.card N.S) ^ 4 ∧
      Fintype.card X.V =
        2 * (b * Fintype.card N.S) + (1 + 4 * (2 * b * (Fintype.card N.E + Fintype.card N.S))) *
          (2 * (2 * b * (Fintype.card N.E + Fintype.card N.S)) - 2 * (b * Fintype.card N.S)) ∧
      4 * ((2 * b * (Fintype.card N.E + Fintype.card N.S)) *
          (2 * b * (Fintype.card N.E + Fintype.card N.S))) ≤ Fintype.card X.V ∧
      Fintype.card X.V ≤ 12 * ((2 * b * (Fintype.card N.E + Fintype.card N.S)) *
          (2 * b * (Fintype.card N.E + Fintype.card N.S))) ∧
      (∀ (K : Type u) [Field K], (∃ p ∈ P, CharP K p) →
        X.linearCodingCapacity K = 1 ∧ X.AchievesRate K 1 1) ∧
      (∀ (K : Type u) [Field K], X.linearCodingCapacity K ≤ N.linearCodingCapacity K) ∧
      X.fractionalFlowRate ≤ N.fractionalFlowRate := by
  obtain ⟨i⟩ := hS
  have hsimple := splitNetwork_isSimple (k := b) (n := b) hloop
  have hleaf := splitNetwork_hasLeafTerminals (N := N) (k := b) (n := b)
  have hleafX := B0083.Network.degreeReduction_hasLeafTerminals hleaf
  have hV := card_degreeReduction_splitNetwork N b hloop
  have hB := card_bounds_of_eq (s := b * Fintype.card N.S)
    (e := 2 * b * (Fintype.card N.E + Fintype.card N.S))
    (by nlinarith [Nat.zero_le (b * Fintype.card N.E)]) hV
  have hrate1 : ∀ (K : Type u) [Field K], (∃ p ∈ P, CharP K p) →
      (degreeReduction (splitNetwork N b b)).AchievesRate K 1 1 := by
    intro K _ hK
    obtain ⟨n, hn, hdvd, h⟩ := hrate K hK
    have h' := B0126.Network.achievesRate_mul_left (b / n) h
    rw [Nat.div_mul_cancel hdvd, Nat.mul_div_cancel' hdvd] at h'
    exact achievesRate_degreeReduction_splitNetwork_of_achievesRate hcap h'
  refine ⟨degreeReduction (splitNetwork N b b), B0083.Network.degreeReduction_isSimple hsimple,
    fun _ => rfl, hleafX,
    fun v => by convert B0083.Network.degreeReduction_degree_le_three hleaf v,
    fun hc => B0083.Network.degreeReduction_connected hsimple hleaf
      (splitNetwork_connected hb hc) (i, ⟨0, hb⟩),
    card_splitNetwork_session (n := b), fun hedge => ?_, ?_, hV, hB.1, hB.2,
    fun K _ hK => ⟨?_, hrate1 K hK⟩,
    fun K _ => B0126.Network.le_of_natCast_mul_le hb
      (linearCodingCapacity_degreeReduction_splitNetwork_le hcap hb K),
    B0126.Network.le_of_natCast_mul_le hb
      (fractionalFlowRate_degreeReduction_splitNetwork_le hcap hb)⟩
  · exact card_le_card_splitNetwork.trans
      (B0083.Network.card_le_card_degreeReduction (splitNetwork_exists_edge hb hedge))
  · rw [← card_splitNetwork_vertex]
    exact B0083.Network.card_degreeReduction_le hsimple
  · exact B0073.Network.linearCodingCapacity_eq_one _ hleafX (fun _ => rfl) (i, ⟨0, hb⟩)
      one_pos (hrate1 K hK)

end

section

open Classical

theorem card_offDiag_subtype (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card {x : α × α // ¬ x.1 = x.2} = Fintype.card α * Fintype.card α - Fintype.card α := by
  rw [Fintype.card_subtype_compl, Fintype.card_prod]
  congr 1
  refine Fintype.card_congr ⟨fun x => x.1.1, fun a => ⟨(a, a), rfl⟩, fun x => ?_, fun _ => rfl⟩
  exact Subtype.ext (Prod.ext rfl x.2)

theorem two_mul_card_edge_add_le {N : Network} (hN : N.IsSimple) :
    2 * Fintype.card N.E + Fintype.card N.V ≤ Fintype.card N.V * Fintype.card N.V := by
  let f : N.E × Bool → {x : N.V × N.V // ¬ x.1 = x.2} := fun x =>
    if x.2 then ⟨N.ends x.1, hN.1 x.1⟩ else ⟨(N.ends x.1).swap, fun h => hN.1 x.1 h.symm⟩
  have hf : Function.Injective f := by
    rintro ⟨e, b⟩ ⟨g, c⟩ h
    have h' := congrArg Subtype.val h
    cases b <;> cases c
    · have h1 : (N.ends e).swap = (N.ends g).swap := h'
      have h2 := hN.2 e g (Or.inl (Prod.swap_injective h1))
      rw [h2]
    · have h1 : (N.ends e).swap = N.ends g := h'
      have h2 : e = g := hN.2 e g (Or.inr (by rw [← h1, Prod.swap_swap]))
      subst h2
      exact absurd (congrArg Prod.fst h1).symm (hN.1 e)
    · have h1 : N.ends e = (N.ends g).swap := h'
      have h2 : e = g := hN.2 e g (Or.inr h1)
      subst h2
      exact absurd (congrArg Prod.fst h1) (hN.1 e)
    · have h1 : N.ends e = N.ends g := h'
      rw [hN.2 e g (Or.inl h1)]
  have h := Fintype.card_le_of_injective f hf
  rw [card_offDiag_subtype, Fintype.card_prod, Fintype.card_bool] at h
  have h2 : Fintype.card N.V ≤ Fintype.card N.V * Fintype.card N.V := Nat.le_mul_self _
  omega

theorem cor_degreeReduction_card_le {N : Network} (hN : N.IsSimple) :
    Fintype.card (degreeReduction N).V ≤
        Fintype.card N.V + 2 * Fintype.card N.E + 8 * Fintype.card N.E ^ 2 ∧
      Fintype.card N.V + 2 * Fintype.card N.E + 8 * Fintype.card N.E ^ 2 ≤
        2 * Fintype.card N.V ^ 4 := by
  have hDart : Fintype.card (Dart N) = Fintype.card N.E * 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]
  have hDc : dartCount N = Fintype.card N.E * 2 := hDart
  have h1 : Fintype.card (degreeReduction N).V ≤ Fintype.card N.V + Fintype.card N.E * 2 +
      Fintype.card N.E * 2 * (Fintype.card N.E * 2 * 2) := by
    show Fintype.card (DegreeReductionVertex N) ≤ _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, hDc]
    have a := Fintype.card_le_of_injective (Subtype.val : {v : N.V // IsTerminal N v} → N.V)
      Subtype.val_injective
    have b := Fintype.card_le_of_injective (Subtype.val : NonterminalDart N → Dart N)
      Subtype.val_injective
    rw [hDart] at b
    have c := Nat.mul_le_mul_right (Fintype.card N.E * 2 * 2) b
    linarith
  have h2 := two_mul_card_edge_add_le hN
  set v := Fintype.card N.V
  set m := Fintype.card N.E
  refine ⟨by nlinarith, ?_⟩
  rcases Nat.eq_zero_or_pos v with hv | hv
  · have hm : m = 0 := by rw [hv] at h2; omega
    rw [hv, hm]
    norm_num
  · have h3 : (2 * m + v) * (2 * m + v) ≤ (v * v) * (v * v) := Nat.mul_le_mul h2 h2
    have e1 : m ≤ m * v := Nat.le_mul_of_pos_right m hv
    have e2 : v ≤ v * v := Nat.le_mul_self v
    have e4 : v ^ 4 = (v * v) * (v * v) := by ring
    rw [e4]
    nlinarith

theorem two_mul_card_lt_pairs (v : ℕ) :
    2 * Fintype.card {x : Fin v × Fin v // x.1 < x.2} = v * (v - 1) := by
  let f : {x : Fin v × Fin v // x.1 < x.2} × Bool → {x : Fin v × Fin v // ¬ x.1 = x.2} :=
    fun x => if x.2 then ⟨x.1.1, x.1.2.ne⟩ else ⟨x.1.1.swap, x.1.2.ne'⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x, hx⟩, b⟩ ⟨⟨y, hy⟩, c⟩ h
      have h' := congrArg Subtype.val h
      cases b <;> cases c
      · have h1 : x.swap = y.swap := h'
        have h2 := Prod.swap_injective h1
        subst h2
        rfl
      · have h1 : x.swap = y := h'
        rw [← h1] at hy
        exact absurd (hx.trans hy) (lt_irrefl _)
      · have h1 : x = y.swap := h'
        rw [h1] at hx
        exact absurd (hx.trans hy) (lt_irrefl _)
      · have h1 : x = y := h'
        subst h1
        rfl
    · rintro ⟨x, hx⟩
      rcases lt_or_gt_of_ne hx with h | h
      · exact ⟨(⟨x, h⟩, true), rfl⟩
      · exact ⟨(⟨x.swap, h⟩, false), Subtype.ext (Prod.swap_swap x)⟩
  have h := Fintype.card_of_bijective hf
  rw [card_offDiag_subtype, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  rw [Nat.mul_sub_one, ← h, mul_comm]

theorem cor_complete_degreeReduction (v : ℕ) :
    ∃ N : Network, N.IsSimple ∧ Fintype.card N.V = v ∧ Fintype.card N.S = 0 ∧
      2 * Fintype.card N.E = v * (v - 1) ∧
      Fintype.card (degreeReduction N).V = v * (v - 1) + 2 * (v * (v - 1)) ^ 2 := by
  let N : Network :=
    { V := Fin v
      E := {x : Fin v × Fin v // x.1 < x.2}
      S := Empty
      ends := Subtype.val
      cap := fun _ => 1
      src := Empty.elim
      snk := Empty.elim }
  have hsimple : N.IsSimple := by
    refine ⟨fun (e : {x : Fin v × Fin v // x.1 < x.2}) => ne_of_lt e.2,
      fun (e f : {x : Fin v × Fin v // x.1 < x.2}) h => ?_⟩
    rcases h with h | h
    · exact Subtype.ext h
    · have h1 : e.1 = f.1.swap := h
      have he := e.2
      have hf := f.2
      rw [h1] at he
      exact absurd (he.trans hf) (lt_irrefl _)
  have hleaf : N.HasLeafTerminals :=
    ⟨fun a => Empty.elim a, fun a => Empty.elim a, fun i => Empty.elim i, fun i => Empty.elim i⟩
  have hS : Fintype.card N.S = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun a => Empty.elim a⟩
  have hE : 2 * Fintype.card N.E = v * (v - 1) := two_mul_card_lt_pairs v
  have hD := (card_degreeReduction_eq hsimple.1 hleaf).2
  refine ⟨N, hsimple, Fintype.card_fin v, hS, hE, ?_⟩
  rw [hD, hS, ← hE, mul_zero, Nat.sub_zero, zero_add]
  ring

end

end P0017Scalar
