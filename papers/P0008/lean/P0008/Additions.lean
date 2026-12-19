import P0008.Theorems

namespace P0008

open Finset B0004 B0004.Statements

section Search

variable {V : Type} [DecidableEq V]

private theorem fiber_card (F : CNF V) (hF : F.Exact3) (K : ℕ) (S : Finset (Clause V))
    (hS : S ∈ F.powerset.filter fun S => S.card ≤ K) :
    ((candidates F K).filter fun T => T.image Prod.fst = S).card = 3 ^ S.card := by
  rw [mem_filter, mem_powerset] at hS
  have hpi : (S.pi fun c => c).card = 3 ^ S.card := by
    rw [Finset.card_pi]
    exact prod_eq_pow_card fun c hc => (hF c (hS.1 hc)).1
  rw [← hpi]
  symm
  refine card_bij (fun f _ => S.attach.image fun c => (c.1, f c.1 c.2)) ?_ ?_ ?_
  · intro f hf
    rw [mem_pi] at hf
    simp only [mem_filter, candidates, mem_powerset]
    refine ⟨⟨?_, card_image_le.trans (by rw [card_attach]; exact hS.2), ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨c, -, rfl⟩ := mem_image.1 hp
      simp only [exceptionPairs, mem_biUnion, mem_image]
      exact ⟨c.1, hS.1 c.2, f c.1 c.2, hf c.1 c.2, rfl⟩
    · intro p hp q hq h
      obtain ⟨c, -, rfl⟩ := mem_image.1 hp
      obtain ⟨d, -, rfl⟩ := mem_image.1 hq
      have hcd : c = d := Subtype.ext h
      subst hcd
      rfl
    · rw [image_image]
      ext c
      simp
  · intro f _ g _ h
    funext c hc
    have hm : (c, f c hc) ∈ S.attach.image fun c => (c.1, g c.1 c.2) := by
      rw [← h]
      exact mem_image.2 ⟨⟨c, hc⟩, mem_attach _ _, rfl⟩
    obtain ⟨⟨d, hd⟩, -, he⟩ := mem_image.1 hm
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    subst h1
    exact h2.symm
  · intro T hT
    simp only [mem_filter, candidates, mem_powerset] at hT
    obtain ⟨⟨hsub, -, hfun⟩, rfl⟩ := hT
    have hex : ∀ c ∈ T.image Prod.fst, ∃ l, (c, l) ∈ T := by
      intro c hc
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
      exact ⟨p.2, hp⟩
    refine ⟨fun c hc => (hex c hc).choose, ?_, ?_⟩
    · rw [mem_pi]
      intro c hc
      have hm := hsub (hex c hc).choose_spec
      simp only [exceptionPairs, mem_biUnion, mem_image] at hm
      obtain ⟨d, -, l, hl, he⟩ := hm
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      subst h1
      rw [← h2]
      exact hl
    · ext p
      constructor
      · intro hp
        obtain ⟨c, -, rfl⟩ := mem_image.1 hp
        exact (hex c.1 c.2).choose_spec
      · intro hp
        have hc : p.1 ∈ T.image Prod.fst := mem_image_of_mem _ hp
        refine mem_image.2 ⟨⟨p.1, hc⟩, mem_attach _ _, ?_⟩
        exact hfun _ (hex p.1 hc).choose_spec _ hp rfl

theorem prop_calls (F : CNF V) (hF : F.Exact3) (K : ℕ) :
    (candidates F K).card = ∑ j ∈ range (min K F.card + 1), F.card.choose j * 3 ^ j := by
  have hmap : ∀ T ∈ candidates F K,
      T.image Prod.fst ∈ F.powerset.filter fun S => S.card ≤ K := by
    intro T hT
    simp only [candidates, mem_filter, mem_powerset] at hT ⊢
    refine ⟨fun c hc => ?_, card_image_le.trans hT.2.1⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
    have hm := hT.1 hp
    simp only [exceptionPairs, mem_biUnion, mem_image] at hm
    obtain ⟨d, hd, l, -, rfl⟩ := hm
    exact hd
  refine (card_eq_sum_card_fiberwise (f := fun T => T.image Prod.fst)
    (fun T hT => hmap T hT)).trans ?_
  refine (sum_congr rfl fun S hS => fiber_card F hF K S hS).trans ?_
  rw [sum_filter, sum_powerset_apply_card (fun m => if m ≤ K then 3 ^ m else 0)]
  have hr : range (min K F.card + 1) = (range (F.card + 1)).filter fun m => m ≤ K := by
    ext m
    simp only [mem_range, mem_filter]
    omega
  rw [hr, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  simp only [smul_eq_mul]
  split_ifs <;> simp

theorem lem_complete (F : CNF V) (hF : F.Exact3) (K : ℕ)
    (oracle : Finset (Finset V × Bool) → Option (V → Bool)) (hadm : Admissible oracle)
    (h : ∃ z ∈ F.models, F.exceptions (F.ext z) ≤ K) : (solveA F K oracle).Nonempty := by
  obtain ⟨z, hz, hcnt⟩ := h
  have hxF := model_holds F hz
  set x := F.ext z
  let T : Finset (Clause V × Lit V) := (F.filter fun c => ntrue x c = 2).biUnion
    fun c => (c.filter fun l => x l.1 ≠ l.2).image fun l => (c, l)
  have memT : ∀ p, p ∈ T ↔ p.1 ∈ F ∧ ntrue x p.1 = 2 ∧ p.2 ∈ p.1 ∧ x p.2.1 ≠ p.2.2 := by
    intro p
    constructor
    · intro hp
      simp only [T, mem_biUnion, mem_filter, mem_image] at hp
      obtain ⟨c, ⟨hc, h2⟩, l, ⟨hl, hlv⟩, rfl⟩ := hp
      exact ⟨hc, h2, hl, hlv⟩
    · rintro ⟨hc, h2, hl, hlv⟩
      simp only [T, mem_biUnion, mem_filter, mem_image]
      exact ⟨p.1, ⟨hc, h2⟩, p.2, ⟨hl, hlv⟩, rfl⟩
  have hfun : ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p = q := by
    intro p hp q hq h
    obtain ⟨hc, h2, hl, hlv⟩ := (memT p).1 hp
    obtain ⟨-, -, hl', hlv'⟩ := (memT q).1 hq
    obtain ⟨l0, -, -, huniq⟩ := false_unique x p.1 (hF _ hc) h2
    exact Prod.ext h ((huniq p.2 hl hlv).trans (huniq q.2 (h ▸ hl') hlv').symm)
  have hcard : T.card ≤ K := by
    refine card_biUnion_le.trans ?_
    calc ∑ c ∈ F.filter (fun c => ntrue x c = 2),
          ((c.filter fun l => x l.1 ≠ l.2).image fun l => (c, l)).card
        ≤ ∑ _c ∈ F.filter (fun c => ntrue x c = 2), 1 := by
          apply sum_le_sum
          intro c hc
          rw [mem_filter] at hc
          refine card_image_le.trans (card_le_one.2 ?_)
          intro l hl l' hl'
          rw [mem_filter] at hl hl'
          obtain ⟨l0, -, -, huniq⟩ := false_unique x c (hF c hc.1) hc.2
          exact (huniq l hl.1 hl.2).trans (huniq l' hl'.1 hl'.2).symm
      _ = (F.filter fun c => ntrue x c = 2).card := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ K := hcnt
  have hTc : T ∈ candidates F K := by
    simp only [candidates, mem_filter, mem_powerset]
    refine ⟨?_, hcard, hfun⟩
    intro p hp
    obtain ⟨hc, -, hl, -⟩ := (memT p).1 hp
    simp only [exceptionPairs, mem_biUnion, mem_image]
    exact ⟨p.1, hc, p.2, hl, rfl⟩
  have hsys : ∀ q ∈ system F T, EqHolds x q := by
    intro q hq
    simp only [system, mem_union, mem_biUnion, mem_image, mem_filter] at hq
    rcases hq with ⟨p, hp, l, hl, rfl⟩ | ⟨c, ⟨hc, hnot⟩, rfl⟩
    · rw [eqHolds_single]
      obtain ⟨hc, h2, hl0, hlv0⟩ := (memT p).1 hp
      obtain ⟨l0, -, -, huniq⟩ := false_unique x p.1 (hF _ hc) h2
      split_ifs with he
      · rw [he]
        revert hlv0
        cases x p.2.1 <;> cases p.2.2 <;> simp
      · by_contra hne
        exact he ((huniq l hl hne).trans (huniq p.2 hl0 hlv0).symm)
    · rw [parity_iff x c (hF c hc)]
      have hpos : 0 < ntrue x c := (ntrue_pos_iff x c).2 (hxF c hc)
      have hle := ntrue_le x c (hF c hc)
      have hne2 : ntrue x c ≠ 2 := by
        intro h2
        obtain ⟨l0, hl0, hlv0, -⟩ := false_unique x c (hF c hc) h2
        exact hnot (c, l0) ((memT (c, l0)).2 ⟨hc, h2, hl0, hlv0⟩) rfl
      have h13 : ntrue x c = 1 ∨ ntrue x c = 3 := by omega
      rcases h13 with h | h <;> rw [h] <;> decide
  obtain ⟨y, hy, hysys⟩ := hadm _ ⟨x, hsys⟩
  have hFy : F.Holds y := by
    intro c hc
    by_cases hex : ∃ p ∈ T, p.1 = c
    · obtain ⟨p, hp, rfl⟩ := hex
      obtain ⟨l, hl, hne⟩ := other_lit p.1 (hF _ hc) p.2
      have hq : (({l.1}, if l = p.2 then !l.2 else l.2) : Finset V × Bool) ∈ system F T := by
        simp only [system, mem_union, mem_biUnion, mem_image]
        exact Or.inl ⟨p, hp, l, hl, rfl⟩
      have hl1 := hysys _ hq
      rw [if_neg hne, eqHolds_single] at hl1
      exact ⟨l, hl, hl1⟩
    · push Not at hex
      have hq : (c.image Prod.fst, parityRHS c) ∈ system F T := by
        simp only [system, mem_union, mem_image, mem_filter]
        exact Or.inr ⟨c, ⟨hc, fun p hp => hex p hp⟩, rfl⟩
      obtain ⟨k, hk⟩ := (parity_iff y c (hF c hc)).1 (hysys _ hq)
      exact (ntrue_pos_iff y c).1 (by omega)
  refine ⟨fun i => y i, ?_⟩
  simp only [solveA, mem_biUnion]
  refine ⟨T, hTc, ?_⟩
  rw [hy]
  simp [hFy]

private theorem exist_good_real (F : CNF V) (hF : F.Exact3) (C : ℝ) (hC : 0 ≤ C)
    (μ : (F.vars → Bool) → ℝ) (hμ : F.IsLaw μ) (hβ : F.lawBeta μ ≤ C / F.card) :
    ∃ z ∈ F.models, ((F.filter fun c => ntrue (F.ext z) c = 2).card : ℝ) ≤ 3 * C := by
  have htot : ∑ z, μ z * ((F.filter fun c => ntrue (F.ext z) c = 2).card : ℝ) ≤ 3 * C := by
    have e1 : ∀ z, μ z * ((F.filter fun c => ntrue (F.ext z) c = 2).card : ℝ) =
        ∑ c ∈ F, μ z * (if ntrue (F.ext z) c = 2 then (1 : ℝ) else 0) := by
      intro z
      rw [card_filter, Nat.cast_sum, mul_sum]
      apply sum_congr rfl
      intro c _
      split_ifs <;> simp
    simp only [e1]
    rw [sum_comm]
    calc ∑ c ∈ F, ∑ z, μ z * (if ntrue (F.ext z) c = 2 then (1 : ℝ) else 0)
        ≤ ∑ _c ∈ F, 3 * F.lawBeta μ := sum_le_sum fun c hc => exc_expect F μ hμ c hc (hF c hc)
      _ = 3 * F.lawBeta μ * F.card := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ 3 * C := by
          rcases Nat.eq_zero_or_pos F.card with h0 | h0
          · rw [h0, Nat.cast_zero, mul_zero]
            linarith
          · have hM : (0 : ℝ) < F.card := by exact_mod_cast h0
            rw [le_div_iff₀ hM] at hβ
            nlinarith
  by_contra hno
  push Not at hno
  obtain ⟨z0, hz0⟩ : ∃ z, 0 < μ z := by
    by_contra h
    push Not at h
    have hs := sum_nonpos (s := univ) (f := μ) (fun z _ => h z)
    rw [hμ.2.2] at hs
    linarith
  have hmod : ∀ z, μ z ≠ 0 → z ∈ F.models := fun z hz => by
    by_contra hn
    exact hz (hμ.2.1 z hn)
  have hlt : ∑ z, μ z * (3 * C) <
      ∑ z, μ z * ((F.filter fun c => ntrue (F.ext z) c = 2).card : ℝ) := by
    apply sum_lt_sum
    · intro z _
      by_cases hz : μ z = 0
      · rw [hz, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hno z (hmod z hz)).le (hμ.1 z)
    · exact ⟨z0, mem_univ _, mul_lt_mul_of_pos_left (hno z0 (hmod z0 hz0.ne')) hz0⟩
  rw [← sum_mul, hμ.2.2, one_mul] at hlt
  linarith

theorem cor_real (F : CNF V) (hF : F.Exact3) (C : ℝ) (hC : 0 ≤ C)
    (oracle : Finset (Finset V × Bool) → Option (V → Bool)) :
    (F.NearYes (C / F.card) → Admissible oracle → (solveA F ⌊3 * C⌋₊ oracle).Nonempty) ∧
      (candidates F ⌊3 * C⌋₊).card ≤ ∑ j ∈ range (⌊3 * C⌋₊ + 1), (3 * F.card).choose j := by
  refine ⟨fun hNY hadm => ?_, candidates_card F _ hF⟩
  obtain ⟨μ, hμ, hβ⟩ := hNY
  obtain ⟨z, hz, hcnt⟩ := exist_good_real F hF C hC μ hμ hβ
  exact lem_complete F hF _ oracle hadm ⟨z, hz, Nat.le_floor hcnt⟩

end Search

private theorem xorCNF_nonempty {W : Type} [DecidableEq W] (a b c : W) (r : Bool) :
    (xorCNF a b c r).Nonempty := by
  unfold xorCNF
  exact Finset.Nonempty.image ⟨(!r, false, false), by cases r <;> decide⟩ _

theorem cor_compiler (P : CSP) (e : ℕ) (h : 2 * P.w ≤ e) :
    1 ≤ (reduceCSP P e).card ∧
      (reduceCSP P e).beta ≤ 1024 * ((P.cons.length : ℝ) + 1) / (reduceCSP P e).card := by
  have hlen : 0 < (daSystem P e).rings.length := by
    rw [System.rings, List.length_append, List.length_map, eqs_def, List.length_cons]
    omega
  have hr := rings_ne _ (sysOK_da P e) ⟨0, hlen⟩
  let p : Phase (daSystem P e).rings := ⟨⟨0, hlen⟩, ⟨0, by unfold ParityRing.len; omega⟩⟩
  have hM : 1 ≤ (reduceCSP P e).card := by
    obtain ⟨c, hc⟩ := xorCNF_nonempty (Sum.inr p)
      (Sum.inl (((daSystem P e).rings.get p.1).pos p.2))
      (Sum.inr ⟨p.1, ((daSystem P e).rings.get p.1).next p.2⟩)
      (((daSystem P e).rings.get p.1).rhsAt p.2)
    refine card_pos.2 ⟨c, ?_⟩
    rw [reduceCSP, System.compile, ringCNF]
    exact mem_union_left _ (mem_biUnion.2 ⟨p, mem_univ _, hc⟩)
  obtain ⟨-, -, hb, -, hle, -⟩ := prop_compiler P e h
  refine ⟨hM, ?_⟩
  have hM' : (0 : ℝ) < (reduceCSP P e).card := by exact_mod_cast hM
  have hle' : ((reduceCSP P e).card : ℝ) ≤ 1024 * ((P.cons.length : ℝ) + 1) * 2 ^ e := by
    exact_mod_cast hle
  have hm : (0 : ℝ) ≤ 1024 * ((P.cons.length : ℝ) + 1) := by positivity
  rw [le_div_iff₀ hM']
  rcases le_or_gt 0 (reduceCSP P e).beta with h0 | h0
  · calc (reduceCSP P e).beta * (reduceCSP P e).card
        ≤ (reduceCSP P e).beta * (1024 * ((P.cons.length : ℝ) + 1) * 2 ^ e) :=
          mul_le_mul_of_nonneg_left hle' h0
      _ = ((reduceCSP P e).beta * 2 ^ e) * (1024 * ((P.cons.length : ℝ) + 1)) := by ring
      _ ≤ 1 * (1024 * ((P.cons.length : ℝ) + 1)) := mul_le_mul_of_nonneg_right hb hm
      _ = 1024 * ((P.cons.length : ℝ) + 1) := one_mul _
  · nlinarith

end P0008
