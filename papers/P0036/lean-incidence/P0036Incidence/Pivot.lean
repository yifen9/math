module

public import P0036Incidence.PivotCheck

@[expose] public section

namespace P0036Incidence

open B0073 B0073.BravermanHe B0143 B0143.BravermanHe Finset

theorem galoisElement_sumN (n : ℕ) (f : ℕ → ℕ) :
    galoisElement (sumN n f) = ∑ i : Fin n, galoisElement (f i) := by
  induction n with
  | zero => simp [sumN, galoisElement_zero]
  | succ n ih => rw [sumN, galoisElement_add9, ih, Fin.sum_univ_castSucc]; rfl

theorem galoisElement_mul_two (x : ℕ) : galoisElement (mul9 2 x) = -galoisElement x := by
  have h3 : (3 : GaloisField 3 2) = 0 := by exact_mod_cast natCast_three
  have h2 : galoisElement 2 = -1 := by
    simp only [galoisElement, Nat.reduceMod, Nat.reduceDiv, Nat.cast_ofNat, Nat.cast_zero,
      zero_mul, add_zero]
    linear_combination h3
  rw [galoisElement_mul9, h2, neg_one_mul]

theorem galoisElement_ite (p : Prop) [Decidable p] :
    galoisElement (if p then 1 else 0) = if p then 1 else 0 := by
  split_ifs
  · exact galoisElement_one
  · exact galoisElement_zero

theorem quartic_fact {v i r : ℕ} (hv : v < 182) (hi : i < 10) (hr : r < 5) :
    quarticEntry v i r = phiAt v i r := by
  have h := quarticCheck_eq
  simp only [quarticCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h v hv i hi r hr

theorem pencil_fact {v i : ℕ} (hv : v < 182) (hi : i < 10) :
    lin9 (pencilCoord v i).1 (pencilCoord v i).2 (neighborTriple v 0) (neighborTriple v 1) =
      neighborTriple v i := by
  have h := pencilCheck_eq
  simp only [pencilCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h v hv i hi

theorem pivot_fact {v i j : ℕ} (hv : v < 182) (hi : i < 10) (hj : j < 5) :
    sumN 5 (fun s => mul9 (phiAt v i s) (pivotInvAt v s j)) =
      if i < 5 then (if i = j then 1 else 0) else lambdaEntry v (i - 5) j := by
  have h := pivotCheck_eq
  simp only [pivotCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  exact (h v hv).1 i hi j hj

theorem last_fact {v r s : ℕ} (hv : v < 182) (hr : r < 5) (hs : s < 5) :
    phiAt v (5 + r) s = sumN 5 (fun t => mul9 (lambdaEntry v r t) (phiAt v t s)) := by
  have h := pivotCheck_eq
  simp only [pivotCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  exact (h v hv).2 r hr s hs

theorem zeroAbove_fact {p q : ℕ} (hp : p < 166) (hq : q < 910)
    (hpq : sessionIncidences.getD p 0 < q) : witnessDigit q p = 0 := by
  have hall : ∀ a b, zeroAboveCheck a b = true → a ≤ p → p < a + b → witnessDigit q p = 0 := by
    intro a b h ha hb
    simp only [zeroAboveCheck, List.all_eq_true, List.mem_range'_1, List.mem_range,
      Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact (h p ⟨ha, hb⟩ q hq).resolve_left (by omega)
  by_cases h0 : p < 42
  · exact hall 0 42 zeroAboveCheck_0 (by omega) (by omega)
  by_cases h1 : p < 84
  · exact hall 42 42 zeroAboveCheck_1 (by omega) (by omega)
  by_cases h2 : p < 126
  · exact hall 84 42 zeroAboveCheck_2 (by omega) (by omega)
  · exact hall 126 40 zeroAboveCheck_3 (by omega) (by omega)

theorem leftInv_fact {v : ℕ} (hv : v < 182) :
    (∀ j < 5, positionAt v j < 10) ∧ ∀ r < 5, ∀ r' < 5,
      sumN 5 (fun j => mul9 (leftInvAt v r j) (phiAt v (positionAt v j) r')) =
        if r = r' then 1 else 0 := by
  have h := leftInvCheck_eq
  simp only [leftInvCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact h v hv

theorem stageOk_of_lt {q : ℕ} (hq : q < 910) : stageOk q = true := by
  have hall : ∀ a b, stageCheck a b = true → a ≤ q → q < a + b → stageOk q = true := by
    intro a b h ha hb
    simp only [stageCheck, List.all_eq_true, List.mem_range'_1] at h
    exact h q ⟨ha, hb⟩
  by_cases h0 : q < 130
  · exact hall 0 130 stageCheck_0 (by omega) (by omega)
  by_cases h1 : q < 260
  · exact hall 130 130 stageCheck_1 (by omega) (by omega)
  by_cases h2 : q < 390
  · exact hall 260 130 stageCheck_2 (by omega) (by omega)
  by_cases h3 : q < 520
  · exact hall 390 130 stageCheck_3 (by omega) (by omega)
  by_cases h4 : q < 650
  · exact hall 520 130 stageCheck_4 (by omega) (by omega)
  by_cases h5 : q < 780
  · exact hall 650 130 stageCheck_5 (by omega) (by omega)
  · exact hall 780 130 stageCheck_6 (by omega) (by omega)

theorem quarticSystem_le : quarticSystem ≤ relationSystem := by
  intro z hz v r
  obtain ⟨y, hy⟩ := hz v
  have hy' : ∀ i : Fin 10, z (edgeAt v i) =
      ∑ s : Fin 5, galoisElement (phiAt v i s) * y s := by
    intro i
    rw [hy i]
    exact Finset.sum_congr rfl fun s _ => by rw [quartic_fact v.isLt i.isLt s.isLt]
  have h5 := hy' ⟨5 + r, by omega⟩
  calc z (edgeAt v (5 + r)) = ∑ s : Fin 5, galoisElement (phiAt v (5 + r) s) * y s := h5
    _ = ∑ s : Fin 5, ∑ t : Fin 5,
          galoisElement (lambdaEntry v r t) * (galoisElement (phiAt v t s) * y s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [last_fact v.isLt r.isLt s.isLt, galoisElement_sumN, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by rw [galoisElement_mul9]; ring
    _ = ∑ t : Fin 5, galoisElement (lambdaEntry v r t) *
          ∑ s : Fin 5, galoisElement (phiAt v t s) * y s := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
    _ = ∑ t : Fin 5, galoisElement (lambdaEntry v r t) * z (edgeAt v t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hy' ⟨t, by omega⟩]

theorem relationSystem_le : relationSystem ≤ quarticSystem := by
  intro z hz v
  refine ⟨fun r => ∑ j : Fin 5, galoisElement (pivotInvAt v r j) * z (edgeAt v j), fun i => ?_⟩
  have key : ∑ r : Fin 5, galoisElement (quarticEntry v i r) *
      ∑ j : Fin 5, galoisElement (pivotInvAt v r j) * z (edgeAt v j) =
      ∑ j : Fin 5, galoisElement (if (i : ℕ) < 5 then (if (i : ℕ) = j then 1 else 0)
        else lambdaEntry v (i - 5) j) * z (edgeAt v j) := by
    calc _ = ∑ r : Fin 5, ∑ j : Fin 5, galoisElement (phiAt v i r) *
          galoisElement (pivotInvAt v r j) * z (edgeAt v j) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [quartic_fact v.isLt i.isLt r.isLt, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin 5, ∑ r : Fin 5, galoisElement (phiAt v i r) *
          galoisElement (pivotInvAt v r j) * z (edgeAt v j) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← pivot_fact v.isLt i.isLt j.isLt, galoisElement_sumN, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ => by rw [galoisElement_mul9]
  rw [key]
  by_cases hi : (i : ℕ) < 5
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin 5)]
    · simp [galoisElement_one]
    · intro j _ hj
      have hij : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [hij, galoisElement_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hi, ↓reduceIte]
    have h := hz v ⟨i - 5, by omega⟩
    have hi5 : (5 + (i - 5 : ℕ)) = (i : ℕ) := by omega
    simp only [hi5] at h
    exact h

theorem quarticSystem_eq : quarticSystem = relationSystem :=
  le_antisymm quarticSystem_le relationSystem_le

noncomputable def witnessVector (p : ℕ) : Fin 910 → GaloisField 3 2 :=
  fun q => galoisElement (witnessDigit q p)

theorem witnessVector_mem {p : ℕ} (hp : p < 166) : witnessVector p ∈ quarticSystem := by
  rw [quarticSystem_eq]
  intro v r
  have h := relation v r p hp
  simp only [witnessVector, edgeAt]
  rw [Nat.mod_eq_of_lt (localEdge_lt v (by omega : 5 + (r : ℕ) < 10))]
  rw [h]
  exact Finset.sum_congr rfl fun s _ => by
    rw [Nat.mod_eq_of_lt (localEdge_lt v (by omega : (s : ℕ) < 10))]

theorem derived_eq {z : Fin 910 → GaloisField 3 2} (hz : z ∈ quarticSystem)
    (t : Fin 18 → GaloisField 3 2) {v : ℕ} (hv : v < 182)
    (hP : ∀ j < 5, z (edgeAt v (positionAt v j)) =
      ∑ m : Fin 18, galoisElement (coeffAt (localEdge v (positionAt v j)) m) * t m)
    {i : ℕ} (hi : i < 10) :
    z (edgeAt v i) = ∑ m : Fin 18, galoisElement (derivedAt v i m) * t m := by
  obtain ⟨y, hy⟩ := hz ⟨v, hv⟩
  have hy' : ∀ i', i' < 10 → z (edgeAt v i') =
      ∑ r : Fin 5, galoisElement (phiAt v i' r) * y r := by
    intro i' hi'
    rw [hy ⟨i', hi'⟩]
    exact Finset.sum_congr rfl fun s _ => by rw [quartic_fact hv hi' s.isLt]
  obtain ⟨hpos, hinv⟩ := leftInv_fact hv
  have hyr : ∀ r : Fin 5,
      y r = ∑ j : Fin 5, galoisElement (leftInvAt v r j) * z (edgeAt v (positionAt v j)) := by
    intro r
    have h1 : ∑ j : Fin 5, galoisElement (leftInvAt v r j) * z (edgeAt v (positionAt v j)) =
        ∑ j : Fin 5, ∑ r' : Fin 5, galoisElement (leftInvAt v r j) *
          (galoisElement (phiAt v (positionAt v j) r') * y r') :=
      Finset.sum_congr rfl fun j _ => by rw [hy' _ (hpos j j.isLt), Finset.mul_sum]
    have h2 : ∀ r' : Fin 5, ∑ j : Fin 5, galoisElement (leftInvAt v r j) *
        (galoisElement (phiAt v (positionAt v j) r') * y r') =
        (if (r : ℕ) = r' then 1 else 0) * y r' := by
      intro r'
      rw [← galoisElement_ite, ← hinv r r.isLt r' r'.isLt, galoisElement_sumN, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [galoisElement_mul9]; ring
    rw [h1, Finset.sum_comm]
    simp only [h2]
    simp [Fin.val_inj]
  rw [hy' i hi]
  simp only [hyr, hP _ (Fin.is_lt _), derivedAt, galoisElement_sumN, galoisElement_mul9,
    Finset.mul_sum, Finset.sum_mul]
  conv_rhs =>
    rw [Finset.sum_comm]
    enter [2, r]
    rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun m _ => by ring

theorem edgeAt_eq {v i q : ℕ} (h : localEdge v i = q) (hq : q < 910) :
    edgeAt v i = ⟨q, hq⟩ :=
  Fin.ext (by simp [edgeAt, h, Nat.mod_eq_of_lt hq])

theorem eq_coeff_of_mem {z : Fin 910 → GaloisField 3 2} (hz : z ∈ quarticSystem)
    (h0 : ∀ q : Fin 910, (q : ℕ) ∈ sessionIncidences → z q = 0) (n : ℕ) :
    ∀ q (hq : q < 910), stageAt q = n → z ⟨q, hq⟩ = ∑ m : Fin 18, galoisElement (coeffAt q m) *
      z ⟨paramAt m % 910, Nat.mod_lt _ (by norm_num)⟩ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hq hn
    have hok := stageOk_of_lt hq
    by_cases hs : stageAt q = 0
    · simp only [stageOk, hs, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range, beq_iff_eq, List.any_eq_true] at hok
      rcases hok with ⟨hI, hc⟩ | ⟨k, hk, hkq, hc⟩
      · rw [h0 ⟨q, hq⟩ hI]
        simp [hc _ (Fin.is_lt _), galoisElement_zero]
      · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin 18)]
        · rw [hc k hk]
          have e1 : (if k = k then (1 : ℕ) else 0) = 1 := by simp
          rw [e1, galoisElement_one, one_mul]
          congr 1
          exact Fin.ext (by simp [hkq, Nat.mod_eq_of_lt hq])
        · intro m _ hm
          have hne : k ≠ (m : ℕ) := fun h => hm (Fin.ext h.symm)
          rw [hc m m.isLt]
          simp only [hne, ↓reduceIte, galoisElement_zero, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
    · simp only [stageOk, hs, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        List.all_eq_true, List.mem_range] at hok
      obtain ⟨⟨⟨⟨ho, hi⟩, hloc⟩, hst⟩, hc⟩ := hok
      have hpos := (leftInv_fact ho).1
      have hP : ∀ j < 5, z (edgeAt (ownerAt q) (positionAt (ownerAt q) j)) =
          ∑ m : Fin 18, galoisElement (coeffAt (localEdge (ownerAt q)
            (positionAt (ownerAt q) j)) m) * z ⟨paramAt m % 910, Nat.mod_lt _ (by norm_num)⟩ := by
        intro j hj
        have hq' := localEdge_lt ⟨ownerAt q, ho⟩ (hpos j hj)
        rw [edgeAt_eq rfl hq']
        exact ih _ (by rw [← hn]; exact hst j hj) _ hq' rfl
      have hd := derived_eq hz _ ho hP hi
      rw [edgeAt_eq hloc hq] at hd
      rw [hd]
      exact Finset.sum_congr rfl fun m _ => by rw [hc m m.isLt]

theorem eq_zero_of_mem_quarticSystem {z : Fin 910 → GaloisField 3 2} (hz : z ∈ quarticSystem)
    (h0 : ∀ q : Fin 910, (q : ℕ) ∈ sessionIncidences → z q = 0) : z = 0 := by
  let t : Fin 18 → GaloisField 3 2 := fun m => z ⟨paramAt m % 910, Nat.mod_lt _ (by norm_num)⟩
  have hall : ∀ q (hq : q < 910),
      z ⟨q, hq⟩ = ∑ m : Fin 18, galoisElement (coeffAt q m) * t m :=
    fun q hq => eq_coeff_of_mem hz h0 _ q hq rfl
  have hcons := consCheck_eq
  simp only [consCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at hcons
  obtain ⟨hcv, hK⟩ := hcons
  have hrow : ∀ c : Fin 18, ∑ b : Fin 18, galoisElement (consRow c b) * t b = 0 := by
    intro c
    obtain ⟨hv, hi⟩ := hcv c c.isLt
    have hpos := (leftInv_fact hv).1
    have hP : ∀ j < 5, z (edgeAt (consVertexAt c) (positionAt (consVertexAt c) j)) =
        ∑ m : Fin 18, galoisElement (coeffAt (localEdge (consVertexAt c)
          (positionAt (consVertexAt c) j)) m) * t m := by
      intro j hj
      have hq' := localEdge_lt ⟨consVertexAt c, hv⟩ (hpos j hj)
      rw [edgeAt_eq rfl hq']
      exact hall _ hq'
    have h1 := derived_eq hz t hv hP hi
    have hq := localEdge_lt ⟨consVertexAt c, hv⟩ hi
    have h2 := hall _ hq
    rw [← edgeAt_eq rfl hq] at h2
    simp only [consRow, galoisElement_add9, galoisElement_mul_two, add_mul, neg_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [← h1, ← h2, add_neg_cancel]
  have ht : ∀ a : Fin 18, t a = 0 := by
    intro a
    have e1 : t a = ∑ b : Fin 18, (if (a : ℕ) = b then 1 else 0) * t b := by
      simp [Fin.val_inj]
    rw [e1]
    calc ∑ b : Fin 18, (if (a : ℕ) = b then 1 else 0) * t b
        = ∑ b : Fin 18, ∑ c : Fin 18, galoisElement (consInvAt a c) *
            (galoisElement (consRow c b) * t b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← galoisElement_ite, ← hK a a.isLt b b.isLt, galoisElement_sumN, Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ => by rw [galoisElement_mul9]; ring
      _ = ∑ c : Fin 18, galoisElement (consInvAt a c) *
            ∑ b : Fin 18, galoisElement (consRow c b) * t b := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
      _ = 0 := by simp [hrow]
  funext q
  rw [hall q q.isLt]
  simp [ht]

def sessionAt (p : Fin 166) : Fin 910 :=
  ⟨sessionIncidences.getD p 0, by
    apply lt_of_mem_sessionIncidences
    rw [List.getD_eq_getElem _ _ (by rw [length_sessionIncidences]; exact p.isLt)]
    exact List.getElem_mem _⟩

theorem mem_sessionIncidences_iff (q : ℕ) :
    q ∈ sessionIncidences ↔ ∃ p : Fin 166, (sessionAt p : ℕ) = q := by
  constructor
  · intro h
    obtain ⟨p, hp, hpq⟩ := List.mem_iff_getElem.1 h
    have hp' : p < 166 := by rw [← length_sessionIncidences]; exact hp
    refine ⟨⟨p, hp'⟩, ?_⟩
    simp only [sessionAt]
    rw [List.getD_eq_getElem _ _ hp, hpq]
  · rintro ⟨p, rfl⟩
    simp only [sessionAt]
    rw [List.getD_eq_getElem _ _ (by rw [length_sessionIncidences]; exact p.isLt)]
    exact List.getElem_mem _

theorem cor_free_columns (j : Fin 910) :
    (j : ℕ) ∈ sessionIncidences ↔
      ∃ z ∈ quarticSystem, z j = 1 ∧ ∀ i : Fin 910, j < i → z i = 0 := by
  constructor
  · intro hj
    obtain ⟨p, hp⟩ := (mem_sessionIncidences_iff _).1 hj
    have hpj : sessionAt p = j := Fin.ext hp
    refine ⟨witnessVector p, witnessVector_mem p.isLt, ?_, fun i hi => ?_⟩
    · rw [← hpj]
      simp only [witnessVector, sessionAt]
      rw [unit_digit p.isLt p.isLt]
      simp [galoisElement_one]
    · have hlt : sessionIncidences.getD p 0 < i := by
        have := Fin.lt_def.1 hi
        rw [← hp] at this
        exact this
      simp only [witnessVector]
      rw [zeroAbove_fact p.isLt i.isLt hlt, galoisElement_zero]
  · rintro ⟨z, hz, h1, hgt⟩
    by_contra hj
    let z' : Fin 910 → GaloisField 3 2 :=
      z - ∑ p : Fin 166, z (sessionAt p) • witnessVector p
    have hz' : z' ∈ quarticSystem :=
      quarticSystem.sub_mem hz (quarticSystem.sum_mem fun p _ =>
        quarticSystem.smul_mem _ (witnessVector_mem p.isLt))
    have h0 : ∀ q : Fin 910, (q : ℕ) ∈ sessionIncidences → z' q = 0 := by
      intro q hq
      obtain ⟨p', hp'⟩ := (mem_sessionIncidences_iff _).1 hq
      have hq' : q = sessionAt p' := Fin.ext hp'.symm
      subst hq'
      have hsum : ∑ p : Fin 166, z (sessionAt p) * witnessVector p (sessionAt p') =
          z (sessionAt p') := by
        rw [Finset.sum_eq_single p']
        · simp only [witnessVector, sessionAt]
          rw [unit_digit p'.isLt p'.isLt]
          simp [galoisElement_one]
        · intro p _ hp
          simp only [witnessVector, sessionAt]
          have hne : (p' : ℕ) ≠ p := fun h => hp (Fin.ext h.symm)
          rw [unit_digit p'.isLt p.isLt]
          simp only [hne, ↓reduceIte, galoisElement_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
      simp only [z', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsum, sub_self]
    have hzero := eq_zero_of_mem_quarticSystem hz' h0
    have hj0 : z j = ∑ p : Fin 166, z (sessionAt p) * witnessVector p j := by
      have := congrFun hzero j
      simp only [z', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, sub_eq_zero] at this
      exact this
    have hterm : ∀ p : Fin 166, z (sessionAt p) * witnessVector p j = 0 := by
      intro p
      rcases lt_trichotomy (sessionAt p) j with h | h | h
      · simp only [witnessVector]
        rw [zeroAbove_fact p.isLt j.isLt (Fin.lt_def.1 h), galoisElement_zero, mul_zero]
      · exact absurd ((mem_sessionIncidences_iff _).2 ⟨p, congrArg Fin.val h⟩) hj
      · rw [hgt _ h, zero_mul]
    rw [hj0, Finset.sum_eq_zero fun p _ => hterm p] at h1
    exact zero_ne_one h1

end P0036Incidence
