module

public import P0036Incidence.PivotTable
public import B0143.BravermanHe.Certificate

@[expose] public section

namespace P0036Incidence

open B0073 B0073.BravermanHe B0143 B0143.BravermanHe Finset

def sumN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => add9 (sumN n f) (f n)

def pow9 (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => mul9 x (pow9 x e)

def neighborTriple (v i : ℕ) : ℕ × ℕ × ℕ :=
  points.getD
    ((if (incidences.getD (localEdge v i) (0, 0)).1 = v then
      (incidences.getD (localEdge v i) (0, 0)).2
    else (incidences.getD (localEdge v i) (0, 0)).1) % 91)
    (0, 0, 0)

def lin9 (l m : ℕ) (u w : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (add9 (mul9 l u.1) (mul9 m w.1), add9 (mul9 l u.2.1) (mul9 m w.2.1),
    add9 (mul9 l u.2.2) (mul9 m w.2.2))

def pencilCoord (v i : ℕ) : ℕ × ℕ :=
  (((List.range 81).find? fun c => lin9 (c / 9) (c % 9) (neighborTriple v 0)
    (neighborTriple v 1) == neighborTriple v i).getD 0 / 9,
   ((List.range 81).find? fun c => lin9 (c / 9) (c % 9) (neighborTriple v 0)
    (neighborTriple v 1) == neighborTriple v i).getD 0 % 9)

def quarticEntry (v i r : ℕ) : ℕ :=
  mul9 (pow9 (if 91 ≤ v then pow9 (pencilCoord v i).1 3 else (pencilCoord v i).1) (4 - r))
    (pow9 (if 91 ≤ v then pow9 (pencilCoord v i).2 3 else (pencilCoord v i).2) r)

def edgeAt (v i : ℕ) : Fin 910 :=
  ⟨localEdge v i % 910, Nat.mod_lt _ (by norm_num)⟩

def quarticSystem : Submodule (GaloisField 3 2) (Fin 910 → GaloisField 3 2) where
  carrier := {z | ∀ v : Fin 182, ∃ y : Fin 5 → GaloisField 3 2, ∀ i : Fin 10,
    z (edgeAt v i) = ∑ r : Fin 5, galoisElement (quarticEntry v i r) * y r}
  add_mem' := by
    intro z z' hz hz' v
    obtain ⟨y, hy⟩ := hz v
    obtain ⟨y', hy'⟩ := hz' v
    refine ⟨y + y', fun i => ?_⟩
    simp only [Pi.add_apply, hy i, hy' i, mul_add, Finset.sum_add_distrib]
  zero_mem' := fun _ => ⟨0, fun _ => by simp⟩
  smul_mem' := by
    intro c z hz v
    obtain ⟨y, hy⟩ := hz v
    refine ⟨c • y, fun i => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hy i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

def relationSystem : Submodule (GaloisField 3 2) (Fin 910 → GaloisField 3 2) where
  carrier := {z | ∀ (v : Fin 182) (r : Fin 5),
    z (edgeAt v (5 + r)) = ∑ s : Fin 5, galoisElement (lambdaEntry v r s) * z (edgeAt v s)}
  add_mem' := by
    intro z z' hz hz' v r
    simp only [Pi.add_apply, hz v r, hz' v r, mul_add, Finset.sum_add_distrib]
  zero_mem' := fun _ _ => by simp
  smul_mem' := by
    intro c z hz v r
    simp only [Pi.smul_apply, smul_eq_mul, hz v r, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring

def phiAt (v i r : ℕ) : ℕ := (phiTable.getD v []).getD (5 * i + r) 0

def pivotInvAt (v s j : ℕ) : ℕ := (pivotInvTable.getD v []).getD (5 * s + j) 0

def positionAt (v j : ℕ) : ℕ := (positionTable.getD v []).getD j 0

def leftInvAt (v r j : ℕ) : ℕ := (leftInvTable.getD v []).getD (5 * r + j) 0

def coeffAt (q m : ℕ) : ℕ := (coeffTable.getD q []).getD m 0

def stageAt (q : ℕ) : ℕ := stageTable.getD q 0

def ownerAt (q : ℕ) : ℕ := ownerTable.getD q 0

def ownerPosAt (q : ℕ) : ℕ := ownerPosTable.getD q 0

def paramAt (k : ℕ) : ℕ := paramTable.getD k 0

def consVertexAt (c : ℕ) : ℕ := consistencyVertexTable.getD c 0

def consPosAt (c : ℕ) : ℕ := consistencyPosTable.getD c 0

def consInvAt (a c : ℕ) : ℕ := (consistencyInvTable.getD a []).getD c 0

def derivedAt (v i m : ℕ) : ℕ :=
  sumN 5 fun r => mul9 (phiAt v i r)
    (sumN 5 fun j => mul9 (leftInvAt v r j) (coeffAt (localEdge v (positionAt v j)) m))

def consRow (c b : ℕ) : ℕ :=
  add9 (coeffAt (localEdge (consVertexAt c) (consPosAt c)) b)
    (mul9 2 (derivedAt (consVertexAt c) (consPosAt c) b))

def quarticCheck : Bool :=
  (List.range 182).all fun v => (List.range 10).all fun i => (List.range 5).all fun r =>
    quarticEntry v i r == phiAt v i r

def pencilCheck : Bool :=
  (List.range 182).all fun v => (List.range 10).all fun i =>
    lin9 (pencilCoord v i).1 (pencilCoord v i).2 (neighborTriple v 0) (neighborTriple v 1) ==
      neighborTriple v i

def pivotCheck : Bool :=
  (List.range 182).all fun v =>
    ((List.range 10).all fun i => (List.range 5).all fun j =>
      sumN 5 (fun s => mul9 (phiAt v i s) (pivotInvAt v s j)) ==
        if i < 5 then (if i = j then 1 else 0) else lambdaEntry v (i - 5) j) &&
    ((List.range 5).all fun r => (List.range 5).all fun s =>
      phiAt v (5 + r) s == sumN 5 (fun t => mul9 (lambdaEntry v r t) (phiAt v t s)))

def zeroAboveCheck (a b : ℕ) : Bool :=
  (List.range' a b).all fun p => (List.range 910).all fun q =>
    decide (q ≤ sessionIncidences.getD p 0) || witnessDigit q p == 0

def leftInvCheck : Bool :=
  (List.range 182).all fun v =>
    ((List.range 5).all fun j => decide (positionAt v j < 10)) &&
    ((List.range 5).all fun r => (List.range 5).all fun r' =>
      sumN 5 (fun j => mul9 (leftInvAt v r j) (phiAt v (positionAt v j) r')) ==
        if r = r' then 1 else 0)

def stageOk (q : ℕ) : Bool :=
  if stageAt q = 0 then
    (decide (q ∈ sessionIncidences) && (List.range 18).all fun m => coeffAt q m == 0) ||
      (List.range 18).any fun k => paramAt k == q &&
        (List.range 18).all fun m => coeffAt q m == if k = m then 1 else 0
  else
    decide (ownerAt q < 182) && decide (ownerPosAt q < 10) &&
      localEdge (ownerAt q) (ownerPosAt q) == q &&
      ((List.range 5).all fun j =>
        decide (stageAt (localEdge (ownerAt q) (positionAt (ownerAt q) j)) < stageAt q)) &&
      (List.range 18).all fun m => coeffAt q m == derivedAt (ownerAt q) (ownerPosAt q) m

def stageCheck (a b : ℕ) : Bool :=
  (List.range' a b).all stageOk

def consCheck : Bool :=
  ((List.range 18).all fun c => decide (consVertexAt c < 182) && decide (consPosAt c < 10)) &&
    (List.range 18).all fun a => (List.range 18).all fun b =>
      sumN 18 (fun c => mul9 (consInvAt a c) (consRow c b)) == if a = b then 1 else 0

theorem quarticCheck_eq : quarticCheck = true := by
  simp only [quarticCheck, quarticEntry, pencilCoord, neighborTriple, incidences_eq]
  decide +kernel

theorem pencilCheck_eq : pencilCheck = true := by
  simp only [pencilCheck, pencilCoord, neighborTriple, incidences_eq]
  decide +kernel

theorem pivotCheck_eq : pivotCheck = true := by
  decide +kernel

theorem zeroAboveCheck_0 : zeroAboveCheck 0 42 = true := by
  decide +kernel

theorem zeroAboveCheck_1 : zeroAboveCheck 42 42 = true := by
  decide +kernel

theorem zeroAboveCheck_2 : zeroAboveCheck 84 42 = true := by
  decide +kernel

theorem zeroAboveCheck_3 : zeroAboveCheck 126 40 = true := by
  decide +kernel

theorem leftInvCheck_eq : leftInvCheck = true := by
  decide +kernel

theorem stageCheck_0 : stageCheck 0 130 = true := by
  decide +kernel

theorem stageCheck_1 : stageCheck 130 130 = true := by
  decide +kernel

theorem stageCheck_2 : stageCheck 260 130 = true := by
  decide +kernel

theorem stageCheck_3 : stageCheck 390 130 = true := by
  decide +kernel

theorem stageCheck_4 : stageCheck 520 130 = true := by
  decide +kernel

theorem stageCheck_5 : stageCheck 650 130 = true := by
  decide +kernel

theorem stageCheck_6 : stageCheck 780 130 = true := by
  decide +kernel

theorem consCheck_eq : consCheck = true := by
  decide +kernel

end P0036Incidence
