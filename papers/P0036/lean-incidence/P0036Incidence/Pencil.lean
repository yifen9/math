module

public import P0036Incidence.Pivot

@[expose] public section

namespace P0036Incidence

open B0073 B0073.BravermanHe B0143 B0143.BravermanHe Module

def minor9 (u w : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (add9 (mul9 u.2.1 w.2.2) (mul9 2 (mul9 u.2.2 w.2.1)),
   add9 (mul9 u.2.2 w.1) (mul9 2 (mul9 u.1 w.2.2)),
   add9 (mul9 u.1 w.2.1) (mul9 2 (mul9 u.2.1 w.1)))

def ownTriple (v : ℕ) : ℕ × ℕ × ℕ := points.getD (v % 91) (0, 0, 0)

def independenceCheck : Bool :=
  (List.range 182).all fun v =>
    (minor9 (neighborTriple v 0) (neighborTriple v 1)).1 != 0 ||
    (minor9 (neighborTriple v 0) (neighborTriple v 1)).2.1 != 0 ||
    (minor9 (neighborTriple v 0) (neighborTriple v 1)).2.2 != 0

def planeCheck : Bool :=
  (List.range 182).all fun v =>
    ((List.range 10).all fun i => dot9 (ownTriple v) (neighborTriple v i) == 0) &&
    decide ((ownTriple v).1 < 9) && decide ((ownTriple v).2.1 < 9) &&
    decide ((ownTriple v).2.2 < 9) &&
    ((ownTriple v).1 != 0 || (ownTriple v).2.1 != 0 || (ownTriple v).2.2 != 0)

theorem independenceCheck_eq : independenceCheck = true := by
  simp only [independenceCheck, neighborTriple, incidences_eq]
  decide +kernel

theorem planeCheck_eq : planeCheck = true := by
  simp only [planeCheck, neighborTriple, incidences_eq]
  decide +kernel

noncomputable def tripleVector (t : ℕ × ℕ × ℕ) : Fin 3 → GaloisField 3 2 :=
  ![galoisElement t.1, galoisElement t.2.1, galoisElement t.2.2]

noncomputable def dotWith (p : Fin 3 → GaloisField 3 2) :
    (Fin 3 → GaloisField 3 2) →ₗ[GaloisField 3 2] GaloisField 3 2 where
  toFun x := p 0 * x 0 + p 1 * x 1 + p 2 * x 2
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem add9_lt (x y : ℕ) : add9 x y < 9 := by
  unfold add9
  omega

theorem galoisElement_ne_zero {x : ℕ} (hx : x < 9) (h0 : x ≠ 0) : galoisElement x ≠ 0 := by
  intro h
  have ha : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hb : x / 3 < 3 := by omega
  have hab : x % 3 + x / 3 ≠ 0 := by omega
  unfold galoisElement at h
  generalize x % 3 = a at h ha hab
  generalize x / 3 = b at h hb hab
  have h2 : ((a ^ 2 + b ^ 2 : ℕ) : GaloisField 3 2) = 0 := by
    push_cast
    linear_combination ((a : GaloisField 3 2) - (b : GaloisField 3 2) * sqrtNegOne) * h +
      (b : GaloisField 3 2) ^ 2 * sqrtNegOne_mul_self
  rw [CharP.cast_eq_zero_iff (GaloisField 3 2) 3] at h2
  interval_cases a <;> interval_cases b <;> revert hab h2 <;> decide

theorem galoisElement_minor (x y z w : ℕ) :
    galoisElement (add9 (mul9 x y) (mul9 2 (mul9 z w))) =
      galoisElement x * galoisElement y - galoisElement z * galoisElement w := by
  rw [galoisElement_add9, galoisElement_mul_two, galoisElement_mul9, galoisElement_mul9]
  ring

theorem pair_independent {F : Type*} [Field F] (a0 a1 a2 b0 b1 b2 : F)
    (h : a1 * b2 - a2 * b1 ≠ 0 ∨ a2 * b0 - a0 * b2 ≠ 0 ∨ a0 * b1 - a1 * b0 ≠ 0) :
    LinearIndependent F ![![a0, a1, a2], ![b0, b1, b2]] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e0 : s * a0 + t * b0 = 0 := by simpa using congrFun hst 0
  have e1 : s * a1 + t * b1 = 0 := by simpa using congrFun hst 1
  have e2 : s * a2 + t * b2 = 0 := by simpa using congrFun hst 2
  rcases h with h | h | h
  · exact ⟨(mul_eq_zero.mp (by linear_combination b2 * e1 - b1 * e2 :
        s * (a1 * b2 - a2 * b1) = 0)).resolve_right h,
      (mul_eq_zero.mp (by linear_combination a1 * e2 - a2 * e1 :
        t * (a1 * b2 - a2 * b1) = 0)).resolve_right h⟩
  · exact ⟨(mul_eq_zero.mp (by linear_combination b0 * e2 - b2 * e0 :
        s * (a2 * b0 - a0 * b2) = 0)).resolve_right h,
      (mul_eq_zero.mp (by linear_combination a2 * e0 - a0 * e2 :
        t * (a2 * b0 - a0 * b2) = 0)).resolve_right h⟩
  · exact ⟨(mul_eq_zero.mp (by linear_combination b1 * e0 - b0 * e1 :
        s * (a0 * b1 - a1 * b0) = 0)).resolve_right h,
      (mul_eq_zero.mp (by linear_combination a0 * e1 - a1 * e0 :
        t * (a0 * b1 - a1 * b0) = 0)).resolve_right h⟩

theorem tripleVector_lin9 (l m : ℕ) (u w : ℕ × ℕ × ℕ) :
    tripleVector (lin9 l m u w) =
      galoisElement l • tripleVector u + galoisElement m • tripleVector w := by
  funext k
  fin_cases k <;> simp [tripleVector, lin9, galoisElement_add9, galoisElement_mul9]

theorem cor_pencil_basis (v : Fin 182) :
    LinearIndependent (GaloisField 3 2)
        ![tripleVector (neighborTriple v 0), tripleVector (neighborTriple v 1)] ∧
      ∀ i : Fin 10, tripleVector (neighborTriple v i) ∈
        Submodule.span (GaloisField 3 2)
          {tripleVector (neighborTriple v 0), tripleVector (neighborTriple v 1)} := by
  constructor
  · have h := independenceCheck_eq
    simp only [independenceCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, or_assoc,
      bne_iff_ne, ne_eq] at h
    refine pair_independent _ _ _ _ _ _ ?_
    rcases h v v.isLt with h | h | h
    · left
      have := galoisElement_ne_zero
        (x := (minor9 (neighborTriple v 0) (neighborTriple v 1)).1) (add9_lt _ _) h
      simp only [minor9] at this
      rw [galoisElement_minor] at this
      exact this
    · right; left
      have := galoisElement_ne_zero
        (x := (minor9 (neighborTriple v 0) (neighborTriple v 1)).2.1) (add9_lt _ _) h
      simp only [minor9] at this
      rw [galoisElement_minor] at this
      exact this
    · right; right
      have := galoisElement_ne_zero
        (x := (minor9 (neighborTriple v 0) (neighborTriple v 1)).2.2) (add9_lt _ _) h
      simp only [minor9] at this
      rw [galoisElement_minor] at this
      exact this
  · intro i
    rw [Submodule.mem_span_pair]
    refine ⟨galoisElement (pencilCoord v i).1, galoisElement (pencilCoord v i).2, ?_⟩
    rw [← tripleVector_lin9, pencil_fact v.isLt i.isLt]

theorem mem_ker_dotWith (v : Fin 182) (i : Fin 10) :
    tripleVector (neighborTriple v i) ∈ LinearMap.ker (dotWith (tripleVector (ownTriple v))) := by
  have h := planeCheck_eq
  simp only [planeCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  have h0 := congrArg galoisElement ((h v v.isLt).1.1.1.1 i i.isLt)
  rw [LinearMap.mem_ker]
  simpa [dot9, galoisElement_add9, galoisElement_mul9, galoisElement_zero, dotWith,
    tripleVector] using h0

theorem dotWith_ne_zero (v : Fin 182) : dotWith (tripleVector (ownTriple v)) ≠ 0 := by
  have h := planeCheck_eq
  simp only [planeCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    or_assoc, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, hnz⟩ := h v v.isLt
  intro hf
  rcases hnz with hn | hn | hn
  · apply galoisElement_ne_zero h1 hn
    have := LinearMap.congr_fun hf ![1, 0, 0]
    simpa [dotWith, tripleVector] using this
  · apply galoisElement_ne_zero h2 hn
    have := LinearMap.congr_fun hf ![0, 1, 0]
    simpa [dotWith, tripleVector] using this
  · apply galoisElement_ne_zero h3 hn
    have := LinearMap.congr_fun hf ![0, 0, 1]
    simpa [dotWith, tripleVector] using this

theorem cor_pencil_plane (v : Fin 182) :
    Submodule.span (GaloisField 3 2)
        {tripleVector (neighborTriple v 0), tripleVector (neighborTriple v 1)} =
      LinearMap.ker (dotWith (tripleVector (ownTriple v))) := by
  have hle : Submodule.span (GaloisField 3 2)
      {tripleVector (neighborTriple v 0), tripleVector (neighborTriple v 1)} ≤
      LinearMap.ker (dotWith (tripleVector (ownTriple v))) := by
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact mem_ker_dotWith v 0
    · exact mem_ker_dotWith v 1
  have hspan := finrank_span_eq_card (cor_pencil_basis v).1
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at hspan
  have hr := LinearMap.finrank_range_add_finrank_ker (dotWith (tripleVector (ownTriple v)))
  rw [Module.finrank_fin_fun] at hr
  have hrange : finrank (GaloisField 3 2)
      (LinearMap.range (dotWith (tripleVector (ownTriple v)))) = 1 := by
    apply le_antisymm
    · exact (Submodule.finrank_le _).trans (Module.finrank_self (R := GaloisField 3 2)).le
    · rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      exact dotWith_ne_zero v
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

end P0036Incidence
