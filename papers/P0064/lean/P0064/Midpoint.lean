module

public import P0064.Theorems

@[expose] public section

noncomputable section

namespace P0064

open B0184 Finset Real

variable {A B : Type} [Fintype A] [Fintype B]

def leftRecord (P : Table A B) (hP : IsLaw P) : Extension P :=
  Extension.ofRecords P P hP Prod.fst Prod.snd Prod.fst (fun _ => ()) (law_pair_self P)

def rightRecord (P : Table A B) (hP : IsLaw P) : Extension P :=
  Extension.ofRecords P P hP Prod.fst Prod.snd (fun _ => ()) Prod.snd (law_pair_self P)

theorem left_values (P : Table A B) (hP : IsLaw P) :
    condMutualInfo P Prod.fst Prod.snd (fun i : A × B => code i.1) = 0 ∧
      condMutualInfo P Prod.fst Prod.snd (fun _ : A × B => code ()) = M P ∧
      mutualInfo P (fun i : A × B => code i.1) (fun _ : A × B => code ()) = 0 :=
  ⟨condMutualInfo_eq_zero_of_left hP.1 Prod.fst Prod.snd (fun i : A × B => code i.1)
      fun _ _ h => code_injective h,
    condMutualInfo_const hP Prod.fst Prod.snd (code ()),
    mutualInfo_const_right hP (fun i : A × B => code i.1) (code ())⟩

theorem right_values (P : Table A B) (hP : IsLaw P) :
    condMutualInfo P Prod.fst Prod.snd (fun _ : A × B => code ()) = M P ∧
      condMutualInfo P Prod.fst Prod.snd (fun i : A × B => code i.2) = 0 ∧
      mutualInfo P (fun _ : A × B => code ()) (fun i : A × B => code i.2) = 0 :=
  ⟨condMutualInfo_const hP Prod.fst Prod.snd (code ()),
    condMutualInfo_eq_zero_of_right hP.1 Prod.fst Prod.snd (fun i : A × B => code i.2)
      fun _ _ h => code_injective h,
    mutualInfo_const_left hP (code ()) (fun i : A × B => code i.2)⟩

theorem leftRecord_triple (P : Table A B) (hP : IsLaw P) :
    ![0, M P, 0] ∈ ingletonTriples P := by
  refine ⟨leftRecord P hP, ?_⟩
  obtain ⟨h1, h2, h3⟩ := left_values P hP
  show ![condMutualInfo P Prod.fst Prod.snd (fun i : A × B => code i.1),
    condMutualInfo P Prod.fst Prod.snd (fun _ : A × B => code ()),
    mutualInfo P (fun i : A × B => code i.1) (fun _ : A × B => code ())] = ![0, M P, 0]
  rw [h1, h2, h3]

theorem rightRecord_triple (P : Table A B) (hP : IsLaw P) :
    ![M P, 0, 0] ∈ ingletonTriples P := by
  refine ⟨rightRecord P hP, ?_⟩
  obtain ⟨h1, h2, h3⟩ := right_values P hP
  show ![condMutualInfo P Prod.fst Prod.snd (fun _ : A × B => code ()),
    condMutualInfo P Prod.fst Prod.snd (fun i : A × B => code i.2),
    mutualInfo P (fun _ : A × B => code ()) (fun i : A × B => code i.2)] = ![M P, 0, 0]
  rw [h1, h2, h3]

theorem leftRecord_costT (P : Table A B) (hP : IsLaw P) : (leftRecord P hP).costT = M P := by
  obtain ⟨h1, h2, h3⟩ := left_values P hP
  show condMutualInfo P Prod.fst Prod.snd (fun i : A × B => code i.1) +
    condMutualInfo P Prod.fst Prod.snd (fun _ : A × B => code ()) +
    mutualInfo P (fun i : A × B => code i.1) (fun _ : A × B => code ()) = M P
  rw [h1, h2, h3, zero_add, add_zero]

theorem T_le_M (P : Table A B) (hP : IsLaw P) : T P ≤ M P :=
  (T_le (leftRecord P hP)).trans_eq (leftRecord_costT P hP)

theorem midpoint_eq (t : ℝ) :
    (![t / 2, t / 2, 0] : Point) = (1 / 2 : ℝ) • ![0, t, 0] + (1 / 2 : ℝ) • ![t, 0, 0] := by
  funext i
  fin_cases i <;> simp [div_eq_inv_mul]

theorem cor_midpoint (P : Table A B) (hP : IsLaw P) :
    ![0, M P, 0] ∈ ingletonTriples P ∧ ![M P, 0, 0] ∈ ingletonTriples P ∧
      ![M P / 2, M P / 2, 0] ∈ convexHull ℝ (ingletonRegion P) ∧
      T P ≤ M P / 2 + M P / 2 + 0 := by
  have h1 := leftRecord_triple P hP
  have h2 := rightRecord_triple P hP
  refine ⟨h1, h2, ?_, by linarith [T_le_M P hP]⟩
  rw [midpoint_eq]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (subset_closure h1))
    (subset_convexHull ℝ _ (subset_closure h2)) (by norm_num) (by norm_num) (by norm_num)

theorem cor_endpoint (P : Table A B) (hP : IsLaw P) (h : M P = 0) :
    E P = 0 ∧ T P = 0 ∧ Tinf P = 0 := by
  have hE := E_le_M hP
  have hT := T_le_M P hP
  have hI := Tinf_le_T P
  refine ⟨le_antisymm (by linarith) (E_nonneg P), le_antisymm (by linarith) (T_nonneg P),
    le_antisymm (by linarith) (Tinf_nonneg P)⟩

theorem T_power_zero {P : Table A B} (hP : IsLaw P) : T (power P 0) = 0 :=
  le_antisymm ((T_le_M _ (isLaw_power hP 0)).trans_eq (M_power_zero hP)) (T_nonneg _)

theorem cor_power_point_outside :
    let n : ℕ := 2 ^ 400; let ε : ℝ := 1 / (400 * (n : ℝ))
    ∃ r : Extension (power (erasure ε) n),
      (r.costT / n < T (erasure ε)) ∧
      ((n : ℝ)⁻¹ • ![condMutualInfo r.μ r.X r.Y r.C, condMutualInfo r.μ r.X r.Y r.D,
          mutualInfo r.μ r.C r.D])
        ∉ closure (convexHull ℝ (ingletonRegion (erasure ε))) := by
  intro n ε
  have hfc := B0184.R0482.1
  obtain ⟨-, -, h3, -⟩ := hfc
  have h3' : T (power (erasure ε) n) < (n : ℝ) * T (erasure ε) := h3
  have hε0 : 0 ≤ ε := by
    show 0 ≤ 1 / (400 * ((2 ^ 400 : ℕ) : ℝ))
    positivity
  have hε1 : ε ≤ 1 := by
    show 1 / (400 * ((2 ^ 400 : ℕ) : ℝ)) ≤ 1
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ ((2 ^ 400 : ℕ) : ℝ) :=
      Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (by positivity))
    linarith
  have : Nonempty (Extension (power (erasure ε) n)) :=
    nonempty_extension (isLaw_power (isLaw_erasure hε0 hε1) n)
  obtain ⟨r, hr⟩ := exists_costT_lt (P := power (erasure ε) n) (sub_pos.2 h3')
  have hn : (0 : ℝ) < n := by
    show (0 : ℝ) < ((2 ^ 400 : ℕ) : ℝ)
    positivity
  have hlt : r.costT / n < T (erasure ε) := by
    rw [div_lt_iff₀ hn]
    linarith
  refine ⟨r, hlt, fun hmem => ?_⟩
  have h := (closure_convexHull_subset (erasure ε) hmem).1
  change T (erasure ε) ≤ (n : ℝ)⁻¹ * condMutualInfo r.μ r.X r.Y r.C +
    (n : ℝ)⁻¹ * condMutualInfo r.μ r.X r.Y r.D + (n : ℝ)⁻¹ * mutualInfo r.μ r.C r.D at h
  have hs : (n : ℝ)⁻¹ * condMutualInfo r.μ r.X r.Y r.C +
      (n : ℝ)⁻¹ * condMutualInfo r.μ r.X r.Y r.D + (n : ℝ)⁻¹ * mutualInfo r.μ r.C r.D =
      r.costT / n := by
    rw [Extension.costT]
    ring
  linarith

end P0064
