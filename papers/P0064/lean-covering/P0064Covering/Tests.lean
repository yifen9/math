module

public import P0064Covering.Theorems

@[expose] public section

noncomputable section

namespace P0064Covering

open B0184 B0185

open Finset Real Classical

def restrictGrid {A B : Type} {j k : ℕ} (h : j ≤ k) (g : Grid A B k) : Grid A B j :=
  fun a b => g (Fin.castLE h a) (Fin.castLE h b)

variable {A B : Type} [Fintype A] [Fintype B]

theorem cor_linear_tests_fail {P : Table A B} (hP : IsLaw P) (hT : 0 < T P) :
    ∃ N : ℕ, ∀ k : ℕ, N < k → ¬ LinearTestsFeasible P k := by
  obtain ⟨-, -, -, h, -⟩ := thm_covering_criterion P hP
  by_contra hc
  push Not at hc
  exact hT.ne' (h.mpr hc)

theorem cor_linear_pass_bound {P : Table A B} (hP : IsLaw P) {k : ℕ} (hk : 0 < k)
    (h : LinearTestsFeasible P k) :
    T P ≤ 2 * entropyModulus (cellCount P) (2 * √((cellCount P : ℝ) * (26 / k))) := by
  obtain ⟨a, -, ha⟩ := linear_array hP hk h
  obtain ⟨r, -, -, -, -, -, hr⟩ := extension_of_discrepancy hP hk a ha
  exact (T_le r).trans hr

theorem cor_zero_uniform_records {P : Table A B} (hP : IsLaw P) (hT : T P = 0) {k : ℕ}
    (hk : 0 < k) :
    ∃ r : Extension P, mutualInfo r.μ r.C r.D = 0 ∧ r.cardC ≤ k ∧ r.cardD ≤ k ∧
      HasUniformLaw r.μ r.C k ∧ HasUniformLaw r.μ r.D k ∧
      r.costT ≤ 2 * entropyModulus (cellCount P) (4 * √((cellCount P : ℝ) / k)) := by
  obtain ⟨a, -, ha⟩ := sharpArrayTests_of_zero hP hT k hk
  obtain ⟨r, h1, h2, h3, h4, h5, h6⟩ := extension_of_discrepancy hP hk a ha
  have hs : 2 * √((cellCount P : ℝ) * (4 / k)) = 4 * √((cellCount P : ℝ) / k) := by
    rw [show (cellCount P : ℝ) * (4 / k) = 2 ^ 2 * ((cellCount P : ℝ) / k) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  exact ⟨r, h1, h2, h3, h4, h5, h6.trans_eq (by rw [hs])⟩

theorem cor_linear_tests_restrict {P : Table A B} {j k : ℕ} (hjk : j ≤ k)
    (h : LinearTestsFeasible P k) : LinearTestsFeasible P j := by
  obtain ⟨w, hw, hsupp, hentry, hpair, hrow, hcol⟩ := h
  have hinj : Function.Injective (Fin.castLE hjk) := Fin.castLE_injective hjk
  refine ⟨law w (restrictGrid hjk), isLaw_law hw _, fun g hg => ?_, fun a b z => ?_,
    fun a b c d z z' hac hbd => ?_, fun i => ?_, fun i => ?_⟩
  · rw [law_eq_sum_pos hw.1] at hg
    obtain ⟨g₀, hg₀, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg.ne'
    have hg₁ : g₀ ∈ univ.filter (fun ω => restrictGrid hjk ω = g ∧ 0 < w ω) := by
      convert hg₀
    obtain ⟨rfl, hpos⟩ := (Finset.mem_filter.mp hg₁).2
    exact fun a b => hsupp g₀ hpos (Fin.castLE hjk a) (Fin.castLE hjk b)
  · rw [prob_law hw]
    exact hentry (Fin.castLE hjk a) (Fin.castLE hjk b) z
  · rw [prob_law hw]
    exact hpair (Fin.castLE hjk a) (Fin.castLE hjk b) (Fin.castLE hjk c) (Fin.castLE hjk d)
      z z' (hinj.ne hac) (hinj.ne hbd)
  · intro x y a b c d hab hac had hbc hbd hcd
    simp only [prob_law hw]
    exact hrow (Fin.castLE hjk i) x y (Fin.castLE hjk a) (Fin.castLE hjk b) (Fin.castLE hjk c)
      (Fin.castLE hjk d) (hinj.ne hab) (hinj.ne hac) (hinj.ne had) (hinj.ne hbc)
      (hinj.ne hbd) (hinj.ne hcd)
  · intro x y a b c d hab hac had hbc hbd hcd
    simp only [prob_law hw]
    exact hcol (Fin.castLE hjk i) x y (Fin.castLE hjk a) (Fin.castLE hjk b) (Fin.castLE hjk c)
      (Fin.castLE hjk d) (hinj.ne hab) (hinj.ne hac) (hinj.ne had) (hinj.ne hbc)
      (hinj.ne hbd) (hinj.ne hcd)

theorem cor_component_witness {P : Table A B} (hP : IsLaw P) :
    UniformUncertaintyGap P ↔
      ∃ j ∈ components P, ∃ k : ℕ, 4 ≤ k ∧ ¬ LinearTestsFeasible (componentLaw P j) k := by
  obtain ⟨-, -, -, -, -, h, -⟩ := thm_component_criterion P hP
  rw [uniform_gap_iff_strict hP]
  constructor
  · intro hlt
    by_contra hc
    push Not at hc
    exact hlt.ne' (h.mpr hc)
  · rintro ⟨j, hj, k, hk, hf⟩
    exact lt_of_le_of_ne (M_le_E_add_T hP) fun he => hf (h.mp he.symm j hj k hk)

theorem cor_component_minimum {P : Table A B} (hP : IsLaw P) :
    UniformUncertaintyGap P ↔ ∃ j ∈ components P, ∃ k : ℕ, 0 < k ∧
      ∃ a : Grid A B k, Supported (componentLaw P j) a ∧
        4 / (k : ℝ) < arrayDistance (componentLaw P j) a ∧
        ∀ a' : Grid A B k, Supported (componentLaw P j) a' →
          arrayDistance (componentLaw P j) a ≤ arrayDistance (componentLaw P j) a' := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := thm_component_criterion P hP
  rw [uniform_gap_iff_strict hP]
  constructor
  · intro hlt
    by_contra hc
    refine hlt.ne' (h.mpr fun j hj k hk => ?_)
    by_contra hn
    obtain ⟨z, hz⟩ := exists_pos_of_isLaw (component_isLaw hP hj)
    obtain ⟨a, ha, hmin⟩ := (univ.filter fun a : Grid A B k =>
      Supported (componentLaw P j) a).exists_min_image (arrayDistance (componentLaw P j))
      ⟨fun _ _ => z, mem_filter.mpr ⟨mem_univ _, fun _ _ => hz⟩⟩
    refine hc ⟨j, hj, k, hk, a, (mem_filter.mp ha).2, ?_, fun a' ha' =>
      hmin a' (mem_filter.mpr ⟨mem_univ _, ha'⟩)⟩
    exact not_le.mp fun hle => hn ⟨a, (mem_filter.mp ha).2, hle⟩
  · rintro ⟨j, hj, k, hk, a, -, hlt, hmin⟩
    refine lt_of_le_of_ne (M_le_E_add_T hP) fun he => ?_
    obtain ⟨a', ha', hle⟩ := h.mp he.symm j hj k hk
    linarith [hmin a' ha']

end P0064Covering
