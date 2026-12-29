module

public import B0098

public section

namespace P0009Marginal

open Matrix B0098 B0098.Statements
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem lamMax_mono {ω ω' : Matrix ι ι ℂ} (hω : ω.PosSemidef) (hω' : ω'.PosSemidef)
    (hle : (ω - ω').PosSemidef) : lamMax ω' ≤ lamMax ω := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [lamMax_eq hω'.1, lamMax_eq hω.1, Real.iSup_of_isEmpty, Real.iSup_of_isEmpty]
  · have h := ((lamMax_le_iff hω.1 _).mp le_rfl).add hle
    rw [sub_add_sub_cancel] at h
    exact (lamMax_le_iff hω'.1 _).mpr h

theorem sum_max_eigenvalues_mono {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (B - A).PosSemidef) :
    ∑ k, max (hA.eigenvalues k) 0 ≤ ∑ k, max (hB.eigenvalues k) 0 := by
  have hQ : (hA.cfc fun x => if 0 < x then (1 : ℝ) else 0).PosSemidef :=
    posSemidef_cfc hA fun _ => by split_ifs <;> norm_num
  have hQ1 : (1 - hA.cfc fun x => if 0 < x then (1 : ℝ) else 0).PosSemidef := by
    have h := posSemidef_cfc_sub hA (f := fun x => if 0 < x then (1 : ℝ) else 0)
      (g := fun _ => 1) fun _ => by split_ifs <;> norm_num
    rwa [cfc_const_one] at h
  have e : (hA.cfc fun x => if 0 < x then (1 : ℝ) else 0) * A = hA.cfc fun x => max x 0 := by
    calc (hA.cfc fun x => if 0 < x then (1 : ℝ) else 0) * A =
          (hA.cfc fun x => if 0 < x then (1 : ℝ) else 0) * hA.cfc (fun x => x) := by
          rw [cfc_id_eq]
      _ = hA.cfc (fun x => (if 0 < x then (1 : ℝ) else 0) * x) := cfc_mul_cfc hA _ _
      _ = hA.cfc fun x => max x 0 := by
          congr 1
          funext x
          split_ifs with h
          · rw [one_mul, max_eq_left h.le]
          · rw [zero_mul, max_eq_right (not_lt.mp h)]
  have hQA : ((hA.cfc fun x => if 0 < x then (1 : ℝ) else 0) * A).trace.re =
      ∑ k, max (hA.eigenvalues k) 0 := by
    rw [e, ← sum_eigenvalues_eq_re_trace]
  have h1 := re_trace_mul_nonneg hQ hAB
  have h2 := re_trace_mul_le_sum_max hB hQ hQ1
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at h1
  linarith

omit [Fintype ι] in
theorem isHermitian_sub_smul_one {ω : Matrix ι ι ℂ} (hω : ω.IsHermitian) (a : ℝ) :
    (ω - a • (1 : Matrix ι ι ℂ)).IsHermitian :=
  hω.sub (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])

theorem pos_part_trace_mono {ω ω' : Matrix ι ι ℂ} (hω : ω.IsHermitian) (hω' : ω'.IsHermitian)
    (hle : (ω - ω').PosSemidef) (a : ℝ) :
    ∑ k, max ((isHermitian_sub_smul_one hω' a).eigenvalues k) 0 ≤
      ∑ k, max ((isHermitian_sub_smul_one hω a).eigenvalues k) 0 :=
  sum_max_eigenvalues_mono _ _ (by rw [sub_sub_sub_cancel_right]; exact hle)

theorem cfc_clip_commute {ω : Matrix ι ι ℂ} (hω : ω.PosSemidef) (a : ℝ) :
    hω.1.cfc (clip a) * ω = ω * hω.1.cfc (clip a) := by
  calc hω.1.cfc (clip a) * ω = hω.1.cfc (clip a) * hω.1.cfc (fun x => x) := by
        rw [cfc_id_eq]
    _ = hω.1.cfc (fun x => clip a x * x) := cfc_mul_cfc _ _ _
    _ = hω.1.cfc (fun x => x * clip a x) := by
        congr 1
        funext x
        ring
    _ = hω.1.cfc (fun x => x) * hω.1.cfc (clip a) := (cfc_mul_cfc _ _ _).symm
    _ = ω * hω.1.cfc (clip a) := by rw [cfc_id_eq]

theorem clip_trace_loss {ω : Matrix ι ι ℂ} (hω : ω.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    (ω - hω.1.cfc (clip a) * ω * (hω.1.cfc (clip a))ᴴ).trace.re =
      ∑ k, max (hω.1.eigenvalues k - a) 0 := by
  rw [cfc_clip_mul_mul hω ha]
  have e : ω - hω.1.cfc (fun x => min x a) = hω.1.cfc (fun x => max (x - a) 0) := by
    calc ω - hω.1.cfc (fun x => min x a) =
          hω.1.cfc (fun x => x) - hω.1.cfc (fun x => min x a) := by rw [cfc_id_eq]
      _ = hω.1.cfc (fun x => x - min x a) := (B0098.cfc_sub hω.1 _ _).symm
      _ = hω.1.cfc (fun x => max (x - a) 0) := by
          congr 1
          funext x
          rcases le_total x a with h | h
          · rw [min_eq_left h, sub_self, max_eq_right (by linarith)]
          · rw [min_eq_right h, max_eq_left (by linarith)]
  rw [e, ← sum_eigenvalues_eq_re_trace]

end P0009Marginal
