module

public import P0051.Optima
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace P0051

open B0162 B0162.Statements Finset Filter Topology

noncomputable section

theorem cor_isBroadcast_iff {I J W : Type*} [Fintype J] (A : PartialMatrix (ZMod 2) I J)
    (w : (J → ZMod 2) → W) :
    IsBroadcast A w ↔
      ∀ x y, (SimpleGraph.addCayley (generatingSet A)).Adj x y → w x ≠ w y := by
  constructor
  · intro hw x y hadj hxy
    obtain ⟨i, hz, h1⟩ := (adj_iff A x y).1 hadj
    have := hw i x y hxy fun j hj => zmod_two_eq_of_add_eq_zero (hz j hj)
    rw [Matrix.mulVec_add, Pi.add_apply, this, CharTwo.add_self_eq_zero] at h1
    exact zero_ne_one h1
  · intro hw i x y hxy hstar
    by_contra hne
    refine hw x y ((adj_iff A x y).2 ⟨i, fun j hj => ?_, ?_⟩) hxy
    · simp [hstar j hj, CharTwo.add_self_eq_zero]
    · rw [Matrix.mulVec_add, Pi.add_apply]
      exact zmod_two_add_eq_one_of_ne hne

theorem exists_isBroadcast_of_colorable {I J : Type*} [Fintype J]
    (A : PartialMatrix (ZMod 2) I J) {k : ℕ}
    (h : (SimpleGraph.addCayley (generatingSet A)).Colorable k) :
    ∃ w : (J → ZMod 2) → Fin k, IsBroadcast A w := by
  obtain ⟨C⟩ := h
  exact ⟨fun x => C x, (cor_isBroadcast_iff A _).2 fun x y hadj => C.valid hadj⟩

theorem exists_isBroadcast_bits_of_colorable {I J : Type*} [Fintype J]
    (A : PartialMatrix (ZMod 2) I J) {k : ℕ}
    (h : (SimpleGraph.addCayley (generatingSet A)).Colorable k) :
    ∃ w : (J → ZMod 2) → (Fin (Nat.clog 2 k) → ZMod 2), IsBroadcast A w := by
  obtain ⟨w, hw⟩ := exists_isBroadcast_of_colorable A h
  have hcard : Fintype.card (Fin k) ≤ Fintype.card (Fin (Nat.clog 2 k) → ZMod 2) := by
    simpa using Nat.le_pow_clog (by norm_num : 1 < 2) k
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun x => e (w x), (cor_isBroadcast_iff A _).2 fun x y hadj hxy => ?_⟩
  exact (cor_isBroadcast_iff A w).1 hw x y hadj (e.injective hxy)

theorem cor_face_messages (t : ℕ) (ht : 3 ≤ t)
    (hsq : 2 * (t + 1 : ℝ) ≤ Real.sqrt ((t ^ 3 : ℕ) : ℝ)) :
    (∃ w : (FaceCol (t ^ 3) t → ZMod 2) → Fin (6 * t ^ 3),
      IsBroadcast (faceMatrix (t ^ 3) t) w) ∧
    (∃ w : (FaceCol (t ^ 3) t → ZMod 2) → (Fin (Nat.clog 2 (6 * t ^ 3)) → ZMod 2),
      IsBroadcast (faceMatrix (t ^ 3) t) w) ∧
    ∀ (k : ℕ) (w : (FaceCol (t ^ 3) t → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)),
      IsBroadcast (faceMatrix (t ^ 3) t) w → t + 4 ≤ 2 * k := by
  have htN : t + 1 ≤ t ^ 3 := by have := nine_mul_le_cube ht; omega
  obtain ⟨-, hlow, -, -, hcol, hlin⟩ := thm_faces.1 (t ^ 3) t (by omega) htN
  have hc := hcol hsq
  exact ⟨exists_isBroadcast_of_colorable _ hc, exists_isBroadcast_bits_of_colorable _ hc,
    fun k w hw => by have := hlin k w hw; omega⟩

theorem le_two_pow_self (t : ℕ) : t ≤ 2 ^ t := by
  induction t with
  | zero => simp
  | succ k ih =>
    have := pow_pos (by norm_num : 0 < 2) k
    rw [pow_succ]
    omega

theorem pow_self_le_card_faceCol {t : ℕ} (ht : 3 ≤ t) :
    t ^ t ≤ Fintype.card (FaceCol (t ^ 3) t) := by
  have htN : t + 1 ≤ t ^ 3 := by have := nine_mul_le_cube ht; omega
  rw [(thm_faces.1 (t ^ 3) t (by omega) htN).1]
  have hb : t ^ 2 ≤ t ^ 3 - 1 + 1 - t := by
    have h3u : 3 * t ^ 2 ≤ t * t ^ 2 := Nat.mul_le_mul_right _ ht
    have htu : t ≤ t ^ 2 := by nlinarith
    have hu : t ^ 3 = t * t ^ 2 := by ring
    omega
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (t ^ 3 - 1) t
  have h2 := (Nat.pow_le_pow_left hb t).trans (Nat.pow_sub_le_descFactorial (t ^ 3 - 1) t)
  have h3 := Nat.factorial_le_pow t
  have h4 : (t ^ 2) ^ t = t ^ t * t ^ t := by rw [← pow_mul, two_mul, pow_add]
  have h5 : t ^ t * t ^ t ≤ t ^ t * (t ^ 3 - 1).choose t := by
    rw [← h4]
    exact h2.trans (h1.le.trans (Nat.mul_le_mul_right _ h3))
  have h6 := Nat.le_of_mul_le_mul_left h5 (pow_pos (by omega) t)
  have h7 : (t ^ 3 - 1).choose t ≤ ∑ j ∈ range (t + 1), (t ^ 3 - 1).choose j :=
    single_le_sum (f := fun j => (t ^ 3 - 1).choose j) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega))
  omega

theorem cor_face_order (t : ℕ) (ht : 3 ≤ t) :
    Real.logb 2 (Fintype.card (FaceCol (t ^ 3) t)) /
        Real.logb 2 (Real.logb 2 (Fintype.card (FaceCol (t ^ 3) t))) / 8 ≤
      (minRank (faceMatrix (t ^ 3) t) : ℝ) ∧
    (minRank (faceMatrix (t ^ 3) t) : ℝ) ≤
      8 * Real.logb 2 (Fintype.card (FaceCol (t ^ 3) t)) /
        Real.logb 2 (Real.logb 2 (Fintype.card (FaceCol (t ^ 3) t))) := by
  refine ⟨(thm_faces.2 t ht).1, ?_⟩
  have htN : t + 1 ≤ t ^ 3 := by have := nine_mul_le_cube ht; omega
  have hup := (thm_faces.1 (t ^ 3) t (by omega) htN).2.2.1
  have hn4 : (4 : ℝ) ≤ Fintype.card (FaceCol (t ^ 3) t) := by
    exact_mod_cast four_le_card_faceCol_cube ht
  have hnle : (Fintype.card (FaceCol (t ^ 3) t) : ℝ) ≤ (t : ℝ) ^ (4 * t) := by
    exact_mod_cast card_faceCol_cube_le ht
  have hnge : (t : ℝ) ^ t ≤ Fintype.card (FaceCol (t ^ 3) t) := by
    exact_mod_cast pow_self_le_card_faceCol ht
  set D := Real.logb 2 (Fintype.card (FaceCol (t ^ 3) t)) with hD
  have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hnpos : (0 : ℝ) < Fintype.card (FaceCol (t ^ 3) t) := by linarith
  have hlt : 0 < Real.logb 2 t := Real.logb_pos (by norm_num) (by linarith)
  have hDge : t * Real.logb 2 t ≤ D := by
    calc (t : ℝ) * Real.logb 2 t = Real.logb 2 ((t : ℝ) ^ t) := by rw [Real.logb_pow]
      _ ≤ D := Real.logb_le_logb_of_le (by norm_num) (by positivity) hnge
  have hDle : D ≤ 4 * t * Real.logb 2 t := by
    calc D ≤ Real.logb 2 ((t : ℝ) ^ (4 * t)) :=
          Real.logb_le_logb_of_le (by norm_num) hnpos hnle
      _ = 4 * t * Real.logb 2 t := by rw [Real.logb_pow]; push_cast; ring
  have hlogt : Real.logb 2 t ≤ t := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast]
    exact_mod_cast le_two_pow_self t
  have hD2 : 2 ≤ D := by
    rw [hD, Real.le_logb_iff_rpow_le (by norm_num) hnpos,
      show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    exact hn4
  have h9 : (9 : ℝ) ≤ t * t := by nlinarith
  have hq1 : 4 * t * Real.logb 2 t ≤ 4 * t * t :=
    mul_le_mul_of_nonneg_left hlogt (by positivity)
  have hq2 : 4 * (t : ℝ) * t ≤ (t : ℝ) ^ 4 := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ t * t) (by linarith : (0 : ℝ) ≤ t * t - 9)]
  have hDt4 : D ≤ (t : ℝ) ^ 4 := by linarith
  have hL : Real.logb 2 D ≤ 4 * Real.logb 2 t := by
    calc Real.logb 2 D ≤ Real.logb 2 ((t : ℝ) ^ 4) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hDt4
      _ = 4 * Real.logb 2 t := by rw [Real.logb_pow]; push_cast; ring
  have hLpos : 0 < Real.logb 2 D := Real.logb_pos (by norm_num) (by linarith)
  have hr : (minRank (faceMatrix (t ^ 3) t) : ℝ) ≤ 2 * t := by
    have : minRank (faceMatrix (t ^ 3) t) ≤ 2 * t := by omega
    exact_mod_cast this
  rw [le_div_iff₀ hLpos]
  calc (minRank (faceMatrix (t ^ 3) t) : ℝ) * Real.logb 2 D ≤ (2 * t) * (4 * Real.logb 2 t) :=
        mul_le_mul hr hL hLpos.le (by positivity)
    _ = 8 * (t * Real.logb 2 t) := by ring
    _ ≤ 8 * D := by linarith

def faceDensities (t : ℕ) : Set ℝ :=
  {x | ∃ M f, IsCompletion (faceMatrix (t ^ 3) t) M ∧ Consistent (faceMatrix (t ^ 3) t) f ∧
    x = ((solutions M f).card : ℝ) / 2 ^ Fintype.card (FaceCol (t ^ 3) t)}

def faceDensity (t : ℕ) : ℝ := sSup (faceDensities t)

theorem cor_face_density_bounds (t : ℕ) (ht : 3 ≤ t) :
    1 / 4 - (t + 1 : ℝ) / (4 * (t : ℝ) ^ ((3 : ℝ) / 2)) ≤ faceDensity t ∧
      faceDensity t ≤ 1 / 4 := by
  have htN : t + 1 ≤ t ^ 3 := by have := nine_mul_le_cube ht; omega
  have hmr : 2 ≤ minRank (faceMatrix (t ^ 3) t) := by
    have := (thm_faces.1 (t ^ 3) t (by omega) htN).2.1
    omega
  obtain ⟨M, f, hM, hf, hL⟩ := (thm_faces.2 t ht).2
  have hpos : (0 : ℝ) < 2 ^ Fintype.card (FaceCol (t ^ 3) t) := by positivity
  have hub : ∀ x ∈ faceDensities t, x ≤ 1 / 4 := by
    rintro x ⟨M', f', hM', hf', rfl⟩
    have h4 := four_mul_card_solutions_le _ hmr M' f' hM' hf'
    have h4' : (4 : ℝ) * (solutions M' f').card ≤ 2 ^ Fintype.card (FaceCol (t ^ 3) t) := by
      exact_mod_cast h4
    rw [div_le_iff₀ hpos]
    linarith
  have hmem : ((solutions M f).card : ℝ) / 2 ^ Fintype.card (FaceCol (t ^ 3) t) ∈
      faceDensities t := ⟨M, f, hM, hf, rfl⟩
  unfold faceDensity
  refine ⟨?_, csSup_le ⟨_, hmem⟩ hub⟩
  calc _ ≤ ((solutions M f).card : ℝ) / 2 ^ Fintype.card (FaceCol (t ^ 3) t) := by
        rw [le_div_iff₀ hpos]
        exact hL
    _ ≤ sSup (faceDensities t) := le_csSup ⟨1 / 4, fun x hx => hub x hx⟩ hmem

theorem face_error_le (t : ℕ) (ht : 1 ≤ t) :
    (t + 1 : ℝ) / (4 * (t : ℝ) ^ ((3 : ℝ) / 2)) ≤ 1 / (2 * (t : ℝ) ^ ((1 : ℝ) / 2)) := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hs : 0 < (t : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  have e1 : (t : ℝ) ^ ((3 : ℝ) / 2) = t * (t : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem face_error_tendsto :
    Tendsto (fun t : ℕ => 1 / (2 * (t : ℝ) ^ ((1 : ℝ) / 2))) atTop (𝓝 0) := by
  have h := (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop
  refine h.congr fun t => ?_
  simp [one_div, Function.comp]

theorem cor_face_density : Tendsto faceDensity atTop (𝓝 (1 / 4)) := by
  have hq := (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub face_error_tendsto
  rw [sub_zero] at hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hq tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with t ht
    have h1 := (cor_face_density_bounds t ht).1
    have h2 := face_error_le t (by omega)
    linarith
  · filter_upwards [eventually_ge_atTop 3] with t ht
    exact (cor_face_density_bounds t ht).2

theorem cor_full_cube : ∀ N t : ℕ, t + 1 ≤ N →
    Fintype.card (CubeVertex N) = 2 ^ N ∧
    t + 4 ≤ 2 * minRank (allFacesMatrix N t) ∧ minRank (allFacesMatrix N t) ≤ t + 2 ∧
    ∃ M f, IsCompletion (allFacesMatrix N t) M ∧ Consistent (allFacesMatrix N t) f ∧
      (1 / 4 - (t + 1 : ℝ) / (4 * Real.sqrt N)) * 2 ^ (2 ^ N) ≤ ((solutions M f).card : ℝ) :=
  all_faces_matrices

end

end P0051
