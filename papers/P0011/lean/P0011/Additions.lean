module

public import P0011.Theorems

public section

namespace P0011

open B0040

theorem cor_separating_composite (m : ℕ) (hm : Odd m) (h3 : 3 ≤ m) :
    (∀ (d : ℕ) (φ : IntSys.Γ m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB →*
        Matrix.unitaryGroup (Fin d) ℂ),
        φ (IntSys.J m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB) ^
          (m / m.minFac) = 1) ∧
    (∀ (P : FinPres) (w : Word P.n), ∃ φ : IntSys.Γ m (toLin m P w).denseA (toLin m P w).denseB →*
        Matrix.unitaryGroup (Fin 1) ℂ,
        orderOf (φ (IntSys.J m (toLin m P w).denseA (toLin m P w).denseB)) = m / m.minFac) ∧
    IsGreatest {k | ∃ (d : ℕ) (φ : IntSys.Γ m (toLin m bs bsWord).denseA
        (toLin m bs bsWord).denseB →* Matrix.unitaryGroup (Fin d) ℂ),
        orderOf (φ (IntSys.J m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB)) = k}
      (m / m.minFac) := by
  have hq3 := minFac_three_le hm h3
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hpos : 0 < m / m.minFac := Nat.div_pos (Nat.minFac_le (by omega)) (by omega)
  have ha : ∀ (d : ℕ) (φ : IntSys.Γ m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB →*
      Matrix.unitaryGroup (Fin d) ℂ),
      φ (IntSys.J m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB) ^
        (m / m.minFac) = 1 := by
    intro d φ
    have : Fact m.minFac.Prime := ⟨hp⟩
    obtain ⟨f, hf⟩ : ∃ f : (reduce m.minFac bs bsWord).Γ →*
        IntSys.Γ m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB,
        f (reduce m.minFac bs bsWord).J =
          IntSys.J m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB ^ (m / m.minFac) :=
      lin_hom (by omega) (Nat.minFac_pos m) (Nat.minFac_dvd m) (reduce m.minFac bs bsWord)
    have h : φ (f (reduce m.minFac bs bsWord).J) = 1 :=
      (thm_separating.2.2 _ hp hq3).2.1 d (φ.comp f)
    rwa [hf, map_pow] at h
  have hb : ∀ (P : FinPres) (w : Word P.n),
      ∃ φ : IntSys.Γ m (toLin m P w).denseA (toLin m P w).denseB →*
        Matrix.unitaryGroup (Fin 1) ℂ,
        orderOf (φ (IntSys.J m (toLin m P w).denseA (toLin m P w).denseB)) = m / m.minFac := by
    intro P w
    let u : Matrix.unitaryGroup (Fin 1) ℂ := ⟨ω (m / m.minFac) • 1, Unitary.smul_mem_of_mem
      (Unitary.mem_iff.mpr ⟨star_ω_mul_ω _, (mul_comm _ _).trans (star_ω_mul_ω _)⟩) (one_mem _)⟩
    have hu : orderOf u = m / m.minFac := by
      rw [← orderOf_injective (Matrix.unitaryGroup (Fin 1) ℂ).subtype Subtype.val_injective u]
      change orderOf (ω (m / m.minFac) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = _
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (orderOf_injective (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ)).toMonoidHom
        (algebraMap ℂ _).injective _).trans (ω_prim hpos).eq_orderOf.symm
    have huq : u ^ (m / m.minFac) = 1 := hu ▸ pow_orderOf_eq_one u
    have hum : u ^ m = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hu ▸ Nat.div_dvd_of_dvd (Nat.minFac_dvd m))
    have hc : ∀ c ∈ (linOf m (reduce m.minFac P w)).cons,
        c.Holds (fun _ => (1 : Matrix.unitaryGroup (Fin 1) ℂ)) u := by
      intro c hc
      rcases LinSys.mem_linOf _ hc with rfl | ⟨r, hr⟩ | ⟨v, hv⟩
      · rfl
      · rcases LinSys.mem_rowCons _ hr with ⟨ii, rfl⟩ | ⟨i, rfl | rfl⟩ | rfl
        · simp [LinCons.Holds]
        · simp [LinCons.Holds]
        · simp [LinCons.Holds]
        · refine (LinCons.holds_tri _ _ _ _ _ _).mpr ⟨Commute.one_left _, Commute.one_left _,
            Commute.one_left _, ?_⟩
          rw [LinSys.cast_rhs_val _ (by omega) (Nat.minFac_pos m) (Nat.minFac_dvd m), pow_mul,
            huq, one_pow]
          simp
      · rcases LinSys.mem_varCons _ hv with ⟨i, rfl | rfl⟩ | rfl <;> simp [LinCons.Holds]
    have hrels := (toLin m P w).rep_rels (fun _ => 1) u (fun _ => one_pow m) hum
      (fun _ => Commute.one_left u) hc
    exact ⟨PresentedGroup.toGroup hrels,
      (congrArg orderOf (PresentedGroup.toGroup.of hrels)).trans hu⟩
  refine ⟨ha, hb, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := hb bs bsWord
    exact ⟨1, φ, hφ⟩
  · rintro k ⟨d, φ, rfl⟩
    exact Nat.le_of_dvd hpos (orderOf_dvd_of_pow_eq_one (ha d φ))

theorem cor_separating_composite_nonprime (m : ℕ) (hm : Odd m) (h3 : 3 ≤ m) (hnp : ¬ m.Prime) :
    2 ≤ m / m.minFac ∧
    ∃ φ : IntSys.Γ m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB →*
        Matrix.unitaryGroup (Fin 1) ℂ,
        φ (IntSys.J m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB) ≠ 1 := by
  have hpos : 0 < m.minFac := Nat.minFac_pos m
  obtain ⟨k, hk⟩ := Nat.minFac_dvd m
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk
      omega
    · simp only [zero_add, mul_one] at hk
      have hpr : m.Prime := by
        rw [hk]
        exact Nat.minFac_prime (by omega)
      exact absurd hpr hnp
    · omega
  have hdiv : m / m.minFac = k := by
    calc m / m.minFac = m.minFac * k / m.minFac := by rw [← hk]
      _ = k := Nat.mul_div_cancel_left k hpos
  have h2 : 2 ≤ m / m.minFac := by
    rw [hdiv]
    exact hk2
  obtain ⟨φ, hφ⟩ := (cor_separating_composite m hm h3).2.1 bs bsWord
  refine ⟨h2, φ, fun h => ?_⟩
  rw [h, orderOf_one, hdiv] at hφ
  omega

theorem cor_linm_size (m : ℕ) (hm : Odd m) (h3 : 3 ≤ m) (P : FinPres) (w : Word P.n) :
    Fintype.card (toLin m P w).V ≤ 2 ^ (8 * m.minFac + 8) * P.size w ^ 2 ∧
    (toLin m P w).cons.length ≤ 2 ^ (8 * m.minFac + 8) * P.size w ^ 2 := by
  have hq3 := minFac_three_le hm h3
  have : Fact (Nat.minFac m).Prime := ⟨Nat.minFac_prime (by omega)⟩
  have hk : ∀ r, ((reduce (Nat.minFac m) P w).row r).length ≤
      2 ^ Nat.minFac m * 2 ^ Nat.minFac m + 1 := fun r => by
    rw [reduce_row hq3 r]
    exact grow_row_length hq3 r
  have bound : ∀ T : ℕ, T ≤ Fintype.card (reduce (Nat.minFac m) P w).V * (2 * Nat.minFac m + 1) +
      1 + Fintype.card (reduce (Nat.minFac m) P w).R *
        ((2 ^ Nat.minFac m * 2 ^ Nat.minFac m + 1) * (2 ^ Nat.minFac m * 2 ^ Nat.minFac m + 1) +
          2 * ((2 ^ Nat.minFac m * 2 ^ Nat.minFac m + 1) * Nat.minFac m) + 1) →
      T ≤ 2 ^ (8 * m.minFac + 8) * P.size w ^ 2 := by
    intro T hT
    have key := lin_size_arith (two_pow_ge hq3) (le_two_pow (Nat.minFac m))
      (reduce_card_V hq3 P w) (reduce_card_R hq3 P w)
    rw [two_pow_four] at key
    have hN : 1 ≤ P.size w := by unfold FinPres.size; omega
    have hpow : 2 ^ (8 * Nat.minFac m + 8) =
        256 * ((2 ^ Nat.minFac m * 2 ^ Nat.minFac m * (2 ^ Nat.minFac m * 2 ^ Nat.minFac m)) *
          (2 ^ Nat.minFac m * 2 ^ Nat.minFac m * (2 ^ Nat.minFac m * 2 ^ Nat.minFac m))) := by
      rw [pow_add, mul_comm 8 (Nat.minFac m), pow_mul]
      ring
    rw [hpow]
    set x := 2 ^ Nat.minFac m
    set N := P.size w
    have hx0 : 0 < x := by positivity
    have h1 : 0 < x * x * (x * x) * (x * x * (x * x)) * N ^ 2 := by positivity
    linarith
  exact ⟨bound _ ((LinSys.linOf_card_V (m := m) (reduce (Nat.minFac m) P w) (by omega) _ hk).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)),
    bound _ ((LinSys.linOf_cons_length (m := m) (reduce (Nat.minFac m) P w) (by omega) _ hk).trans
      (le_of_eq (by ring)))⟩

theorem cor_corner_injective {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] {F K : Type*} [CommRing F] [Ring K] (ι : F →+* K) {c : C → D}
    (hc : Function.Injective c) (γ : C → Kˣ) (hι : Function.Injective ι) :
    (∀ g, fMat c γ * (embMat ι c γ g - 1) * eMat c γ = ι.mapMatrix (g - 1)) ∧
    Function.Injective (embMat ι c γ) ∧ Function.Injective (embGL ι hc γ) := by
  have key : ∀ g, fMat c γ * (embMat ι c γ g - 1) * eMat c γ = ι.mapMatrix (g - 1) := by
    intro g
    rw [embMat, add_sub_cancel_left]
    calc fMat c γ * (eMat c γ * ι.mapMatrix (g - 1) * fMat c γ) * eMat c γ =
          fMat c γ * eMat c γ * ι.mapMatrix (g - 1) * (fMat c γ * eMat c γ) := by
            simp only [Matrix.mul_assoc]
      _ = ι.mapMatrix (g - 1) := by rw [fMat_mul_eMat hc, Matrix.one_mul, Matrix.mul_one]
  have hinj : Function.Injective (embMat ι c γ) := by
    intro g h e
    have e' := (key g).symm.trans
      ((congrArg (fun M => fMat c γ * (M - 1) * eMat c γ) e).trans (key h))
    exact sub_left_inj.mp (Matrix.map_injective hι e')
  exact ⟨key, hinj, fun a b e => Units.ext (hinj (congrArg Units.val e))⟩

end P0011
