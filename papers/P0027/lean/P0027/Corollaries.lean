module

public import P0027.Theorems

@[expose] public section

namespace P0027

open B0062 B0062.Statements Multiplicative

theorem hasPropertyT_of_kazhdanPair {G : Type} [Group G]
    (K : SoficGroups.KazhdanPair.{0, 0} G) : HasPropertyT G :=
  ⟨K.generators, K.kazhdanConstant, K.positive, K.invariant⟩

theorem mk_smul_eq_zero_of_mem_center {x : Heis} (hx : x ∈ Subgroup.center Heis) (t : D) :
    ((t • x.v : Fin 3 → D) : Z) = 0 := by
  rw [Subgroup.mem_center_iff] at hx
  have h : x.z = x.z + ((t • x.v : Fin 3 → D) : Z) := by
    have := congrArg Heis.z (hx (tHom (ofAdd t)))
    simpa only [Heis.mul_z, tHom_z, tHom_v, tHom_t, toAdd_ofAdd, smul_zero,
      QuotientAddGroup.mk_zero, zero_add, add_zero] using this
  exact add_left_cancel (a := x.z) (b := ((t • x.v : Fin 3 → D) : Z)) (c := 0)
    (by rw [add_zero]; exact h.symm)

theorem t_eq_zero_of_mem_center {x : Heis} (hx : x ∈ Subgroup.center Heis) : x.t = 0 := by
  rw [Subgroup.mem_center_iff] at hx
  have h : x.z + ((x.t • (Pi.single 1 1 : Fin 3 → D) : Fin 3 → D) : Z) = x.z := by
    have := congrArg Heis.z (hx (vHom (ofAdd (Pi.single 1 1))))
    simpa only [Heis.mul_z, vHom_z, vHom_v, vHom_t, toAdd_ofAdd, zero_smul,
      QuotientAddGroup.mk_zero, zero_add, add_zero] using this
  have h0 : ((x.t • (Pi.single 1 1 : Fin 3 → D) : Fin 3 → D) : Z) = 0 :=
    add_left_cancel (a := x.z) (b := ((x.t • (Pi.single 1 1 : Fin 3 → D) : Fin 3 → D) : Z))
      (c := 0) (by rw [add_zero]; exact h)
  have h1 := ((mk_eq_zero_iff _).mp h0).1
  simpa using h1

theorem v_eq_zero_of_mem_center {x : Heis} (hx : x ∈ Subgroup.center Heis) : x.v = 0 := by
  obtain ⟨h1, h2, n, hn⟩ := (mk_eq_zero_iff _).mp (mk_smul_eq_zero_of_mem_center hx 1)
  obtain ⟨-, -, m, hm⟩ :=
    (mk_eq_zero_iff _).mp (mk_smul_eq_zero_of_mem_center hx (half ^ n.natAbs))
  have hv0 : ((x.v 0 : D) : ℚ) = n := by simpa using hn
  have hm' : (2⁻¹ : ℚ) ^ n.natAbs * n = m := by
    rw [← hm, ← hv0]
    simp [coe_half]
  have hq : (n : ℚ) = 2 ^ n.natAbs * m := by
    rw [← hm', ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0), one_pow,
      one_mul]
  have hz : n = 2 ^ n.natAbs * m := by exact_mod_cast hq
  have hn0 : n = 0 := by
    by_contra hne
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hz
      exact hne hz
    have ha := congrArg Int.natAbs hz
    rw [Int.natAbs_mul, Int.natAbs_pow] at ha
    have hpos : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm0
    have hlt : n.natAbs < 2 ^ n.natAbs := Nat.lt_two_pow_self
    have h22 : (2 : ℤ).natAbs = 2 := rfl
    rw [h22] at ha
    nlinarith [Nat.zero_le (2 ^ n.natAbs)]
  have e0 : x.v 0 = 0 := Subtype.ext (by rw [hv0, hn0]; simp)
  have e1 : x.v 1 = 0 := by simpa using h1
  have e2 : x.v 2 = 0 := by simpa using h2
  funext i
  fin_cases i
  exacts [e0, e1, e2]

theorem center_heis : Subgroup.center Heis = zeta.range := by
  ext x
  rw [MonoidHom.mem_range]
  constructor
  · intro hx
    refine ⟨ofAdd x.z, ?_⟩
    apply Heis.ext
    · rw [zeta_v, v_eq_zero_of_mem_center hx]
    · rw [zeta_t, t_eq_zero_of_mem_center hx]
    · rw [zeta_z, toAdd_ofAdd]
  · rintro ⟨z, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro g
    exact (zeta_comm z g).eq.symm

end P0027
