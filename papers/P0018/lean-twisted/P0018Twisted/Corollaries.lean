module

public import B0119.Verify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace P0018Twisted

open Finset Function B0058 B0063 B0119

attribute [local instance] neZero_of_prime

universe u

theorem cor_not_abelian_exact (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : p + 2 ≤ k) :
    ∃ N : Nilspace (ZMod p × ZMod p × ZMod p), N.toCubeStructure = twistedCubes p (k - p - 1) ∧
      N.IsStep k ∧ ¬ N.IsStep (k - 1) ∧ N.IsHomogeneous p ∧
      ∀ (A : Type u) [AddCommGroup A] (G : ℕ → AddSubgroup A), IsFiltration G →
        ∀ e : ZMod p × ZMod p × ZMod p ≃ A,
          ¬ CubeStructure.IsIsomorphism N.toCubeStructure (CubeStructure.filtered G) e := by
  obtain ⟨N, hN, h1, h2, h3, h4, -⟩ := B0119.R0284.{u} p hp (k - p - 1) (by omega)
  have e1 : p + 1 + (k - p - 1) = k := by omega
  have e2 : p + (k - p - 1) = k - 1 := by omega
  rw [e1] at h1
  rw [e2] at h2
  refine ⟨N, hN, h1, h2, h3, fun A _ G hG e => ?_⟩
  rw [hN]
  exact h4 A G hG e

theorem cor_not_subabelian_exact (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : p + 3 ≤ k) :
    ∃ N : Nilspace (ZMod p × ZMod p × ZMod p), N.toCubeStructure = twistedCubes p (k - p - 1) ∧
      N.IsStep k ∧ ¬ N.IsStep (k - 1) ∧ N.IsHomogeneous p ∧
      ∀ (A : Type u) [AddCommGroup A] (f : ZMod p × ZMod p × ZMod p → A),
        N.toCubeStructure.IsMorphism (CubeStructure.degree k A) f → ¬ Function.Injective f := by
  obtain ⟨N, hN, h1, h2, h3, -, h5⟩ := B0119.R0284.{u} p hp (k - p - 1) (by omega)
  have e1 : p + 1 + (k - p - 1) = k := by omega
  have e2 : p + (k - p - 1) = k - 1 := by omega
  rw [e1] at h1 h5
  rw [e2] at h2
  refine ⟨N, hN, h1, h2, h3, fun A _ f hf => ?_⟩
  rw [hN] at hf
  exact h5 (by omega) A f hf

theorem cor_isMorphism_invariant (p : ℕ) (hp : p.Prime) (b : ℕ) (hb : 2 ≤ b)
    (A : Type u) [AddCommGroup A] (f : ZMod p × ZMod p × ZMod p → A)
    (hf : (twistedCubes p b).IsMorphism (CubeStructure.degree (p + 1 + b) A) f)
    (w : ZMod p × ZMod p × ZMod p) (t : ZMod p) : f (w + (0, 0, t)) = f w := by
  have : Fact p.Prime := ⟨hp⟩
  have h2p := hp.two_le
  have hG := isFiltration_twistFiltration (p := p) (show 1 ≤ b by omega)
  obtain ⟨H, hH⟩ : ∃ H : ZMod p × ZMod (p ^ 2) × ZMod p → A, ∀ q, H q = f (twistMap p q) :=
    ⟨_, fun _ => rfl⟩
  have hP : IsFilteredPolynomialLT (twistFiltration p b) (p + 1 + b + 1) H := by
    rw [show H = fun q => f (twistMap p q) from funext hH]
    exact isFilteredPolynomialLT_of_isMorphism (by omega) hf
  obtain ⟨ex, hex⟩ : ∃ x : ZMod p × ZMod (p ^ 2) × ZMod p, x = (1, 0, 0) := ⟨_, rfl⟩
  obtain ⟨ey, hey⟩ : ∃ x : ZMod p × ZMod (p ^ 2) × ZMod p, x = (0, 1, 0) := ⟨_, rfl⟩
  obtain ⟨ez, hez⟩ : ∃ x : ZMod p × ZMod (p ^ 2) × ZMod p, x = (0, 0, 1) := ⟨_, rfl⟩
  have hexm : ex ∈ twistFiltration p b b := by
    rw [hex]
    refine mem_prodFiltration_iff.2 ⟨?_, mem_prodFiltration_iff.2 ⟨zero_mem _, zero_mem _⟩⟩
    rw [degreeFiltration_of_le le_rfl]
    exact AddSubgroup.mem_top _
  have heym : ey ∈ twistFiltration p b 2 := by
    rw [hey]
    refine mem_prodFiltration_iff.2 ⟨zero_mem _, mem_prodFiltration_iff.2 ⟨?_, zero_mem _⟩⟩
    rw [zmodSquareFiltration_of_le_two le_rfl]
    exact AddSubgroup.mem_top _
  have hezm : ez ∈ twistFiltration p b (p + 1 + b) := by
    rw [hez]
    refine mem_prodFiltration_iff.2 ⟨zero_mem _, mem_prodFiltration_iff.2 ⟨zero_mem _, ?_⟩⟩
    rw [degreeFiltration_of_le le_rfl]
    exact AddSubgroup.mem_top _
  have hzz : ∀ h q, fwdDiff h (fwdDiff ez H) q = 0 := by
    intro h q
    have h1 := isFilteredPolynomialLT_fwdDiff hG.antitone (d := p + 1 + b) (by omega) hP hezm
    have h2 := isFilteredPolynomialLT_fwdDiff hG.antitone (d := 1) le_rfl h1
      (show h ∈ twistFiltration p b 1 by rw [hG.2.1]; exact AddSubgroup.mem_top _)
    exact (h2.mono (by omega)).eq_zero hG q
  obtain ⟨l, hl⟩ : ∃ l : A, l = H ez - H 0 := ⟨_, rfl⟩
  have hconst : ∀ q, H (q + ez) = H q + l := by
    intro q
    have h := hzz q 0
    simp only [fwdDiff, zero_add] at h
    rw [hl, ← sub_eq_zero.1 h]
    abel
  have hlin : ∀ q (m : ℕ), H (q + m • ez) = H q + m • l := by
    intro q m
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, ← add_assoc, hconst, ih, succ_nsmul, add_assoc]
  have hpex : p • ex = 0 := by
    rw [hex]
    ext <;> simp
  have hfib : ∀ q : ZMod p × ZMod (p ^ 2) × ZMod p, H (q + p • ey + q.1.val • ez) = H q := by
    rintro ⟨x, y, z⟩
    have e1 : ((x, y, z) : ZMod p × ZMod (p ^ 2) × ZMod p) + p • ey + x.val • ez =
        (x, y + digitShift p 1, z + x) := by
      rw [hey, hez, digitShift_one]
      ext <;> simp
    rw [e1, hH, hH]
    congr 1
    rw [twistMap_apply, twistMap_apply]
    simp only [map_add, reduction_digitShift, add_zero, secondDigit_add_digitShift,
      Prod.mk.injEq, true_and]
    ring
  have hE : ∀ q : ZMod p × ZMod (p ^ 2) × ZMod p, H (q + p • ey) = H q - q.1.val • l := by
    intro q
    have h := hfib q
    rw [hlin] at h
    exact eq_sub_of_add_eq h
  have hV1 : (fwdDiff ex)^[p] (fwdDiff ey H) = 0 := by
    have h1 := isFilteredPolynomialLT_fwdDiff hG.antitone (d := 2) (by norm_num) hP heym
    have h2 := isFilteredPolynomialLT_fwdDiff_iter hG.antitone (d := b) (by omega) hexm p h1
    obtain ⟨t, ht⟩ : ∃ t, t = p * b := ⟨_, rfl⟩
    have hpb : p + b ≤ t := by
      rw [ht]
      nlinarith
    funext q
    exact (h2.mono (by rw [← ht]; omega)).eq_zero hG q
  have hV2 : fwdDiff ex ((fwdDiff ey)^[p] H) = 0 := by
    have h1 := isFilteredPolynomialLT_fwdDiff_iter hG.antitone (d := 2) (by norm_num) heym p hP
    have h2 := isFilteredPolynomialLT_fwdDiff hG.antitone (d := b) (by omega) h1 hexm
    funext q
    exact (h2.mono (by omega)).eq_zero hG q
  have hK := nsmul_fwdDiff_eq_zero hp hpex hV1
  have hpk : ∀ k, 1 ≤ k → p • fwdDiff ex ((fwdDiff ey)^[k] H) = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Function.iterate_succ_apply, fwdDiff_iter_comm, ← fwdDiff_iter_const_smul, hK]
    exact Function.iterate_fixed (fwdDiff_zero_fun ey) j
  have hshift : ∀ q, H (q + ex + p • ey) - H (q + ex) = H (q + p • ey) - H q := by
    intro q
    rw [shift_eq_sum_fwdDiff_iter ey H p (q + ex), shift_eq_sum_fwdDiff_iter ey H p q,
      sub_eq_sub_iff_sub_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      rw [← smul_sub]
      have hkp : k ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rcases eq_or_lt_of_le hkp with hkeq | hklt
      · rw [hkeq, Nat.choose_self, one_smul]
        exact congrFun hV2 q
      · obtain ⟨m, hm⟩ := hp.dvd_choose_self hk0 hklt
        rw [hm, mul_comm, ← smul_smul]
        have h := congrFun (hpk k (Nat.one_le_iff_ne_zero.2 hk0)) q
        rw [show p • ((fwdDiff ey)^[k] H (q + ex) - (fwdDiff ey)^[k] H q) = 0 from h,
          smul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  have hl0 : l = 0 := by
    have hs := hshift 0
    rw [hE, hE] at hs
    have h1 : ((0 : ZMod p × ZMod (p ^ 2) × ZMod p) + ex).1 = 1 := by
      rw [hex]
      simp
    have h0 : (0 : ZMod p × ZMod (p ^ 2) × ZMod p).1 = 0 := rfl
    rw [h1, h0, ZMod.val_zero, zero_smul, sub_zero, sub_self, sub_sub_cancel_left, neg_eq_zero,
      ZMod.val_one, one_smul] at hs
    exact hs
  have hinv : ∀ q, H (q + ez) = H q := fun q => by rw [hconst, hl0, add_zero]
  have hstep : ∀ y : ZMod p × ZMod p × ZMod p, f (y + (0, 0, 1)) = f y := by
    intro y
    obtain ⟨q, hq⟩ : ∃ q, twistMap p q = y :=
      ⟨(y.1, ((y.2.1.val : ℕ) : ZMod (p ^ 2)),
        y.2.2 + y.1 * secondDigit p ((y.2.1.val : ℕ) : ZMod (p ^ 2))), by
        rw [twistMap_apply, reduction_natCast, ZMod.natCast_zmod_val, add_sub_cancel_right]⟩
    have key : twistMap p (q + ez) = twistMap p q + (0, 0, 1) := by
      rw [hez, twistMap_apply, twistMap_apply]
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp only [Prod.snd_add, Prod.fst_add, add_zero]
      ring
    rw [← hq, ← key, ← hH, ← hH]
    exact hinv q
  have hnat : ∀ (n : ℕ) (y : ZMod p × ZMod p × ZMod p),
      f (y + (0, 0, (n : ZMod p))) = f y := by
    intro n
    induction n with
    | zero =>
      intro y
      congr 1
      ext <;> simp
    | succ n ih =>
      intro y
      have e : y + (0, 0, ((n + 1 : ℕ) : ZMod p)) = y + (0, 0, (n : ZMod p)) + (0, 0, 1) := by
        simp only [add_assoc, Prod.mk_add_mk, add_zero, Nat.cast_succ]
      rw [e, hstep, ih]
  have h := hnat t.val w
  rwa [ZMod.natCast_zmod_val] at h

end P0018Twisted
