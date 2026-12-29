module

public import P0030.Theorems
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace P0030

open Matrix Cardinal

noncomputable section

universe u v w

section

variable {k : Type u} [Field k] {L : Type v} {M : Type w} [AddCommGroup L] [Module k L]
  [AddCommGroup M] [Module k M]

theorem exists_int_matrix_model {r : ℕ} (h : ℤ → L →ₗ[k] M) (h1 : h 1 = 0)
    (hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r) (j : ℤ) {n : ℕ} (hn : (h j).rank = n) :
    ∃ f : ℤ → Matrix (Fin n) (Fin n) k, f 1 = 0 ∧ IsUnit (f j) ∧
      ∀ a b, (f (a + b) - f a - f b).rank ≤ r := by
  classical
  set R := LinearMap.range (h j)
  have hR : Module.rank k R = n := hn
  have : Module.Finite k R := Module.finite_of_rank_eq_nat hR
  have hRn : Module.finrank k R = n := Module.finrank_eq_of_rank_eq hR
  obtain ⟨L', hL'⟩ := (LinearMap.ker (h j)).exists_isCompl
  obtain ⟨M', hM'⟩ := R.exists_isCompl
  let π : M →ₗ[k] R := R.projectionOnto M' hM'
  let φ : ℤ → L' →ₗ[k] R := fun a => π ∘ₗ h a ∘ₗ L'.subtype
  let e : L' ≃ₗ[k] R :=
    (Submodule.quotientEquivOfIsCompl _ _ hL').symm.trans (h j).quotKerEquivRange
  have he : ∀ x : L', φ j x = e x := by
    intro x
    have h2 : (e x : M) = h j x := by
      simp only [e, LinearEquiv.trans_apply, Submodule.quotientEquivOfIsCompl_symm_apply]
      rfl
    apply Subtype.ext
    rw [h2]
    show ((R.projectionOnto M' hM') (h j x) : M) = h j x
    rw [Submodule.projectionOnto_apply_of_mem_left hM' (LinearMap.mem_range_self _ _)]
  let bR : Module.Basis (Fin n) k R := Module.finBasisOfFinrankEq k R hRn
  let bL : Module.Basis (Fin n) k L' := bR.map e.symm
  refine ⟨fun a => LinearMap.toMatrix bL bR (φ a), ?_, ?_, ?_⟩
  · show LinearMap.toMatrix bL bR (φ 1) = 0
    have h0 : φ 1 = 0 := by
      simp only [φ, h1, LinearMap.zero_comp, LinearMap.comp_zero]
    rw [h0, map_zero]
  · have hN1 : LinearMap.toMatrix bL bR (φ j) = 1 := by
      ext i l
      rw [LinearMap.toMatrix_apply, Module.Basis.map_apply, he, LinearEquiv.apply_symm_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
      rcases eq_or_ne i l with rfl | hil
      · simp
      · simp [hil, hil.symm]
    show IsUnit (LinearMap.toMatrix bL bR (φ j))
    rw [hN1]
    exact isUnit_one
  · intro a b
    show (LinearMap.toMatrix bL bR (φ (a + b)) - LinearMap.toMatrix bL bR (φ a) -
      LinearMap.toMatrix bL bR (φ b)).rank ≤ r
    rw [← map_sub, ← map_sub]
    have hφ : φ (a + b) - φ a - φ b = π ∘ₗ (h (a + b) - h a - h b) ∘ₗ L'.subtype := by
      simp only [φ, LinearMap.comp_sub, LinearMap.sub_comp]
    rw [hφ, Matrix.rank_eq_finrank_range_toLin _ bR bL, Matrix.toLin_toMatrix]
    have hle : LinearMap.rank (π ∘ₗ (h (a + b) - h a - h b) ∘ₗ L'.subtype) ≤ r :=
      ((LinearMap.rank_comp_le_right _ π).trans (LinearMap.rank_comp_le_left _ _)).trans
        (hd a b)
    unfold LinearMap.rank at hle
    rw [← Module.finrank_eq_rank] at hle
    exact_mod_cast hle

end

theorem exists_int_complex_model {k : Type u} [Field k] [CharZero k] {n r : ℕ} {j : ℤ}
    (f : ℤ → Matrix (Fin n) (Fin n) k) (h1 : f 1 = 0) (hj : IsUnit (f j))
    (hdef : ∀ a b, (f (a + b) - f a - f b).rank ≤ r) :
    ∃ f' : ℤ → Matrix (Fin n) (Fin n) ℂ, f' 1 = 0 ∧ IsUnit (f' j) ∧
      ∀ a b, (f' (a + b) - f' a - f' b).rank ≤ r := by
  classical
  let D : ℤ × ℤ → Matrix (Fin n) (Fin n) k := fun p => f (p.1 + p.2) - f p.1 - f p.2
  choose U V hUV using fun p : ℤ × ℤ => B0033.exists_rank_factor (D p)
  let S : Set k := (⋃ a : ℤ, Set.range (fun q : Fin n × Fin n => f a q.1 q.2)) ∪
    ((⋃ p : ℤ × ℤ, Set.range (fun q : Fin n × Fin (D p).rank => U p q.1 q.2)) ∪
      (⋃ p : ℤ × ℤ, Set.range (fun q : Fin (D p).rank × Fin n => V p q.1 q.2)))
  have hS : S.Countable :=
    (Set.countable_iUnion fun _ => Set.countable_range _).union
      ((Set.countable_iUnion fun _ => Set.countable_range _).union
        (Set.countable_iUnion fun _ => Set.countable_range _))
  let K := Subfield.closure S
  have hKc : Countable K := by
    have h2 : #S ≤ ℵ₀ := mk_le_aleph0_iff.mpr hS.to_subtype
    exact mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max S).trans (max_le h2 le_rfl))
  obtain ⟨σ, hσ⟩ := B0033.countable_embeds K
  have mf : ∀ a i l, f a i l ∈ K := fun a i l =>
    Subfield.subset_closure (Or.inl (Set.mem_iUnion.mpr ⟨a, ⟨(i, l), rfl⟩⟩))
  have mU : ∀ p i l, U p i l ∈ K := fun p i l =>
    Subfield.subset_closure (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨p, ⟨(i, l), rfl⟩⟩)))
  have mV : ∀ p l i, V p l i ∈ K := fun p l i =>
    Subfield.subset_closure (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨(l, i), rfl⟩⟩)))
  let fK : ℤ → Matrix (Fin n) (Fin n) K := fun a => Matrix.of fun i l => ⟨f a i l, mf a i l⟩
  let UK : ∀ p, Matrix (Fin n) (Fin (D p).rank) K := fun p =>
    Matrix.of fun i l => ⟨U p i l, mU p i l⟩
  let VK : ∀ p, Matrix (Fin (D p).rank) (Fin n) K := fun p =>
    Matrix.of fun l i => ⟨V p l i, mV p l i⟩
  have hfK : ∀ a, (fK a).map K.subtype = f a := fun a => by
    ext i l
    rfl
  have hUK : ∀ p, (UK p).map K.subtype = U p := fun p => by
    ext i l
    rfl
  have hVK : ∀ p, (VK p).map K.subtype = V p := fun p => by
    ext i l
    rfl
  have hinj : ∀ {m l : Type} {A B : Matrix m l K}, A.map K.subtype = B.map K.subtype → A = B :=
    fun h => Matrix.map_injective Subtype.val_injective h
  have hDK : ∀ p : ℤ × ℤ, fK (p.1 + p.2) - fK p.1 - fK p.2 = UK p * VK p := by
    intro p
    apply hinj
    rw [Matrix.map_sub _ (map_sub K.subtype), Matrix.map_sub _ (map_sub K.subtype), Matrix.map_mul,
      hfK, hfK, hfK, hUK, hVK]
    exact hUV p
  have hf1 : fK 1 = 0 := by
    apply hinj
    rw [hfK, h1, Matrix.map_zero _ (map_zero K.subtype)]
  refine ⟨fun a => (fK a).map σ, ?_, ?_, ?_⟩
  · show (fK 1).map σ = 0
    rw [hf1, Matrix.map_zero _ (map_zero σ)]
  · show IsUnit ((fK j).map σ)
    have hd0 : (f j).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hj).ne_zero
    have hdK : (fK j).det ≠ 0 := by
      intro h0
      apply hd0
      rw [← hfK j, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    have hdC : ((fK j).map σ).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact fun h0 => hdK (hσ (h0.trans (map_zero σ).symm))
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdC)
  · intro a b
    show ((fK (a + b)).map σ - (fK a).map σ - (fK b).map σ).rank ≤ r
    rw [← Matrix.map_sub _ (map_sub σ), ← Matrix.map_sub _ (map_sub σ)]
    have e := hDK (a, b)
    simp only at e
    rw [e, Matrix.map_mul]
    exact ((rank_mul_le_left _ _).trans (rank_le_width _)).trans (hdef a b)

section

variable {n r N : ℕ}

def speriod (N : ℕ) (j : ℤ) (u : ℤ → Matrix (Fin n) (Fin n) ℂ) (x : ZMod N) :
    Matrix (Fin n) (Fin n) ℂ :=
  u (x.val : ℤ) - (x.val : ℂ) • ((j : ℂ)⁻¹ • u j)

theorem speriod_defect [NeZero N] {j : ℤ} (hj : j = N ∨ j = -N) (u : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (hu : ∀ a b, (u (a + b) - u a - u b).rank ≤ r) (x y : ZMod N) :
    (speriod N j u (x + y) - speriod N j u x - speriod N j u y).rank ≤ 2 * r := by
  have e : speriod N j u (x + y) - speriod N j u x - speriod N j u y =
      (u ((x.val : ℤ) + y.val) - u x.val - u y.val) -
        (u ((x.val : ℤ) + y.val) - u (x + y).val -
          ((x.val : ℂ) + y.val - (x + y).val) • ((j : ℂ)⁻¹ • u j)) := by
    unfold speriod
    rw [sub_smul, add_smul]
    abel
  have h2 : (u ((x.val : ℤ) + y.val) - u (x + y).val -
      ((x.val : ℂ) + y.val - (x + y).val) • ((j : ℂ)⁻¹ • u j)).rank ≤ r := by
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    rcases lt_or_ge (x.val + y.val) N with hlt | hge
    · have hc : (x + y).val = x.val + y.val := by rw [ZMod.val_add, Nat.mod_eq_of_lt hlt]
      rw [hc]
      simp
    · have hc : (x + y).val + N = x.val + y.val := by
        rw [ZMod.val_add, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      have hcoef : ((x.val : ℂ) + y.val - (x + y).val) = N := by
        have := congrArg (Nat.cast : ℕ → ℂ) hc
        push_cast at this
        linear_combination -this
      have hcz : ((x.val : ℤ) + y.val) = ((x + y).val : ℤ) + N := by
        have := congrArg (Nat.cast : ℕ → ℤ) hc
        push_cast at this
        omega
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      rw [hcoef]
      rcases hj with hj | hj
      · have hw : (N : ℂ) • ((j : ℂ)⁻¹ • u j) = u N := by
          rw [hj, smul_smul]
          push_cast
          rw [mul_inv_cancel₀ hNc, one_smul]
        rw [hw, hcz]
        exact hu _ _
      · have hw : (N : ℂ) • ((j : ℂ)⁻¹ • u j) = -u (-N) := by
          rw [hj, smul_smul]
          push_cast
          rw [inv_neg, mul_neg, mul_inv_cancel₀ hNc, neg_smul, one_smul]
        have hc' : ((x.val : ℤ) + y.val) + -(N : ℤ) = (x + y).val := by
          rw [hcz]
          ring
        have e2 : u ((x.val : ℤ) + y.val) - u (x + y).val - -u (-N) =
            -(u (((x.val : ℤ) + y.val) + -(N : ℤ)) - u ((x.val : ℤ) + y.val) - u (-N)) := by
          rw [hc']
          abel
        rw [hw, e2, B0033.rank_neg']
        exact hu _ _
  rw [e]
  refine (B0033.rank_sub_le' _ _).trans ?_
  have h1 := hu (x.val : ℤ) (y.val : ℤ)
  omega

theorem rank_speriod_one (hN : 2 ≤ N) {j : ℤ} (hj : j ≠ 0) (u : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (h1 : u 1 = 0) (hu : IsUnit (u j)) : (speriod N j u 1).rank = n := by
  have hv : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
  unfold speriod
  rw [hv, Nat.cast_one, Nat.cast_one, h1, zero_sub, one_smul, B0033.rank_neg',
    rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (Int.cast_ne_zero.mpr hj))),
    rank_of_isUnit _ hu, Fintype.card_fin]

theorem rank_speriod_succ [NeZero N] (hN : 2 ≤ N) {j : ℤ} (hj : j = N ∨ j = -N)
    (u : ℤ → Matrix (Fin n) (Fin n) ℂ) (h1 : u 1 = 0) (hu : IsUnit (u j))
    (hd : ∀ a b, (u (a + b) - u a - u b).rank ≤ r) (x : ZMod N) :
    n ≤ (speriod N j u (x + 1)).rank + (speriod N j u x).rank + 2 * r := by
  have hj0 : j ≠ 0 := by omega
  have e : speriod N j u 1 = (speriod N j u (x + 1) - speriod N j u x) -
      (speriod N j u (x + 1) - speriod N j u x - speriod N j u 1) := by abel
  have h := B0033.rank_sub_le' (speriod N j u (x + 1) - speriod N j u x)
    (speriod N j u (x + 1) - speriod N j u x - speriod N j u 1)
  rw [← e, rank_speriod_one hN hj0 u h1 hu] at h
  have h2 := speriod_defect hj u hd x 1
  have h3 := B0033.rank_sub_le' (speriod N j u (x + 1)) (speriod N j u x)
  omega

end

theorem cor_reverse (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ (N : ℕ) [NeZero N] (n : ℕ) (P : ZMod N → Matrix (Fin n) (Fin n) ℂ),
      (N : ℝ) * ∑ x, ((P x).rank : ℝ) ≤ C * ∑ x, ∑ y, ((P (x + y) - P x - P y).rank : ℝ))
    (k : Type u) [Field k] [CharZero k] (L : Type v) [AddCommGroup L] [Module k L]
    (M : Type w) [AddCommGroup M] [Module k M] (r : ℕ) (f : ℤ → L →ₗ[k] M)
    (hf : ∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ r) (j : ℤ) :
    ∃ n : ℕ, (f j - j • f 1).rank = n ∧ (n : ℝ) ≤ (4 * C + 2) * r := by
  let h : ℤ → L →ₗ[k] M := fun a => f a - a • f 1
  have h1 : h 1 = 0 := by simp [h]
  have hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r := fun a b => by
    show ((f (a + b) - (a + b) • f 1) - (f a - a • f 1) - (f b - b • f 1)).rank ≤ r
    rw [B0033.normalise]
    exact hf a b
  have habs : (h j).rank ≤ (h j.natAbs).rank + ((2 * r : ℕ) : Cardinal) := by
    rcases Int.natAbs_eq j with hj | hj
    · rw [← hj]
      exact le_self_add
    · have := B0033.rank_le_rank_neg_add hd j
      rwa [show -j = (j.natAbs : ℤ) by omega] at this
  have hfin : (h j).rank < ℵ₀ :=
    (habs.trans (add_le_add (B0033.rank_natCast_le h1 hd j.natAbs) le_rfl)).trans_lt
      (by rw [← Nat.cast_add]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
  refine ⟨n, hn, ?_⟩
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rcases lt_or_ge j.natAbs 2 with hsmall | hN
  · have hn2 : n ≤ 2 * r := by
      have hc : j = 0 ∨ j = 1 ∨ j = -1 := by omega
      rcases hc with rfl | rfl | rfl
      · have h0 := B0033.rank_at_zero_le hd
        rw [hn] at h0
        have : n ≤ r := by exact_mod_cast h0
        omega
      · rw [h1, LinearMap.rank_zero] at hn
        have : n = 0 := by exact_mod_cast hn.symm
        omega
      · have h0 := B0033.rank_le_rank_neg_add hd (-1)
        rw [neg_neg, h1, LinearMap.rank_zero, zero_add, hn] at h0
        exact_mod_cast h0
    have : (n : ℝ) ≤ 2 * r := by exact_mod_cast hn2
    nlinarith
  · set N := j.natAbs
    have hjN : j = N ∨ j = -N := Int.natAbs_eq j
    have : NeZero N := ⟨by omega⟩
    obtain ⟨u, u1, uj, ud⟩ := exists_int_matrix_model h h1 hd j hn
    obtain ⟨u', u1', uj', ud'⟩ := exists_int_complex_model u u1 uj ud
    have hsucc := rank_speriod_succ hN hjN u' u1' uj' ud'
    have hdef := speriod_defect hjN u' ud'
    set P := speriod N j u'
    have hS : ∑ x, (P (x + 1)).rank = ∑ x, (P x).rank :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
    have hsum : N * n ≤ 2 * ∑ x, (P x).rank + N * (2 * r) := by
      calc N * n = ∑ _x : ZMod N, n := by rw [Finset.sum_const, Finset.card_univ, ZMod.card,
            smul_eq_mul]
        _ ≤ ∑ x, ((P (x + 1)).rank + (P x).rank + 2 * r) :=
            Finset.sum_le_sum fun x _ => hsucc x
        _ = 2 * ∑ x, (P x).rank + N * (2 * r) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hS, Finset.sum_const,
              Finset.card_univ, ZMod.card, smul_eq_mul]
            ring
    have hD : ∑ x, ∑ y, (P (x + y) - P x - P y).rank ≤ N * (N * (2 * r)) := by
      calc ∑ x, ∑ y, (P (x + y) - P x - P y).rank ≤ ∑ _x : ZMod N, ∑ _y : ZMod N, 2 * r :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hdef x y
        _ = N * (N * (2 * r)) := by
            simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    have hCP := hC N n P
    have h1' : ((N : ℝ) * n) ≤ 2 * ((∑ x, (P x).rank : ℕ) : ℝ) + N * (2 * r) := by
      exact_mod_cast hsum
    have hD' : ((∑ x, ∑ y, (P (x + y) - P x - P y).rank : ℕ) : ℝ) ≤ N * (N * (2 * r)) := by
      exact_mod_cast hD
    push_cast at h1' hD'
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h3 := mul_le_mul_of_nonneg_left hD' hC0
    have h4 := mul_le_mul_of_nonneg_left h1' hN0.le
    have h5 : (N : ℝ) * N * n ≤ (N : ℝ) * N * ((4 * C + 2) * r) := by nlinarith
    exact le_of_mul_le_mul_left h5 (mul_pos hN0 hN0)

section

variable {n r N : ℕ}

def crep (N : ℕ) (x : ZMod N) : ℤ := if x.val ≤ N / 2 then (x.val : ℤ) else (x.val : ℤ) - N

def cperiod (N : ℕ) (j : ℤ) (u : ℤ → Matrix (Fin n) (Fin n) ℂ) (x : ZMod N) :
    Matrix (Fin n) (Fin n) ℂ :=
  u (crep N x) - ((crep N x : ℤ) : ℂ) • ((j : ℂ)⁻¹ • u j)

theorem val_add_cases [NeZero N] (x y : ZMod N) :
    (x + y).val = x.val + y.val ∨ (x + y).val + N = x.val + y.val := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rw [ZMod.val_add]
  rcases lt_or_ge (x.val + y.val) N with h | h
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega

theorem crep_add [NeZero N] (x y : ZMod N) :
    crep N x + crep N y = crep N (x + y) + N ∨ crep N x + crep N y = crep N (x + y) ∨
      crep N x + crep N y + N = crep N (x + y) := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hxy := ZMod.val_lt (x + y)
  have hv := val_add_cases x y
  unfold crep
  split_ifs <;> omega

theorem crep_wrap [NeZero N] (x y : ZMod N) (h : crep N x + crep N y ≠ crep N (x + y)) :
    (x.val ≤ N / 2 ∧ y.val ≤ N / 2 ∧ N / 2 < x.val + y.val) ∨
      (N / 2 < x.val ∧ N / 2 < y.val ∧ x.val + y.val ≤ N + N / 2) := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hxy := ZMod.val_lt (x + y)
  have hv := val_add_cases x y
  unfold crep at h
  split_ifs at h <;> omega

theorem rank_bracket_le (hN : N ≠ 0) {j : ℤ} (hj : j = N ∨ j = -N)
    (u : ℤ → Matrix (Fin n) (Fin n) ℂ) (hu : ∀ a b, (u (a + b) - u a - u b).rank ≤ r) (a b : ℤ)
    (hab : a = b + N ∨ a = b ∨ a + N = b) :
    (u a - u b - ((a - b : ℤ) : ℂ) • ((j : ℂ)⁻¹ • u j)).rank ≤ r := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hp : ((N : ℤ) : ℂ) • ((j : ℂ)⁻¹ • u j) = u N ∨
      ((N : ℤ) : ℂ) • ((j : ℂ)⁻¹ • u j) = -u (-N) := by
    rcases hj with hj | hj
    · left
      rw [hj, smul_smul]
      push_cast
      rw [mul_inv_cancel₀ hNc, one_smul]
    · right
      rw [hj, smul_smul]
      push_cast
      rw [inv_neg, mul_neg, mul_inv_cancel₀ hNc, neg_smul, one_smul]
  rcases hab with rfl | rfl | rfl
  · rw [show b + (N : ℤ) - b = N by ring]
    rcases hp with hp | hp
    · rw [hp]
      exact hu b N
    · rw [hp]
      have e : u (b + N) - u b - -u (-N) = -(u ((b + N) + -N) - u (b + N) - u (-N)) := by
        rw [show b + (N : ℤ) + -N = b by ring]
        abel
      rw [e, B0033.rank_neg']
      exact hu _ _
  · simp
  · rw [show a - (a + (N : ℤ)) = -(N : ℤ) by ring, Int.cast_neg, neg_smul]
    rcases hp with hp | hp
    · rw [hp]
      have e : u a - u (a + N) - -u N = -(u (a + N) - u a - u N) := by abel
      rw [e, B0033.rank_neg']
      exact hu _ _
    · rw [hp, neg_neg]
      have e : u a - u (a + N) - u (-N) = u ((a + N) + -N) - u (a + N) - u (-N) := by
        rw [show a + (N : ℤ) + -N = a by ring]
      rw [e]
      exact hu _ _

theorem cperiod_defect (j : ℤ) (u : ℤ → Matrix (Fin n) (Fin n) ℂ) (x y : ZMod N) :
    cperiod N j u (x + y) - cperiod N j u x - cperiod N j u y =
      (u (crep N x + crep N y) - u (crep N x) - u (crep N y)) -
        (u (crep N x + crep N y) - u (crep N (x + y)) -
          ((crep N x + crep N y - crep N (x + y) : ℤ) : ℂ) • ((j : ℂ)⁻¹ • u j)) := by
  unfold cperiod
  push_cast
  rw [sub_smul, add_smul]
  abel

theorem rank_cperiod_defect [NeZero N] {j : ℤ} (hj : j = N ∨ j = -N)
    (u : ℤ → Matrix (Fin n) (Fin n) ℂ) (hu : ∀ a b, (u (a + b) - u a - u b).rank ≤ r)
    (x y : ZMod N) :
    (cperiod N j u (x + y) - cperiod N j u x - cperiod N j u y).rank ≤ r + r := by
  rw [cperiod_defect]
  refine (B0033.rank_sub_le' _ _).trans ?_
  have h1 := hu (crep N x) (crep N y)
  have h2 := rank_bracket_le (NeZero.ne N) hj u hu (crep N x + crep N y) (crep N (x + y))
    (crep_add x y)
  omega

theorem rank_cperiod_defect_of [NeZero N] {j : ℤ} (u : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (hu : ∀ a b, (u (a + b) - u a - u b).rank ≤ r) (x y : ZMod N)
    (h : crep N x + crep N y = crep N (x + y)) :
    (cperiod N j u (x + y) - cperiod N j u x - cperiod N j u y).rank ≤ r := by
  have h0 : u (crep N x + crep N y) - u (crep N (x + y)) -
      ((crep N x + crep N y - crep N (x + y) : ℤ) : ℂ) • ((j : ℂ)⁻¹ • u j) = 0 := by
    rw [h]
    simp
  rw [cperiod_defect, h0, sub_zero]
  exact hu _ _

theorem rank_cperiod_one (hN : 2 ≤ N) {j : ℤ} (hj : j ≠ 0) (u : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (h1 : u 1 = 0) (hu : IsUnit (u j)) : (cperiod N j u 1).rank = n := by
  have hv : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
  have hc : crep N 1 = 1 := by
    unfold crep
    rw [hv]
    split_ifs <;> omega
  unfold cperiod
  rw [hc, Int.cast_one, h1, zero_sub, one_smul, B0033.rank_neg',
    rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (Int.cast_ne_zero.mpr hj))),
    rank_of_isUnit _ hu, Fintype.card_fin]

theorem rank_cperiod_succ [NeZero N] (hN : 2 ≤ N) {j : ℤ} (hj : j = N ∨ j = -N)
    (u : ℤ → Matrix (Fin n) (Fin n) ℂ) (h1 : u 1 = 0) (hu : IsUnit (u j))
    (hd : ∀ a b, (u (a + b) - u a - u b).rank ≤ r) (x : ZMod N) :
    n + (if x = 0 then r else 0) ≤ (cperiod N j u (x + 1)).rank + (cperiod N j u x).rank + r +
      (if x = ((N / 2 : ℕ) : ZMod N) then r else 0) := by
  have hj0 : j ≠ 0 := by omega
  have hP1 := rank_cperiod_one hN hj0 u h1 hu
  by_cases hx0 : x = 0
  · rw [hx0, zero_add, hP1, ite_eq_left rfl]
    omega
  · rw [ite_eq_right hx0]
    have e : cperiod N j u 1 = (cperiod N j u (x + 1) - cperiod N j u x) -
        (cperiod N j u (x + 1) - cperiod N j u x - cperiod N j u 1) := by abel
    have h2 := B0033.rank_sub_le' (cperiod N j u (x + 1) - cperiod N j u x)
      (cperiod N j u (x + 1) - cperiod N j u x - cperiod N j u 1)
    rw [← e, hP1] at h2
    have h3 := B0033.rank_sub_le' (cperiod N j u (x + 1)) (cperiod N j u x)
    have h4 : (cperiod N j u (x + 1) - cperiod N j u x - cperiod N j u 1).rank ≤
        r + (if x = ((N / 2 : ℕ) : ZMod N) then r else 0) := by
      by_cases hw : crep N x + crep N 1 = crep N (x + 1)
      · exact (rank_cperiod_defect_of u hd x 1 hw).trans (Nat.le_add_right _ _)
      · have hxv := crep_wrap x 1 hw
        have hv : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
        rw [hv] at hxv
        have hxh : x.val = N / 2 := by omega
        have hxe : x = ((N / 2 : ℕ) : ZMod N) := by rw [← hxh, ZMod.natCast_zmod_val]
        rw [ite_eq_left hxe]
        exact rank_cperiod_defect hj u hd x 1
    omega

def wrapCount (N a b : ℕ) : ℕ :=
  if (a ≤ N / 2 ∧ b ≤ N / 2 ∧ N / 2 < a + b) ∨ (N / 2 < a ∧ N / 2 < b ∧ a + b ≤ N + N / 2)
  then 1 else 0

theorem wrap_row_count (N a : ℕ) (ha : a < N) :
    ∑ b ∈ Finset.range N, wrapCount N a b = min a (N - a) := by
  unfold wrapCount
  rw [← Finset.card_filter]
  have e : (Finset.range N).filter (fun b => (a ≤ N / 2 ∧ b ≤ N / 2 ∧ N / 2 < a + b) ∨
      (N / 2 < a ∧ N / 2 < b ∧ a + b ≤ N + N / 2)) =
        Finset.Ico (if a ≤ N / 2 then N / 2 + 1 - a else N / 2 + 1)
          (if a ≤ N / 2 then N / 2 + 1 else N + N / 2 + 1 - a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    split_ifs <;> constructor <;> intro h <;> omega
  rw [e, Nat.card_Ico, Nat.min_def]
  split_ifs <;> omega

theorem four_mul_sum_min (N : ℕ) : 4 * ∑ a ∈ Finset.range N, min a (N - a) ≤ N * N := by
  refine Nat.strong_induction_on N ?_
  intro N ih
  rcases N with _ | _ | N
  · simp
  · simp
  · have h := ih N (by omega)
    have hs : ∀ a ∈ Finset.range N, min (a + 1) (N + 1 + 1 - (a + 1)) = min a (N - a) + 1 := by
      intro a ha
      rw [Finset.mem_range] at ha
      simp only [Nat.min_def]
      split_ifs <;> omega
    have hm0 : min 0 (N + 1 + 1 - 0) = 0 := Nat.zero_min _
    have hm1 : min (N + 1) (N + 1 + 1 - (N + 1)) = 1 := by
      rw [Nat.min_def]
      split_ifs <;> omega
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_congr rfl hs,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hm0, hm1]
    nlinarith

theorem sum_val_zmod (N : ℕ) [NeZero N] (g : ℕ → ℕ) :
    ∑ x : ZMod N, g x.val = ∑ a ∈ Finset.range N, g a := by
  refine Finset.sum_nbij' (fun x => x.val) (fun a => (a : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro a _
    exact Finset.mem_univ _
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro a ha
    exact ZMod.val_cast_of_lt (Finset.mem_range.mp ha)
  · intro x _
    rfl

theorem sum_wrapCount [NeZero N] :
    ∑ x : ZMod N, ∑ y : ZMod N, wrapCount N x.val y.val =
      ∑ a ∈ Finset.range N, min a (N - a) := by
  rw [Finset.sum_congr rfl fun a ha => (wrap_row_count N a (Finset.mem_range.mp ha)).symm,
    ← sum_val_zmod N fun a => ∑ b ∈ Finset.range N, wrapCount N a b]
  exact Finset.sum_congr rfl fun x _ => sum_val_zmod N fun b => wrapCount N x.val b

theorem sum_rank_cperiod_defect [NeZero N] {j : ℤ} (hj : j = N ∨ j = -N)
    (u : ℤ → Matrix (Fin n) (Fin n) ℂ) (hu : ∀ a b, (u (a + b) - u a - u b).rank ≤ r) :
    ∑ x, ∑ y, (cperiod N j u (x + y) - cperiod N j u x - cperiod N j u y).rank ≤
      N * N * r + (∑ a ∈ Finset.range N, min a (N - a)) * r := by
  have hpair : ∀ x y : ZMod N,
      (cperiod N j u (x + y) - cperiod N j u x - cperiod N j u y).rank ≤
        r + wrapCount N x.val y.val * r := by
    intro x y
    by_cases hw : crep N x + crep N y = crep N (x + y)
    · exact (rank_cperiod_defect_of u hu x y hw).trans (Nat.le_add_right _ _)
    · rw [wrapCount, ite_eq_left (crep_wrap x y hw), one_mul]
      exact rank_cperiod_defect hj u hu x y
  calc ∑ x, ∑ y, (cperiod N j u (x + y) - cperiod N j u x - cperiod N j u y).rank ≤
        ∑ x : ZMod N, ∑ y : ZMod N, (r + wrapCount N x.val y.val * r) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpair x y
    _ = N * N * r + (∑ x : ZMod N, ∑ y : ZMod N, wrapCount N x.val y.val) * r := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul, Finset.sum_mul]
        ring
    _ = N * N * r + (∑ a ∈ Finset.range N, min a (N - a)) * r := by rw [sum_wrapCount]

end

theorem cor_reverse_centred (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ (N : ℕ) [NeZero N] (n : ℕ) (P : ZMod N → Matrix (Fin n) (Fin n) ℂ),
      (N : ℝ) * ∑ x, ((P x).rank : ℝ) ≤ C * ∑ x, ∑ y, ((P (x + y) - P x - P y).rank : ℝ))
    (k : Type u) [Field k] [CharZero k] (L : Type v) [AddCommGroup L] [Module k L]
    (M : Type w) [AddCommGroup M] [Module k M] (r : ℕ) (f : ℤ → L →ₗ[k] M)
    (hf : ∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ r) (j : ℤ) :
    ∃ n : ℕ, (f j - j • f 1).rank = n ∧ (n : ℝ) ≤ (5 * C / 2 + 1) * r := by
  have hC1 : 1 ≤ C := by
    have h := hC 1 1 fun _ => 1
    simp [B0033.rank_neg'] at h
    linarith
  let h : ℤ → L →ₗ[k] M := fun a => f a - a • f 1
  have h1 : h 1 = 0 := by simp [h]
  have hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r := fun a b => by
    show ((f (a + b) - (a + b) • f 1) - (f a - a • f 1) - (f b - b • f 1)).rank ≤ r
    rw [B0033.normalise]
    exact hf a b
  have habs : (h j).rank ≤ (h j.natAbs).rank + ((2 * r : ℕ) : Cardinal) := by
    rcases Int.natAbs_eq j with hj | hj
    · rw [← hj]
      exact le_self_add
    · have := B0033.rank_le_rank_neg_add hd j
      rwa [show -j = (j.natAbs : ℤ) by omega] at this
  have hfin : (h j).rank < ℵ₀ :=
    (habs.trans (add_le_add (B0033.rank_natCast_le h1 hd j.natAbs) le_rfl)).trans_lt
      (by rw [← Nat.cast_add]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
  refine ⟨n, hn, ?_⟩
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rcases lt_or_ge j.natAbs 2 with hsmall | hN
  · have hn2 : n ≤ 2 * r := by
      have hc : j = 0 ∨ j = 1 ∨ j = -1 := by omega
      rcases hc with rfl | rfl | rfl
      · have h0 := B0033.rank_at_zero_le hd
        rw [hn] at h0
        have : n ≤ r := by exact_mod_cast h0
        omega
      · rw [h1, LinearMap.rank_zero] at hn
        have : n = 0 := by exact_mod_cast hn.symm
        omega
      · have h0 := B0033.rank_le_rank_neg_add hd (-1)
        rw [neg_neg, h1, LinearMap.rank_zero, zero_add, hn] at h0
        exact_mod_cast h0
    have : (n : ℝ) ≤ 2 * r := by exact_mod_cast hn2
    have h2 := mul_nonneg (sub_nonneg.mpr hC1) hr0
    nlinarith
  · set N := j.natAbs
    have hjN : j = N ∨ j = -N := Int.natAbs_eq j
    have : NeZero N := ⟨by omega⟩
    obtain ⟨u, u1, uj, ud⟩ := exists_int_matrix_model h h1 hd j hn
    obtain ⟨u', u1', uj', ud'⟩ := exists_int_complex_model u u1 uj ud
    have hsucc := rank_cperiod_succ hN hjN u' u1' uj' ud'
    have hdef := sum_rank_cperiod_defect hjN u' ud'
    have hW := four_mul_sum_min N
    set P := cperiod N j u'
    set W := ∑ a ∈ Finset.range N, min a (N - a)
    have hS : ∑ x, (P (x + 1)).rank = ∑ x, (P x).rank :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
    have hsum : N * n + r ≤ 2 * ∑ x, (P x).rank + N * r + r := by
      calc N * n + r = ∑ x : ZMod N, (n + if x = 0 then r else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
              smul_eq_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
        _ ≤ ∑ x : ZMod N, ((P (x + 1)).rank + (P x).rank + r +
              if x = ((N / 2 : ℕ) : ZMod N) then r else 0) :=
            Finset.sum_le_sum fun x _ => hsucc x
        _ = 2 * ∑ x, (P x).rank + N * r + r := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hS,
              Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, Finset.sum_ite_eq',
              ite_eq_left (Finset.mem_univ _)]
            ring
    have hCP := hC N n P
    have h1' : ((N : ℝ) * n + r) ≤ 2 * ((∑ x, (P x).rank : ℕ) : ℝ) + N * r + r := by
      exact_mod_cast hsum
    have hD' : ((∑ x, ∑ y, (P (x + y) - P x - P y).rank : ℕ) : ℝ) ≤ N * N * r + W * r := by
      exact_mod_cast hdef
    have hW' : (4 : ℝ) * W ≤ N * N := by exact_mod_cast hW
    push_cast at h1' hD'
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h3 := mul_le_mul_of_nonneg_left hD' hC0
    have h4 := mul_le_mul_of_nonneg_left h1' hN0.le
    have h5 := mul_le_mul_of_nonneg_left hW' (mul_nonneg hC0 hr0)
    have h6 : (N : ℝ) * N * n ≤ (N : ℝ) * N * ((5 * C / 2 + 1) * r) := by nlinarith
    exact le_of_mul_le_mul_left h6 (mul_pos hN0 hN0)

end

end P0030
