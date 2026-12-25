module

public import P0023.Corollaries
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Tactic.Group

@[expose] public section

namespace P0023

open B0074.Statements

universe u v w

attribute [-simp] Fin.natAdd_eq_addNat

theorem perm_apply_inv {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

theorem perm_inv_apply {α : Type*} (f : Equiv.Perm α) (x : α) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

theorem prism_isSimple {n k : ℕ} {t h : Fin k → Fin n} (hs : IsSimple t h) :
    IsSimple (prismTail t) (prismHead h) := by
  refine ⟨B0074.prism_loopless hs.1, fun g g' hgg => ?_⟩
  induction g using Fin.addCases with
  | left g =>
    induction g using Fin.addCases with
    | left e =>
      induction g' using Fin.addCases with
      | left g' =>
        induction g' using Fin.addCases with
        | left f =>
          simp only [B0074.prismTail_left_left, B0074.prismHead_left_left,
            Fin.castAdd_inj] at hgg
          rw [hs.2 e f hgg]
        | right f => simp [B0074.castAdd_ne_natAdd] at hgg
      | right w => simp [B0074.castAdd_ne_natAdd] at hgg
    | right e =>
      induction g' using Fin.addCases with
      | left g' =>
        induction g' using Fin.addCases with
        | left f => simp [B0074.natAdd_ne_castAdd] at hgg
        | right f =>
          simp only [B0074.prismTail_left_right, B0074.prismHead_left_right,
            Fin.natAdd_inj] at hgg
          rw [hs.2 e f hgg]
      | right w => simp [B0074.natAdd_ne_castAdd] at hgg
  | right v =>
    induction g' using Fin.addCases with
    | left g' =>
      induction g' using Fin.addCases with
      | left f => simp [B0074.natAdd_ne_castAdd] at hgg
      | right f => simp [B0074.castAdd_ne_natAdd] at hgg
    | right w =>
      simp only [B0074.prismTail_right, B0074.prismHead_right, Fin.castAdd_inj,
        Fin.natAdd_inj] at hgg
      rcases hgg with ⟨hvw, -⟩ | ⟨h1, -⟩
      · rw [hvw]
      · exact absurd h1 (B0074.castAdd_ne_natAdd v w)

theorem cor_prism_girth {n k : ℕ} (t h : Fin k → Fin n) (hs : IsSimple t h)
    (htf : TriangleFree t h) (hdeg : ∀ v, 3 ≤ degree t h v) (e : Fin k) :
    IsSimple (prismTail t) (prismHead h) ∧ TriangleFree (prismTail t) (prismHead h) ∧
      ∃ a b c d : Fin (n + n), a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        Adjacent (prismTail t) (prismHead h) a b ∧ Adjacent (prismTail t) (prismHead h) b c ∧
        Adjacent (prismTail t) (prismHead h) c d ∧ Adjacent (prismTail t) (prismHead h) d a := by
  obtain ⟨-, htf', hc⟩ := cor_prism_class t h hs htf hdeg
  obtain ⟨hne, h1, h2, h3, h4⟩ := hc e
  refine ⟨prism_isSimple hs, htf', Fin.castAdd n (t e), Fin.castAdd n (h e), Fin.natAdd n (h e),
    Fin.natAdd n (t e), hne, B0074.castAdd_ne_natAdd _ _, B0074.castAdd_ne_natAdd _ _,
    B0074.castAdd_ne_natAdd _ _, B0074.castAdd_ne_natAdd _ _,
    fun h5 => hs.1 e ((Fin.natAdd_inj n).1 h5).symm, h1, h2, h3, h4⟩

theorem k1222_isSimple : IsSimple k1222Tail k1222Head := by
  unfold IsSimple
  decide

theorem magic_isSimple : IsSimple magicTail magicHead := by
  unfold IsSimple
  decide

theorem petersen_prism_isSimple :
    IsSimple (prismTail petersenTail) (prismHead petersenHead) :=
  prism_isSimple B0074.petersen_isSimple

theorem cube_prism_isSimple : IsSimple (prismTail cubeTail) (prismHead cubeHead) :=
  prism_isSimple cube_isSimple

theorem sum_incidence_of_closed {n k : ℕ} (t h : Fin k → Fin n) (S : Finset (Fin n)) (g : Fin k)
    (hg : t g ∈ S ↔ h g ∈ S) : ∑ v ∈ S, incidence t h v g = 0 := by
  simp only [incidence, Matrix.of_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  by_cases h1 : h g ∈ S
  · rw [ite_eq_left h1, ite_eq_left (hg.2 h1), sub_self]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hg.1 h2)), sub_self]

theorem cor_determinant_component {n k : ℕ} (t h : Fin k → Fin n) {m : ℕ} (hm : 0 < m)
    (b : Fin n → ℤ) {d : ℕ} {X : Fin k → Matrix.unitaryGroup (Fin d) ℂ}
    (hX : UnitarySolution m (incidence t h) b d X) (S : Finset (Fin n))
    (hS : ∀ e, t e ∈ S ↔ h e ∈ S) : (m : ℤ) ∣ d * ∑ v ∈ S, b v := by
  let φ : Matrix.unitaryGroup (Fin d) ℂ →* ℂˣ :=
    (Matrix.detMonoidHom.comp (Matrix.unitaryGroup (Fin d) ℂ).subtype).toHomUnits
  have hφ : ∀ x : Matrix.unitaryGroup (Fin d) ℂ,
      ((φ x : ℂˣ) : ℂ) = Matrix.det (x : Matrix (Fin d) (Fin d) ℂ) := fun x => by
    simp [φ]
  have key : ∀ v, ((∏ g, φ (X g) ^ incidence t h v g : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * b v / m) ^ d := by
    intro v
    have hv := congrArg Matrix.det (hX.2.2 v)
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← hφ,
      ← B0074.map_list_prod_zpow φ X (incidence t h v), ← Fin.prod_univ_def] at hv
    exact hv
  have hprod : ∏ v ∈ S, ∏ g, φ (X g) ^ incidence t h v g = 1 := by
    rw [Finset.prod_comm]
    simp only [prod_zpow_sum_exponent]
    exact Finset.prod_eq_one fun g _ => by
      rw [sum_incidence_of_closed t h S g (hS g), zpow_zero]
  have h1 : ∏ v ∈ S, Complex.exp (2 * Real.pi * Complex.I * b v / m) ^ d = 1 := by
    calc ∏ v ∈ S, Complex.exp (2 * Real.pi * Complex.I * b v / m) ^ d
        = ∏ v ∈ S, ((∏ g, φ (X g) ^ incidence t h v g : ℂˣ) : ℂ) :=
          Finset.prod_congr rfl fun v _ => (key v).symm
      _ = 1 := by rw [← Units.coe_prod, hprod, Units.val_one]
  simp only [← Complex.exp_nat_mul] at h1
  rw [← Complex.exp_sum] at h1
  have e : ∑ v ∈ S, (d : ℂ) * (2 * Real.pi * Complex.I * b v / m) =
      ((d * ∑ v ∈ S, b v : ℤ) : ℂ) * (2 * Real.pi * Complex.I / m) := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, Complex.exp_int_mul, (Complex.isPrimitiveRoot_exp m hm.ne').zpow_eq_one_iff_dvd] at h1
  exact h1

theorem cor_determinant_component_prism {n k : ℕ} (t h : Fin k → Fin n)
    (σ : Fin (k + k + n) → Bool) {m : ℕ} (hm : 0 < m) (b : Fin (n + n) → ℤ) {d : ℕ}
    {X : Fin (k + k + n) → Matrix.unitaryGroup (Fin d) ℂ}
    (hX : UnitarySolution m (prismIncidence t h σ) b d X) (S : Finset (Fin (n + n)))
    (hS : ∀ g, prismTail t g ∈ S ↔ prismHead h g ∈ S) : (m : ℤ) ∣ d * ∑ v ∈ S, b v := by
  unfold prismIncidence at hX
  refine cor_determinant_component _ _ hm b hX S fun g => ?_
  show (if σ g then prismHead h g else prismTail t g) ∈ S ↔
    (if σ g then prismTail t g else prismHead h g) ∈ S
  rcases Bool.eq_false_or_eq_true (σ g) with hσ | hσ
  · rw [ite_eq_left hσ, ite_eq_left hσ]
    exact (hS g).symm
  · rw [ite_eq_right (by simp [hσ]), ite_eq_right (by simp [hσ])]
    exact hS g

theorem exists_potential {R : Type*} [CommRing R] {n k : ℕ} (t h : Fin k → Fin n) (u w : Fin n)
    (huw : Relation.ReflTransGen (Adjacent t h) u w) : ∃ y : Fin k → R, ∀ v,
      ∑ e, (incidence t h v e : R) * y e = (if w = v then 1 else 0) - (if u = v then 1 else 0) := by
  induction huw with
  | refl => exact ⟨0, fun v => by simp⟩
  | tail _ hwx ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩ := hwx
    · subst ht hh
      refine ⟨y + Pi.single e 1, fun v => ?_⟩
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy v, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [incidence, Matrix.of_apply, Int.cast_sub, Int.cast_ite, Int.cast_one,
        Int.cast_zero]
      ring
    · subst ht hh
      refine ⟨y - Pi.single e 1, fun v => ?_⟩
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hy v, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [incidence, Matrix.of_apply, Int.cast_sub, Int.cast_ite, Int.cast_one,
        Int.cast_zero]
      ring

theorem cor_classical_criterion {n k : ℕ} (t h : Fin k → Fin n)
    (hc : ∀ u v, Relation.ReflTransGen (Adjacent t h) u v) (m : ℕ) (b : Fin n → ℤ) :
    (∃ x : Fin k → ZMod m, ∀ v, ∑ e, (incidence t h v e : ZMod m) * x e = b v) ↔
      (m : ℤ) ∣ ∑ v, b v := by
  constructor
  · intro hx
    by_contra hb
    exact B0074.not_exists_solution_of_not_dvd t h b hb hx
  · intro hb
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact ⟨0, fun v => v.elim0⟩
    have hS : ∑ w, (b w : ZMod m) = 0 := by
      rw [← Int.cast_sum]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hb
    choose y hy using fun w => exists_potential (R := ZMod m) t h ⟨0, hn⟩ w (hc ⟨0, hn⟩ w)
    refine ⟨fun e => ∑ w, (b w : ZMod m) * y w e, fun v => ?_⟩
    calc ∑ e, (incidence t h v e : ZMod m) * ∑ w, (b w : ZMod m) * y w e
        = ∑ w, (b w : ZMod m) * ∑ e, (incidence t h v e : ZMod m) * y w e := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ w, (b w : ZMod m) * ((if w = v then 1 else 0) - (if ⟨0, hn⟩ = v then 1 else 0)) :=
          Finset.sum_congr rfl fun w _ => by rw [hy w v]
      _ = b v := by
          rw [Finset.sum_congr rfl fun w _ => mul_sub (b w : ZMod m) _ _, Finset.sum_sub_distrib]
          by_cases hv : (⟨0, hn⟩ : Fin n) = v
          · subst hv
            simp [hS]
          · simp [hv]

theorem adjacent_reorient {n k : ℕ} (t h : Fin k → Fin n) (σ : Fin k → Bool) (x y : Fin n) :
    Adjacent (fun e => if σ e then h e else t e) (fun e => if σ e then t e else h e) x y ↔
      Adjacent t h x y := by
  unfold Adjacent
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    rcases Bool.eq_false_or_eq_true (σ e) with hσ | hσ
    · simp [hσ] at he
      tauto
    · simp [hσ] at he
      tauto
  · rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    rcases Bool.eq_false_or_eq_true (σ e) with hσ | hσ
    · simp [hσ]
      tauto
    · simp [hσ]
      tauto

theorem prism_connected {n k : ℕ} (t h : Fin k → Fin n)
    (hc : ∀ u v, Relation.ReflTransGen (Adjacent t h) u v) :
    ∀ x y, Relation.ReflTransGen (Adjacent (prismTail t) (prismHead h)) x y := by
  have hcc : ∀ u w, Relation.ReflTransGen (Adjacent (prismTail t) (prismHead h))
      (Fin.castAdd n u) (Fin.castAdd n w) := fun u w =>
    Relation.ReflTransGen.lift (Fin.castAdd n) (fun a b hab => (prism_adjacent_cc t h a b).2 hab)
      u w (hc u w)
  have hnn : ∀ u w, Relation.ReflTransGen (Adjacent (prismTail t) (prismHead h))
      (Fin.natAdd n u) (Fin.natAdd n w) := fun u w =>
    Relation.ReflTransGen.lift (Fin.natAdd n) (fun a b hab => (prism_adjacent_nn t h a b).2 hab)
      u w (hc u w)
  intro x y
  rcases castAdd_or_natAdd x with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
    rcases castAdd_or_natAdd y with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact hcc u w
  · exact (hcc u w).tail ((prism_adjacent_cn t h w w).2 rfl)
  · exact (hnn u w).tail ((prism_adjacent_nc t h w w).2 rfl)
  · exact hnn u w

theorem cor_classical_criterion_prism {n k : ℕ} (t h : Fin k → Fin n)
    (hc : ∀ u v, Relation.ReflTransGen (Adjacent t h) u v) (σ : Fin (k + k + n) → Bool) (m : ℕ)
    (b : Fin (n + n) → ℤ) :
    (∃ x : Fin (k + k + n) → ZMod m,
      ∀ v, ∑ e, (prismIncidence t h σ v e : ZMod m) * x e = b v) ↔ (m : ℤ) ∣ ∑ v, b v := by
  unfold prismIncidence
  exact cor_classical_criterion _ _ (fun x y => Relation.ReflTransGen.mono
    (fun a c hac => (adjacent_reorient (prismTail t) (prismHead h) σ a c).2 hac) x y
    (prism_connected t h hc x y)) m b

theorem cor_monomial_entries {D : Type*} [DecidableEq D] {m : ℕ} (hm : 0 < m) {K : Type*}
    [CommRing K] [Nontrivial K] {ζ : K} (hζ : ζ ^ m = 1) {π : Equiv.Perm (D × ZMod m)}
    (hπ : Commute π (B0074.shift D m)) :
    (∀ q', ∃! q, B0074.monomialMatrix ζ π q' q ≠ 0) ∧
      (∀ q, ∃! q', B0074.monomialMatrix ζ π q' q ≠ 0) ∧
      ∀ q' q, B0074.monomialMatrix ζ π q' q ≠ 0 →
        ∃ j : ℕ, B0074.monomialMatrix ζ π q' q = ζ ^ j := by
  have : NeZero m := ⟨by omega⟩
  have hne : ∀ j : ℕ, ζ ^ j ≠ 0 := by
    intro j h0
    have h1 : (ζ ^ j) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
    rw [h0, zero_pow (NeZero.ne m)] at h1
    exact zero_ne_one h1
  have hiff : ∀ q' q, B0074.monomialMatrix ζ π q' q ≠ 0 ↔ (π (q, 0)).1 = q' := by
    intro q' q
    simp only [B0074.monomialMatrix, Matrix.of_apply]
    split_ifs with hq
    · exact ⟨fun _ => hq, fun _ => hne _⟩
    · exact ⟨fun h0 => absurd rfl h0, fun h0 => absurd h0 hq⟩
  have hinj : ∀ q1 q2, (π (q1, 0)).1 = (π (q2, 0)).1 → q1 = q2 := by
    intro q1 q2 h12
    have e : π (q2, (π (q1, 0)).2 - (π (q2, 0)).2) = π (q1, 0) := by
      rw [B0074.apply_of_commute_shift hπ q2 ((π (q1, 0)).2 - (π (q2, 0)).2), ← h12]
      exact Prod.ext rfl (by simp)
    exact (congrArg Prod.fst (π.injective e)).symm
  refine ⟨fun q' => ?_, fun q => ⟨(π (q, 0)).1, (hiff _ _).2 rfl,
    fun y hy => ((hiff _ _).1 hy).symm⟩,
    fun q' q hq => ⟨(π (q, 0)).2.val, ?_⟩⟩
  · have hex : (π ((π⁻¹ (q', 0)).1, 0)).1 = q' := by
      have h1 : π (π⁻¹ (q', 0)) = (q', 0) := perm_apply_inv π _
      rw [← Prod.mk.eta (p := π⁻¹ (q', 0)), B0074.apply_of_commute_shift hπ] at h1
      exact congrArg Prod.fst h1
    exact ⟨_, (hiff _ _).2 hex, fun y hy => hinj _ _ (((hiff _ _).1 hy).trans hex.symm)⟩
  · simp only [B0074.monomialMatrix, Matrix.of_apply]
    rw [ite_eq_left ((hiff q' q).1 hq)]

theorem cor_prism_monomial (n k : ℕ) (t h : Fin k → Fin n) (hs : IsSimple t h)
    (htf : TriangleFree t h) (hdeg : ∀ v, 3 ≤ degree t h v) (σ : Fin (k + k + n) → Bool)
    (m : ℕ) (hm : 2 ≤ m) (b : Fin (n + n) → ℤ) :
    ∃ d, 0 < d ∧ ∃ (π : Fin (k + k + n) → Equiv.Perm (Fin d × ZMod m))
      (X : Fin (k + k + n) → Matrix.unitaryGroup (Fin d) ℂ),
      (∀ g, Commute (π g) (B0074.shift (Fin d) m)) ∧
        UnitarySolution m (prismIncidence t h σ) b d X ∧
        ∀ g, (X g : Matrix (Fin d) (Fin d) ℂ) =
          B0074.monomialMatrix (Complex.exp (2 * Real.pi * Complex.I / m)) (π g) := by
  have : NeZero m := ⟨by omega⟩
  have hm0 : m ≠ 0 := by omega
  obtain ⟨D, _, _, _, X, hX⟩ :=
    B0074.exists_prism_permutation_solution (m := m) ⟨t, h, hs, htf, hdeg⟩ σ b
  set ψ := ((Fintype.equivFin D).prodCongr (Equiv.refl (ZMod m))).permCongrHom
  have hψ : ψ (B0074.shift D m) = B0074.shift (Fin (Fintype.card D)) m := Equiv.ext fun p => by
    obtain ⟨i, j⟩ := p
    show ((Fintype.equivFin D).prodCongr (Equiv.refl (ZMod m))).permCongr (B0074.shift D m)
      (i, j) = _
    simp [Equiv.permCongr_apply, B0074.shift, B0074.shiftHom_apply]
  have hY : B0074.IsGroupSolution m (prismIncidence t h σ) b (fun j => ψ (X j))
      (B0074.shift (Fin (Fintype.card D)) m) := by
    have h0 := hX.map ψ.toMonoidHom
    rwa [show ψ.toMonoidHom (B0074.shift D m) = B0074.shift (Fin (Fintype.card D)) m from hψ] at h0
  have hU := hY.centralizer_shift.map
    (B0074.unitaryHom (B0074.exp_pow_eq_one hm0) (B0074.star_exp_mul_exp hm0))
  refine ⟨Fintype.card D, Fintype.card_pos, fun g => ψ (X g),
    fun g => B0074.unitaryHom (B0074.exp_pow_eq_one hm0) (B0074.star_exp_mul_exp hm0)
      ⟨ψ (X g), Subgroup.mem_centralizer_singleton_iff.2 (hY.comm_J g).eq⟩,
    fun g => hY.comm_J g, ⟨hU.pow_x, hU.comm, fun i => ?_⟩, fun g => rfl⟩
  refine (congrArg Subtype.val (hU.row i)).trans ?_
  rw [← map_zpow, B0074.coe_unitaryHom, Subgroup.coe_zpow]
  change B0074.monomialMatrix _ (B0074.shift (Fin (Fintype.card D)) m ^ b i) = _
  rw [B0074.shift_zpow, B0074.monomialMatrix_shiftHom, toAdd_ofAdd, B0074.exp_pow_val hm0]

section Wreath

variable (D : Type*) (m : ℕ)

def permAct : Equiv.Perm D →* MulAut (D → Multiplicative (ZMod m)) where
  toFun σ :=
    { toFun := fun f q => f (σ⁻¹ q)
      invFun := fun f q => f (σ q)
      left_inv := fun f => funext fun q => congrArg f (perm_inv_apply σ q)
      right_inv := fun f => funext fun q => congrArg f (perm_apply_inv σ q)
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun _ => rfl

theorem permAct_apply (σ : Equiv.Perm D) (f : D → Multiplicative (ZMod m)) (q : D) :
    permAct D m σ f q = f (σ⁻¹ q) :=
  rfl

variable {D m}

def wreathPerm (b : D → Multiplicative (ZMod m)) (σ : Equiv.Perm D) :
    Equiv.Perm (D × ZMod m) where
  toFun p := (σ p.1, Multiplicative.toAdd (b (σ p.1)) + p.2)
  invFun p := (σ⁻¹ p.1, p.2 - Multiplicative.toAdd (b p.1))
  left_inv p := by
    obtain ⟨x, j⟩ := p
    exact Prod.ext (perm_inv_apply σ x)
      (show Multiplicative.toAdd (b (σ x)) + j - Multiplicative.toAdd (b (σ x)) = j by abel)
  right_inv p := by
    obtain ⟨x, j⟩ := p
    refine Prod.ext (perm_apply_inv σ x) ?_
    show Multiplicative.toAdd (b (σ (σ⁻¹ x))) + (j - Multiplicative.toAdd (b x)) = j
    rw [perm_apply_inv]
    abel

theorem wreathPerm_commute (b : D → Multiplicative (ZMod m)) (σ : Equiv.Perm D) :
    Commute (wreathPerm b σ) (B0074.shift D m) := by
  refine Equiv.ext fun p => ?_
  show (σ p.1, Multiplicative.toAdd (b (σ p.1)) + (p.2 + 1)) =
    (σ p.1, Multiplicative.toAdd (b (σ p.1)) + p.2 + 1)
  rw [add_assoc]

theorem commute_of_mem_centralizer (π : Subgroup.centralizer {B0074.shift D m}) :
    Commute (π : Equiv.Perm (D × ZMod m)) (B0074.shift D m) :=
  Subgroup.mem_centralizer_singleton_iff.1 π.2

variable [NeZero m]

def basePerm (π : Equiv.Perm (D × ZMod m)) (hπ : Commute π (B0074.shift D m)) : Equiv.Perm D where
  toFun q := (π (q, 0)).1
  invFun q := (π⁻¹ (q, 0)).1
  left_inv q := by
    have h0 := B0074.apply_of_commute_shift hπ.inv_left (π (q, 0)).1 (π (q, 0)).2
    rw [Prod.mk.eta, perm_inv_apply] at h0
    exact (congrArg Prod.fst h0).symm
  right_inv q := by
    have h0 := B0074.apply_of_commute_shift hπ (π⁻¹ (q, 0)).1 (π⁻¹ (q, 0)).2
    rw [Prod.mk.eta, perm_apply_inv] at h0
    exact (congrArg Prod.fst h0).symm

theorem basePerm_apply (π : Equiv.Perm (D × ZMod m)) (hπ : Commute π (B0074.shift D m)) (q : D) :
    basePerm π hπ q = (π (q, 0)).1 :=
  rfl

def basePermC (π : Subgroup.centralizer {B0074.shift D m}) : Equiv.Perm D :=
  basePerm (π : Equiv.Perm (D × ZMod m)) (commute_of_mem_centralizer π)

theorem basePermC_apply (π : Subgroup.centralizer {B0074.shift D m}) (q : D) :
    basePermC π q = ((π : Equiv.Perm (D × ZMod m)) (q, 0)).1 :=
  rfl

theorem basePermC_mul (π π' : Subgroup.centralizer {B0074.shift D m}) :
    basePermC (π * π') = basePermC π * basePermC π' := by
  refine Equiv.ext fun q => ?_
  rw [Equiv.Perm.mul_apply, basePermC_apply, basePermC_apply, basePermC_apply, Subgroup.coe_mul,
    Equiv.Perm.mul_apply]
  have h0 := B0074.apply_of_commute_shift (commute_of_mem_centralizer π)
    ((π' : Equiv.Perm (D × ZMod m)) (q, 0)).1 ((π' : Equiv.Perm (D × ZMod m)) (q, 0)).2
  rw [Prod.mk.eta] at h0
  rw [h0]

def wreathHom :
    Subgroup.centralizer {B0074.shift D m} →* (D → Multiplicative (ZMod m)) ⋊[permAct D m]
      Equiv.Perm D where
  toFun π := ⟨fun q => Multiplicative.ofAdd (((π : Equiv.Perm (D × ZMod m))
      ((basePermC π)⁻¹ q, 0)).2),
    basePermC π⟩
  map_one' := by
    exact SemidirectProduct.ext (funext fun _ => rfl) (Equiv.ext fun _ => rfl)
  map_mul' π π' := by
    refine SemidirectProduct.ext (funext fun q => ?_) (basePermC_mul π π')
    have h1 : (π' : Equiv.Perm (D × ZMod m))
        ((basePermC π')⁻¹
          ((basePermC π)⁻¹ q), 0) =
        ((basePermC π)⁻¹ q,
          ((π' : Equiv.Perm (D × ZMod m)) ((basePermC π')⁻¹
            ((basePermC π)⁻¹ q), 0)).2) :=
      Prod.ext (perm_apply_inv (basePermC π') _) rfl
    simp only [SemidirectProduct.mul_left, Pi.mul_apply, permAct_apply]
    refine (congrArg Multiplicative.ofAdd ?_).trans (ofAdd_add _ _)
    rw [basePermC_mul π π', mul_inv_rev, Equiv.Perm.mul_apply, Subgroup.coe_mul,
      Equiv.Perm.mul_apply, h1]
    exact congrArg Prod.snd (B0074.apply_of_commute_shift (commute_of_mem_centralizer π) _ _)

theorem cor_wreath :
    ∃ e : Subgroup.centralizer {B0074.shift D m} ≃*
        (D → Multiplicative (ZMod m)) ⋊[permAct D m] Equiv.Perm D,
      ∀ π q, (e π).right q = ((π : Equiv.Perm (D × ZMod m)) (q, 0)).1 ∧
        (e π).left ((e π).right q) =
          Multiplicative.ofAdd (((π : Equiv.Perm (D × ZMod m)) (q, 0)).2) := by
  refine ⟨MulEquiv.ofBijective (wreathHom (D := D) (m := m)) ⟨?_, ?_⟩, fun π q => ⟨rfl, ?_⟩⟩
  · intro π π' he
    have hr : basePermC π = basePermC π' := congrArg SemidirectProduct.right he
    have hl := congrArg SemidirectProduct.left he
    refine Subtype.ext (Equiv.ext fun p => ?_)
    obtain ⟨x, j⟩ := p
    rw [B0074.apply_of_commute_shift (commute_of_mem_centralizer π) x j,
      B0074.apply_of_commute_shift (commute_of_mem_centralizer π') x j]
    have h1 : ((π : Equiv.Perm (D × ZMod m)) (x, 0)).1 =
        ((π' : Equiv.Perm (D × ZMod m)) (x, 0)).1 :=
      congrArg (fun s : Equiv.Perm D => s x) hr
    have h2 := congrFun hl (basePermC π x)
    change Multiplicative.ofAdd (((π : Equiv.Perm (D × ZMod m))
        ((basePermC π)⁻¹
          (basePermC π x), 0)).2) =
      Multiplicative.ofAdd (((π' : Equiv.Perm (D × ZMod m))
        ((basePermC π')⁻¹
          (basePermC π x), 0)).2) at h2
    rw [← hr, perm_inv_apply] at h2
    exact Prod.ext h1 (congrArg (· + j) (Multiplicative.ofAdd.injective h2))
  · rintro ⟨b, σ⟩
    refine ⟨⟨wreathPerm b σ, Subgroup.mem_centralizer_singleton_iff.2 (wreathPerm_commute b σ).eq⟩,
      ?_⟩
    have hσ : basePerm (wreathPerm b σ) (wreathPerm_commute b σ) = σ :=
      Equiv.ext fun _ => rfl
    refine SemidirectProduct.ext (funext fun q => ?_) hσ
    show Multiplicative.ofAdd ((wreathPerm b σ
      ((basePerm (wreathPerm b σ) (wreathPerm_commute b σ))⁻¹ q, 0)).2) = b q
    rw [hσ]
    show Multiplicative.ofAdd (Multiplicative.toAdd (b (σ (σ⁻¹ q))) + 0) = b q
    rw [perm_apply_inv, add_zero, ofAdd_toAdd]
  · show Multiplicative.ofAdd (((π : Equiv.Perm (D × ZMod m))
      ((basePermC π)⁻¹
        (basePermC π q), 0)).2) = _
    rw [perm_inv_apply]

end Wreath

theorem cor_glued_level {n k m : ℕ} (B : B0074.TriangleFreeGraph n k) (c : Fin n → ZMod m)
    (v : Fin n) (a : ZMod m) (q : Fin n × B0074.Coordinates k m) :
    B.Glued c (v, (a, 0)) q ↔ ∃ u, q = (u, (a, 0)) := by
  constructor
  · rintro (rfl | ⟨-, ⟨_, h1, h2⟩ | ⟨_, -, _, _, h1, h2⟩⟩)
    · exact ⟨v, rfl⟩
    · exact ⟨q.1, Prod.ext rfl (h2.trans h1.symm)⟩
    · obtain ⟨rfl, rfl⟩ := B.eq_zero_of_eq_add_smul c h1
      exact ⟨q.1, Prod.ext rfl (by rw [h2, zero_smul, add_zero])⟩
  · rintro ⟨u, rfl⟩
    by_cases hvu : v = u
    · subst hvu
      exact Or.inl rfl
    · exact Or.inr ⟨hvu, Or.inl ⟨a, rfl, rfl⟩⟩

theorem cor_glued_off_level {n k m : ℕ} (B : B0074.TriangleFreeGraph n k) (c : Fin n → ZMod m)
    (p : Fin n × B0074.Coordinates k m) (hp : ∀ a, p.2 ≠ (a, 0)) (w : Fin n) (hw : p.1 ≠ w)
    {y : B0074.Coordinates k m} (hy : B.Glued c p (w, y)) :
    ∃ e, B0074.Joins B.tail B.head e p.1 w ∧ ∃ a j : ZMod m,
      p.2 = (a, 0) + j • B.edgeVector c p.1 e ∧ y = (a, 0) + j • B.edgeVector c w e := by
  rcases hy with h0 | ⟨-, ⟨a, h1, -⟩ | h0⟩
  · exact absurd (congrArg Prod.fst h0) hw
  · exact absurd h1 (hp a)
  · exact h0

theorem cor_glued_off_level_unique {n k m : ℕ} (B : B0074.TriangleFreeGraph n k)
    (c : Fin n → ZMod m) (p : Fin n × B0074.Coordinates k m) (hp : ∀ a, p.2 ≠ (a, 0)) (w : Fin n)
    (hw : p.1 ≠ w) {y y' : B0074.Coordinates k m} (hy : B.Glued c p (w, y))
    (hy' : B.Glued c p (w, y')) : y = y' := by
  obtain ⟨e, he, _, _, h1, h2⟩ := cor_glued_off_level B c p hp w hw hy
  obtain ⟨e', he', _, _, h1', h2'⟩ := cor_glued_off_level B c p hp w hw hy'
  have hee : e = e' := he.eq_of_isSimple B.isSimple he'
  subst hee
  obtain ⟨rfl, rfl⟩ := B.eq_of_add_smul_edgeVector c (h1.symm.trans h1')
  exact h2.trans h2'.symm

section GroupQuotient

variable {r c : ℕ}

def solutionRels (m : ℕ) (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ) :
    Set (FreeGroup (Option (Fin c))) :=
  {g | ∃ j, g = FreeGroup.of (some j) ^ m} ∪
    {g | ∃ j, g = FreeGroup.of (some j) * FreeGroup.of none * (FreeGroup.of (some j))⁻¹ *
      (FreeGroup.of none)⁻¹} ∪
    {g | ∃ i j l, A i j ≠ 0 ∧ A i l ≠ 0 ∧ g = FreeGroup.of (some j) * FreeGroup.of (some l) *
      (FreeGroup.of (some j))⁻¹ * (FreeGroup.of (some l))⁻¹} ∪
    {g | ∃ i, g = ((List.finRange c).map fun j => FreeGroup.of (some j) ^ A i j).prod *
      (FreeGroup.of none ^ b i)⁻¹}

abbrev SolutionGroup (m : ℕ) (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ) : Type :=
  PresentedGroup (solutionRels m A b)

theorem lift_solutionRels {m : ℕ} {A : Matrix (Fin r) (Fin c) ℤ} {b : Fin r → ℤ} {G : Type*}
    [Group G] {x : Fin c → G} {J : G} (hs : B0074.IsGroupSolution m A b x J) :
    ∀ g ∈ solutionRels m A b, FreeGroup.lift (fun o : Option (Fin c) => o.elim J x) g = 1 := by
  intro g hg
  simp only [solutionRels, Set.mem_union, Set.mem_ofPred_eq] at hg
  rcases hg with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, j, l, hj, hl, rfl⟩) | ⟨i, rfl⟩
  · simp only [map_pow, FreeGroup.lift_apply_of, Option.elim_some]
    exact hs.pow_x j
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Option.elim_some, Option.elim_none]
    rw [(hs.comm_J j).eq, mul_inv_cancel_right, mul_inv_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Option.elim_some]
    rw [(hs.comm i j l hj hl).eq, mul_inv_cancel_right, mul_inv_cancel]
  · simp only [map_mul, map_inv, map_zpow, map_list_prod, List.map_map, Function.comp_def,
      FreeGroup.lift_apply_of, Option.elim_some, Option.elim_none]
    rw [hs.row i, mul_inv_cancel]

theorem cor_finite_quotient (n k : ℕ) (t h : Fin k → Fin n) (hs : IsSimple t h)
    (htf : TriangleFree t h) (hdeg : ∀ v, 3 ≤ degree t h v) (σ : Fin (k + k + n) → Bool)
    (m : ℕ) (hm : 0 < m) (b : Fin (n + n) → ℤ) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H)
      (φ : SolutionGroup m (prismIncidence t h σ) b →* H),
      Function.Surjective φ ∧ orderOf (φ (PresentedGroup.of none)) = m := by
  obtain ⟨_, _, _, _, _, hsol, -, hJ⟩ := cor_group_solution t h hs htf hdeg σ m hm b
  refine ⟨(PresentedGroup.toGroup (lift_solutionRels hsol)).range, inferInstance, inferInstance,
    (PresentedGroup.toGroup (lift_solutionRels hsol)).rangeRestrict,
    MonoidHom.rangeRestrict_surjective _, ?_⟩
  rw [← orderOf_injective (PresentedGroup.toGroup (lift_solutionRels hsol)).range.subtype
    Subtype.val_injective]
  show orderOf (PresentedGroup.toGroup (lift_solutionRels hsol) (PresentedGroup.of none)) = m
  rw [PresentedGroup.toGroup.of]
  exact hJ

end GroupQuotient

section CharP

variable {k : Type u} [Field k] {L : Type v} {M : Type w} [AddCommGroup L] [Module k L]
  [AddCommGroup M] [Module k M]

theorem rank_mul_sub_le {r : ℕ} (f : ℤ → L →ₗ[k] M) (hf : ∀ a b, (f (a + b) - f a - f b).rank ≤ r)
    (v : ℤ) : ∀ u : ℕ,
      (f (((u + 1 : ℕ) : ℤ) * v) - ((u + 1 : ℕ) : ℤ) • f v).rank ≤ ((u * r : ℕ) : Cardinal) := by
  intro u
  induction u with
  | zero => simp
  | succ u ih =>
    have e : f (((u + 1 + 1 : ℕ) : ℤ) * v) - ((u + 1 + 1 : ℕ) : ℤ) • f v =
        (f (((u + 1 : ℕ) : ℤ) * v + v) - f (((u + 1 : ℕ) : ℤ) * v) - f v) +
          (f (((u + 1 : ℕ) : ℤ) * v) - ((u + 1 : ℕ) : ℤ) • f v) := by
      rw [show ((u + 1 + 1 : ℕ) : ℤ) * v = ((u + 1 : ℕ) : ℤ) * v + v by push_cast; ring,
        show ((u + 1 + 1 : ℕ) : ℤ) = ((u + 1 : ℕ) : ℤ) + 1 by omega, add_smul, one_smul]
      abel
    rw [e]
    calc _ ≤ (f (((u + 1 : ℕ) : ℤ) * v + v) - f (((u + 1 : ℕ) : ℤ) * v) - f v).rank +
          (f (((u + 1 : ℕ) : ℤ) * v) - ((u + 1 : ℕ) : ℤ) • f v).rank := LinearMap.rank_add_le _ _
      _ ≤ r + ((u * r : ℕ) : Cardinal) := add_le_add (hf _ _) ih
      _ = (((u + 1) * r : ℕ) : Cardinal) := by
          push_cast
          ring

theorem cor_char_p (p : ℕ) [CharP k p] (hp : p ≠ 0) (r : ℕ) (f : ℤ → L →ₗ[k] M)
    (hf : ∀ a b, (f (a + b) - f a - f b).rank ≤ r) (j : ℤ) :
    (f j - j • f 1).rank ≤ ((2 * (p - 1) * r : ℕ) : Cardinal) := by
  let g : ℤ → L →ₗ[k] M := fun a => f a - a • f 1
  have g1 : g 1 = 0 := by simp [g]
  have hg : ∀ a b, (g (a + b) - g a - g b).rank ≤ r := fun a b => by
    show ((f (a + b) - (a + b) • f 1) - (f a - a • f 1) - (f b - b • f 1)).rank ≤ r
    rw [B0074.defect_sub_smul_eq]
    exact hf a b
  have hpz : ∀ x : L →ₗ[k] M, (p : ℤ) • x = 0 := fun x => by
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hp)
  have hpos : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hA : ∀ q : ℤ, (g (p * q)).rank ≤ (((p - 1) * r : ℕ) : Cardinal) := fun q => by
    have h0 := rank_mul_sub_le g hg q (p - 1)
    rw [hp1, hpz, sub_zero] at h0
    exact h0
  show (g j).rank ≤ _
  have hj : j = p * (j / p) + j % p := (Int.mul_ediv_add_emod j p).symm
  have hs0 : 0 ≤ j % p := Int.emod_nonneg j hpos.ne'
  have hsp : j % p < p := Int.emod_lt_of_pos j hpos
  obtain ⟨s, hs⟩ : ∃ s : ℕ, j % p = s := ⟨(j % p).toNat, (Int.toNat_of_nonneg hs0).symm⟩
  rw [hs] at hj hsp
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · rw [hj, Nat.cast_zero, add_zero]
    exact (hA _).trans (by exact_mod_cast Nat.mul_le_mul_right r (by omega))
  · have hB : (g s).rank ≤ (((s - 1) * r : ℕ) : Cardinal) := by
      have h0 := rank_mul_sub_le g hg 1 (s - 1)
      rw [Nat.sub_add_cancel hs1, mul_one, g1, smul_zero, sub_zero] at h0
      exact h0
    have e : g j = (g (p * (j / p) + s) - g (p * (j / p)) - g s) + g (p * (j / p)) + g s := by
      rw [← hj]
      abel
    have hnat : r + (p - 1) * r + (s - 1) * r ≤ 2 * (p - 1) * r := by
      have h3 : 1 + (p - 1) + (s - 1) ≤ 2 * (p - 1) := by omega
      calc r + (p - 1) * r + (s - 1) * r = (1 + (p - 1) + (s - 1)) * r := by ring
        _ ≤ 2 * (p - 1) * r := Nat.mul_le_mul_right r h3
    rw [e]
    calc _ ≤ (g (p * (j / p) + s) - g (p * (j / p)) - g s + g (p * (j / p))).rank + (g s).rank :=
          LinearMap.rank_add_le _ _
      _ ≤ ((g (p * (j / p) + s) - g (p * (j / p)) - g s).rank + (g (p * (j / p))).rank) +
          (g s).rank := add_le_add (LinearMap.rank_add_le _ _) le_rfl
      _ ≤ (r + (((p - 1) * r : ℕ) : Cardinal)) + (((s - 1) * r : ℕ) : Cardinal) :=
          add_le_add (add_le_add (hg _ _) (hA _)) hB
      _ = ((r + (p - 1) * r + (s - 1) * r : ℕ) : Cardinal) := by norm_cast
      _ ≤ ((2 * (p - 1) * r : ℕ) : Cardinal) := by exact_mod_cast hnat

theorem cor_char_p_min (p : ℕ) [CharP k p] (hp : p ≠ 0) (r : ℕ) (f : ℤ → L →ₗ[k] M)
    (hf : ∀ a b, (f (a + b) - f a - f b).rank ≤ r) (j : ℤ) :
    (f j - j • f 1).rank ≤ ((min 76 (2 * (p - 1)) * r : ℕ) : Cardinal) := by
  rcases le_total 76 (2 * (p - 1)) with h0 | h0
  · rw [min_eq_left h0]
    exact thm_near_additive k L M r f hf j
  · rw [min_eq_right h0]
    exact cor_char_p p hp r f hf j

end CharP

section Interval

theorem periodic_defect_internal {k K : Type*} [Field k] [Field K] {n N r : ℕ} [NeZero N]
    (hN : (N : k) ≠ 0) (φ : k →+* K) (g : ℕ → Matrix (Fin n) (Fin n) k)
    (hg : ∀ a b, a + b ≤ N → (g (a + b) - g a - g b).rank ≤ r) (a c : ZMod N) :
    (B0074.periodicExtension φ g N (a + c) - B0074.periodicExtension φ g N a -
      B0074.periodicExtension φ g N c).rank ≤ 2 * r := by
  have hα := ZMod.val_lt a
  have hγ := ZMod.val_lt c
  unfold B0074.periodicExtension
  rw [← map_sub, ← map_sub, RingHom.mapMatrix_apply]
  refine (B0074.rank_map_le φ _).trans ?_
  by_cases h : a.val + c.val < N
  · have hv : (a + c).val = a.val + c.val := by
      rw [ZMod.val_add, Nat.mod_eq_of_lt h]
    have e : g (a + c).val - ((((a + c).val : ℕ) : k) / N) • g N -
        (g a.val - (((a.val : ℕ) : k) / N) • g N) - (g c.val - (((c.val : ℕ) : k) / N) • g N) =
          g (a.val + c.val) - g a.val - g c.val := by
      rw [hv, Nat.cast_add, add_div, add_smul]
      abel
    rw [e]
    exact (hg _ _ h.le).trans (by omega)
  · have hv : (a + c).val = a.val + c.val - N := by
      rw [ZMod.val_add, Nat.mod_eq_sub_mod (show N ≤ a.val + c.val by omega),
        Nat.mod_eq_of_lt (show a.val + c.val - N < N by omega)]
    have e : g (a + c).val - ((((a + c).val : ℕ) : k) / N) • g N -
        (g a.val - (((a.val : ℕ) : k) / N) • g N) - (g c.val - (((c.val : ℕ) : k) / N) • g N) =
          (g (a.val + (N - a.val)) - g a.val - g (N - a.val)) -
            (g ((N - a.val) + (a.val + c.val - N)) - g (N - a.val) - g (a.val + c.val - N)) := by
      rw [show a.val + (N - a.val) = N by omega,
        show N - a.val + (a.val + c.val - N) = c.val by omega, hv,
        Nat.cast_sub (show N ≤ a.val + c.val by omega), Nat.cast_add, sub_div, add_div,
        div_self hN, sub_smul, add_smul, one_smul]
      abel
    rw [e]
    have h1 := hg a.val (N - a.val) (by omega)
    have h2 := hg (N - a.val) (a.val + c.val - N) (by omega)
    exact (B0074.rank_sub_le _ _).trans (by omega)

theorem periodic_zero_internal {k K : Type*} [Field k] [Field K] {n N r : ℕ} [NeZero N]
    (φ : k →+* K) (g : ℕ → Matrix (Fin n) (Fin n) k)
    (hg : ∀ a b, a + b ≤ N → (g (a + b) - g a - g b).rank ≤ r) :
    (B0074.periodicExtension φ g N 0).rank ≤ r := by
  unfold B0074.periodicExtension
  rw [ZMod.val_zero, Nat.cast_zero, zero_div, zero_smul, sub_zero, RingHom.mapMatrix_apply]
  refine (B0074.rank_map_le φ _).trans ?_
  have e : g 0 = -(g (0 + 0) - g 0 - g 0) := by
    rw [add_zero]
    abel
  rw [e, B0074.rank_neg]
  exact hg 0 0 (by omega)

theorem dim_le_internal {k : Type u} [Field k] (r : ℕ) {N n : ℕ} (hN2 : 2 ≤ N)
    (hNk : (N : k) ≠ 0) (g : ℕ → Matrix (Fin n) (Fin n) k) (hg1 : g 1 = 0) (hgN : IsUnit (g N))
    (hg : ∀ a b, a + b ≤ N → (g (a + b) - g a - g b).rank ≤ r) : n ≤ 73 * r := by
  have : NeZero (N : k) := ⟨hNk⟩
  have : NeZero N := ⟨by omega⟩
  have hζ := IsCyclotomicExtension.zeta_spec N k (CyclotomicField N k)
  set ζ := IsCyclotomicExtension.zeta N k (CyclotomicField N k)
  set φ := algebraMap k (CyclotomicField N k)
  set F := B0074.periodicExtension φ g N
  have hF : ∀ a c, (F (a + c) - F a - F c).rank ≤ 2 * r :=
    periodic_defect_internal hNk φ g hg
  let b : Fin (6 + 6) → ℤ := fun v => if v = 0 then 1 else 0
  obtain ⟨D, _, _, _, X, hX⟩ := B0074.exists_prism_permutation_solution (m := N)
    ⟨B0074.k33Tail, B0074.k33Head, B0074.k33_isSimple, B0074.k33_triangleFree,
      B0074.k33_three_le_degree⟩ (fun _ => false) b
  rw [B0074.prismIncidence_false] at hX
  have hU := hX.centralizer_shift.map
    (B0074.monomialHom (K := CyclotomicField N k) hζ.pow_eq_one).toHomUnits
  have hl := B0074.prism_loopless (t := B0074.k33Tail) (h := B0074.k33Head)
    B0074.k33_isSimple.1
  have key := B0074.rank_sum_le_of_solution hζ F hF (prismTail B0074.k33Tail)
    (prismHead B0074.k33Head) hl B0074.k33_prism_head_surjective _ (fun v => (b v : ZMod N))
    hU.pow_x
    (fun v j l hj hl' => hU.comm v j l (B0074.incidence_ne_zero hl hj)
      (B0074.incidence_ne_zero hl hl'))
    (fun v => by
      rw [hU.row v, ← map_zpow, MonoidHom.coe_toHomUnits, B0074.monomialHom_apply,
        Subgroup.coe_zpow]
      change B0074.monomialMatrix ζ (B0074.shift D N ^ b v) = _
      rw [B0074.shift_zpow, B0074.monomialMatrix_shiftHom, toAdd_ofAdd])
  rw [B0074.k33_prism_sum_degree] at key
  have hsum : ∑ v, F (b v : ZMod N) = F 1 + (11 : CyclotomicField N k) • F 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    have e : ∀ v ∈ Finset.univ.erase (0 : Fin (6 + 6)), F (b v : ZMod N) = F 0 := fun v hv => by
      simp [b, Finset.ne_of_mem_erase hv]
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul (CyclotomicField N k)]
    simp [b]
  have h1 : (F 1).rank = n := B0074.rank_periodicExtension_one hN2 hNk φ g hg1 hgN
  have h0 : (F 0).rank ≤ r := periodic_zero_internal φ g hg
  have h2 : F 1 = ∑ v, F (b v : ZMod N) - (11 : CyclotomicField N k) • F 0 := by
    rw [hsum, add_sub_cancel_right]
  have h3 := (B0074.rank_sub_le (∑ v, F (b v : ZMod N)) ((11 : CyclotomicField N k) • F 0)).trans
    (add_le_add key ((B0074.rank_smul_le (11 : CyclotomicField N k) (F 0)).trans h0))
  rw [← h2, h1] at h3
  omega

variable {k : Type u} [Field k] {L : Type v} {M : Type w} [AddCommGroup L] [Module k L]
  [AddCommGroup M] [Module k M]

theorem exists_matrix_model_internal {r : ℕ} (h : ℤ → L →ₗ[k] M) (h1 : h 1 = 0) (N : ℕ)
    (hd : ∀ a b : ℕ, a + b ≤ N → (h ((a : ℤ) + b) - h a - h b).rank ≤ r) {n : ℕ}
    (hn : (h N).rank = n) :
    ∃ f : ℕ → Matrix (Fin n) (Fin n) k, f 1 = 0 ∧ IsUnit (f N) ∧
      ∀ a b, a + b ≤ N → (f (a + b) - f a - f b).rank ≤ r := by
  classical
  set R := LinearMap.range (h N) with hRdef
  have hR : Module.rank k R = n := hn
  have : Module.Finite k R := Module.finite_of_rank_eq_nat hR
  have hRn : Module.finrank k R = n := Module.finrank_eq_of_rank_eq hR
  obtain ⟨L', hL'⟩ := (LinearMap.ker (h N)).exists_isCompl
  obtain ⟨M', hM'⟩ := R.exists_isCompl
  let π : M →ₗ[k] R := R.projectionOnto M' hM'
  let φ : ℤ → L' →ₗ[k] R := fun a => π ∘ₗ h a ∘ₗ L'.subtype
  let e : L' ≃ₗ[k] R :=
    (Submodule.quotientEquivOfIsCompl _ _ hL').symm.trans (h N).quotKerEquivRange
  have he : ∀ x : L', φ N x = e x := by
    intro x
    have h2 : (e x : M) = h N x := by
      simp only [e, LinearEquiv.trans_apply, Submodule.quotientEquivOfIsCompl_symm_apply]
      rfl
    apply Subtype.ext
    rw [h2]
    show ((R.projectionOnto M' hM') (h N x) : M) = h N x
    rw [Submodule.projectionOnto_apply_of_mem_left hM' (LinearMap.mem_range_self _ _)]
  let bR : Module.Basis (Fin n) k R := Module.finBasisOfFinrankEq k R hRn
  let bL : Module.Basis (Fin n) k L' := bR.map e.symm
  refine ⟨fun a => LinearMap.toMatrix bL bR (φ a), ?_, ?_, ?_⟩
  · show LinearMap.toMatrix bL bR (φ ((1 : ℕ) : ℤ)) = 0
    have h0 : φ ((1 : ℕ) : ℤ) = 0 := by
      simp only [φ, Nat.cast_one, h1, LinearMap.zero_comp, LinearMap.comp_zero]
    rw [h0, map_zero]
  · have hN1 : LinearMap.toMatrix bL bR (φ N) = 1 := by
      ext i j
      rw [LinearMap.toMatrix_apply, Module.Basis.map_apply, he, LinearEquiv.apply_symm_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, hij.symm]
    show IsUnit (LinearMap.toMatrix bL bR (φ N))
    rw [hN1]
    exact isUnit_one
  · intro a b hab
    show (LinearMap.toMatrix bL bR (φ ((a + b : ℕ) : ℤ)) - LinearMap.toMatrix bL bR (φ a) -
      LinearMap.toMatrix bL bR (φ b)).rank ≤ r
    rw [← map_sub, ← map_sub]
    have hφ : φ ((a + b : ℕ) : ℤ) - φ a - φ b = π ∘ₗ (h (a + b) - h a - h b) ∘ₗ L'.subtype := by
      simp only [φ, Nat.cast_add, LinearMap.comp_sub, LinearMap.sub_comp]
    rw [hφ, Matrix.rank_eq_finrank_range_toLin _ bR bL, Matrix.toLin_toMatrix]
    have hle : LinearMap.rank (π ∘ₗ (h (a + b) - h a - h b) ∘ₗ L'.subtype) ≤ r :=
      ((LinearMap.rank_comp_le_right _ π).trans (LinearMap.rank_comp_le_left _ _)).trans
        (hd a b hab)
    unfold LinearMap.rank at hle
    rw [← Module.finrank_eq_rank] at hle
    exact_mod_cast hle

theorem rank_le_internal {r : ℕ} {h : ℤ → L →ₗ[k] M} (h1 : h 1 = 0) {N : ℕ}
    (hd : ∀ a b : ℕ, a + b ≤ N → (h ((a : ℤ) + b) - h a - h b).rank ≤ r) :
    ∀ j : ℕ, j ≤ N → (h j).rank ≤ (((j + 1) * r : ℕ) : Cardinal) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := hd 0 0 (by omega)
    rw [Nat.cast_zero] at h0
    rw [Nat.cast_zero, Nat.zero_add, Nat.one_mul]
    have e : h 0 = -(h (0 + 0) - h 0 - h 0) := by
      rw [add_zero]
      abel
    rw [e, B0074.linearMap_rank_neg]
    exact h0
  | succ j ih =>
    intro hj
    have e : h ((j + 1 : ℕ) : ℤ) = h j + (h ((j : ℤ) + ((1 : ℕ) : ℤ)) - h j - h ((1 : ℕ) : ℤ)) := by
      rw [Nat.cast_one, h1, Nat.cast_add, Nat.cast_one]
      abel
    calc (h ((j + 1 : ℕ) : ℤ)).rank
        = (h j + (h ((j : ℤ) + ((1 : ℕ) : ℤ)) - h j - h ((1 : ℕ) : ℤ))).rank := by rw [← e]
      _ ≤ (h j).rank + (h ((j : ℤ) + ((1 : ℕ) : ℤ)) - h j - h ((1 : ℕ) : ℤ)).rank :=
          LinearMap.rank_add_le _ _
      _ ≤ (((j + 1) * r : ℕ) : Cardinal) + r :=
          add_le_add (ih (by omega)) (hd j 1 (by omega))
      _ = (((j + 1 + 1) * r : ℕ) : Cardinal) := by
          push_cast
          ring

theorem cor_interval_nonneg_internal (r N : ℕ) (f : ℤ → L →ₗ[k] M)
    (hf : ∀ a b : ℕ, a + b ≤ N → (f ((a : ℤ) + b) - f a - f b).rank ≤ r) :
    ∀ j : ℕ, j ≤ N → (f j - (j : ℤ) • f 1).rank ≤ ((74 * r : ℕ) : Cardinal) := by
  let h : ℤ → L →ₗ[k] M := fun a => f a - a • f 1
  have h1 : h 1 = 0 := by simp [h]
  have hd : ∀ a b : ℕ, a + b ≤ N → (h ((a : ℤ) + b) - h a - h b).rank ≤ r :=
    fun a b hab => by
      show ((f ((a : ℤ) + b) - ((a : ℤ) + b) • f 1) - (f a - (a : ℤ) • f 1) -
        (f b - (b : ℤ) • f 1)).rank ≤ r
      rw [B0074.defect_sub_smul_eq]
      exact hf a b hab
  have step : ∀ i : ℕ, i + 1 ≤ N → (h ((i + 1 : ℕ) : ℤ)).rank ≤ (h i).rank + r := by
    intro i hi
    have e : h ((i + 1 : ℕ) : ℤ) = h i + (h ((i : ℤ) + ((1 : ℕ) : ℤ)) - h i - h ((1 : ℕ) : ℤ)) := by
      rw [Nat.cast_one, h1, Nat.cast_add, Nat.cast_one]
      abel
    calc (h ((i + 1 : ℕ) : ℤ)).rank
        = (h i + (h ((i : ℤ) + ((1 : ℕ) : ℤ)) - h i - h ((1 : ℕ) : ℤ))).rank := by rw [← e]
      _ ≤ (h i).rank + (h ((i : ℤ) + ((1 : ℕ) : ℤ)) - h i - h ((1 : ℕ) : ℤ)).rank :=
          LinearMap.rank_add_le _ _
      _ ≤ (h i).rank + r := add_le_add le_rfl (hd i 1 hi)
  have h73 : ∀ i : ℕ, 1 ≤ i → i ≤ N → (i : k) ≠ 0 →
      (h i).rank ≤ ((73 * r : ℕ) : Cardinal) := by
    intro i hi1 hiN hik
    rcases Nat.lt_or_ge i 2 with hi | hi
    · obtain rfl : i = 1 := by omega
      rw [Nat.cast_one, h1, LinearMap.rank_zero]
      exact zero_le
    · have hd' : ∀ a b : ℕ, a + b ≤ i → (h ((a : ℤ) + b) - h a - h b).rank ≤ r :=
        fun a b hab => hd a b (by omega)
      have hfin : (h i).rank < Cardinal.aleph0 :=
        (rank_le_internal h1 hd' i le_rfl).trans_lt Cardinal.natCast_lt_aleph0
      obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
      obtain ⟨g, g1, gN, gd⟩ := exists_matrix_model_internal h h1 i hd' hn
      rw [hn]
      exact_mod_cast dim_le_internal r hi hik g g1 gN gd
  intro j hj
  show (h j).rank ≤ _
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0 := rank_le_internal h1 hd 0 (Nat.zero_le N)
    rw [Nat.zero_add, Nat.one_mul] at h0
    exact h0.trans (by exact_mod_cast (by omega : r ≤ 74 * r))
  · by_cases hjk : (j : k) = 0
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hik : (i : k) ≠ 0 := by
        intro hi0
        rw [Nat.cast_add, Nat.cast_one, hi0, zero_add] at hjk
        exact one_ne_zero hjk
      have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact (hik Nat.cast_zero).elim
        · exact hi
      calc (h ((i + 1 : ℕ) : ℤ)).rank ≤ (h i).rank + r := step i hj
        _ ≤ ((73 * r : ℕ) : Cardinal) + r := add_le_add (h73 i hi1 (by omega) hik) le_rfl
        _ = ((74 * r : ℕ) : Cardinal) := by
            push_cast
            ring
    · exact (h73 j (by omega) hj hjk).trans (by exact_mod_cast (by omega : 73 * r ≤ 74 * r))

theorem cor_interval_internal (r N : ℕ) (f : ℤ → L →ₗ[k] M)
    (hf : ∀ a b : ℤ, |a| ≤ N → |b| ≤ N → |a + b| ≤ N → (f (a + b) - f a - f b).rank ≤ r) :
    ∀ j : ℤ, |j| ≤ N → (f j - j • f 1).rank ≤ ((76 * r : ℕ) : Cardinal) := by
  have hpos := cor_interval_nonneg_internal r N f fun a b hab =>
    hf a b (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)
      (abs_le.2 ⟨by omega, by omega⟩)
  have h0 : (f 0).rank ≤ r := by
    have e0 : f 0 = -(f (0 + 0) - f 0 - f 0) := by
      rw [add_zero]
      abel
    rw [e0, B0074.linearMap_rank_neg]
    exact hf 0 0 (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)
      (abs_le.2 ⟨by omega, by omega⟩)
  intro j hj
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · have hn : n ≤ N := by
      have := (abs_le.1 hj).2
      omega
    exact (hpos n hn).trans (by exact_mod_cast (by omega : 74 * r ≤ 76 * r))
  · have hn : n ≤ N := by
      have := (abs_le.1 hj).1
      omega
    have e : f (-(n : ℤ)) - (-(n : ℤ)) • f 1 =
        f 0 - (f n - (n : ℤ) • f 1) - (f (-(n : ℤ) + n) - f (-(n : ℤ)) - f n) := by
      rw [neg_add_cancel, neg_smul]
      abel
    rw [e]
    calc _ ≤ (f 0 - (f n - (n : ℤ) • f 1)).rank +
          (f (-(n : ℤ) + n) - f (-(n : ℤ)) - f n).rank := B0074.linearMap_rank_sub_le _ _
      _ ≤ ((f 0).rank + (f n - (n : ℤ) • f 1).rank) + r :=
          add_le_add (B0074.linearMap_rank_sub_le _ _)
            (hf _ _ (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)
              (abs_le.2 ⟨by omega, by omega⟩))
      _ ≤ (r + ((74 * r : ℕ) : Cardinal)) + r := add_le_add (add_le_add h0 (hpos n hn)) le_rfl
      _ = ((76 * r : ℕ) : Cardinal) := by
          push_cast
          ring

end Interval

section K4

def k4Tail : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

def k4Head : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

theorem k4_isSimple : IsSimple k4Tail k4Head := by
  unfold IsSimple
  decide +kernel

theorem k4_three_le_degree : ∀ v, 3 ≤ degree k4Tail k4Head v := by
  decide +kernel

def k4Pair : Fin 6 → Fin 3 := ![0, 1, 2, 2, 1, 0]

theorem k4_share : ∀ i j : Fin 6, k4Pair i ≠ k4Pair j →
    ∃ v, incidence k4Tail k4Head v i ≠ 0 ∧ incidence k4Tail k4Head v j ≠ 0 := by
  decide

theorem list_prod_mul_of_commute {G : Type*} [Group G] {ι : Type*} (a c : ι → G)
    (hac : ∀ i j, Commute (c i) (a j)) :
    ∀ l : List ι, (l.map fun i => a i * c i).prod = (l.map a).prod * (l.map c).prod
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.prod_cons, list_prod_mul_of_commute a c hac l]
    rw [mul_assoc, ← mul_assoc (c x), (B0074.commute_list_prod_of_forall (c x) a l (hac x)).eq]
    simp only [mul_assoc]

theorem list_prod_central {G : Type*} [Group G] {ι : Type*} (J : G) (β : ι → ℤ) (c : ι → G)
    (hc : ∀ i, Commute (c i) J) :
    ∀ l : List ι, (l.map fun i => J ^ β i * c i).prod = J ^ (l.map β).sum * (l.map c).prod
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, list_prod_central J β c hc l,
      zpow_add]
    rw [mul_assoc, ← mul_assoc (c x), ((hc x).zpow_right _).eq]
    simp only [mul_assoc]

def k4Part {G : Type*} [Group G] (A : Fin 6 → G) (i j : Fin 6) (v : Fin 4) : G :=
  A i ^ incidence k4Tail k4Head v i * A j ^ incidence k4Tail k4Head v j

theorem k4_word {G : Type*} [Group G] (A : Fin 6 → G)
    (hA : ∀ i j : Fin 6, k4Pair i ≠ k4Pair j → Commute (A i) (A j)) (l : List (Fin 4))
    (hl : l = [0, 1, 2, 0, 3, 2, 1, 3] ∨ l = [3, 1, 2, 3, 0, 2, 1, 0]) :
    (l.map fun v => ((List.finRange 6).map fun e => A e ^ incidence k4Tail k4Head v e).prod).prod =
      1 := by
  have q : ∀ i1 i2 j1 j2 : Fin 6, k4Pair i1 ≠ k4Pair j1 → k4Pair i1 ≠ k4Pair j2 →
      k4Pair i2 ≠ k4Pair j1 → k4Pair i2 ≠ k4Pair j2 → ∀ a b c d : ℤ,
        Commute (A i1 ^ a * A i2 ^ b) (A j1 ^ c * A j2 ^ d) :=
    fun i1 i2 j1 j2 h11 h12 h21 h22 a b c d =>
      (((hA _ _ h11).zpow_zpow a c).mul_right ((hA _ _ h12).zpow_zpow a d)).mul_left
        (((hA _ _ h21).zpow_zpow b c).mul_right ((hA _ _ h22).zpow_zpow b d))
  have c34 : (A 3)⁻¹ * (A 4)⁻¹ = (A 4)⁻¹ * (A 3)⁻¹ := (hA 3 4 (by decide)).inv_inv.eq
  have c35 : A 3 * (A 5)⁻¹ = (A 5)⁻¹ * A 3 := (hA 3 5 (by decide)).inv_right.eq
  have c15 : A 1 * ((A 5)⁻¹ * A 3) = (A 5)⁻¹ * (A 1 * A 3) := by
    rw [← mul_assoc, (hA 1 5 (by decide)).inv_right.eq, mul_assoc]
  have c45 : A 4 * A 5 = A 5 * A 4 := (hA 4 5 (by decide)).eq
  have c25 : A 2 * (A 5 * A 4) = A 5 * (A 2 * A 4) := by
    rw [← mul_assoc, (hA 2 5 (by decide)).eq, mul_assoc]
  have c24 : A 2 * A 4 = A 4 * A 2 := (hA 2 4 (by decide)).eq
  have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  have hR : ∀ v : Fin 4,
      ((List.finRange 6).map fun e => A e ^ incidence k4Tail k4Head v e).prod =
        k4Part A 0 5 v * (k4Part A 1 4 v * k4Part A 2 3 v) := by
    intro v
    fin_cases v <;>
      simp [hfr, k4Part, incidence, k4Tail, k4Head, c34, c35, c15, c45, c25, c24]
  rw [List.map_congr_left (fun v _ => hR v),
    list_prod_mul_of_commute (k4Part A 0 5) (fun v => k4Part A 1 4 v * k4Part A 2 3 v)
      (fun _ _ => (q 1 4 0 5 (by decide) (by decide) (by decide) (by decide) _ _ _ _).mul_left
        (q 2 3 0 5 (by decide) (by decide) (by decide) (by decide) _ _ _ _)) l,
    list_prod_mul_of_commute (k4Part A 1 4) (k4Part A 2 3)
      (fun _ _ => q 2 3 1 4 (by decide) (by decide) (by decide) (by decide) _ _ _ _) l]
  rcases hl with rfl | rfl <;> simp [k4Part, incidence, k4Tail, k4Head]

theorem prismIncidence_reorient_self {n k : ℕ} (t h : Fin k → Fin n) (σ : Fin (k + k + n) → Bool) :
    (Matrix.of fun i j => if σ j then -prismIncidence t h σ i j else prismIncidence t h σ i j) =
      prismIncidence t h fun _ => false := by
  ext i j
  rw [Matrix.of_apply, B0074.prismIncidence_eq_reorient t h σ]
  rcases Bool.eq_false_or_eq_true (σ j) with hσ | hσ <;> simp [hσ]

theorem k4_prism_pow_false {G : Type*} [Group G] (m : ℕ) (b : Fin (4 + 4) → ℤ)
    (y : Fin (6 + 6 + 4) → G) (J : G)
    (hs : B0074.IsGroupSolution m (incidence (prismTail k4Tail) (prismHead k4Head)) b y J) :
    J ^ (2 * ∑ v, b v) = 1 := by
  have hA : ∀ i j : Fin 6, k4Pair i ≠ k4Pair j →
      Commute (y (Fin.castAdd 4 (Fin.castAdd 6 i))) (y (Fin.castAdd 4 (Fin.castAdd 6 j))) := by
    intro i j hij
    obtain ⟨v, hvi, hvj⟩ := k4_share i j hij
    exact hs.comm (Fin.castAdd 4 v) _ _ (by rwa [B0074.incidence_prism_castAdd_left_left])
      (by rwa [B0074.incidence_prism_castAdd_left_left])
  have hB : ∀ i j : Fin 6, k4Pair i ≠ k4Pair j →
      Commute (y (Fin.castAdd 4 (Fin.natAdd 6 i))) (y (Fin.castAdd 4 (Fin.natAdd 6 j))) := by
    intro i j hij
    obtain ⟨v, hvi, hvj⟩ := k4_share i j hij
    exact hs.comm (Fin.natAdd 4 v) _ _ (by rwa [B0074.incidence_prism_natAdd_left_right])
      (by rwa [B0074.incidence_prism_natAdd_left_right])
  have hRA : ∀ v : Fin 4, ((List.finRange 6).map fun e =>
      y (Fin.castAdd 4 (Fin.castAdd 6 e)) ^ incidence k4Tail k4Head v e).prod =
        J ^ b (Fin.castAdd 4 v) * y (Fin.natAdd (6 + 6) v) := by
    intro v
    have h0 := hs.row (Fin.castAdd 4 v)
    rw [B0074.prism_row_castAdd] at h0
    exact mul_inv_eq_iff_eq_mul.1 h0
  have hRB : ∀ v : Fin 4, ((List.finRange 6).map fun e =>
      y (Fin.castAdd 4 (Fin.natAdd 6 e)) ^ incidence k4Tail k4Head v e).prod =
        J ^ b (Fin.natAdd 4 v) * (y (Fin.natAdd (6 + 6) v))⁻¹ := by
    intro v
    have h0 := hs.row (Fin.natAdd 4 v)
    rw [B0074.prism_row_natAdd] at h0
    exact eq_mul_inv_of_mul_eq h0
  have hC : ∀ v : Fin 4, Commute (y (Fin.natAdd (6 + 6) v)) J := fun v => hs.comm_J _
  have h2 := k4_word _ hA [3, 1, 2, 3, 0, 2, 1, 0] (Or.inr rfl)
  rw [List.map_congr_left (fun v _ => hRA v),
    list_prod_central J (fun v => b (Fin.castAdd 4 v)) _ hC] at h2
  have h1 := k4_word _ hB [0, 1, 2, 0, 3, 2, 1, 3] (Or.inl rfl)
  rw [List.map_congr_left (fun v _ => hRB v),
    list_prod_central J (fun v => b (Fin.natAdd 4 v)) _ (fun v => (hC v).inv_left)] at h1
  have hinv : ([0, 1, 2, 0, 3, 2, 1, 3].map fun v : Fin 4 => (y (Fin.natAdd (6 + 6) v))⁻¹).prod =
      (([3, 1, 2, 3, 0, 2, 1, 0].map fun v : Fin 4 => y (Fin.natAdd (6 + 6) v)).prod)⁻¹ := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev,
      mul_assoc]
  rw [hinv, eq_inv_of_mul_eq_one_right h2, inv_inv, ← zpow_add] at h1
  have hsum : 2 * ∑ v, b v =
      ([0, 1, 2, 0, 3, 2, 1, 3].map fun v : Fin 4 => b (Fin.natAdd 4 v)).sum +
      ([3, 1, 2, 3, 0, 2, 1, 0].map fun v : Fin 4 => b (Fin.castAdd 4 v)).sum := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_add,
      Fin.sum_univ_four]
    ring
  rw [hsum]
  exact h1

theorem k4_prism_pow {G : Type*} [Group G] (σ : Fin (6 + 6 + 4) → Bool) (m : ℕ)
    (b : Fin (4 + 4) → ℤ) (x : Fin (6 + 6 + 4) → G) (J : G)
    (hs : B0074.IsGroupSolution m (prismIncidence k4Tail k4Head σ) b x J) :
    J ^ (2 * ∑ v, b v) = 1 := by
  have h0 := hs.reorient σ
  rw [prismIncidence_reorient_self, B0074.prismIncidence_false] at h0
  exact k4_prism_pow_false m b _ J h0

noncomputable def unitaryShift (d m : ℕ) [NeZero m] : Matrix.unitaryGroup (Fin d) ℂ :=
  B0074.unitaryHom (B0074.exp_pow_eq_one (NeZero.ne m)) (B0074.star_exp_mul_exp (NeZero.ne m))
    ⟨B0074.shift (Fin d) m, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩

theorem coe_unitaryShift_zpow (d m : ℕ) [NeZero m] (z : ℤ) :
    ((unitaryShift d m ^ z : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * z / m) • 1 := by
  unfold unitaryShift
  rw [← map_zpow, B0074.coe_unitaryHom, Subgroup.coe_zpow]
  change B0074.monomialMatrix _ (B0074.shift (Fin d) m ^ z) = _
  rw [B0074.shift_zpow, B0074.monomialMatrix_shiftHom, toAdd_ofAdd,
    B0074.exp_pow_val (NeZero.ne m)]

theorem k4_prism_no_solution (σ : Fin (6 + 6 + 4) → Bool) (m : ℕ) (hm : 3 ≤ m)
    (b : Fin (4 + 4) → ℤ) (hb : ∑ v, b v = 1) (d : ℕ) (hd : 0 < d)
    (X : Fin (6 + 6 + 4) → Matrix.unitaryGroup (Fin d) ℂ) :
    ¬ UnitarySolution m (prismIncidence k4Tail k4Head σ) b d X := by
  intro hX
  have : NeZero m := ⟨by omega⟩
  have hm0 : m ≠ 0 := by omega
  have hs : B0074.IsGroupSolution m (prismIncidence k4Tail k4Head σ) b X (unitaryShift d m) :=
    { pow_x := hX.1
      comm_J := fun j => Subtype.ext (by
        have h1 := coe_unitaryShift_zpow d m 1
        rw [zpow_one] at h1
        show (X j : Matrix (Fin d) (Fin d) ℂ) * (unitaryShift d m : Matrix (Fin d) (Fin d) ℂ) =
          (unitaryShift d m : Matrix (Fin d) (Fin d) ℂ) * (X j : Matrix (Fin d) (Fin d) ℂ)
        rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul])
      comm := hX.2.1
      row := fun i => Subtype.ext (by rw [coe_unitaryShift_zpow]; exact hX.2.2 i) }
  have hp := k4_prism_pow σ m b X (unitaryShift d m) hs
  rw [hb, mul_one] at hp
  have hv : ((unitaryShift d m ^ (2 : ℤ) : Matrix.unitaryGroup (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ) = 1 :=
    congrArg Subtype.val hp
  rw [coe_unitaryShift_zpow] at hv
  have he := congrFun (congrFun hv ⟨0, hd⟩) ⟨0, hd⟩
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at he
  have hz : Complex.exp (2 * Real.pi * Complex.I / m) ^ 2 = 1 := by
    rw [← Complex.exp_nat_mul]
    convert he using 2
    push_cast
    ring
  have hdvd := ((Complex.isPrimitiveRoot_exp m hm0).pow_eq_one_iff_dvd 2).1 hz
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

end K4

end P0023
