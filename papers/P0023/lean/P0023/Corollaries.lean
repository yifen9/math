module

public import P0023.Graphs
public import P0023.NearAdditive
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace P0023

open B0074.Statements

universe u v

attribute [-simp] Fin.natAdd_eq_addNat

theorem cor_modulus_one_group {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ) :
    B0074.IsGroupSolution 1 A b (fun _ => 1) (B0074.shift Unit 1) where
  pow_x _ := one_pow _
  comm_J _ := Commute.one_left _
  comm _ _ _ _ _ := Commute.one_left _
  row i := by
    rw [B0074.shift_zpow, Subsingleton.elim ((b i : ℤ) : ZMod 1) 0, ofAdd_zero, map_one]
    simp

theorem cor_reduction_converse {Q : Type*} [Group Q] {n k m : ℕ} {t h : Fin k → Fin n}
    (l : Q → ZMod m) (A : Fin k → Q)
    (hAA : ∀ v e f, B0074.IsIncident t h v e → B0074.IsIncident t h v f → Commute (A e) (A f))
    (b : Fin (n + n) → ℤ)
    (hX : B0074.IsGroupSolution m (prismIncidence t h fun _ => false) b
      (Fin.append (Fin.append (fun e => B0074.leftPerm m (A e))
        fun e => B0074.rightPerm m l (A e)⁻¹)
        fun v => B0074.leftPerm m (B0074.rowProduct t h A v) *
          B0074.shift Q m ^ (-b (Fin.castAdd n v)))
      (B0074.shift Q m)) (v : Fin n) (q : Q) :
    l (B0074.rowProduct t h A v * q) =
      ((b (Fin.castAdd n v) + b (Fin.natAdd n v) : ℤ) : ZMod m) + l q := by
  have hcomm : ∀ e f, Commute (A e ^ incidence t h v e) (A f ^ incidence t h v f) := by
    intro e f
    by_cases he : B0074.IsIncident t h v e
    · by_cases hf : B0074.IsIncident t h v f
      · exact (hAA v e f he hf).zpow_zpow _ _
      · rw [B0074.incidence_eq_zero hf, zpow_zero]
        exact Commute.one_right _
    · rw [B0074.incidence_eq_zero he, zpow_zero]
      exact Commute.one_left _
  have hr := hX.row (Fin.natAdd n v)
  rw [B0074.prismIncidence_false, B0074.prism_row_natAdd] at hr
  simp only [Fin.append_left, Fin.append_right] at hr
  rw [B0074.map_list_prod_zpow (B0074.rightPerm m l) (fun e => (A e)⁻¹) (incidence t h v),
    B0074.prod_map_inv_zpow A (incidence t h v) hcomm] at hr
  simp only [B0074.rowProduct] at hr ⊢
  have h2 := congrArg (fun π : Equiv.Perm (Q × ZMod m) => (π (q, 0)).2) hr
  simp only [Equiv.Perm.mul_apply, B0074.rightPerm_apply, B0074.leftPerm_apply,
    B0074.shift_zpow, B0074.shiftHom_apply, toAdd_ofAdd, inv_mul_cancel_left] at h2
  push_cast at h2 ⊢
  linear_combination h2

theorem prod_zpow_sum_exponent {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι) (a : G)
    (f : ι → ℤ) : ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

theorem cor_determinant {n k : ℕ} (t h : Fin k → Fin n) {m : ℕ} (hm : 0 < m) (b : Fin n → ℤ)
    {d : ℕ} {X : Fin k → Matrix.unitaryGroup (Fin d) ℂ}
    (hX : UnitarySolution m (incidence t h) b d X) : (m : ℤ) ∣ d * ∑ v, b v := by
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
  have hprod : ∏ v, ∏ g, φ (X g) ^ incidence t h v g = 1 := by
    rw [Finset.prod_comm]
    simp only [prod_zpow_sum_exponent, B0074.sum_incidence, zpow_zero, Finset.prod_const_one]
  have h1 : ∏ v, Complex.exp (2 * Real.pi * Complex.I * b v / m) ^ d = 1 := by
    calc ∏ v, Complex.exp (2 * Real.pi * Complex.I * b v / m) ^ d
        = ∏ v, ((∏ g, φ (X g) ^ incidence t h v g : ℂˣ) : ℂ) :=
          Finset.prod_congr rfl fun v _ => (key v).symm
      _ = 1 := by rw [← Units.coe_prod, hprod, Units.val_one]
  simp only [← Complex.exp_nat_mul] at h1
  rw [← Complex.exp_sum] at h1
  have e : ∑ v, (d : ℂ) * (2 * Real.pi * Complex.I * b v / m) =
      ((d * ∑ v, b v : ℤ) : ℂ) * (2 * Real.pi * Complex.I / m) := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, Complex.exp_int_mul, (Complex.isPrimitiveRoot_exp m hm.ne').zpow_eq_one_iff_dvd] at h1
  exact h1

theorem cor_determinant_coprime {n k : ℕ} (t h : Fin k → Fin n) {m : ℕ} (hm : 0 < m)
    (b : Fin n → ℤ) {d : ℕ} {X : Fin k → Matrix.unitaryGroup (Fin d) ℂ}
    (hX : UnitarySolution m (incidence t h) b d X) (hb : ¬ (m : ℤ) ∣ ∑ v, b v) :
    ¬ Nat.Coprime m d := fun hc =>
  hb ((Nat.isCoprime_iff_coprime.2 hc).dvd_of_dvd_mul_left (cor_determinant t h hm b hX))

theorem cor_determinant_prism {n k : ℕ} (t h : Fin k → Fin n) (σ : Fin (k + k + n) → Bool)
    {m : ℕ} (hm : 0 < m) (b : Fin (n + n) → ℤ) {d : ℕ}
    {X : Fin (k + k + n) → Matrix.unitaryGroup (Fin d) ℂ}
    (hX : UnitarySolution m (prismIncidence t h σ) b d X) : (m : ℤ) ∣ d * ∑ v, b v := by
  unfold prismIncidence at hX
  exact cor_determinant _ _ hm b hX

theorem cor_determinant_prism_coprime {n k : ℕ} (t h : Fin k → Fin n)
    (σ : Fin (k + k + n) → Bool) {m : ℕ} (hm : 0 < m) (b : Fin (n + n) → ℤ) {d : ℕ}
    {X : Fin (k + k + n) → Matrix.unitaryGroup (Fin d) ℂ}
    (hX : UnitarySolution m (prismIncidence t h σ) b d X) (hb : ¬ (m : ℤ) ∣ ∑ v, b v) :
    ¬ Nat.Coprime m d := fun hc =>
  hb ((Nat.isCoprime_iff_coprime.2 hc).dvd_of_dvd_mul_left (cor_determinant_prism t h σ hm b hX))

theorem rank_le_rank_map {K L : Type*} [Field K] [Field L] (φ : K →+* L) {α β : Type*}
    [Fintype α] [Fintype β] (A : Matrix α β K) : A.rank ≤ (A.map φ).rank := by
  classical
  obtain ⟨S, T, hST⟩ := B0074.exists_mul_mul_eq_one A
  have h : S.map φ * A.map φ * T.map φ = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hST, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have h2 := Matrix.rank_one (n := Fin A.rank) (R := L)
  rw [← h, Fintype.card_fin] at h2
  rw [← h2]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem cor_cyclic_field {K : Type u} [Field K] {N : ℕ} (hN : (N : K) ≠ 0)
    {α β : Type v} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : ZMod N → Matrix α β K) {ρ : ℕ} (hF : ∀ a c, (F (a + c) - F a - F c).rank ≤ ρ)
    (c : ZMod N) : (F c).rank ≤ 37 * ρ := by
  have : NeZero N := ⟨fun h0 => hN (by rw [h0, Nat.cast_zero])⟩
  have : NeZero (N : K) := ⟨hN⟩
  let φ := algebraMap K (CyclotomicField N K)
  refine (rank_le_rank_map φ (F c)).trans
    (cor_cyclic (IsCyclotomicExtension.zeta_spec N K (CyclotomicField N K))
      (fun a => (F a).map φ) (fun a c => ?_) c)
  have e : (F (a + c)).map φ - (F a).map φ - (F c).map φ = (F (a + c) - F a - F c).map φ := by
    ext i j
    simp
  rw [e]
  exact (B0074.rank_map_le φ _).trans (hF a c)

def lowerSlope (x : ℤ) (i : Fin 3) : ℤ :=
  if i = 0 then (2 * x + 2) / 5 else if i = 1 then (x + 2) / 5 else if x % 5 = 0 then 1 else 0

def lowerMap (r : ℕ) (x : ℤ) : Matrix (Fin (3 * r)) (Fin (3 * r)) ℚ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.diagonal fun p : Fin 3 × Fin r => (lowerSlope x p.1 : ℚ))

theorem lowerSlope_defect (x y : ℤ) :
    ∃ c : Fin 3, ∀ i, i ≠ c → lowerSlope (x + y) i - lowerSlope x i - lowerSlope y i = 0 := by
  have rx : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  have ry : y % 5 = 0 ∨ y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4 := by omega
  by_cases h5 : x % 5 = 0 ∨ y % 5 = 0 ∨ (x + y) % 5 = 0
  · refine ⟨2, fun i hi => ?_⟩
    fin_cases i <;> simp [lowerSlope] at hi ⊢ <;>
      rcases rx with rx | rx | rx | rx | rx <;> rcases ry with ry | ry | ry | ry | ry <;> omega
  · simp only [not_or] at h5
    obtain ⟨hx, hy, hxy⟩ := h5
    by_cases h0 : (2 * (x + y) + 2) / 5 - (2 * x + 2) / 5 - (2 * y + 2) / 5 = 0
    · refine ⟨1, fun i hi => ?_⟩
      fin_cases i
      · simpa [lowerSlope] using h0
      · exact absurd rfl hi
      · simp [lowerSlope, hx, hy, hxy]
    · have hD1 : ((x + y) + 2) / 5 - (x + 2) / 5 - (y + 2) / 5 = 0 := by
        rcases rx with rx | rx | rx | rx | rx <;> rcases ry with ry | ry | ry | ry | ry <;> omega
      refine ⟨0, fun i hi => ?_⟩
      fin_cases i
      · exact absurd rfl hi
      · simpa [lowerSlope] using hD1
      · simp [lowerSlope, hx, hy, hxy]

theorem cor_lower_bound (r : ℕ) : ∃ f : ℤ → Matrix (Fin (3 * r)) (Fin (3 * r)) ℚ,
    (∀ a c, (f (a + c) - f a - f c).rank ≤ r) ∧ ∃ j : ℤ, (f j - j • f 1).rank = 3 * r := by
  refine ⟨lowerMap r, fun a c => ?_, 5, ?_⟩
  · obtain ⟨i0, hi0⟩ := lowerSlope_defect a c
    have e : lowerMap r (a + c) - lowerMap r a - lowerMap r c =
        Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.diagonal fun p : Fin 3 × Fin r =>
          ((lowerSlope (a + c) p.1 - lowerSlope a p.1 - lowerSlope c p.1 : ℤ) : ℚ)) := by
      ext i j
      simp only [lowerMap, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.diagonal_apply]
      split_ifs <;> simp
    have hinj : Function.Injective fun p : {p : Fin 3 × Fin r //
        ((lowerSlope (a + c) p.1 - lowerSlope a p.1 - lowerSlope c p.1 : ℤ) : ℚ) ≠ 0} =>
        p.1.2 := by
      intro p q hpq
      have hp : p.1.1 = i0 := by
        by_contra hne
        exact p.2 (by rw [hi0 _ hne, Int.cast_zero])
      have hq : q.1.1 = i0 := by
        by_contra hne
        exact q.2 (by rw [hi0 _ hne, Int.cast_zero])
      exact Subtype.ext (Prod.ext (hp.trans hq.symm) hpq)
    rw [e, Matrix.rank_reindex, Matrix.rank_diagonal]
    exact (Fintype.card_le_of_injective _ hinj).trans (Fintype.card_fin r).le
  · have h1 : lowerMap r 1 = 0 := by
      ext i j
      simp [lowerMap, lowerSlope]
    have hall : ∀ p : Fin 3 × Fin r, ((lowerSlope 5 p.1 : ℤ) : ℚ) ≠ 0 := by
      rintro ⟨i, _⟩
      fin_cases i <;> simp [lowerSlope]
    have hcard : Fintype.card {p : Fin 3 × Fin r // ((lowerSlope 5 p.1 : ℤ) : ℚ) ≠ 0} =
        3 * r := by
      calc Fintype.card {p : Fin 3 × Fin r // ((lowerSlope 5 p.1 : ℤ) : ℚ) ≠ 0}
          = (Finset.univ : Finset (Fin 3 × Fin r)).card :=
            Fintype.card_of_subtype _ fun p => by simp [hall p]
        _ = 3 * r := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [h1, smul_zero, sub_zero, lowerMap, Matrix.rank_reindex, Matrix.rank_diagonal]
    exact hcard

theorem cor_lower_bound_constant (C : ℕ)
    (hC : ∀ f : ℤ → Matrix (Fin 3) (Fin 3) ℚ, (∀ a c, (f (a + c) - f a - f c).rank ≤ 1) →
      ∀ j : ℤ, (f j - j • f 1).rank ≤ C) : 3 ≤ C := by
  obtain ⟨f, hf, j, hj⟩ := cor_lower_bound 1
  exact hj.symm.trans_le (hC f hf j)

theorem castAdd_or_natAdd {n : ℕ} (x : Fin (n + n)) :
    (∃ u, x = Fin.castAdd n u) ∨ ∃ u, x = Fin.natAdd n u := by
  induction x using Fin.addCases with
  | left u => exact Or.inl ⟨u, rfl⟩
  | right u => exact Or.inr ⟨u, rfl⟩

theorem not_adjacent_self {n k : ℕ} {t h : Fin k → Fin n} (hl : ∀ e, t e ≠ h e) (u : Fin n) :
    ¬ Adjacent t h u u := by
  rintro ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact hl e (h1.trans h2.symm)
  · exact hl e (h1.trans h2.symm)

section PrismAdjacency

variable {n k : ℕ} (t h : Fin k → Fin n)

theorem prism_adjacent_cc (u w : Fin n) :
    Adjacent (prismTail t) (prismHead h) (Fin.castAdd n u) (Fin.castAdd n w) ↔
      Adjacent t h u w := by
  unfold Adjacent
  constructor
  · rintro ⟨g, hg⟩
    induction g using Fin.addCases with
    | left g =>
      induction g using Fin.addCases with
      | left e => exact ⟨e, by simpa using hg⟩
      | right e => simp [B0074.natAdd_ne_castAdd] at hg
    | right v => simp [B0074.natAdd_ne_castAdd] at hg
  · rintro ⟨e, he⟩
    exact ⟨Fin.castAdd n (Fin.castAdd k e), by simpa using he⟩

theorem prism_adjacent_nn (u w : Fin n) :
    Adjacent (prismTail t) (prismHead h) (Fin.natAdd n u) (Fin.natAdd n w) ↔
      Adjacent t h u w := by
  unfold Adjacent
  constructor
  · rintro ⟨g, hg⟩
    induction g using Fin.addCases with
    | left g =>
      induction g using Fin.addCases with
      | left e => simp [B0074.castAdd_ne_natAdd] at hg
      | right e => exact ⟨e, by simpa [Fin.natAdd_inj] using hg⟩
    | right v => simp [B0074.castAdd_ne_natAdd] at hg
  · rintro ⟨e, he⟩
    exact ⟨Fin.castAdd n (Fin.natAdd k e), by simpa [Fin.natAdd_inj] using he⟩

theorem prism_adjacent_cn (u w : Fin n) :
    Adjacent (prismTail t) (prismHead h) (Fin.castAdd n u) (Fin.natAdd n w) ↔ u = w := by
  unfold Adjacent
  constructor
  · rintro ⟨g, hg⟩
    induction g using Fin.addCases with
    | left g =>
      induction g using Fin.addCases with
      | left e => simp [B0074.castAdd_ne_natAdd] at hg
      | right e => simp [B0074.natAdd_ne_castAdd] at hg
    | right v =>
      simp [B0074.castAdd_ne_natAdd, B0074.natAdd_ne_castAdd, Fin.natAdd_inj] at hg
      obtain ⟨rfl, rfl⟩ := hg
      rfl
  · rintro rfl
    exact ⟨Fin.natAdd (k + k) u, Or.inl ⟨by simp, by simp⟩⟩

theorem prism_adjacent_nc (u w : Fin n) :
    Adjacent (prismTail t) (prismHead h) (Fin.natAdd n u) (Fin.castAdd n w) ↔ u = w := by
  unfold Adjacent
  constructor
  · rintro ⟨g, hg⟩
    induction g using Fin.addCases with
    | left g =>
      induction g using Fin.addCases with
      | left e => simp [B0074.castAdd_ne_natAdd] at hg
      | right e => simp [B0074.natAdd_ne_castAdd] at hg
    | right v =>
      simp [B0074.castAdd_ne_natAdd, B0074.natAdd_ne_castAdd, Fin.natAdd_inj] at hg
      obtain ⟨rfl, rfl⟩ := hg
      rfl
  · rintro rfl
    exact ⟨Fin.natAdd (k + k) u, Or.inr ⟨by simp, by simp⟩⟩

theorem prism_degree_castAdd (v : Fin n) :
    degree (prismTail t) (prismHead h) (Fin.castAdd n v) = degree t h v + 1 := by
  unfold degree
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [B0074.natAdd_ne_castAdd]

theorem prism_degree_natAdd (v : Fin n) :
    degree (prismTail t) (prismHead h) (Fin.natAdd n v) = degree t h v + 1 := by
  unfold degree
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [B0074.castAdd_ne_natAdd, Fin.natAdd_inj]

end PrismAdjacency

theorem prism_four_le_degree {n k : ℕ} {t h : Fin k → Fin n} (hdeg : ∀ v, 3 ≤ degree t h v) :
    ∀ w, 4 ≤ degree (prismTail t) (prismHead h) w := by
  intro w
  rcases castAdd_or_natAdd w with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [prism_degree_castAdd]
    have := hdeg v
    omega
  · rw [prism_degree_natAdd]
    have := hdeg v
    omega

theorem prism_triangleFree {n k : ℕ} {t h : Fin k → Fin n} (hl : ∀ e, t e ≠ h e)
    (htf : TriangleFree t h) : TriangleFree (prismTail t) (prismHead h) := by
  unfold TriangleFree at htf ⊢
  intro x y z hxy hyz hzx
  rcases castAdd_or_natAdd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases castAdd_or_natAdd y with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases castAdd_or_natAdd z with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
    simp only [prism_adjacent_cc, prism_adjacent_nn, prism_adjacent_cn,
      prism_adjacent_nc] at hxy hyz hzx <;>
    first
    | exact htf _ _ _ hxy hyz hzx
    | (subst_vars; simp_all [not_adjacent_self hl])

theorem cor_prism_class {n k : ℕ} (t h : Fin k → Fin n) (hs : IsSimple t h)
    (htf : TriangleFree t h) (hdeg : ∀ v, 3 ≤ degree t h v) :
    (∀ w, 4 ≤ degree (prismTail t) (prismHead h) w) ∧
      TriangleFree (prismTail t) (prismHead h) ∧
      ∀ e, Fin.castAdd n (t e) ≠ Fin.castAdd n (h e) ∧
        Adjacent (prismTail t) (prismHead h) (Fin.castAdd n (t e)) (Fin.castAdd n (h e)) ∧
        Adjacent (prismTail t) (prismHead h) (Fin.castAdd n (h e)) (Fin.natAdd n (h e)) ∧
        Adjacent (prismTail t) (prismHead h) (Fin.natAdd n (h e)) (Fin.natAdd n (t e)) ∧
        Adjacent (prismTail t) (prismHead h) (Fin.natAdd n (t e)) (Fin.castAdd n (t e)) :=
  ⟨prism_four_le_degree hdeg, prism_triangleFree hs.1 htf, fun e =>
    ⟨fun he => hs.1 e (Fin.castAdd_inj.1 he),
      (prism_adjacent_cc t h _ _).2 (adjacent_tail_head t h e),
      (prism_adjacent_cn t h _ _).2 rfl, (prism_adjacent_nn t h _ _).2 (adjacent_head_tail t h e),
      (prism_adjacent_nc t h _ _).2 rfl⟩⟩

def petersenPath : Fin (10 + 10) → List (Fin (15 + 15 + 10)) :=
  ![[], [2, 5], [1, 8], [0, 11], [2, 12], [1, 13], [0, 14], [0], [1], [2], [30], [2, 5, 31],
    [1, 8, 32], [0, 11, 33], [2, 12, 34], [1, 13, 35], [0, 14, 36], [0, 37], [1, 38], [2, 39]]

def petersenSign : Fin (15 + 15 + 10) → ℤ :=
  ![1, 1, 1, 0, 0, -1, 0, 0, -1, 0, 0, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def petersenPotential (v : Fin (10 + 10)) (e : Fin (15 + 15 + 10)) : ℤ :=
  if e ∈ petersenPath v then petersenSign e else 0

theorem petersenPotential_spec : ∀ v w : Fin (10 + 10),
    ∑ e, incidence (prismTail petersenTail) (prismHead petersenHead) w e * petersenPotential v e =
      (if w = v then 1 else 0) - (if w = 0 then 1 else 0) := by
  decide +kernel

theorem cor_petersen_classical_solution (σ : Fin (15 + 15 + 10) → Bool) (m : ℕ)
    (b : Fin (10 + 10) → ℤ) (hb : (m : ℤ) ∣ ∑ v, b v) :
    ∃ x : Fin (15 + 15 + 10) → ZMod m,
      ∀ v, ∑ e, (prismIncidence petersenTail petersenHead σ v e : ZMod m) * x e = b v := by
  have hS : ∑ v, (b v : ZMod m) = 0 := by
    rw [← Int.cast_sum]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hb
  let x0 : Fin (15 + 15 + 10) → ZMod m := fun e =>
    ∑ v, (b v : ZMod m) * (petersenPotential v e : ZMod m)
  have h0 : ∀ w, ∑ e, (incidence (prismTail petersenTail) (prismHead petersenHead) w e :
      ZMod m) * x0 e = b w := by
    intro w
    have step : ∀ v, ∑ e, (incidence (prismTail petersenTail) (prismHead petersenHead) w e :
        ZMod m) * ((b v : ZMod m) * (petersenPotential v e : ZMod m)) =
        (b v : ZMod m) * (((if w = v then 1 else 0) - (if w = 0 then 1 else 0) : ℤ) : ZMod m) := by
      intro v
      rw [← petersenPotential_spec v w, Int.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by push_cast; ring
    simp only [x0, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun v _ => step v]
    push_cast
    by_cases hw : w = 0
    · subst hw
      simp [mul_sub, Finset.sum_sub_distrib, hS]
    · simp [hw]
  refine ⟨fun e => if σ e then -x0 e else x0 e, fun w => ?_⟩
  rw [← h0 w, B0074.prismIncidence_eq_reorient, B0074.prismIncidence_false]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases Bool.eq_false_or_eq_true (σ e) with hσ | hσ <;> simp [hσ]

theorem connected_of_parent {n k : ℕ} {t h : Fin k → Fin n} (s : Set (Fin n)) (v : Fin n)
    (hv : v ∈ s) (p : Fin n → Fin n) (d : Fin n → ℕ)
    (hp : ∀ x ∈ s, x ≠ v → p x ∈ s ∧ Adjacent t h x (p x) ∧ d (p x) < d x) :
    ((SimpleGraph.fromRel (Adjacent t h)).induce s).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v, hv⟩, fun w => ?_⟩
  obtain ⟨w, hw⟩ := w
  have key : ∀ N w (hw : w ∈ s), d w ≤ N →
      ((SimpleGraph.fromRel (Adjacent t h)).induce s).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
    intro N
    induction N with
    | zero =>
      intro w hw hdw
      by_cases hvw : w = v
      · subst hvw
        exact SimpleGraph.Reachable.refl _
      · have := (hp w hw hvw).2.2
        omega
    | succ N ih =>
      intro w hw hdw
      by_cases hvw : w = v
      · subst hvw
        exact SimpleGraph.Reachable.refl _
      · obtain ⟨hps, hadj, hlt⟩ := hp w hw hvw
        have hne : p w ≠ w := fun heq => by
          rw [heq] at hlt
          exact lt_irrefl _ hlt
        have hadj' : (SimpleGraph.fromRel (Adjacent t h)).Adj (p w) w :=
          (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inr hadj⟩
        exact (ih (p w) hps (by omega)).trans
          (show ((SimpleGraph.fromRel (Adjacent t h)).induce s).Adj ⟨p w, hps⟩ ⟨w, hw⟩ from
            hadj').reachable
  exact key _ w hw le_rfl

theorem minorModel_of_tables {n k n' k' : ℕ} {t h : Fin k → Fin n} {t' h' : Fin k' → Fin n'}
    (β : Fin n → Option (Fin n')) (root : Fin n' → Fin n) (p : Fin n → Fin n) (d : Fin n → ℕ)
    (lift : Fin k' → Fin k) (hroot : ∀ u, β (root u) = some u)
    (hp : ∀ u x, β x = some u → x ≠ root u →
      β (p x) = some u ∧ Adjacent t h x (p x) ∧ d (p x) < d x)
    (hlift : ∀ e, (β (t (lift e)) = some (t' e) ∧ β (h (lift e)) = some (h' e)) ∨
      (β (t (lift e)) = some (h' e) ∧ β (h (lift e)) = some (t' e))) :
    MinorModel t h t' h' β := by
  refine ⟨fun u => connected_of_parent _ (root u) (hroot u) p d fun x hx hxv => hp u x hx hxv,
    ?_⟩
  intro u u' huu
  unfold Adjacent at huu
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := huu
  · rcases hlift e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, _, h1, h2, adjacent_tail_head _ _ _⟩
    · exact ⟨_, _, h2, h1, adjacent_head_tail _ _ _⟩
  · rcases hlift e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, _, h2, h1, adjacent_head_tail _ _ _⟩
    · exact ⟨_, _, h1, h2, adjacent_tail_head _ _ _⟩

def k1222Tail : Fin 18 → Fin 7 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4]

def k1222Head : Fin 18 → Fin 7 := ![1, 2, 3, 4, 5, 6, 3, 4, 5, 6, 3, 4, 5, 6, 5, 6, 5, 6]

def magicTail : Fin 18 → Fin 11 := ![0, 1, 4, 0, 2, 4, 0, 3, 4, 1, 2, 4, 1, 3, 4, 2, 3, 4]

def magicHead : Fin 18 → Fin 11 := ![5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10]

def k1222Branch : Fin (10 + 10) → Fin 7 :=
  ![3, 2, 6, 5, 6, 2, 6, 5, 0, 3, 1, 4, 0, 5, 6, 5, 4, 1, 0, 1]

def k1222Root : Fin 7 → Fin (10 + 10) := ![8, 10, 1, 0, 11, 3, 2]

def k1222Parent : Fin (10 + 10) → Fin (10 + 10) :=
  ![0, 1, 2, 3, 2, 1, 2, 3, 8, 0, 10, 11, 18, 3, 4, 13, 11, 10, 8, 10]

def k1222Depth : Fin (10 + 10) → ℕ := ![0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 2, 1, 2, 2, 1, 1, 1, 1]

def k1222Lift : Fin 18 → Fin (15 + 15 + 10) :=
  ![16, 13, 1, 22, 28, 8, 30, 20, 26, 27, 5, 31, 10, 4, 0, 12, 18, 36]

theorem cor_k1222_minor_model :
    MinorModel (prismTail petersenTail) (prismHead petersenHead) k1222Tail k1222Head
      fun v => some (k1222Branch v) :=
  minorModel_of_tables _ k1222Root k1222Parent k1222Depth k1222Lift (by decide +kernel)
    (by unfold Adjacent; decide +kernel) (by decide +kernel)

theorem cor_k1222_minor :
    IsMinor (prismTail petersenTail) (prismHead petersenHead) k1222Tail k1222Head :=
  ⟨_, cor_k1222_minor_model⟩

def magicBranch : Fin (10 + 10) → Option (Fin 11) :=
  ![some 4, some 3, some 1, some 5, some 5, some 7, some 9, some 4, some 7, some 10, none, some 6,
    some 8, some 0, some 8, some 0, some 4, some 4, some 7, some 2]

def magicRoot : Fin 11 → Fin (10 + 10) := ![13, 2, 19, 1, 0, 3, 11, 5, 12, 6, 9]

def magicParent : Fin (10 + 10) → Fin (10 + 10) :=
  ![0, 1, 2, 3, 3, 5, 6, 0, 5, 9, 10, 11, 12, 13, 12, 13, 17, 7, 8, 19]

def magicDepth : Fin (10 + 10) → ℕ := ![0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 3, 2, 2, 0]

def magicLift : Fin 18 → Fin (15 + 15 + 10) :=
  ![33, 6, 11, 18, 20, 19, 28, 3, 1, 32, 27, 22, 7, 4, 14, 39, 5, 2]

theorem cor_magic_minor_model :
    MinorModel (prismTail petersenTail) (prismHead petersenHead) magicTail magicHead
      magicBranch :=
  minorModel_of_tables _ magicRoot magicParent magicDepth magicLift (by decide +kernel)
    (by unfold Adjacent; decide +kernel) (by decide +kernel)

theorem cor_magic_minor :
    IsMinor (prismTail petersenTail) (prismHead petersenHead) magicTail magicHead :=
  ⟨_, cor_magic_minor_model⟩

def magicCubeBranch : Fin (8 + 8) → Fin 11 := ![5, 5, 4, 4, 6, 0, 6, 7, 8, 1, 4, 9, 2, 2, 10, 3]

def magicCubeRoot : Fin 11 → Fin (8 + 8) := ![5, 9, 12, 15, 2, 0, 4, 7, 8, 11, 14]

def magicCubeParent : Fin (8 + 8) → Fin (8 + 8) :=
  ![0, 0, 2, 2, 4, 5, 4, 7, 8, 9, 2, 11, 12, 12, 14, 15]

def magicCubeDepth : Fin (8 + 8) → ℕ := ![0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0]

def magicCubeLift : Fin 18 → Fin (12 + 12 + 8) :=
  ![9, 25, 4, 2, 28, 10, 7, 31, 11, 12, 20, 16, 17, 23, 13, 18, 15, 22]

theorem cor_magic_cube_minor_model :
    MinorModel (prismTail cubeTail) (prismHead cubeHead) magicTail magicHead
      fun v => some (magicCubeBranch v) :=
  minorModel_of_tables _ magicCubeRoot magicCubeParent magicCubeDepth magicCubeLift
    (by decide +kernel) (by unfold Adjacent; decide +kernel) (by decide +kernel)

theorem cor_magic_cube_minor :
    IsMinor (prismTail cubeTail) (prismHead cubeHead) magicTail magicHead :=
  ⟨_, cor_magic_cube_minor_model⟩

end P0023
