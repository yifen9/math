module

public import P0036Cayley.Rates
public import P0036Cayley.Explicit
public import P0036Cayley.Girth
public import P0036Cayley.Tensor
public import P0036Cayley.Weak

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open scoped ENNReal

theorem fractionalFlowRate_eq_top_of_local {N : Network} (hloc : ∀ i, N.src i = N.snk i) :
    N.fractionalFlowRate = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have hf : N.IsMulticommodityFlow (r : ℝ) (fun _ _ _ => 0) := by
    refine ⟨fun _ _ _ => le_rfl, fun e => ?_, fun i v => ?_⟩
    · simp
    · rw [hloc i, sub_self]
      simp [B0073.Network.netOutflow]
  unfold B0073.Network.fractionalFlowRate
  refine le_iSup_of_le (r : ℝ) (le_iSup_of_le r.2 (le_iSup_of_le ⟨_, hf⟩ ?_))
  rw [ENNReal.ofReal_coe_nnreal]

theorem certifiesRate_of_local {N : Network} (hloc : ∀ i, N.src i = N.snk i) (K : Type*)
    [Field K] (k n : ℕ) : N.CertifiesRate K k n :=
  B0128.Network.certifiesRate_of_routes
    (W := fun _ : N.S × Fin k => ([] : List (N.E × Bool)))
    (fun j hj => absurd (hloc j.1) hj)
    (fun _ => by
      refine le_of_eq_of_le (Fintype.card_eq_zero_iff.2 ⟨fun u => ?_⟩) (Nat.zero_le _)
      exact Fin.elim0 u.1.2)

theorem linearCertificateRate_eq_top_of_local {N : Network} (hloc : ∀ i, N.src i = N.snk i)
    (K : Type*) [Field K] : N.linearCertificateRate K = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  unfold B0082.Network.linearCertificateRate
  refine le_iSup_of_le ⌈r⌉₊ (le_iSup_of_le 1 (le_iSup_of_le one_pos
    (le_iSup_of_le (certifiesRate_of_local hloc K _ 1) ?_)))
  rw [Nat.cast_one, div_one, ← ENNReal.coe_natCast]
  exact ENNReal.coe_le_coe.2 (Nat.le_ceil r)

theorem cor_local_sessions {N : Network} (hloc : ∀ i, N.src i = N.snk i) (K : Type*)
    [Field K] : N.fractionalFlowRate = ⊤ ∧ N.linearCertificateRate K = ⊤ :=
  ⟨fractionalFlowRate_eq_top_of_local hloc, linearCertificateRate_eq_top_of_local hloc K⟩

theorem not_isSpectralPoint_of_subsingleton {F : Type*} [Field F] {ι : Type} [Fintype ι]
    [DecidableEq ι] [Subsingleton ι] (φ : Tensor F ι → ℝ) : ¬ IsSpectralPoint φ := by
  intro hφ
  have hall : ∀ (n : ℕ) (c : (i : ι) → (Tensor.unit F n : Tensor F ι).index i),
      (Tensor.unit F n : Tensor F ι).entry c = 1 := by
    intro n c
    dsimp only [Tensor.unit]
    exact ite_eq_left fun i j => by cases Subsingleton.elim i j; rfl
  have hcard : Fintype.card ((i : ι) → (Tensor.unit F 1 : Tensor F ι).index i) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨fun _ => (0 : Fin 1),
      fun y => funext fun i => Subsingleton.elim (α := Fin 1) (y i) 0⟩
  have h := hφ.monotone (Tensor.unit F 2) (Tensor.unit F 1) ⟨fun _ _ _ => 1, fun b => by
    simp only [Finset.prod_const_one, one_mul, hall, Finset.sum_const, Finset.card_univ, hcard,
      one_smul]⟩
  rw [hφ.normalized, hφ.normalized] at h
  norm_num at h

theorem strassenMetricCone_eq_zero_of_card_le_one {P : Type} [Fintype P] [DecidableEq P]
    (hP : Fintype.card P ≤ 1) : strassenMetricCone.{u} P = {0} := by
  have : Subsingleton P := Fintype.card_le_one_iff_subsingleton.1 hP
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ isClosed_singleton
    rintro d ⟨n, w, m, hm, rfl⟩
    rcases n with _ | n
    · simp
    · obtain ⟨-, F, _, φ, hφ, -⟩ := hm 0
      exact absurd hφ (not_isSpectralPoint_of_subsingleton φ)
  · intro d hd
    rw [Set.mem_singleton_iff.1 hd]
    exact subset_closure ⟨0, fun _ => 0, fun _ => 0, fun k => k.elim0, by simp⟩

theorem cor_distortion_five (M : ℕ) (hM : 238418579101562500 ≤ M) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : Fin M → X),
      IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
      IsFiniteUnionOfPlanarConvexSets X ∧ Function.Injective x ∧
      ∀ d ∈ strassenMetricCone.{u} (Fin M), ∀ L : ℝ,
        (∀ i j, i ≠ j → dist (x i) (x j) ≤ d i j ∧ d i j ≤ L * dist (x i) (x j)) →
          Real.log M / (6 * Real.pi * 626 * Real.log 25) ≤ L := by
  have h25 : certificateFieldSize 5 = 25 :=
    (certificateFieldSize_of_five_le le_rfl).trans (by norm_num)
  have hM' : 4 * certificateFieldSize 5 ^ 12 ≤ M := by
    rw [h25]
    calc 4 * 25 ^ 12 = 238418579101562500 := by norm_num
      _ ≤ M := hM
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, X, i1, i2, x, _, hcat, hdim, hfin, hinj, hd⟩ :=
    thm_distortion.{u} 5 Nat.prime_five M hM'
  have h25r : ((certificateFieldSize 5 : ℕ) : ℝ) = 25 := by
    rw [h25]
    norm_num
  refine ⟨X, i1, i2, x, hcat, hdim, hfin, hinj, fun d hdm L hL => ?_⟩
  calc Real.log M / (6 * Real.pi * 626 * Real.log 25) =
      Real.log M / (6 * Real.pi * (((certificateFieldSize 5 : ℕ) : ℝ) ^ 2 + 1) *
        Real.log (certificateFieldSize 5)) := by
        rw [h25r]
        norm_num
    _ ≤ L := hd d hdm L hL

theorem cor_weak_block {N : Network} {P : Type} [Fintype P] [DecidableEq P] {ι : N.V → P}
    {K : Type} [Field K] [Fintype K] {k n : ℕ} (hcert : N.CertifiesRate K k n)
    (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2) (hterm : ∀ i, N.src i ≠ N.snk i)
    (hι : Function.Injective ι) {d : P → P → ℝ} (hd : d ∈ weakStrassenMetricCone.{u} P) :
    (k : ℝ) * ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤
      n * ∑ e, (N.cap e : ℝ) * d (ι (N.ends e).1) (ι (N.ends e).2) := by
  have h := weak_sum_le_sum_of_mem_cone (N := blowup N k n) (ι := ι)
    (certifiesRate_blowup hcert) (fun _ => rfl) (fun e => hloop e.1) (fun j => hterm j.1) hι hd
  have h1 : ∑ j : (blowup N k n).S, d (ι ((blowup N k n).src j)) (ι ((blowup N k n).snk j)) =
      (k : ℝ) * ∑ i, d (ι (N.src i)) (ι (N.snk i)) := by
    change ∑ j : N.S × Fin k, d (ι (N.src j.1)) (ι (N.snk j.1)) = _
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have h2 : ∑ e : (blowup N k n).E,
      d (ι ((blowup N k n).ends e).1) (ι ((blowup N k n).ends e).2) =
      n * ∑ e, (N.cap e : ℝ) * d (ι (N.ends e).1) (ι (N.ends e).2) := by
    change ∑ s : (Σ e : N.E, Fin (N.cap e * n)), d (ι (N.ends s.1).1) (ι (N.ends s.1).2) = _
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  calc (k : ℝ) * ∑ i, d (ι (N.src i)) (ι (N.snk i)) = _ := h1.symm
    _ ≤ _ := h
    _ = _ := h2

theorem cor_network_distortion_ratio (N : Network) [Nonempty N.S] {M : ℕ} (ι : N.V → Fin M)
    (hι : Function.Injective ι) {ℓ : ℝ} {m r : ℕ} (hℓ0 : 0 < ℓ) (hℓπ : ℓ < Real.pi)
    (hG : N.underlyingGraph.Connected)
    (hcyc : ∀ v (c : N.underlyingGraph.Walk v v), c.IsCycle → m ≤ c.length)
    (hm : 2 * Real.pi ≤ ℓ * m)
    (hpath : ∀ i (q : N.underlyingGraph.Walk (N.src i) (N.snk i)), r ≤ q.length)
    (hr : Real.pi ≤ ℓ * r) (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2)
    (hterm : ∀ i, N.src i ≠ N.snk i)
    (hcone : ∀ d ∈ strassenMetricCone.{u} (Fin M),
      ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2))
    (hℓ : ℓ = 2 * Real.pi / m) {a : ℝ} (ha : 0 < a)
    (hE : (Fintype.card N.E : ℝ) ≤ a * Fintype.card N.S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : Fin M → X),
      IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
      IsUnitConeBall N.underlyingGraph ℓ X ∧
      IsFiniteUnionOfPlanarConvexSets X ∧ Function.Injective x ∧
      ∀ d ∈ strassenMetricCone.{u} (Fin M), ∀ L : ℝ,
        (∀ i j, i ≠ j → dist (x i) (x j) ≤ d i j ∧ d i j ≤ L * dist (x i) (x j)) →
          (m : ℝ) / (Real.pi * a) ≤ L := by
  obtain ⟨X, i1, i2, x, h1, h2, h3, h4, h5, h6⟩ := B0128.distortion_of_network_ball N ι hι hℓ0
    hℓπ hG hcyc hm hpath hr hloop hterm hcone
  refine ⟨X, i1, i2, x, h1, h2, h3, h4, h5, fun d hd L hL => ?_⟩
  have hb := h6 d hd L hL
  have hS : (1 : ℝ) ≤ Fintype.card N.S := by exact_mod_cast Fintype.card_pos
  have hm0 : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [hℓ, h, Nat.cast_zero, div_zero] at hℓ0
      exact absurd hℓ0 (lt_irrefl 0)
    · exact_mod_cast h
  have hℓm : ℓ * m = 2 * Real.pi := by
    rw [hℓ]
    exact div_mul_cancel₀ _ hm0.ne'
  have hE0 : (0 : ℝ) ≤ Fintype.card N.E := Nat.cast_nonneg _
  have hL0 : 0 < L := by
    by_contra hL'
    push Not at hL'
    have : L * ℓ * Fintype.card N.E ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hL' hℓ0.le) hE0
    linarith
  have h2' : 2 ≤ L * ℓ * a := by
    have : L * ℓ * Fintype.card N.E ≤ L * ℓ * (a * Fintype.card N.S) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    nlinarith
  have h3' := mul_le_mul_of_nonneg_right h2' hm0.le
  have e : L * ℓ * a * m = 2 * Real.pi * (L * a) := by
    rw [← hℓm]
    ring
  rw [div_le_iff₀ (mul_pos Real.pi_pos ha)]
  nlinarith [Real.pi_pos]

theorem strassenMetricCone_nonneg {P : Type} [Fintype P] [DecidableEq P] {d : P → P → ℝ}
    (hd : d ∈ strassenMetricCone.{u} P) (x y : P) : 0 ≤ d x y := by
  have hclosed : IsClosed {d : P → P → ℝ | 0 ≤ d x y} :=
    isClosed_le continuous_const ((continuous_apply y).comp (continuous_apply x))
  refine closure_minimal (fun d' hd' => ?_) hclosed hd
  obtain ⟨n, w, m, hm, rfl⟩ := hd'
  simp only [Set.mem_ofPred_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_nonneg fun k _ => mul_nonneg (hm k).1 ?_
  obtain ⟨-, F, _, φ, hφ, c, hc, hmk⟩ := hm k
  rw [hmk]
  unfold strassenDist
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hc.le (Real.logb_nonneg one_lt_two (hφ.one_le_pairUnit (by norm_num) x y))

theorem strassenMetricCone_self {P : Type} [Fintype P] [DecidableEq P] {d : P → P → ℝ}
    (hd : d ∈ strassenMetricCone.{u} P) (x : P) : d x x = 0 := by
  have hclosed : IsClosed {d : P → P → ℝ | d x x = 0} :=
    isClosed_eq ((continuous_apply x).comp (continuous_apply x)) continuous_const
  refine closure_minimal (fun d' hd' => ?_) hclosed hd
  obtain ⟨n, w, m, hm, rfl⟩ := hd'
  simp only [Set.mem_ofPred_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨-, F, _, φ, hφ, c, hc, hmk⟩ := hm k
  rw [hmk]
  simp [strassenDist]

def pathNetwork (n : ℕ) : Network where
  V := Fin (n + 1)
  E := Fin n
  S := Unit
  ends e := (e.castSucc, e.succ)
  cap _ := 1
  src _ := 0
  snk _ := Fin.last n

theorem pathNetwork_loop (n : ℕ) (e : (pathNetwork n).E) :
    ((pathNetwork n).ends e).1 ≠ ((pathNetwork n).ends e).2 :=
  (show Fin.castSucc (e : Fin n) < Fin.succ e from Fin.castSucc_lt_succ).ne

theorem pathNetwork_isSimple (n : ℕ) : (pathNetwork n).IsSimple := by
  refine ⟨pathNetwork_loop n, fun (e f : Fin n) h => ?_⟩
  rcases h with h | h
  · exact Fin.castSucc_injective _ (congrArg Prod.fst h)
  · have h1 : ((Fin.castSucc (e : Fin n) : Fin (n + 1)) : ℕ) =
        (Fin.succ (f : Fin n) : Fin (n + 1)) :=
      congrArg (fun x : Fin (n + 1) × Fin (n + 1) => (x.1 : ℕ)) h
    have h2 : ((Fin.succ (e : Fin n) : Fin (n + 1)) : ℕ) =
        (Fin.castSucc (f : Fin n) : Fin (n + 1)) :=
      congrArg (fun x : Fin (n + 1) × Fin (n + 1) => (x.2 : ℕ)) h
    rw [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega

theorem pathNetwork_connected (n : ℕ) : (pathNetwork n).underlyingGraph.Connected := by
  have hr : ∀ i (hi : i < n + 1), (pathNetwork n).underlyingGraph.Reachable
      (⟨0, by omega⟩ : Fin (n + 1)) ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => exact fun _ => SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans
        (B0082.Network.adj_of_ends (pathNetwork n) (e := (⟨i, by omega⟩ : Fin n))
          (pathNetwork_loop n _)).reachable
  have hpre : (pathNetwork n).underlyingGraph.Preconnected := fun (u v : Fin (n + 1)) =>
    (hr u.1 u.2).symm.trans (hr v.1 v.2)
  exact @SimpleGraph.Connected.mk _ _ hpre ⟨(⟨0, by omega⟩ : Fin (n + 1))⟩

theorem fin_castSucc_eq_zero_or_succ_eq_zero {n : ℕ} (hn : 0 < n) (e : Fin n) :
    (Fin.castSucc e = 0 ∨ Fin.succ e = 0) ↔ e = ⟨0, hn⟩ := by
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
  omega

theorem fin_castSucc_eq_last_or_succ_eq_last {n : ℕ} (hn : 0 < n) (e : Fin n) :
    (Fin.castSucc e = Fin.last n ∨ Fin.succ e = Fin.last n) ↔ e = ⟨n - 1, by omega⟩ := by
  have := e.isLt
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
  omega

theorem pathNetwork_isLeaf_zero {n : ℕ} (hn : 0 < n) :
    (pathNetwork n).IsLeaf (0 : Fin (n + 1)) := by
  unfold B0073.Network.IsLeaf
  rw [Finset.card_eq_one]
  refine ⟨(⟨0, hn⟩ : Fin n), ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (fin_castSucc_eq_zero_or_succ_eq_zero hn e).trans Finset.mem_singleton.symm

theorem pathNetwork_isLeaf_last {n : ℕ} (hn : 0 < n) :
    (pathNetwork n).IsLeaf (Fin.last n) := by
  unfold B0073.Network.IsLeaf
  rw [Finset.card_eq_one]
  refine ⟨(⟨n - 1, by omega⟩ : Fin n), ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (fin_castSucc_eq_last_or_succ_eq_last hn e).trans Finset.mem_singleton.symm

theorem pathNetwork_hasLeafTerminals {n : ℕ} (hn : 0 < n) : (pathNetwork n).HasLeafTerminals :=
  ⟨fun a b _ => Subsingleton.elim (α := Unit) a b, fun a b _ => Subsingleton.elim (α := Unit) a b,
    fun _ _ => show (0 : Fin (n + 1)) ≠ Fin.last n from
      Fin.ne_of_val_ne (by rw [Fin.val_zero, Fin.val_last]; omega),
    fun _ => ⟨pathNetwork_isLeaf_zero hn, pathNetwork_isLeaf_last hn⟩⟩

theorem pathNetwork_degree_le (n : ℕ) (v : (pathNetwork n).V) : (pathNetwork n).degree v ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin n))

theorem pathNetwork_one_certifiesRate (K : Type*) [Field K] :
    (pathNetwork 1).CertifiesRate K 1 1 := by
  refine B0128.Network.certifiesRate_of_routes
    (W := fun _ => ([((0 : Fin 1), true)] : List (Fin 1 × Bool))) (fun _ _ => ⟨rfl, rfl⟩)
    fun e => Fintype.card_le_one_iff.2 fun a b => ?_
  obtain ⟨⟨⟨i, t⟩, k⟩, ha⟩ := a
  obtain ⟨⟨⟨i', t'⟩, k'⟩, hb⟩ := b
  obtain rfl : i = i' := Subsingleton.elim (α := Unit) i i'
  obtain rfl : t = t' := Subsingleton.elim (α := Fin 1) t t'
  obtain rfl : k = k' := Subsingleton.elim (α := Fin 1) k k'
  rfl

theorem pathNetwork_two_certifiesRate (K : Type*) [Field K] :
    (pathNetwork 2).CertifiesRate K 1 1 := by
  refine B0128.Network.certifiesRate_of_routes
    (W := fun _ => ([((0 : Fin 2), true), ((1 : Fin 2), true)] : List (Fin 2 × Bool)))
    (fun _ _ => ⟨rfl, rfl, rfl⟩) fun e => Fintype.card_le_one_iff.2 fun a b => ?_
  obtain ⟨⟨⟨i, t⟩, k⟩, ha⟩ := a
  obtain ⟨⟨⟨i', t'⟩, k'⟩, hb⟩ := b
  obtain rfl : i = i' := Subsingleton.elim (α := Unit) i i'
  obtain rfl : t = t' := Subsingleton.elim (α := Fin 1) t t'
  have hk : ∀ k : Fin 2,
      (([((0 : Fin 2), true), ((1 : Fin 2), true)] : List (Fin 2 × Bool)).get k).1 = k := by
    decide
  obtain rfl : k = k' := Fin.ext (congrArg Fin.val
    (((hk k).symm.trans (ha.trans hb.symm)).trans (hk k')))
  rfl

theorem strassenMetricCone_triangle {P : Type} [Fintype P] [DecidableEq P] {d : P → P → ℝ}
    (hd : d ∈ strassenMetricCone.{u} P) (x y z : P) : d x z ≤ d x y + d y z := by
  by_cases hxz : x = z
  · subst hxz
    rw [strassenMetricCone_self hd]
    exact add_nonneg (strassenMetricCone_nonneg hd _ _) (strassenMetricCone_nonneg hd _ _)
  by_cases hxy : x = y
  · subst hxy
    rw [strassenMetricCone_self hd, zero_add]
  by_cases hyz : y = z
  · subst hyz
    rw [strassenMetricCone_self hd, add_zero]
  have hinj : Function.Injective (![x, y, z] : Fin 3 → P) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have h := B0128.Network.sum_le_sum_of_mem_strassenMetricCone_of_finite (N := pathNetwork 2)
    (K := ZMod 2) (ι := (![x, y, z] : Fin 3 → P)) (pathNetwork_two_certifiesRate _)
    (fun _ => rfl) (pathNetwork_loop 2)
    (fun _ => show (0 : Fin 3) ≠ Fin.last 2 by decide) hinj hd
  change ∑ _i : Unit, d x z ≤
    ∑ e : Fin 2, d ((![x, y, z] : Fin 3 → P) e.castSucc) ((![x, y, z] : Fin 3 → P) e.succ) at h
  simpa [Fin.sum_univ_two] using h

theorem cor_strassen_metric {P : Type} [Fintype P] [DecidableEq P] {d : P → P → ℝ}
    (hd : d ∈ strassenMetricCone.{u} P) (x y z : P) :
    d x z ≤ d x y + d y z ∧ 0 ≤ d x y ∧ d x x = 0 :=
  ⟨strassenMetricCone_triangle hd x y z, strassenMetricCone_nonneg hd x y,
    strassenMetricCone_self hd x⟩

theorem log_le_comparison_bound {p : ℕ} (hp : p.Prime) {M : ℕ} (hM2 : 2 ≤ M)
    (hM : M < 4 * certificateFieldSize p ^ 16) :
    Real.log M ≤
      8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) * Real.log (certificateFieldSize p) := by
  have h5 : 5 ≤ p ^ Nat.clog p 5 := Nat.le_pow_clog hp.one_lt 5
  have hq25 : 25 ≤ certificateFieldSize p := by
    unfold certificateFieldSize
    calc 25 = 5 ^ 2 := by norm_num
      _ ≤ (p ^ Nat.clog p 5) ^ 2 := Nat.pow_le_pow_left h5 2
  have hq : (25 : ℝ) ≤ certificateFieldSize p := by exact_mod_cast hq25
  have hq0 : (0 : ℝ) < certificateFieldSize p := by linarith
  have hlq : (1 : ℝ) / 2 ≤ Real.log (certificateFieldSize p) := by
    have h := Real.one_sub_inv_le_log_of_pos hq0
    have hinv : ((certificateFieldSize p : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hq0 (by norm_num)]
      linarith
    linarith
  have hMr : (M : ℝ) ≤ 4 * (certificateFieldSize p : ℝ) ^ 16 := by exact_mod_cast hM.le
  have h1 : Real.log M ≤ Real.log (4 * (certificateFieldSize p : ℝ) ^ 16) :=
    Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hMr
  have h2 := B0082.log_four_mul_pow_le hq0 16
  have h3 : (22 : ℝ) ≤ 8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3
    (by linarith : (0 : ℝ) ≤ Real.log (certificateFieldSize p))
  push_cast at h2
  linarith

theorem cor_comparison_every (p : ℕ) (hp : p.Prime) (M : ℕ) (hM : 2 ≤ M) :
    ∃ (N : Network) (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = certificateFieldSize p ∧ N.CertifiesRate F 1 1 ∧
      N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
      (∀ v, N.degree v ≤ certificateFieldSize p) ∧ Fintype.card N.V ≤ M ∧
      N.fractionalFlowRate ≤ min 1 (ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        Real.log (certificateFieldSize p) / Real.log M)) ∧
      ∀ (K : Type u) [Field K] [CharZero K], N.linearCertificateRate K ≤
        min 1 (ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
          Real.log (certificateFieldSize p) / Real.log M)) := by
  by_cases hbig : 4 * certificateFieldSize p ^ 16 ≤ M
  · obtain ⟨N, F, i1, i2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      thm_comparison.{u}.2 p hp M hbig
    obtain ⟨i⟩ := nonempty_sessions (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h9)
    exact ⟨N, F, i1, i2, h1, h2, h3, h4, h5, h6, h7, h8,
      le_min ((B0128.fractionalFlowRate_le_linearCertificateRate N ℚ).trans
        (rate_le_one ℚ h6 h5 i)) h9, fun K _ _ => le_min (rate_le_one K h6 h5 i) (h10 K)⟩
  · have := Fact.mk hp
    let : Fintype (GaloisField p (2 * Nat.clog p 5)) := Fintype.ofFinite _
    have hc : 0 < Nat.clog p 5 := Nat.clog_pos hp.one_lt (by norm_num)
    have hcardG : Fintype.card (GaloisField p (2 * Nat.clog p 5)) = certificateFieldSize p := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p _ (by omega), certificateFieldSize_eq_pow]
    have hlogM : 0 < Real.log M := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
    have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        Real.log (certificateFieldSize p) / Real.log M) :=
      ENNReal.one_le_ofReal.2 ((one_le_div hlogM).2
        (log_le_comparison_bound hp hM (not_le.1 hbig)))
    have hL := pathNetwork_hasLeafTerminals (n := 1) one_pos
    have hcap : ∀ e, (pathNetwork 1).cap e = 1 := fun _ => rfl
    have hq1 : 1 ≤ certificateFieldSize p := one_le_certificateFieldSize hp
    refine ⟨pathNetwork 1, GaloisField p (2 * Nat.clog p 5), inferInstance, inferInstance, hcardG,
      pathNetwork_one_certifiesRate _, pathNetwork_isSimple 1, pathNetwork_connected 1, hcap, hL,
      fun v => (pathNetwork_degree_le 1 v).trans hq1, (Fintype.card_fin 2).trans_le hM,
      le_min ?_ (le_trans ?_ hone), fun K _ _ => le_min (rate_le_one K hL hcap ())
        ((rate_le_one K hL hcap ()).trans hone)⟩ <;>
    exact (B0128.fractionalFlowRate_le_linearCertificateRate _ ℚ).trans (rate_le_one ℚ hL hcap ())

end P0036Cayley
