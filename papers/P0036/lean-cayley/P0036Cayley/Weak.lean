module

public import B0128

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

structure IsWeakSpectralPoint {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : Tensor F ι → ℝ) : Prop where
  monotone : ∀ S T : Tensor F ι, S.IsRestriction T → φ S ≤ φ T
  multiplicative : ∀ S T : Tensor F ι, φ (S.tensorProduct T) = φ S * φ T
  unit_one : φ (Tensor.unit F 1) = 1

def IsWeakStrassenMetric (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ) : Prop :=
  ∃ (F : Type u) (_ : Field F) (φ : Tensor F ι → ℝ), IsWeakSpectralPoint φ ∧
    ∃ c : ℝ, 0 < c ∧ d = strassenDist φ c

def weakStrassenMetricCone (ι : Type) [Fintype ι] [DecidableEq ι] : Set (ι → ι → ℝ) :=
  closure {d | ∃ (n : ℕ) (w : Fin n → ℝ) (m : Fin n → ι → ι → ℝ),
    (∀ k, 0 ≤ w k ∧ IsWeakStrassenMetric.{u} ι (m k)) ∧ d = ∑ k, w k • m k}

section Spectral

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isWeakSpectralPoint_of_isSpectralPoint {φ : Tensor F ι → ℝ} (hφ : IsSpectralPoint φ) :
    IsWeakSpectralPoint φ :=
  ⟨hφ.monotone, hφ.multiplicative, by rw [hφ.normalized, Nat.cast_one]⟩

theorem strassenMetricCone_subset_weak :
    strassenMetricCone.{u} ι ⊆ weakStrassenMetricCone.{u} ι := by
  refine closure_mono ?_
  rintro d ⟨n, w, m, hm, rfl⟩
  refine ⟨n, w, m, fun k => ⟨(hm k).1, ?_⟩, rfl⟩
  obtain ⟨F', hF', φ, hφ, c, hc, h⟩ := (hm k).2
  exact ⟨F', hF', φ, isWeakSpectralPoint_of_isSpectralPoint hφ, c, hc, h⟩

theorem weak_eq_of_equiv {φ : Tensor F ι → ℝ} (hφ : IsWeakSpectralPoint φ)
    {S T : Tensor F ι} (e : ∀ i, S.index i ≃ T.index i)
    (h : ∀ b, S.entry b = T.entry fun i => e i (b i)) : φ S = φ T :=
  le_antisymm (hφ.monotone _ _ (Tensor.isRestriction_of_equiv e h))
    (hφ.monotone _ _ (Tensor.isRestriction_of_equiv_symm e h))

theorem weak_eq_one {φ : Tensor F ι → ℝ} (hφ : IsWeakSpectralPoint φ)
    (T : Tensor F ι) (e : ∀ i, T.index i ≃ Fin 1) (h : ∀ a, T.entry a = 1) : φ T = 1 := by
  rw [weak_eq_of_equiv hφ (T := Tensor.unit F 1) e, hφ.unit_one]
  intro b
  have hb : ∀ i j, (e i) (b i) = (e j) (b j) := fun i j => Subsingleton.elim _ _
  simp only [Tensor.unit, h]
  exact (ite_eq_left hb).symm

theorem weak_familyProduct_fin {φ : Tensor F ι → ℝ} (hφ : IsWeakSpectralPoint φ) :
    ∀ (n : ℕ) (T : Fin n → Tensor F ι), φ (Tensor.familyProduct T) = ∏ c, φ (T c)
  | 0, T => by
    rw [Fin.prod_univ_zero]
    refine weak_eq_one hφ _ (fun i => (Equiv.ofUnique ((c : Fin 0) → (T c).index i) (Fin 1) :)) ?_
    intro a
    show ∏ c : Fin 0, (T c).entry (fun i => a i c) = 1
    exact Fin.prod_univ_zero _
  | n + 1, T => by
    let e : ∀ i, (Tensor.familyProduct T).index i ≃
        ((T 0).tensorProduct (Tensor.familyProduct fun c : Fin n => T c.succ)).index i :=
      fun i => (Fin.consEquiv fun c => (T c).index i).symm
    rw [weak_eq_of_equiv hφ e, hφ.multiplicative, weak_familyProduct_fin hφ n,
      Fin.prod_univ_succ]
    intro a
    show ∏ c, (T c).entry (fun i => a i c) =
      (T 0).entry (fun i => a i 0) * ∏ c : Fin n, (T c.succ).entry fun i => a i c.succ
    exact Fin.prod_univ_succ _

theorem weak_familyProduct {φ : Tensor F ι → ℝ} (hφ : IsWeakSpectralPoint φ)
    {C : Type} [Fintype C] [DecidableEq C] (T : C → Tensor F ι) :
    φ (Tensor.familyProduct T) = ∏ c, φ (T c) := by
  let σ := Fintype.equivFin C
  let e : ∀ i, (Tensor.familyProduct T).index i ≃
      (Tensor.familyProduct fun k => T (σ.symm k)).index i :=
    fun i => Equiv.piCongrLeft' (fun c => (T c).index i) σ
  rw [weak_eq_of_equiv hφ e, weak_familyProduct_fin hφ]
  · exact Fintype.prod_equiv σ.symm _ _ fun _ => rfl
  · intro a
    show ∏ c, (T c).entry (fun i => a i c) =
      ∏ k, (T (σ.symm k)).entry fun i => a i (σ.symm k)
    exact (Fintype.prod_equiv σ.symm _ _ fun _ => rfl).symm

theorem weak_familyProduct_sigma {φ : Tensor F ι → ℝ} (hφ : IsWeakSpectralPoint φ)
    {E : Type} [Fintype E] [DecidableEq E] (m : E → ℕ) (T : E → Tensor F ι) :
    φ (Tensor.familyProduct fun c : (Σ e, Fin (m e)) => T c.1) = ∏ e, φ (T e) ^ m e := by
  rw [weak_familyProduct hφ, Fintype.prod_sigma]
  simp

theorem weak_one_le_pairUnit {φ : Tensor F ι → ℝ} (hφ : IsWeakSpectralPoint φ) {q : ℕ}
    (hq : 1 ≤ q) (x y : ι) : 1 ≤ φ (Tensor.pairUnit F q x y) := by
  have h := hφ.monotone _ _ (Tensor.unit_one_isRestriction_pairUnit (F := F) hq x y)
  rwa [hφ.unit_one] at h

theorem weak_pairUnit_pow {φ : Tensor F ι → ℝ} (hφ : IsWeakSpectralPoint φ) (a r : ℕ)
    (x y : ι) : φ (Tensor.pairUnit F (a ^ r) x y) = φ (Tensor.pairUnit F a x y) ^ r := by
  have h1 : φ (Tensor.familyProduct fun _ : Fin r => Tensor.pairUnit F a x y) =
      φ (Tensor.pairUnit F a x y) ^ r := by
    rw [weak_familyProduct hφ]
    simp
  rw [← h1]
  refine weak_eq_of_equiv hφ (fun i => Tensor.powEquiv (i = x ∨ i = y) a r) fun b => ?_
  show (if Fin.val (b x) = Fin.val (b y) then (1 : F) else 0) =
    ∏ c : Fin r, if Fin.val (Tensor.powEquiv (x = x ∨ x = y) a r (b x) c) =
      Fin.val (Tensor.powEquiv (y = x ∨ y = y) a r (b y) c) then 1 else 0
  have key := Tensor.powEquiv_val_eq_iff (a := a) (r := r) (Or.inl rfl : x = x ∨ x = y)
    (Or.inr rfl : y = x ∨ y = y) (b x) (b y)
  by_cases hv : Fin.val (b x) = Fin.val (b y)
  · rw [ite_eq_left hv]
    exact (Finset.prod_eq_one fun c _ => ite_eq_left (key.2 hv c)).symm
  · rw [ite_eq_right hv]
    obtain ⟨c, hc⟩ : ∃ c, ¬ Fin.val (Tensor.powEquiv (x = x ∨ x = y) a r (b x) c) =
        Fin.val (Tensor.powEquiv (y = x ∨ y = y) a r (b y) c) := by
      by_contra hne
      push Not at hne
      exact hv (key.1 hne)
    exact (Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc)).symm

theorem weak_pairUnit_mono {φ : Tensor F ι → ℝ} (hφ : IsWeakSpectralPoint φ) {a b : ℕ}
    (hab : a ≤ b) (x y : ι) : φ (Tensor.pairUnit F a x y) ≤ φ (Tensor.pairUnit F b x y) :=
  hφ.monotone _ _ (Tensor.pairUnit_isRestriction_pairUnit hab x y)

theorem weak_logb_pairUnit {φ : Tensor F ι → ℝ} (hφ : IsWeakSpectralPoint φ) {a : ℕ}
    (ha : 1 ≤ a) (x y : ι) :
    Real.logb 2 (φ (Tensor.pairUnit F a x y)) =
      Real.logb 2 a * Real.logb 2 (φ (Tensor.pairUnit F 2 x y)) := by
  set u := Real.logb 2 (φ (Tensor.pairUnit F 2 x y))
  set w := Real.logb 2 (φ (Tensor.pairUnit F a x y))
  set τ := Real.logb 2 (a : ℝ)
  have h2 : 1 ≤ φ (Tensor.pairUnit F 2 x y) := weak_one_le_pairUnit hφ (by norm_num) x y
  have hu : 0 ≤ u := Real.logb_nonneg one_lt_two h2
  have h2p : 0 < φ (Tensor.pairUnit F 2 x y) := by linarith
  have hap : 0 < φ (Tensor.pairUnit F a x y) := by linarith [weak_one_le_pairUnit hφ ha x y]
  have key : ∀ M : ℕ, 1 ≤ M → |w - τ * u| ≤ u / M := by
    intro M hM
    set e := Nat.log 2 (a ^ M)
    have haM : a ^ M ≠ 0 := pow_ne_zero _ (by omega)
    have n1 : 2 ^ e ≤ a ^ M := Nat.pow_log_le_self 2 haM
    have n2 : a ^ M < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have m1 := weak_pairUnit_mono hφ n1 x y
    have m2 := weak_pairUnit_mono hφ n2.le x y
    rw [weak_pairUnit_pow hφ, weak_pairUnit_pow hφ] at m1 m2
    have l1 : (e : ℝ) * u ≤ M * w := by
      have h := Real.logb_le_logb_of_le one_lt_two (pow_pos h2p e) m1
      rwa [Real.logb_pow, Real.logb_pow] at h
    have l2 : (M : ℝ) * w ≤ ((e + 1 : ℕ) : ℝ) * u := by
      have h := Real.logb_le_logb_of_le one_lt_two (pow_pos hap M) m2
      rwa [Real.logb_pow, Real.logb_pow] at h
    have t1 : (e : ℝ) ≤ M * τ := by
      have h : ((2 ^ e : ℕ) : ℝ) ≤ ((a ^ M : ℕ) : ℝ) := by exact_mod_cast n1
      have h' := Real.logb_le_logb_of_le one_lt_two (by positivity) h
      push_cast at h'
      rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h'
    have t2 : (M : ℝ) * τ < e + 1 := by
      have h : ((a ^ M : ℕ) : ℝ) < ((2 ^ (e + 1) : ℕ) : ℝ) := by exact_mod_cast n2
      have h' := Real.logb_lt_logb one_lt_two (by positivity) h
      push_cast at h'
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h'
      push_cast at h'
      exact h'
    push_cast at l2
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have A : (M : ℝ) * (w - τ * u) ≤ u := by nlinarith
    have B : -u ≤ (M : ℝ) * (w - τ * u) := by nlinarith
    rw [abs_le]
    constructor
    · rw [show -(u / M) = -u / M by ring, div_le_iff₀ hMpos]
      linarith
    · rw [le_div_iff₀ hMpos]
      linarith
  by_contra hne
  have hδ : 0 < |w - τ * u| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨M, hM⟩ := exists_nat_gt (u / |w - τ * u|)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (div_nonneg hu hδ.le) hM
  have hM1 : 1 ≤ M := by
    have : 0 < M := by exact_mod_cast hM0
    omega
  have h1 := key M hM1
  rw [div_lt_iff₀ hδ] at hM
  rw [le_div_iff₀ hM0] at h1
  linarith

end Spectral

section Certificate

variable {N : Network} {P : Type} [Fintype P] [DecidableEq P] {ι : N.V → P}

theorem weak_sum_logb_pairUnit_le {K : Type} [Field K] [Fintype K] {k n : ℕ}
    (C : N.LinearCertificate K k n) (hu : ∀ a, ∃! x, ∀ v, N.view v x a a ∈ C.check v)
    {F : Type*} [Field F] {φ : Tensor F P → ℝ} (hφ : IsWeakSpectralPoint φ) :
    ∑ j : N.S × Fin k,
        Real.logb 2 (φ (Tensor.pairUnit F (Fintype.card K) (ι (N.src j.1)) (ι (N.snk j.1)))) ≤
      n * ∑ e, (N.cap e : ℝ) *
        Real.logb 2 (φ (Tensor.pairUnit F (Fintype.card K) (ι (N.ends e).1) (ι (N.ends e).2))) := by
  classical
  have hres := B0082.Network.sessionTensor_isRestriction_slotTensor (ι := ι) C hu F
  have h := hφ.monotone _ _ hres
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have h1 : φ (N.sessionTensor ι F (Fintype.card K) k) =
      ∏ j : N.S × Fin k,
        φ (Tensor.pairUnit F (Fintype.card K) (ι (N.src j.1)) (ι (N.snk j.1))) :=
    weak_familyProduct hφ _
  have h2 : φ (N.slotTensor ι F (Fintype.card K) n) =
      ∏ e, φ (Tensor.pairUnit F (Fintype.card K) (ι (N.ends e).1) (ι (N.ends e).2)) ^
        (N.cap e * n) :=
    weak_familyProduct_sigma hφ (fun e => N.cap e * n)
      (fun e => Tensor.pairUnit F (Fintype.card K) (ι (N.ends e).1) (ι (N.ends e).2))
  rw [h1, h2] at h
  have hpos : ∀ x y : P, 0 < φ (Tensor.pairUnit F (Fintype.card K) x y) :=
    fun x y => lt_of_lt_of_le one_pos (weak_one_le_pairUnit hφ hq x y)
  have hlog := Real.logb_le_logb_of_le one_lt_two
    (Finset.prod_pos fun j _ => hpos _ _) h
  rw [Real.logb_prod _ _ fun j _ => (hpos _ _).ne',
    Real.logb_prod _ _ fun e _ => (pow_pos (hpos _ _) _).ne'] at hlog
  refine hlog.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Real.logb_pow]
  push_cast
  ring

theorem weak_sum_strassenDist_le_of_finite {K : Type} [Field K] [Fintype K]
    (hcert : N.CertifiesRate K 1 1) (hcap : ∀ e, N.cap e = 1)
    (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2) (hterm : ∀ i, N.src i ≠ N.snk i)
    (hι : Function.Injective ι) {F : Type*} [Field F] {φ : Tensor F P → ℝ}
    (hφ : IsWeakSpectralPoint φ) {c : ℝ} (hc : 0 < c) :
    ∑ i, strassenDist φ c (ι (N.src i)) (ι (N.snk i)) ≤
      ∑ e, strassenDist φ c (ι (N.ends e).1) (ι (N.ends e).2) := by
  obtain ⟨C⟩ := hcert
  obtain ⟨C', hC'⟩ := C.exists_unique_certificate
  have key := weak_sum_logb_pairUnit_le (ι := ι) C' hC' hφ
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have e1 : ∀ x y : P, Real.logb 2 (φ (Tensor.pairUnit F (Fintype.card K) x y)) =
      Real.logb 2 (Fintype.card K) * Real.logb 2 (φ (Tensor.pairUnit F 2 x y)) := fun x y =>
    weak_logb_pairUnit hφ hq x y
  simp only [e1, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, hcap,
    Nat.cast_one, one_mul] at key
  rw [← Finset.mul_sum, ← Finset.mul_sum] at key
  have hpos : (0 : ℝ) < Real.logb 2 (Fintype.card K) := by
    apply Real.logb_pos one_lt_two
    exact_mod_cast Fintype.one_lt_card
  have h2 := le_of_mul_le_mul_left key hpos
  have e2 : ∀ i, strassenDist φ c (ι (N.src i)) (ι (N.snk i)) =
      c * Real.logb 2 (φ (Tensor.pairUnit F 2 (ι (N.src i)) (ι (N.snk i)))) := fun i =>
    ite_eq_right (hι.ne (hterm i))
  have e3 : ∀ e, strassenDist φ c (ι (N.ends e).1) (ι (N.ends e).2) =
      c * Real.logb 2 (φ (Tensor.pairUnit F 2 (ι (N.ends e).1) (ι (N.ends e).2))) := fun e =>
    ite_eq_right (hι.ne (hloop e))
  rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_congr rfl fun e _ => e3 e,
    ← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h2 hc.le

theorem weak_sum_le_sum_of_mem_cone {K : Type} [Field K] [Fintype K]
    (hcert : N.CertifiesRate K 1 1) (hcap : ∀ e, N.cap e = 1)
    (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2) (hterm : ∀ i, N.src i ≠ N.snk i)
    (hι : Function.Injective ι) {d : P → P → ℝ} (hd : d ∈ weakStrassenMetricCone.{u} P) :
    ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2) := by
  have hclosed : IsClosed {d : P → P → ℝ |
      ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2)} :=
    isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply _).comp (continuous_apply _))
      (continuous_finsetSum _ fun e _ => (continuous_apply _).comp (continuous_apply _))
  refine closure_minimal (fun d' hd' => ?_) hclosed hd
  obtain ⟨m, w, μ, hμ, rfl⟩ := hd'
  simp only [Set.mem_ofPred_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc _ = ∑ j, w j * ∑ i, μ j (ι (N.src i)) (ι (N.snk i)) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ j, w j * ∑ e, μ j (ι (N.ends e).1) (ι (N.ends e).2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        obtain ⟨hw, F, hF, φ, hφ, c, hc, hμj⟩ := hμ j
        rw [hμj]
        exact mul_le_mul_of_nonneg_left
          (weak_sum_strassenDist_le_of_finite hcert hcap hloop hterm hι hφ hc) hw
    _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]

end Certificate

section Distortion

open Real SimpleGraph
open scoped NNReal

theorem weak_distortion_of_network_ball (N : Network) [Nonempty N.S] {M : ℕ} (ι : N.V → Fin M)
    (hι : Function.Injective ι) {ℓ : ℝ} {m r : ℕ} (hℓ0 : 0 < ℓ) (hℓπ : ℓ < π)
    (hG : N.underlyingGraph.Connected)
    (hcyc : ∀ v (c : N.underlyingGraph.Walk v v), c.IsCycle → m ≤ c.length)
    (hm : 2 * π ≤ ℓ * m)
    (hpath : ∀ i (q : N.underlyingGraph.Walk (N.src i) (N.snk i)), r ≤ q.length)
    (hr : π ≤ ℓ * r) (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2)
    (hterm : ∀ i, N.src i ≠ N.snk i)
    (hcone : ∀ d ∈ weakStrassenMetricCone.{u} (Fin M),
      ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2)) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : Fin M → X),
      IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
      IsUnitConeBall N.underlyingGraph ℓ X ∧
      IsFiniteUnionOfPlanarConvexSets X ∧ Function.Injective x ∧
      ∀ d ∈ weakStrassenMetricCone.{u} (Fin M), ∀ L : ℝ,
        (∀ i j, i ≠ j → dist (x i) (x j) ≤ d i j ∧ d i j ≤ L * dist (x i) (x j)) →
          2 * (Fintype.card N.S : ℝ) ≤ L * ℓ * Fintype.card N.E := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty N.S›
  have hdart : ∀ v, ∃ d : N.underlyingGraph.Dart, d.fst = v := by
    intro v
    obtain ⟨u, hu⟩ : ∃ u, u ≠ v := by
      by_cases h : N.src i₀ = v
      · exact ⟨N.snk i₀, fun h' => hterm i₀ (h.trans h'.symm)⟩
      · exact ⟨N.src i₀, h⟩
    obtain ⟨q⟩ := hG.preconnected v u
    rcases q with _ | ⟨h, q⟩
    · exact absurd rfl hu
    · exact ⟨⟨(v, _), h⟩, rfl⟩
  have : Nonempty N.V := ⟨N.src i₀⟩
  obtain ⟨X, hX, hXc, y, hcat, hdim, hpieces, hball, hyd⟩ :=
    exists_cone_points_ball (w := fun _ _ => ℓ) hG (fun _ _ _ => ⟨hℓ0, rfl⟩)
      (fun v c hc => by
        rw [dartWalkLength_const]
        have h := hcyc v c hc
        have h' : (m : ℝ) ≤ c.length := by exact_mod_cast h
        nlinarith)
      (fun d => le_weightedDist_const hℓ0.le hG d.adj.ne) (fun _ => hℓπ) hdart
  have hy1 : ∀ u v, dist (y u 1) (y v 1) =
      √(2 - 2 * Real.cos (min π (weightedDist N.underlyingGraph (fun _ _ => ℓ) u v))) := by
    intro u v
    rw [hyd u v 1 1 le_rfl le_rfl]
    congr 1
    push_cast
    ring
  have hlow : ∀ u v (a b : ℝ≥0), a ≤ 1 → b ≤ 1 → |(a : ℝ) - b| ≤ dist (y u a) (y v b) := by
    intro u v a b ha hb
    rw [hyd u v a b ha hb]
    apply Real.abs_le_sqrt
    have hcos := Real.cos_le_one (min π (weightedDist N.underlyingGraph (fun _ _ => ℓ) u v))
    have hab : (0 : ℝ) ≤ a * b := mul_nonneg a.2 b.2
    nlinarith
  set v₀ := N.src i₀
  let ρ : Fin M → ℝ≥0 := fun i => ⟨1 / (((i : ℕ) : ℝ) + 2), by positivity⟩
  have hρ : ∀ i, (ρ i : ℝ) = 1 / (((i : ℕ) : ℝ) + 2) := fun _ => rfl
  have hρle : ∀ i, (ρ i : ℝ) ≤ 1 / 2 := by
    intro i
    rw [hρ]
    have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hρ1 : ∀ i, ρ i ≤ 1 := by
    intro i
    rw [← NNReal.coe_le_coe, NNReal.coe_one]
    linarith [hρle i]
  let x : Fin M → X := fun i => if h : ∃ v, ι v = i then y h.choose 1 else y v₀ (ρ i)
  have hxι : ∀ v, x (ι v) = y v 1 := by
    intro v
    have h : ∃ v', ι v' = ι v := ⟨v, rfl⟩
    show (if h : ∃ v', ι v' = ι v then y h.choose 1 else y v₀ (ρ (ι v))) = y v 1
    rw [dite_eq_left h, hι h.choose_spec]
  have hxn : ∀ i, (¬∃ v, ι v = i) → x i = y v₀ (ρ i) := fun i h => dite_eq_right h
  have hsess : ∀ i, dist (x (ι (N.src i))) (x (ι (N.snk i))) = 2 := by
    intro i
    rw [hxι, hxι, hy1, min_eq_left (hr.trans (mul_le_weightedDist_const hℓ0.le hG (hpath i))),
      Real.cos_pi, show (2 : ℝ) - 2 * -1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hedge : ∀ e, dist (x (ι (N.ends e).1)) (x (ι (N.ends e).2)) ≤ ℓ := by
    intro e
    rw [hxι, hxι, hy1]
    set θ := min π (weightedDist N.underlyingGraph (fun _ _ => ℓ) (N.ends e).1 (N.ends e).2)
    have hθ0 : 0 ≤ θ := le_min pi_pos.le (weightedDist_nonneg (fun _ _ _ => ⟨hℓ0, rfl⟩) hG _ _)
    have hθℓ : θ ≤ ℓ := (min_le_right _ _).trans (weightedDist_le_of_adj
      (fun _ _ _ => ⟨hℓ0, rfl⟩) (N.adj_of_ends (hloop e)))
    have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
    calc √(2 - 2 * Real.cos θ) ≤ √(θ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = θ := Real.sqrt_sq hθ0
      _ ≤ ℓ := hθℓ
  have hvert : ∀ u v, u ≠ v → 0 < dist (y u 1) (y v 1) := by
    intro u v hne
    rw [hy1]
    set θ := min π (weightedDist N.underlyingGraph (fun _ _ => ℓ) u v)
    have hθ0 : 0 < θ := lt_min pi_pos (hℓ0.trans_le (le_weightedDist_const hℓ0.le hG hne))
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (min_le_left _ _) hθ0
    rw [Real.cos_zero] at hcos
    exact Real.sqrt_pos.mpr (by linarith)
  refine ⟨X, hX, hXc, x, hcat, hdim, hball, hpieces, fun i j hij => ?_, fun d hd L hL => ?_⟩
  · by_cases hi : ∃ v, ι v = i <;> by_cases hj : ∃ v, ι v = j
    · obtain ⟨v, rfl⟩ := hi
      obtain ⟨v', rfl⟩ := hj
      rw [hxι, hxι] at hij
      by_contra hne
      have h := hvert v v' fun h => hne (by rw [h])
      rw [hij, _root_.dist_self] at h
      exact lt_irrefl _ h
    · obtain ⟨v, rfl⟩ := hi
      rw [hxι, hxn j hj] at hij
      have h := hlow v v₀ 1 (ρ j) le_rfl (hρ1 j)
      rw [hij, _root_.dist_self, NNReal.coe_one] at h
      have := hρle j
      have h' := (abs_nonpos_iff.1 h)
      linarith
    · obtain ⟨v, rfl⟩ := hj
      rw [hxι, hxn i hi] at hij
      have h := hlow v₀ v (ρ i) 1 (hρ1 i) le_rfl
      rw [hij, _root_.dist_self, NNReal.coe_one] at h
      have := hρle i
      have h' := (abs_nonpos_iff.1 h)
      linarith
    · rw [hxn i hi, hxn j hj] at hij
      have h := hlow v₀ v₀ (ρ i) (ρ j) (hρ1 i) (hρ1 j)
      rw [hij, _root_.dist_self] at h
      have h' := sub_eq_zero.1 (abs_nonpos_iff.1 h)
      rw [hρ, hρ] at h'
      have h'' : ((i : ℕ) : ℝ) = (j : ℕ) := by
        have hi2 : (0 : ℝ) < ((i : ℕ) : ℝ) + 2 := by positivity
        have hj2 : (0 : ℝ) < ((j : ℕ) : ℝ) + 2 := by positivity
        field_simp at h'
        linarith
      exact Fin.ext (by exact_mod_cast h'')
  · have hQ := hcone d hd
    have hL0 : 0 ≤ L := by
      have h := hL _ _ (hι.ne (hterm i₀))
      rw [hsess] at h
      linarith [h.1, h.2]
    have h1 : 2 * (Fintype.card N.S : ℝ) = ∑ i, dist (x (ι (N.src i))) (x (ι (N.snk i))) := by
      rw [Finset.sum_congr rfl fun i _ => hsess i, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_comm]
    have h2 : ∑ i, dist (x (ι (N.src i))) (x (ι (N.snk i))) ≤
        ∑ i, d (ι (N.src i)) (ι (N.snk i)) :=
      Finset.sum_le_sum fun i _ => (hL _ _ (hι.ne (hterm i))).1
    have h3 : ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2) ≤ ∑ _e : N.E, L * ℓ :=
      Finset.sum_le_sum fun e _ =>
        (hL _ _ (hι.ne (hloop e))).2.trans (mul_le_mul_of_nonneg_left (hedge e) hL0)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    linarith

theorem cor_weak_distortion :
  ∀ p : ℕ, p.Prime → ∀ M : ℕ, 4 * certificateFieldSize p ^ 12 ≤ M →
    ∃ (N : Network) (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = certificateFieldSize p ∧ N.CertifiesRate F 1 1 ∧
      N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
      Fintype.card N.V ≤ M ∧
      Fintype.card N.E ≤ (certificateFieldSize p ^ 2 + 1) * Fintype.card N.S ∧
      (∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
        IsCycle N.augmentedEnds c v → Nat.log (certificateFieldSize p ^ 4) (M / 4) ≤ n + 1) ∧
      ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : Fin M → X),
        IsUnitConeBall N.underlyingGraph
          (2 * Real.pi / Nat.log (certificateFieldSize p ^ 4) (M / 4)) X ∧
        IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
        IsFiniteUnionOfPlanarConvexSets X ∧ Function.Injective x ∧
        ∀ d ∈ weakStrassenMetricCone.{u} (Fin M), ∀ L : ℝ,
          (∀ i j, i ≠ j → dist (x i) (x j) ≤ d i j ∧ d i j ≤ L * dist (x i) (x j)) →
            Real.log M / (6 * Real.pi * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
              Real.log (certificateFieldSize p)) ≤ L := by
  intro p hp M hM
  obtain ⟨K, _, _, _, hK, hfam⟩ := exists_component_family hp
  have hqK : certificateFieldSize p = Fintype.card K := by rw [certificateFieldSize_eq, hK]
  rw [hqK] at hM ⊢
  set Q := Fintype.card K with hQdef
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQr : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (x := 2⁻¹) (by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hlog2Q : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQr
  have hlogQ : (1 : ℝ) / 2 ≤ Real.log Q := hlog2.trans hlog2Q
  set lam : ℝ := (Q : ℝ) ^ 2 + 1 with hlam
  have hlam0 : 0 < lam := by
    rw [hlam]
    positivity
  have hc0 : 0 < 1 / (6 * π * lam * Real.log Q) := by
    apply div_pos one_pos
    exact mul_pos (mul_pos (mul_pos (by norm_num) pi_pos) hlam0) (by linarith)
  have hQ4 : 1 < Q ^ 4 := by
    have : 2 ^ 4 ≤ Q ^ 4 := Nat.pow_le_pow_left hQ2 4
    omega
  have hM4 : (Q ^ 4) ^ 3 ≤ M / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc (Q ^ 4) ^ 3 * 4 = 4 * Q ^ 12 := by ring
      _ ≤ M := hM
  set m := Nat.log (Q ^ 4) (M / 4) with hmdef
  have hm3 : 3 ≤ m := Nat.le_log_of_pow_le hQ4 hM4
  have hM40 : M / 4 ≠ 0 := by
    have : 1 ≤ (Q ^ 4) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have hpow : (Q ^ 4) ^ m ≤ M / 4 := Nat.pow_log_le_self (Q ^ 4) hM40
  have hlt : M / 4 < (Q ^ 4) ^ (m + 1) := Nat.lt_pow_succ_log_self hQ4 (M / 4)
  obtain ⟨N, hsimple, hconn, hcap, hleaf, -, hS, hE, hV, hcyc, hcert⟩ := hfam m hm3
  have hVM : Fintype.card N.V ≤ M := by
    calc Fintype.card N.V ≤ 4 * Q ^ (4 * m) := hV
      _ = 4 * (Q ^ 4) ^ m := by rw [pow_mul]
      _ ≤ 4 * (M / 4) := Nat.mul_le_mul_left 4 hpow
      _ ≤ M := Nat.mul_div_le M 4
  let ι : N.V → Fin M := fun v => Fin.castLE hVM (Fintype.equivFin N.V v)
  have hι : Function.Injective ι := fun a b h =>
    (Fintype.equivFin N.V).injective (Fin.castLE_injective hVM h)
  have : Nonempty N.S := Fintype.card_pos_iff.1 hS
  have hloop := hsimple.1
  have hterm : ∀ i, N.src i ≠ N.snk i := fun i => hleaf.2.2.1 i i
  have hcone : ∀ d ∈ weakStrassenMetricCone.{u} (Fin M),
      ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2) :=
    fun d hd => weak_sum_le_sum_of_mem_cone hcert hcap hloop hterm hι hd
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm0' : (m : ℝ) ≠ 0 := hm0.ne'
  have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  obtain ⟨X, hX, hXc, x, hcat, hdim, hball, hpieces, hinj, hbound⟩ :=
    weak_distortion_of_network_ball.{u} N ι hι (ℓ := 2 * π / m) (m := m) (r := m - 1)
      (div_pos (by positivity) hm0)
      (by
        rw [div_lt_iff₀ hm0]
        nlinarith [pi_pos])
      hconn (fun v c hc => N.girth_le_length_of_isCycle hcyc c hc)
      (le_of_eq (by rw [div_mul_cancel₀ _ hm0']))
      (fun i q => by
        have := N.girth_le_walk_length_add_one hcyc i q
        omega)
      (by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, div_mul_eq_mul_div,
          le_div_iff₀ hm0]
        nlinarith [pi_pos])
      hloop hterm hcone
  have hE' : Fintype.card N.E ≤ (Q ^ 2 + 1) * Fintype.card N.S := by
    rw [sq]
    exact hE
  refine ⟨N, K, inferInstance, inferInstance, rfl, hcert, hsimple, hconn, hcap, hleaf, hVM, hE',
    hcyc, X, hX, hXc, x, hball, hcat, hdim, hpieces, hinj, fun d hd L hL => ?_⟩
  have hb := hbound d hd L hL
  have hSr : (0 : ℝ) < Fintype.card N.S := by exact_mod_cast hS
  have hEr : (Fintype.card N.E : ℝ) ≤ lam * Fintype.card N.S := by
    have h : ((Fintype.card N.E : ℕ) : ℝ) ≤ ((Q * Q + 1) * Fintype.card N.S : ℕ) := by
      exact_mod_cast hE
    push_cast at h
    rw [hlam, sq]
    exact h
  have hLℓ : 0 ≤ L * (2 * π / m) := by
    by_contra hneg
    push Not at hneg
    have : L * (2 * π / m) * Fintype.card N.E ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)
    linarith
  have h6 : 2 * (Fintype.card N.S : ℝ) ≤ (L * (2 * π / m) * lam) * Fintype.card N.S := by
    have := hb.trans (mul_le_mul_of_nonneg_left hEr hLℓ)
    linarith
  have h7 : (2 : ℝ) ≤ L * (2 * π / m) * lam := le_of_mul_le_mul_right h6 hSr
  have h8 : (m : ℝ) ≤ π * lam * L := by
    rw [show L * (2 * π / m) * lam = (2 * π * lam * L) / m by ring, le_div_iff₀ hm0] at h7
    linarith
  set T := (Q ^ 4) ^ (m + 1) with hT
  have hMT : M ≤ 4 * T := by omega
  have hMpos : (0 : ℝ) < M := by
    have : 1 ≤ M := by omega
    exact_mod_cast this
  have hQpos : (0 : ℝ) < Q := by linarith
  have hlogM : Real.log M ≤ 6 * m * Real.log Q := by
    have h1 : Real.log M ≤ Real.log (4 * (Q : ℝ) ^ (4 * (m + 1))) := by
      apply Real.log_le_log hMpos
      have : ((M : ℕ) : ℝ) ≤ ((4 * T : ℕ) : ℝ) := by exact_mod_cast hMT
      rw [hT, ← pow_mul] at this
      push_cast at this
      exact this
    rw [Real.log_mul (by norm_num) (pow_pos hQpos _).ne', Real.log_pow] at h1
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    push_cast at h1
    nlinarith [mul_nonneg (sub_nonneg.2 hm3r) (by linarith : (0 : ℝ) ≤ Real.log Q)]
  have hlogQ0 : 0 < Real.log Q := by linarith
  calc Real.log M / (6 * π * lam * Real.log Q)
      = 1 / (6 * π * lam * Real.log Q) * Real.log M := by ring
    _ ≤ 1 / (6 * π * lam * Real.log Q) * (6 * m * Real.log Q) :=
        mul_le_mul_of_nonneg_left hlogM hc0.le
    _ = m / (π * lam) := by
        have hπ0 := pi_pos.ne'
        have hl0 := hlam0.ne'
        have hq0 := hlogQ0.ne'
        field_simp
    _ ≤ L := by
        rw [div_le_iff₀ (mul_pos pi_pos hlam0)]
        linarith

end Distortion

end P0036Cayley
