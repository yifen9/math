module

public import P0036Cayley.Budget

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open scoped ENNReal

def padNetwork (N : Network) (d : ℕ) : Network where
  V := N.V ⊕ Fin d
  E := N.E
  S := N.S ⊕ Fin d
  ends e := (.inl (N.ends e).1, .inl (N.ends e).2)
  cap := N.cap
  src := Sum.elim (fun i => .inl (N.src i)) .inr
  snk := Sum.elim (fun i => .inl (N.snk i)) .inr

def localEq (K : Type*) [Field K] {X : Type*} {k : ℕ} (inp cl : Fin k → X) :
    Submodule K (X → K) where
  carrier := {z | ∀ t, z (cl t) = z (inp t)}
  add_mem' {a b} ha hb := by
    have ha' : ∀ t, a (cl t) = a (inp t) := ha
    have hb' : ∀ t, b (cl t) = b (inp t) := hb
    show ∀ t, (a + b) (cl t) = (a + b) (inp t)
    intro t
    simp only [Pi.add_apply, ha' t, hb' t]
  zero_mem' := fun _ => rfl
  smul_mem' c z hz := by
    have hz' : ∀ t, z (cl t) = z (inp t) := hz
    show ∀ t, (c • z) (cl t) = (c • z) (inp t)
    intro t
    simp only [Pi.smul_apply, hz' t]

def padInput (N : Network) (d k : ℕ) (n : ℕ) (w : Fin d) (t : Fin k) :
    (padNetwork N d).View k n (.inr w) :=
  .inr (.inl ⟨(.inr w, t), rfl⟩)

def padClaim (N : Network) (d k : ℕ) (n : ℕ) (w : Fin d) (t : Fin k) :
    (padNetwork N d).View k n (.inr w) :=
  .inr (.inr ⟨(.inr w, t), rfl⟩)

def padIncl (N : Network) (d k n : ℕ) (v : N.V) :
    N.View k n v → (padNetwork N d).View k n (.inl v)
  | .inl s => .inl ⟨s.1, s.2.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
  | .inr (.inl j) => .inr (.inl ⟨(.inl j.1.1, j.1.2), congrArg Sum.inl j.2⟩)
  | .inr (.inr j) => .inr (.inr ⟨(.inl j.1.1, j.1.2), congrArg Sum.inl j.2⟩)

def padProj (N : Network) (d k n : ℕ) (v : N.V) :
    (padNetwork N d).View k n (.inl v) → N.View k n v
  | .inl s => .inl ⟨s.1, s.2.imp (fun h => Sum.inl_injective h) (fun h => Sum.inl_injective h)⟩
  | .inr (.inl ⟨(.inl i, t), h⟩) => .inr (.inl ⟨(i, t), Sum.inl_injective h⟩)
  | .inr (.inl ⟨(.inr _, _), h⟩) => (Sum.inr_ne_inl h).elim
  | .inr (.inr ⟨(.inl i, t), h⟩) => .inr (.inr ⟨(i, t), Sum.inl_injective h⟩)
  | .inr (.inr ⟨(.inr _, _), h⟩) => (Sum.inr_ne_inl h).elim

def padExtend {N : Network} {d k : ℕ} {K : Type*} [Zero K] (a : N.S × Fin k → K) :
    (padNetwork N d).S × Fin k → K
  | (.inl i, t) => a (i, t)
  | (.inr _, _) => 0

theorem certifiesRate_pad {N : Network} (d : ℕ) {K : Type*} [Field K] {k n : ℕ}
    (hC : N.CertifiesRate K k n) : (padNetwork N d).CertifiesRate K k n := by
  classical
  obtain ⟨C⟩ := hC
  let chk : (v : (padNetwork N d).V) → Submodule K ((padNetwork N d).View k n v → K) :=
    fun v => match v with
    | .inl v => (C.check v).comap (LinearMap.funLeft K K (padIncl N d k n v))
    | .inr w => localEq K (padInput N d k n w) (padClaim N d k n w)
  refine ⟨⟨chk, fun a' => ?_, fun x' a' c' hacc => ?_⟩⟩
  · obtain ⟨x, hx⟩ := C.complete fun j => a' (.inl j.1, j.2)
    refine ⟨x, fun v => ?_⟩
    rcases v with v | w
    · refine Submodule.mem_comap.2 ?_
      have key : LinearMap.funLeft K K (padIncl N d k n v)
          ((padNetwork N d).view (.inl v) x a' a') =
          N.view v x (fun j => a' (.inl j.1, j.2)) (fun j => a' (.inl j.1, j.2)) := by
        funext z
        rcases z with s | j | j <;> rfl
      rw [key]
      exact hx v
    · exact fun _ => rfl
  · have hs := C.sound x' (fun j => a' (.inl j.1, j.2)) (fun j => c' (.inl j.1, j.2)) fun v => by
      have key : LinearMap.funLeft K K (padIncl N d k n v)
          ((padNetwork N d).view (.inl v) x' a' c') =
          N.view v x' (fun j => a' (.inl j.1, j.2)) (fun j => c' (.inl j.1, j.2)) := by
        funext z
        rcases z with s | j | j <;> rfl
      have hv := Submodule.mem_comap.1 (hacc (.inl v))
      rwa [key] at hv
    funext j
    obtain ⟨i | w, t⟩ := j
    · exact congrFun hs (i, t)
    · exact hacc (.inr w) t

theorem certifiesRate_of_pad {N : Network} (d : ℕ) {K : Type*} [Field K] {k n : ℕ}
    (hC : (padNetwork N d).CertifiesRate K k n) : N.CertifiesRate K k n := by
  classical
  obtain ⟨C⟩ := hC
  have key : ∀ (v : N.V) (x : N.Slot n → K) (a c : N.S × Fin k → K),
      LinearMap.funLeft K K (padProj N d k n v) (N.view v x a c) =
        (padNetwork N d).view (.inl v) x (padExtend a) (padExtend c) := by
    intro v x a c
    funext z
    rcases z with s | ⟨⟨i | w, t⟩, h⟩ | ⟨⟨i | w, t⟩, h⟩
    · rfl
    · rfl
    · exact (Sum.inr_ne_inl h).elim
    · rfl
    · exact (Sum.inr_ne_inl h).elim
  have hzero : ∀ (w : Fin d) (x : N.Slot n → K) (a c : N.S × Fin k → K),
      (padNetwork N d).view (.inr w) x (padExtend a) (padExtend c) = 0 := by
    intro w x a c
    funext z
    rcases z with s | ⟨⟨i | w', t⟩, h⟩ | ⟨⟨i | w', t⟩, h⟩
    · rcases s.2 with h | h
      · exact (Sum.inl_ne_inr h).elim
      · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inl_ne_inr h).elim
    · rfl
    · exact (Sum.inl_ne_inr h).elim
    · rfl
  refine ⟨⟨fun v => (C.check (.inl v)).comap (LinearMap.funLeft K K (padProj N d k n v)),
    fun a => ?_, fun x a c hacc => ?_⟩⟩
  · obtain ⟨x, hx⟩ := C.complete (padExtend a)
    refine ⟨x, fun v => Submodule.mem_comap.2 ?_⟩
    exact (congrArg (fun z => z ∈ C.check (Sum.inl v)) (key v x a a)).mpr (hx (Sum.inl v))
  · have hs := C.sound x (padExtend a) (padExtend c) fun v => by
      rcases v with v | w
      · exact (congrArg (fun z => z ∈ C.check (Sum.inl v)) (key v x a c)).mp
          (Submodule.mem_comap.1 (hacc v))
      · exact (congrArg (fun z => z ∈ C.check (Sum.inr w)) (hzero w x a c)).mpr
          (Submodule.zero_mem _)
    funext j
    exact congrFun hs (.inl j.1, j.2)

theorem rate_pad (N : Network) (d : ℕ) (K : Type*) [Field K] :
    (padNetwork N d).linearCertificateRate K = N.linearCertificateRate K := by
  unfold B0082.Network.linearCertificateRate
  apply le_antisymm
  · refine iSup_le fun k => iSup_le fun n => iSup_le fun hn => iSup_le fun hC => ?_
    exact le_iSup_of_le k (le_iSup_of_le n (le_iSup_of_le hn
      (le_iSup_of_le (certifiesRate_of_pad d hC) le_rfl)))
  · refine iSup_le fun k => iSup_le fun n => iSup_le fun hn => iSup_le fun hC => ?_
    exact le_iSup_of_le k (le_iSup_of_le n (le_iSup_of_le hn
      (le_iSup_of_le (certifiesRate_pad d hC) le_rfl)))

theorem terminals_pad (N : Network) (d : ℕ) :
    (B0128.Network.terminals (padNetwork N d)).card = (B0128.Network.terminals N).card + d := by
  classical
  have h : (Finset.univ.image (Sum.elim (fun i => (Sum.inl (N.src i) : N.V ⊕ Fin d)) Sum.inr) ∪
      Finset.univ.image (Sum.elim (fun i => (Sum.inl (N.snk i) : N.V ⊕ Fin d)) Sum.inr)) =
      (B0128.Network.terminals N).map Function.Embedding.inl ∪
        (Finset.univ : Finset (Fin d)).map Function.Embedding.inr := by
    ext x
    rcases x with v | w
    · simp [B0128.Network.terminals]
    · simp
  have hdis : Disjoint ((B0128.Network.terminals N).map Function.Embedding.inl)
      ((Finset.univ : Finset (Fin d)).map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hx'
    simp at hb
  show (Finset.univ.image (Sum.elim (fun i => (Sum.inl (N.src i) : N.V ⊕ Fin d)) Sum.inr) ∪
      Finset.univ.image (Sum.elim (fun i => (Sum.inl (N.snk i) : N.V ⊕ Fin d)) Sum.inr)).card = _
  rw [h, Finset.card_union_of_disjoint hdis, Finset.card_map, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

noncomputable def budgetSupremumExact (F : Type) [Field F] (R : Network → ℝ≥0∞) (T : ℕ) :
    ℝ≥0∞ :=
  ⨆ (N : Network) (_ : (B0128.Network.terminals N).card = T) (_ : 0 < R N) (_ : R N < ⊤),
    N.linearCertificateRate F / R N

theorem cor_terminal_budget_exact (p : ℕ) [hp : Fact p.Prime] (K : Type u) [Field K] [CharZero K]
    (T : ℕ) (hT : 4 * certificateFieldSize p ^ 16 ≤ T) (R : Network → ℝ≥0∞)
    (hR : R = (fun N => N.fractionalFlowRate) ∨ R = (fun N => N.linearCertificateRate K)) :
    ENNReal.ofReal (Real.log T / (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        Real.log (certificateFieldSize p))) ≤
      budgetSupremumExact (GaloisField p (2 * Nat.clog p 5)) R T ∧
    budgetSupremumExact (GaloisField p (2 * Nat.clog p 5)) R T ≤
      ENNReal.ofReal (20 * (Nat.log 2 T + 1)) := by
  constructor
  · obtain ⟨N₀, F0, i1, i2, hF0, hC, -, -, -, -, -, hV, -, hK⟩ :=
      thm_comparison.{u}.2 p hp.out T hT
    let : Fintype (GaloisField p (2 * Nat.clog p 5)) := Fintype.ofFinite _
    have hc : 0 < Nat.clog p 5 := Nat.clog_pos hp.out.one_lt (by norm_num)
    have hcardG : Fintype.card (GaloisField p (2 * Nat.clog p 5)) = certificateFieldSize p := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p _ (by omega), certificateFieldSize_eq_pow]
    have ht0 : (B0128.Network.terminals N₀).card ≤ T := (Finset.card_le_univ _).trans hV
    set N := padNetwork N₀ (T - (B0128.Network.terminals N₀).card) with hNdef
    have htN : (B0128.Network.terminals N).card = T := by
      rw [hNdef, terminals_pad]
      omega
    have hCG := certifiesRate_pad (T - (B0128.Network.terminals N₀).card)
      (certifiesRate_of_ringEquiv (FiniteField.ringEquivOfCardEq (hF0.trans hcardG.symm)) hC)
    have h1 := one_le_rate_of_certifies hCG
    have hRB : R N ≤ ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        Real.log (certificateFieldSize p) / Real.log T) := by
      rcases hR with rfl | rfl
      · exact (B0128.fractionalFlowRate_le_linearCertificateRate N K).trans
          ((rate_pad N₀ _ K).trans_le (hK K))
      · exact (rate_pad N₀ _ K).trans_le (hK K)
    have hRpos : 0 < R N := by
      rw [pos_iff_ne_zero]
      intro h0
      have h2 := rate_le_comparison (GaloisField p (2 * Nat.clog p 5)) K R hR N
      rw [h0, mul_zero] at h2
      exact absurd (h1.trans h2) (not_le.2 zero_lt_one)
    have hRtop : R N < ⊤ := lt_of_le_of_lt hRB ENNReal.ofReal_lt_top
    have hq1 : 1 < certificateFieldSize p := by
      rw [← hF0]
      exact Fintype.one_lt_card
    have hlq : 0 < Real.log (certificateFieldSize p) := Real.log_pos (by exact_mod_cast hq1)
    have hT1 : 1 < T := by
      have : 1 ≤ certificateFieldSize p ^ 16 := Nat.one_le_pow _ _ (by omega)
      omega
    have hlT : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT1)
    have hBpos : 0 < 8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        Real.log (certificateFieldSize p) / Real.log T :=
      div_pos (mul_pos (by positivity) hlq) hlT
    unfold budgetSupremumExact
    refine le_iSup_of_le N (le_iSup_of_le htN (le_iSup_of_le hRpos (le_iSup_of_le hRtop ?_)))
    calc ENNReal.ofReal (Real.log T / (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
          Real.log (certificateFieldSize p))) =
        (ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
          Real.log (certificateFieldSize p) / Real.log T))⁻¹ := by
          rw [← ENNReal.ofReal_inv_of_pos hBpos, inv_div]
      _ ≤ (R N)⁻¹ := ENNReal.inv_le_inv.2 hRB
      _ = 1 * (R N)⁻¹ := (one_mul _).symm
      _ ≤ N.linearCertificateRate (GaloisField p (2 * Nat.clog p 5)) * (R N)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 zero_le
      _ = _ := (div_eq_mul_inv _ _).symm
  · unfold budgetSupremumExact
    refine iSup_le fun N => iSup_le fun ht => iSup_le fun _ => iSup_le fun _ => ?_
    refine ENNReal.div_le_of_le_mul
      ((rate_le_comparison (GaloisField p (2 * Nat.clog p 5)) K R hR N).trans ?_)
    rw [ht]

end P0036Cayley
