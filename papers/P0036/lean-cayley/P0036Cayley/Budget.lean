module

public import P0036Cayley.Growth

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open scoped ENNReal

def transferSubmodule {F F' : Type*} [Field F] [Field F'] (e : F ≃+* F') {X : Type*}
    (W : Submodule F (X → F)) : Submodule F' (X → F') where
  carrier := {z | (fun x => e.symm (z x)) ∈ W}
  add_mem' {a b} ha hb := by
    have ha' : (fun x => e.symm (a x)) ∈ W := ha
    have hb' : (fun x => e.symm (b x)) ∈ W := hb
    have h : (fun x => e.symm ((a + b) x)) =
        (fun x => e.symm (a x)) + (fun x => e.symm (b x)) := by
      funext x
      simp
    show (fun x => e.symm ((a + b) x)) ∈ W
    rw [h]
    exact W.add_mem ha' hb'
  zero_mem' := by
    have h : (fun x => e.symm ((0 : X → F') x)) = 0 := by
      funext x
      simp
    show (fun x => e.symm ((0 : X → F') x)) ∈ W
    rw [h]
    exact W.zero_mem
  smul_mem' c z hz := by
    have hz' : (fun x => e.symm (z x)) ∈ W := hz
    have h : (fun x => e.symm ((c • z) x)) = e.symm c • (fun x => e.symm (z x)) := by
      funext x
      simp
    show (fun x => e.symm ((c • z) x)) ∈ W
    rw [h]
    exact W.smul_mem _ hz'

theorem certifiesRate_of_ringEquiv {N : Network} {F F' : Type*} [Field F] [Field F']
    (e : F ≃+* F') {k n : ℕ} (hC : N.CertifiesRate F k n) : N.CertifiesRate F' k n := by
  obtain ⟨C⟩ := hC
  refine ⟨⟨fun v => transferSubmodule e (C.check v), fun a' => ?_, fun x' a' c' hacc => ?_⟩⟩
  · obtain ⟨x, hx⟩ := C.complete fun j => e.symm (a' j)
    refine ⟨fun s => e (x s), fun v => ?_⟩
    have key : (fun z => e.symm (N.view v (fun s => e (x s)) a' a' z)) =
        N.view v x (fun j => e.symm (a' j)) (fun j => e.symm (a' j)) := by
      funext z
      rcases z with s | j | j
      · exact e.symm_apply_apply _
      · rfl
      · rfl
    show (fun z => e.symm (N.view v (fun s => e (x s)) a' a' z)) ∈ C.check v
    rw [key]
    exact hx v
  · have hs := C.sound (fun s => e.symm (x' s)) (fun j => e.symm (a' j)) (fun j => e.symm (c' j))
      fun v => by
        have key : (fun z => e.symm (N.view v x' a' c' z)) =
            N.view v (fun s => e.symm (x' s)) (fun j => e.symm (a' j))
              (fun j => e.symm (c' j)) := by
          funext z
          rcases z with s | j | j <;> rfl
        have hv : (fun z => e.symm (N.view v x' a' c' z)) ∈ C.check v := hacc v
        rwa [key] at hv
    funext j
    exact e.symm.injective (congrFun hs j)

theorem ofReal_log_mul_le {R : ℝ≥0∞} {B : ℝ} {t M : ℕ} (hB : 0 ≤ B) (htM : t ≤ M) (hM : 1 < M)
    (hR : R ≤ ENNReal.ofReal (B / Real.log M)) :
    ENNReal.ofReal (Real.log t) * R ≤ ENNReal.ofReal B := by
  have hM' : 0 < Real.log M := Real.log_pos (by exact_mod_cast hM)
  have hlt : Real.log t ≤ Real.log M := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact hM'.le
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast htM)
  calc ENNReal.ofReal (Real.log t) * R ≤
      ENNReal.ofReal (Real.log t) * ENNReal.ofReal (B / Real.log M) := by gcongr
    _ = ENNReal.ofReal (Real.log t * (B / Real.log M)) :=
      (ENNReal.ofReal_mul (Real.log_natCast_nonneg t)).symm
    _ ≤ ENNReal.ofReal B := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc', div_le_iff₀ hM']
      nlinarith [Real.log_natCast_nonneg t]

theorem cor_budget_log (p : ℕ) (hp : p.Prime) (M : ℕ)
    (hM : 4 * certificateFieldSize p ^ 16 ≤ M) :
    ∃ (N : Network) (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = certificateFieldSize p ∧ N.CertifiesRate F 1 1 ∧
      N.linearCertificateRate F = 1 ∧ N.HasLeafTerminals ∧ (∀ e, N.cap e = 1) ∧
      N.terminals.card ≤ Fintype.card N.V ∧ Fintype.card N.V ≤ M ∧
      ENNReal.ofReal (Real.log N.terminals.card) * N.fractionalFlowRate ≤
        ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
          Real.log (certificateFieldSize p)) ∧
      ∀ (K : Type u) [Field K] [CharZero K],
        ENNReal.ofReal (Real.log N.terminals.card) * N.linearCertificateRate K ≤
          ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
            Real.log (certificateFieldSize p)) := by
  obtain ⟨N, F, i1, i2, h1, h2, h3, -, -, h6, h7, -, h9, h10, h11⟩ :=
    cor_rate_one_budget.{u} p hp M hM
  have hq := log_certificateFieldSize_nonneg hp
  have hB : (0 : ℝ) ≤ 8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
      Real.log (certificateFieldSize p) := mul_nonneg (by positivity) hq
  have hM1 : 1 < M := by
    have := one_le_certificateFieldSize hp
    have : 1 ≤ certificateFieldSize p ^ 16 := Nat.one_le_pow _ _ (by omega)
    omega
  have htM : N.terminals.card ≤ M := (Finset.card_le_univ _).trans h9
  exact ⟨N, F, i1, i2, h1, h2, h3, h7, h6, Finset.card_le_univ _, h9,
    ofReal_log_mul_le hB htM hM1 h10, fun K _ _ => ofReal_log_mul_le hB htM hM1 (h11 K)⟩

noncomputable def budgetSupremum (F : Type) [Field F] (R : Network → ℝ≥0∞) (T : ℕ) : ℝ≥0∞ :=
  ⨆ (N : Network) (_ : N.terminals.card ≤ T) (_ : 0 < R N) (_ : R N < ⊤),
    N.linearCertificateRate F / R N

theorem rate_le_comparison (F : Type) [Field F] (K : Type u) [Field K] (R : Network → ℝ≥0∞)
    (hR : R = (fun N => N.fractionalFlowRate) ∨ R = (fun N => N.linearCertificateRate K))
    (N : Network) :
    N.linearCertificateRate F ≤
      ENNReal.ofReal (20 * (Nat.log 2 N.terminals.card + 1)) * R N := by
  rcases hR with rfl | rfl
  · exact B0128.Network.linearCertificateRate_le_flow N F
  · exact (B0128.Network.linearCertificateRate_le_flow N F).trans
      (mul_le_mul' le_rfl (B0128.fractionalFlowRate_le_linearCertificateRate N K))

theorem cor_terminal_budget (p : ℕ) [hp : Fact p.Prime] (K : Type u) [Field K] [CharZero K]
    (T : ℕ) (hT : 4 * certificateFieldSize p ^ 16 ≤ T) (R : Network → ℝ≥0∞)
    (hR : R = (fun N => N.fractionalFlowRate) ∨ R = (fun N => N.linearCertificateRate K)) :
    ENNReal.ofReal (Real.log T / (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        Real.log (certificateFieldSize p))) ≤
      budgetSupremum (GaloisField p (2 * Nat.clog p 5)) R T ∧
    budgetSupremum (GaloisField p (2 * Nat.clog p 5)) R T ≤
      ENNReal.ofReal (20 * (Nat.log 2 T + 1)) := by
  constructor
  · obtain ⟨N, F0, i1, i2, hF0, hC, -, -, -, -, -, hV, hflow, hK⟩ :=
      thm_comparison.{u}.2 p hp.out T hT
    let : Fintype (GaloisField p (2 * Nat.clog p 5)) := Fintype.ofFinite _
    have hc : 0 < Nat.clog p 5 := Nat.clog_pos hp.out.one_lt (by norm_num)
    have hcardG : Fintype.card (GaloisField p (2 * Nat.clog p 5)) = certificateFieldSize p := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p _ (by omega), certificateFieldSize_eq_pow]
    have hCG := certifiesRate_of_ringEquiv
      (FiniteField.ringEquivOfCardEq (hF0.trans hcardG.symm)) hC
    have h1 := one_le_rate_of_certifies hCG
    have hRB : R N ≤ ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        Real.log (certificateFieldSize p) / Real.log T) := by
      rcases hR with rfl | rfl
      · exact hflow
      · exact hK K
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
    unfold budgetSupremum
    refine le_iSup_of_le N (le_iSup_of_le ((Finset.card_le_univ _).trans hV)
      (le_iSup_of_le hRpos (le_iSup_of_le hRtop ?_)))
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
  · unfold budgetSupremum
    refine iSup_le fun N => iSup_le fun ht => iSup_le fun _ => iSup_le fun _ => ?_
    refine ENNReal.div_le_of_le_mul
      ((rate_le_comparison (GaloisField p (2 * Nat.clog p 5)) K R hR N).trans ?_)
    have hlog : ((Nat.log 2 N.terminals.card : ℕ) : ℝ) ≤ Nat.log 2 T := by
      exact_mod_cast Nat.log_mono_right ht
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le

end P0036Cayley
