module

public import P0036Cayley.Padding

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open scoped ENNReal

def leafEnds (N : Network) (d : ℕ) :
    N.E ⊕ Fin d → (N.V ⊕ (Fin d × Bool)) × (N.V ⊕ (Fin d × Bool)) :=
  Sum.elim (fun e => (.inl (N.ends e).1, .inl (N.ends e).2))
    (fun w => (.inr (w, false), .inr (w, true)))

def leafPad (N : Network) (d : ℕ) : Network where
  V := N.V ⊕ (Fin d × Bool)
  E := N.E ⊕ Fin d
  S := N.S ⊕ Fin d
  ends := leafEnds N d
  cap := Sum.elim N.cap (fun _ => 1)
  src := Sum.elim (fun i => .inl (N.src i)) (fun w => .inr (w, false))
  snk := Sum.elim (fun i => .inl (N.snk i)) (fun w => .inr (w, true))

def eqSub (K : Type*) [Field K] {X : Type*} (i i' : X) : Submodule K (X → K) :=
  LinearMap.ker ((LinearMap.proj i : (X → K) →ₗ[K] K) - LinearMap.proj i')

theorem mem_eqSub {K : Type*} [Field K] {X : Type*} (i i' : X) (z : X → K) :
    z ∈ eqSub K i i' ↔ z i = z i' := by
  rw [eqSub, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.proj_apply,
    LinearMap.proj_apply, sub_eq_zero]

def leafProj (N : Network) (d k n : ℕ) (v : N.V) :
    (leafPad N d).View k n (.inl v) → N.View k n v
  | .inl ⟨⟨.inl e, t⟩, h⟩ =>
      .inl ⟨⟨e, t⟩, h.imp (fun h' => Sum.inl_injective h') (fun h' => Sum.inl_injective h')⟩
  | .inl ⟨⟨.inr _, _⟩, h⟩ => (h.elim Sum.inr_ne_inl Sum.inr_ne_inl).elim
  | .inr (.inl ⟨(.inl i, t), h⟩) => .inr (.inl ⟨(i, t), Sum.inl_injective h⟩)
  | .inr (.inl ⟨(.inr _, _), h⟩) => (Sum.inr_ne_inl h).elim
  | .inr (.inr ⟨(.inl i, t), h⟩) => .inr (.inr ⟨(i, t), Sum.inl_injective h⟩)
  | .inr (.inr ⟨(.inr _, _), h⟩) => (Sum.inr_ne_inl h).elim

def leafExtend {N : Network} {d k : ℕ} {K : Type*} [Zero K] (a : N.S × Fin k → K) :
    (leafPad N d).S × Fin k → K
  | (.inl i, t) => a (i, t)
  | (.inr _, _) => 0

def leafSlotExtend {N : Network} {d n : ℕ} {K : Type*} [Zero K] (x : N.Slot n → K) :
    (leafPad N d).Slot n → K
  | ⟨.inl e, t⟩ => x ⟨e, t⟩
  | ⟨.inr _, _⟩ => 0

theorem certifiesRate_of_leafPad {N : Network} (d : ℕ) {K : Type*} [Field K] {k n : ℕ}
    (hC : (leafPad N d).CertifiesRate K k n) : N.CertifiesRate K k n := by
  classical
  obtain ⟨C⟩ := hC
  have key : ∀ (v : N.V) (x : N.Slot n → K) (a c : N.S × Fin k → K),
      LinearMap.funLeft K K (leafProj N d k n v) (N.view v x a c) =
        (leafPad N d).view (.inl v) (leafSlotExtend x) (leafExtend a) (leafExtend c) := by
    intro v x a c
    funext z
    rcases z with ⟨⟨e | w, t⟩, h⟩ | ⟨⟨i | w, t⟩, h⟩ | ⟨⟨i | w, t⟩, h⟩
    · rfl
    · exact (h.elim Sum.inr_ne_inl Sum.inr_ne_inl).elim
    · rfl
    · exact (Sum.inr_ne_inl h).elim
    · rfl
    · exact (Sum.inr_ne_inl h).elim
  have hzero : ∀ (w : Fin d × Bool) (x : N.Slot n → K) (a c : N.S × Fin k → K),
      (leafPad N d).view (.inr w) (leafSlotExtend x) (leafExtend a) (leafExtend c) = 0 := by
    intro w x a c
    funext z
    rcases z with ⟨⟨e | w', t⟩, h⟩ | ⟨⟨i | w', t⟩, h⟩ | ⟨⟨i | w', t⟩, h⟩
    · exact (h.elim Sum.inl_ne_inr Sum.inl_ne_inr).elim
    · rfl
    · exact (Sum.inl_ne_inr h).elim
    · rfl
    · exact (Sum.inl_ne_inr h).elim
    · rfl
  refine ⟨⟨fun v => (C.check (.inl v)).comap (LinearMap.funLeft K K (leafProj N d k n v)),
    fun a => ?_, fun x a c hacc => ?_⟩⟩
  · obtain ⟨x', hx⟩ := C.complete (leafExtend a)
    refine ⟨fun s => x' ⟨.inl s.1, s.2⟩, fun v => Submodule.mem_comap.2 ?_⟩
    have e : (leafPad N d).view (.inl v) (leafSlotExtend fun s => x' ⟨.inl s.1, s.2⟩)
        (leafExtend a) (leafExtend a) =
        (leafPad N d).view (.inl v) x' (leafExtend a) (leafExtend a) := by
      funext z
      rcases z with ⟨⟨e | w, t⟩, h⟩ | j | j
      · rfl
      · exact (h.elim Sum.inr_ne_inl Sum.inr_ne_inl).elim
      · rfl
      · rfl
    exact (congrArg (fun z => z ∈ C.check (Sum.inl v))
      ((key v _ a a).trans e)).mpr (hx (Sum.inl v))
  · have hs := C.sound (leafSlotExtend x) (leafExtend a) (leafExtend c) fun v => by
      rcases v with v | w
      · exact (congrArg (fun z => z ∈ C.check (Sum.inl v)) (key v x a c)).mp
          (Submodule.mem_comap.1 (hacc v))
      · exact (congrArg (fun z => z ∈ C.check (Sum.inr w)) (hzero w x a c)).mpr
          (Submodule.zero_mem _)
    funext j
    exact congrFun hs (.inl j.1, j.2)

def leafIncl (N : Network) (d : ℕ) (v : N.V) :
    N.View 1 1 v → (leafPad N d).View 1 1 (.inl v)
  | .inl s => .inl ⟨⟨.inl s.1.1, s.1.2⟩, s.2.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
  | .inr (.inl j) => .inr (.inl ⟨(.inl j.1.1, j.1.2), congrArg Sum.inl j.2⟩)
  | .inr (.inr j) => .inr (.inr ⟨(.inl j.1.1, j.1.2), congrArg Sum.inl j.2⟩)

def gadgetSlot (N : Network) (d : ℕ) (w : Fin d) (b : Bool) :
    (leafPad N d).View 1 1 (.inr (w, b)) :=
  .inl ⟨⟨.inr w, ⟨0, show 0 < 1 * 1 by norm_num⟩⟩, by
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

def gadgetInput (N : Network) (d : ℕ) (w : Fin d) :
    (leafPad N d).View 1 1 (.inr (w, false)) :=
  .inr (.inl ⟨(.inr w, 0), rfl⟩)

def gadgetClaim (N : Network) (d : ℕ) (w : Fin d) :
    (leafPad N d).View 1 1 (.inr (w, true)) :=
  .inr (.inr ⟨(.inr w, 0), rfl⟩)

theorem certifiesRate_leafPad {N : Network} (d : ℕ) {K : Type*} [Field K]
    (hC : N.CertifiesRate K 1 1) : (leafPad N d).CertifiesRate K 1 1 := by
  classical
  obtain ⟨C⟩ := hC
  let chk : (v : (leafPad N d).V) → Submodule K ((leafPad N d).View 1 1 v → K) :=
    fun v => match v with
    | .inl v => (C.check v).comap (LinearMap.funLeft K K (leafIncl N d v))
    | .inr (w, false) => eqSub K (gadgetSlot N d w false) (gadgetInput N d w)
    | .inr (w, true) => eqSub K (gadgetClaim N d w) (gadgetSlot N d w true)
  refine ⟨⟨chk, fun a' => ?_, fun x' a' c' hacc => ?_⟩⟩
  · obtain ⟨x, hx⟩ := C.complete fun j => a' (.inl j.1, j.2)
    let x' : (leafPad N d).Slot 1 → K := fun s => match s with
      | ⟨.inl e, t⟩ => x ⟨e, t⟩
      | ⟨.inr w, _⟩ => a' (.inr w, 0)
    refine ⟨x', fun v => ?_⟩
    rcases v with v | ⟨w, _ | _⟩
    · refine Submodule.mem_comap.2 ?_
      have key : LinearMap.funLeft K K (leafIncl N d v)
          ((leafPad N d).view (.inl v) x' a' a') =
          N.view v x (fun j => a' (.inl j.1, j.2)) (fun j => a' (.inl j.1, j.2)) := by
        funext z
        rcases z with s | j | j <;> rfl
      rw [key]
      exact hx v
    · exact (mem_eqSub _ _ _).2 rfl
    · exact (mem_eqSub _ _ _).2 rfl
  · have hs := C.sound (fun s => x' ⟨.inl s.1, s.2⟩) (fun j => a' (.inl j.1, j.2))
      (fun j => c' (.inl j.1, j.2)) fun v => by
        have key : LinearMap.funLeft K K (leafIncl N d v)
            ((leafPad N d).view (.inl v) x' a' c') =
            N.view v (fun s => x' ⟨.inl s.1, s.2⟩) (fun j => a' (.inl j.1, j.2))
              (fun j => c' (.inl j.1, j.2)) := by
          funext z
          rcases z with s | j | j <;> rfl
        have hv := Submodule.mem_comap.1 (hacc (.inl v))
        rwa [key] at hv
    funext j
    obtain ⟨i | w, t⟩ := j
    · exact congrFun hs (i, t)
    · have h1 := (mem_eqSub _ _ _).1 (hacc (.inr (w, false)))
      have h2 := (mem_eqSub _ _ _).1 (hacc (.inr (w, true)))
      rw [Subsingleton.elim t 0]
      exact h2.trans h1

theorem rate_leafPad_le (N : Network) (d : ℕ) (K : Type*) [Field K] :
    (leafPad N d).linearCertificateRate K ≤ N.linearCertificateRate K := by
  unfold B0082.Network.linearCertificateRate
  refine iSup_le fun k => iSup_le fun n => iSup_le fun hn => iSup_le fun hC => ?_
  exact le_iSup_of_le k (le_iSup_of_le n (le_iSup_of_le hn
    (le_iSup_of_le (certifiesRate_of_leafPad d hC) le_rfl)))

theorem leafPad_isLeaf_inl {N : Network} {d : ℕ} {u : N.V} (hu : N.IsLeaf u) :
    (leafPad N d).IsLeaf (.inl u) := by
  unfold B0073.Network.IsLeaf at hu ⊢
  show (Finset.univ.filter fun e : N.E ⊕ Fin d =>
    (leafEnds N d e).1 = Sum.inl u ∨ (leafEnds N d e).2 = Sum.inl u).card = 1
  have h : (Finset.univ.filter fun e : N.E ⊕ Fin d =>
      (leafEnds N d e).1 = Sum.inl u ∨ (leafEnds N d e).2 = Sum.inl u) =
      (Finset.univ.filter fun e => (N.ends e).1 = u ∨ (N.ends e).2 = u).map
        Function.Embedding.inl := by
    ext x
    rw [Finset.mem_filter]
    rcases x with e | w
    · simp [leafEnds]
    · simp [leafEnds]
  rw [h, Finset.card_map, hu]

theorem leafPad_isLeaf_inr {N : Network} {d : ℕ} (w : Fin d) (b : Bool) :
    (leafPad N d).IsLeaf (.inr (w, b)) := by
  unfold B0073.Network.IsLeaf
  show (Finset.univ.filter fun e : N.E ⊕ Fin d =>
    (leafEnds N d e).1 = Sum.inr (w, b) ∨ (leafEnds N d e).2 = Sum.inr (w, b)).card = 1
  have h : (Finset.univ.filter fun e : N.E ⊕ Fin d =>
      (leafEnds N d e).1 = Sum.inr (w, b) ∨ (leafEnds N d e).2 = Sum.inr (w, b)) =
      {Sum.inr w} := by
    ext x
    rw [Finset.mem_filter]
    rcases x with e | w'
    · simp [leafEnds]
    · cases b
      · simp [leafEnds]
      · simp [leafEnds]
  rw [h, Finset.card_singleton]

theorem leafPad_hasLeafTerminals {N : Network} (d : ℕ) (hL : N.HasLeafTerminals) :
    (leafPad N d).HasLeafTerminals := by
  obtain ⟨h1, h2, h3, h4⟩ := hL
  refine ⟨fun a b h => ?_, fun a b h => ?_, fun a b h => ?_, fun a => ?_⟩
  · rcases a with i | w <;> rcases b with i' | w'
    · exact congrArg Sum.inl (h1 (Sum.inl_injective h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (congrArg Prod.fst (Sum.inr_injective h))
  · rcases a with i | w <;> rcases b with i' | w'
    · exact congrArg Sum.inl (h2 (Sum.inl_injective h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (congrArg Prod.fst (Sum.inr_injective h))
  · rcases a with i | w <;> rcases b with i' | w'
    · exact h3 i i' (Sum.inl_injective h)
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · exact Bool.false_ne_true (congrArg Prod.snd (Sum.inr_injective h))
  · rcases a with i | w
    · exact ⟨leafPad_isLeaf_inl (h4 i).1, leafPad_isLeaf_inl (h4 i).2⟩
    · exact ⟨leafPad_isLeaf_inr w false, leafPad_isLeaf_inr w true⟩

theorem terminals_card_of_leaf {N : Network} (hL : N.HasLeafTerminals) :
    (B0128.Network.terminals N).card = 2 * Fintype.card N.S := by
  classical
  have hdis : Disjoint (Finset.univ.image N.src) (Finset.univ.image N.snk) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hx'
    exact hL.2.2.1 i j hj.symm
  show (Finset.univ.image N.src ∪ Finset.univ.image N.snk).card = _
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hL.1,
    Finset.card_image_of_injective _ hL.2.1, Finset.card_univ]
  ring

theorem terminals_leafPad (N : Network) (d : ℕ) :
    (B0128.Network.terminals (leafPad N d)).card = (B0128.Network.terminals N).card + 2 * d := by
  classical
  have h : (Finset.univ.image (Sum.elim (fun i => (Sum.inl (N.src i) : N.V ⊕ (Fin d × Bool)))
      (fun w => Sum.inr (w, false))) ∪
      Finset.univ.image (Sum.elim (fun i => (Sum.inl (N.snk i) : N.V ⊕ (Fin d × Bool)))
        (fun w => Sum.inr (w, true)))) =
      (B0128.Network.terminals N).map Function.Embedding.inl ∪
        (Finset.univ : Finset (Fin d × Bool)).map Function.Embedding.inr := by
    ext x
    rcases x with v | ⟨w, b⟩
    · simp [B0128.Network.terminals]
    · cases b <;> simp
  have hdis : Disjoint ((B0128.Network.terminals N).map Function.Embedding.inl)
      ((Finset.univ : Finset (Fin d × Bool)).map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hx'
    simp at hb
  show (Finset.univ.image (Sum.elim (fun i => (Sum.inl (N.src i) : N.V ⊕ (Fin d × Bool)))
      (fun w => Sum.inr (w, false))) ∪
      Finset.univ.image (Sum.elim (fun i => (Sum.inl (N.snk i) : N.V ⊕ (Fin d × Bool)))
        (fun w => Sum.inr (w, true)))).card = _
  rw [h, Finset.card_union_of_disjoint hdis, Finset.card_map, Finset.card_map, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

noncomputable def budgetSupremumLeaf (F : Type) [Field F] (R : Network → ℝ≥0∞) (T : ℕ) :
    ℝ≥0∞ :=
  ⨆ (N : Network) (_ : N.HasLeafTerminals) (_ : (B0128.Network.terminals N).card = T)
    (_ : 0 < R N) (_ : R N < ⊤), N.linearCertificateRate F / R N

theorem cor_terminal_budget_leaf (p : ℕ) [hp : Fact p.Prime] (K : Type u) [Field K] [CharZero K]
    (T : ℕ) (hT : 4 * certificateFieldSize p ^ 16 ≤ T) (hTe : Even T) (R : Network → ℝ≥0∞)
    (hR : R = (fun N => N.fractionalFlowRate) ∨ R = (fun N => N.linearCertificateRate K)) :
    ENNReal.ofReal (Real.log T / (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        Real.log (certificateFieldSize p))) ≤
      budgetSupremumLeaf (GaloisField p (2 * Nat.clog p 5)) R T ∧
    budgetSupremumLeaf (GaloisField p (2 * Nat.clog p 5)) R T ≤
      ENNReal.ofReal (20 * (Nat.log 2 T + 1)) := by
  constructor
  · obtain ⟨N₀, F0, i1, i2, hF0, hC, -, -, -, hleaf, -, hV, -, hK⟩ :=
      thm_comparison.{u}.2 p hp.out T hT
    let : Fintype (GaloisField p (2 * Nat.clog p 5)) := Fintype.ofFinite _
    have hc : 0 < Nat.clog p 5 := Nat.clog_pos hp.out.one_lt (by norm_num)
    have hcardG : Fintype.card (GaloisField p (2 * Nat.clog p 5)) = certificateFieldSize p := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p _ (by omega), certificateFieldSize_eq_pow]
    have ht0 : (B0128.Network.terminals N₀).card ≤ T := (Finset.card_le_univ _).trans hV
    have ht2 := terminals_card_of_leaf hleaf
    obtain ⟨r, hr⟩ := hTe
    set N := leafPad N₀ ((T - (B0128.Network.terminals N₀).card) / 2) with hNdef
    have htN : (B0128.Network.terminals N).card = T := by
      rw [hNdef, terminals_leafPad]
      omega
    have hLN : N.HasLeafTerminals := leafPad_hasLeafTerminals _ hleaf
    have hCG := certifiesRate_leafPad ((T - (B0128.Network.terminals N₀).card) / 2)
      (certifiesRate_of_ringEquiv (FiniteField.ringEquivOfCardEq (hF0.trans hcardG.symm)) hC)
    have h1 := one_le_rate_of_certifies hCG
    have hRB : R N ≤ ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        Real.log (certificateFieldSize p) / Real.log T) := by
      rcases hR with rfl | rfl
      · exact (B0128.fractionalFlowRate_le_linearCertificateRate N K).trans
          ((rate_leafPad_le N₀ _ K).trans (hK K))
      · exact (rate_leafPad_le N₀ _ K).trans (hK K)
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
    unfold budgetSupremumLeaf
    refine le_iSup_of_le N (le_iSup_of_le hLN (le_iSup_of_le htN
      (le_iSup_of_le hRpos (le_iSup_of_le hRtop ?_))))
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
  · unfold budgetSupremumLeaf
    refine iSup_le fun N => iSup_le fun _ => iSup_le fun ht => iSup_le fun _ =>
      iSup_le fun _ => ?_
    refine ENNReal.div_le_of_le_mul
      ((rate_le_comparison (GaloisField p (2 * Nat.clog p 5)) K R hR N).trans ?_)
    rw [ht]

end P0036Cayley
