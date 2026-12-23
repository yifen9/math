module

public import P0014Code.Theorems
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace P0014Code

open B0047 B0067 Matrix
open scoped ComplexOrder

theorem lem_b5_A : b5 {Party5.A} = 91 := by
  decide +kernel

theorem lem_b5_singletons : b5 {Party5.A} = 91 ∧ b5 {Party5.B} = 91 ∧ b5 {Party5.C} = 101 ∧
    b5 {Party5.D} = 121 ∧ b5 {Party5.E} = 141 ∧ b5 {Party5.F} = 121 ∧
    ∑ X : Party5, b5 {X} = 666 := by
  decide +kernel

theorem lem_scale_int (n : ℕ) (z : ℤ) (h : (n : ℝ) * boundary5 {Party5.A} = z) : 10 ∣ n := by
  rw [boundary5_eq, lem_b5_A] at h
  push_cast at h
  have h2 : (10 * z : ℝ) = 91 * n := by linarith
  have h3 : 10 * z = 91 * (n : ℤ) := by exact_mod_cast h2
  omega

theorem cor_scale_a :
    (∀ S : Finset Party5, ∃ m : ℕ, 10 * boundary5 S = m) ∧ boundary5 {Party5.A} = 91 / 10 ∧
      (∀ n : ℕ, (∀ S : Finset Party5, ∃ z : ℤ, n * boundary5 S = z) ↔ 10 ∣ n) ∧
      ∀ n : ℕ, 0 < n → (∀ S : Finset Party5, ∃ z : ℤ, n * boundary5 S = z) → 10 ≤ n := by
  have hiff : ∀ n : ℕ, (∀ S : Finset Party5, ∃ z : ℤ, n * boundary5 S = z) ↔ 10 ∣ n := by
    intro n
    constructor
    · intro h
      obtain ⟨z, hz⟩ := h {Party5.A}
      exact lem_scale_int n z hz
    · rintro ⟨k, rfl⟩ S
      refine ⟨k * b5 S, ?_⟩
      rw [boundary5_eq]
      push_cast
      ring
  refine ⟨fun S => ⟨b5 S, ?_⟩, ?_, hiff, fun n hn h => Nat.le_of_dvd hn ((hiff n).1 h)⟩
  · rw [boundary5_eq]
    ring
  · rw [boundary5_eq, lem_b5_A]
    norm_num

def vanishSub {κ : Type} (C : Submodule (ZMod 3) (κ → ZMod 3)) (Z : κ → Prop) :
    Submodule (ZMod 3) (κ → ZMod 3) where
  carrier := {x | x ∈ C ∧ ∀ i, Z i → x i = 0}
  add_mem' {a b} ha hb := by
    obtain ⟨ha, ha'⟩ := ha
    obtain ⟨hb, hb'⟩ := hb
    show a + b ∈ C ∧ ∀ i, Z i → (a + b) i = 0
    exact ⟨C.add_mem ha hb, fun i hi => by simp [ha' i hi, hb' i hi]⟩
  zero_mem' := by
    show (0 : κ → ZMod 3) ∈ C ∧ ∀ i, Z i → (0 : κ → ZMod 3) i = 0
    exact ⟨C.zero_mem, fun _ _ => rfl⟩
  smul_mem' c {x} hx := by
    obtain ⟨hx, hx'⟩ := hx
    show c • x ∈ C ∧ ∀ i, Z i → (c • x) i = 0
    exact ⟨C.smul_mem c hx, fun i hi => by simp [hx' i hi]⟩

theorem lem_card_submodule {κ : Type} [Fintype κ] [DecidableEq κ]
    (D : Submodule (ZMod 3) (κ → ZMod 3)) [DecidablePred (· ∈ D)] :
    (Finset.univ.filter (· ∈ D)).card = 3 ^ Module.finrank (ZMod 3) D := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := D)
  rw [Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  exact h

theorem lem_code_entropy {κ : Type} [Fintype κ] [DecidableEq κ]
    (C : Submodule (ZMod 3) (κ → ZMod 3)) (K : Finset κ) :
    ∃ m : ℤ, entropy (q := 3) K (uniformSuperposition C) / Real.log 3 = m := by
  classical
  let hdec : @DecidablePred (κ → Fin 3) (fun x : κ → ZMod 3 => x ∈ C) := fun _ =>
    Classical.propDecidable _
  have hN : (@Finset.filter (κ → Fin 3) (fun x : κ → ZMod 3 => x ∈ C) hdec Finset.univ).card =
      3 ^ Module.finrank (ZMod 3) C :=
    (card_filter_iff fun _ => Iff.rfl).trans (lem_card_submodule C)
  have hα : (Real.sqrt (Nat.card C))⁻¹ ^ 2 *
      ((@Finset.filter (κ → Fin 3) (fun x : κ → ZMod 3 => x ∈ C) hdec Finset.univ).card : ℝ) =
        1 := by
    rw [hN, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Module.natCard_eq_pow_finrank (K := ZMod 3) (V := C), Nat.card_zmod]
    exact inv_mul_cancel₀ (by positivity)
  have hu : uniformSuperposition C =
      codeState (q := 3) (fun x : κ → ZMod 3 => x ∈ C) (Real.sqrt (Nat.card C))⁻¹ := by
    funext x
    unfold uniformSuperposition codeState
    beta_reduce
    by_cases hx : x ∈ C
    · rw [Set.indicator_of_mem (show x ∈ (C : Set (κ → ZMod 3)) from hx),
        ite_eq_left_of_eq_true _ _ (eq_true hx), Complex.ofReal_inv]
    · rw [Set.indicator_of_notMem (show x ∉ (C : Set (κ → ZMod 3)) from hx),
        ite_eq_right_of_eq_false _ _ (eq_false hx)]
  have h := entropy_div_log (q := 3) (P := fun x : κ → ZMod 3 => x ∈ C) C.zero_mem
    (fun _ _ hx hy => C.sub_mem hx hy) _ hα K (by norm_num) hN
    ((card_filter_iff fun _ => Iff.rfl).trans (lem_card_submodule (vanishSub C fun i => i ∉ K)))
    ((card_filter_iff fun _ => Iff.rfl).trans (lem_card_submodule (vanishSub C fun i => i ∈ K)))
  simp only [Nat.cast_ofNat] at h
  refine ⟨(Module.finrank (ZMod 3) C : ℤ) - Module.finrank (ZMod 3) (vanishSub C fun i => i ∉ K) -
    Module.finrank (ZMod 3) (vanishSub C fun i => i ∈ K), ?_⟩
  rw [hu, h]
  simp only [Int.cast_sub, Int.cast_natCast]

theorem cor_scale_b {κ : Type} [Fintype κ] [DecidableEq κ] (p : κ → Party5)
    (C : Submodule (ZMod 3) (κ → ZMod 3)) (n : ℕ)
    (h : ∀ S : Finset Party5, entropy (q := 3) (Finset.univ.filter fun i => p i ∈ S)
      (uniformSuperposition C) / Real.log 3 = n * boundary5 S) : 10 ∣ n := by
  obtain ⟨m, hm⟩ := lem_code_entropy C (Finset.univ.filter fun i => p i ∈ ({Party5.A} : Finset _))
  rw [h] at hm
  exact lem_scale_int n m hm

theorem lem_trace_reshape {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} (K : Finset κ)
    (ψ : (κ → Fin q) → ℂ) :
    (reshape K ψ * (reshape K ψ)ᴴ).trace = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  have he : ∀ p : ({i // i ∈ K} → Fin q) × ({i // i ∉ K} → Fin q),
      glue K p.1 p.2 = (Equiv.piEquivPiSubtypeProd (· ∈ K) (fun _ => Fin q)).symm p :=
    fun _ => rfl
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, reshape]
  rw [← Fintype.sum_prod_type']
  simp only [he]
  rw [Equiv.sum_comp (Equiv.piEquivPiSubtypeProd (· ∈ K) (fun _ => Fin q)).symm
    (fun x => ψ x * star (ψ x)), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem lem_entropy_bound {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} (hq : 1 ≤ q)
    (ψ : (κ → Fin q) → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (K : Finset κ) :
    entropy K ψ ≤ K.card * Real.log q := by
  have hH := isHermitian_mul_conjTranspose_self (reshape K ψ)
  obtain ⟨N, hNdef⟩ : ∃ N, Fintype.card ({i // i ∈ K} → Fin q) = N := ⟨_, rfl⟩
  have hN0 : N = q ^ K.card := by
    rw [← hNdef, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hN : (N : ℝ) = (q : ℝ) ^ K.card := by
    exact_mod_cast hN0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hNpos : (0 : ℝ) < N := by
    rw [hN]
    exact pow_pos hq' _
  have hsum : ∑ j, hH.eigenvalues j = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [lem_trace_reshape, hψ] at h
    push_cast at h
    exact Complex.ofReal_injective (by push_cast; exact h.symm)
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun _ => (N : ℝ)⁻¹)
    (p := hH.eigenvalues) (fun _ _ => inv_nonneg.mpr hNpos.le)
    (by rw [Finset.sum_const, Finset.card_univ, hNdef, nsmul_eq_mul]
        exact mul_inv_cancel₀ hNpos.ne')
    (fun j _ => Set.mem_Ici.mpr
      ((posSemidef_self_mul_conjTranspose (reshape K ψ)).eigenvalues_nonneg j))
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at hJ
  have hR : Real.negMulLog (N : ℝ)⁻¹ = (N : ℝ)⁻¹ * Real.log N := by
    rw [Real.negMulLog, Real.log_inv]
    ring
  rw [hR] at hJ
  have hlog : Real.log N = K.card * Real.log q := by
    rw [hN, Real.log_pow]
  rw [← hlog]
  exact le_of_mul_le_mul_left hJ (inv_pos.mpr hNpos)

theorem lem_register_count : ∀ X : Party5,
    (Finset.univ.filter fun r : Register => place r ∈ ({X} : Finset Party5)).card = b5 {X} := by
  decide +kernel

theorem cor_registers :
    (10 * boundary5 {Party5.A} = 91 ∧ 10 * boundary5 {Party5.B} = 91 ∧
      10 * boundary5 {Party5.C} = 101 ∧ 10 * boundary5 {Party5.D} = 121 ∧
      10 * boundary5 {Party5.E} = 141 ∧ 10 * boundary5 {Party5.F} = 121 ∧
      ∑ X : Party5, 10 * boundary5 {X} = 666) ∧
    (∀ X : Party5,
      ((Finset.univ.filter fun r : Register => place r ∈ ({X} : Finset Party5)).card : ℝ) =
        10 * boundary5 {X}) ∧
    (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (p : κ → Party5) (ψ : (κ → Fin 3) → ℂ),
      ∑ x, ‖ψ x‖ ^ 2 = 1 →
      (∀ X : Party5, entropy (Finset.univ.filter fun i => p i ∈ ({X} : Finset Party5)) ψ /
        Real.log 3 = 10 * boundary5 {X}) → 666 ≤ Fintype.card κ) ∧
    Fintype.card Register = 666 ∧
    ∀ X : Party5, entropy (q := 3) (Finset.univ.filter fun c => place c ∈ ({X} : Finset Party5))
      (uniformSuperposition code) / Real.log 3 = 10 * boundary5 {X} := by
  have hX : ∀ X : Party5, 10 * boundary5 {X} = (b5 {X} : ℝ) := fun X => by
    rw [boundary5_eq]
    ring
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lem_b5_singletons
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun X => ?_, fun κ _ _ p ψ hψ h => ?_, card_register,
    fun X => entropy_code_eq {X}⟩
  · rw [hX, h1]
    norm_num
  · rw [hX, h2]
    norm_num
  · rw [hX, h3]
    norm_num
  · rw [hX, h4]
    norm_num
  · rw [hX, h5]
    norm_num
  · rw [hX, h6]
    norm_num
  · rw [Finset.sum_congr rfl fun X _ => hX X, ← Nat.cast_sum, h7]
    norm_num
  · rw [hX, lem_register_count X]
  · have hlog : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have hb : ∀ X : Party5, b5 {X} ≤ (Finset.univ.filter fun i => p i = X).card := by
      intro X
      have e1 := lem_entropy_bound (q := 3) (by norm_num) ψ hψ
        (Finset.univ.filter fun i => p i ∈ ({X} : Finset Party5))
      simp only [Nat.cast_ofNat] at e1
      have e2 := h X
      rw [hX, div_eq_iff hlog.ne'] at e2
      have e3 : (b5 {X} : ℝ) * Real.log 3 ≤
          ((Finset.univ.filter fun i => p i ∈ ({X} : Finset Party5)).card : ℝ) * Real.log 3 := by
        rw [← e2]
        exact e1
      have e4 := le_of_mul_le_mul_right e3 hlog
      simp only [Finset.mem_singleton] at e4
      exact_mod_cast e4
    have hc : Fintype.card κ = ∑ X : Party5, (Finset.univ.filter fun i => p i = X).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    rw [hc, ← h7]
    exact Finset.sum_le_sum fun X _ => hb X

def aCount (S : Finset Party5) : ℕ :=
  (Finset.univ.filter fun i : Fin 10 =>
    2 ≤ (Finset.univ.filter fun s => innerParty i s ∈ S).card).card

def bCount (S : Finset Party5) : ℕ :=
  (Finset.univ.filter fun i : Fin 10 =>
    (∃ s, innerParty i s ∈ S) ∧ ∃ s, innerParty i s ∉ S).card

def outerBar (S : Finset Party5) : ℤ :=
  (outerExponent ∅ : ℤ) - outerExponent Sᶜ - outerExponent S

theorem cor_code_ranks_a : ∀ S : Finset Party5,
    (entry reductionsBlock S).rank = min (aCount S) 5 ∧
      (entry reductionsLast S).rank = min (aCount S + S.card) 8 := by
  decide +kernel

theorem cor_code_ranks_b {k : ℕ} {J : Type} [Fintype J] (G : Matrix (Fin k) J (ZMod 3))
    (X : J → Prop) [DecidablePred X] {U V : Matrix (Fin k) (Fin k) (ZMod 3)} {r : ℕ}
    {ρ : Fin k → J} (h : IsRowReduction G X U V r ρ) :
    r = (G.submatrix id (Subtype.val : {j // X j} → J)).rank := by
  classical
  have hker : ∀ l : Fin k → ZMod 3,
      l ∈ LinearMap.ker (G.submatrix id (Subtype.val : {j // X j} → J))ᵀ.mulVecLin ↔
        ∀ j, X j → (l ᵥ* G) j = 0 := by
    intro l
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    constructor
    · intro hl j hj
      exact congrFun hl ⟨j, hj⟩
    · intro hl
      funext j
      exact hl j.1 j.2
  have hc1 := Module.natCard_eq_pow_finrank (K := ZMod 3)
    (V := LinearMap.ker (G.submatrix id (Subtype.val : {j // X j} → J))ᵀ.mulVecLin)
  rw [Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc1
  have hc : 3 ^ (k - r) = 3 ^ Module.finrank (ZMod 3)
      (LinearMap.ker (G.submatrix id (Subtype.val : {j // X j} → J))ᵀ.mulVecLin) := by
    rw [← card_vecMul_vanish G X h, ← hc1]
    exact card_filter_iff fun l => (hker l).symm
  have hk := Nat.pow_right_injective (by norm_num) hc
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (G.submatrix id (Subtype.val : {j // X j} → J))ᵀ.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  rw [← Matrix.rank_transpose, Matrix.rank]
  have := h.1
  omega

theorem cor_code_ranks_certificates (S : Finset Party5) :
    (entry reductionsBlock S).rank = (generatorBlock.submatrix id (Subtype.val :
      {j // vanishingCoord (fun c => innerPlace Empty.elim c ∈ S) j} → Fin 10 ⊕ Empty)).rank ∧
    (entry reductionsLast S).rank = (generatorLast.submatrix id (Subtype.val :
      {j // vanishingCoord (fun c => innerPlace id c ∈ S) j} → Fin 10 ⊕ Party5)).rank :=
  ⟨cor_code_ranks_b _ _ (reductionsBlock_valid S), cor_code_ranks_b _ _ (reductionsLast_valid S)⟩

theorem lem_code_identity : ∀ S : Finset Party5,
    (exponent ∅ : ℤ) - exponent Sᶜ - exponent S =
        10 * (outerBar S + bCount S) + 9 * min (aCount S : ℤ) (10 - aCount S) +
          min ((aCount S : ℤ) + S.card) (16 - aCount S - S.card) ∧
      9 * min (aCount S : ℤ) (10 - aCount S) +
          min ((aCount S : ℤ) + S.card) (16 - aCount S - S.card) =
        min (10 * (aCount S : ℤ) + S.card) (106 - 10 * aCount S - S.card) := by
  decide +kernel

theorem cor_code_ranks_c (S : Finset Party5) :
    (exponent ∅ : ℤ) - exponent Sᶜ - exponent S =
        10 * (outerBar S + bCount S) + 9 * min (aCount S : ℤ) (10 - aCount S) +
          min ((aCount S : ℤ) + S.card) (16 - aCount S - S.card) ∧
      9 * min (aCount S : ℤ) (10 - aCount S) +
          min ((aCount S : ℤ) + S.card) (16 - aCount S - S.card) =
        min (10 * (aCount S : ℤ) + S.card) (106 - 10 * aCount S - S.card) ∧
      10 * boundary5 S = ((10 * (outerBar S + bCount S) +
        min (10 * (aCount S : ℤ) + S.card) (106 - 10 * aCount S - S.card) : ℤ) : ℝ) := by
  obtain ⟨h1, h2⟩ := lem_code_identity S
  refine ⟨h1, h2, ?_⟩
  have h3 : (b5 S : ℤ) = 10 * (outerBar S + bCount S) +
      min (10 * (aCount S : ℤ) + S.card) (106 - 10 * aCount S - S.card) := by
    rw [← exponent_identity S, h1, add_assoc, h2]
  rw [boundary5_eq, ← h3]
  push_cast
  ring

end P0014Code
