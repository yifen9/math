module

public import B0145.FourFactors.Main
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace P0006Four

open B0017.Statements B0017.Z4Cube Finset

def intDet (u v w : ℤ × ℤ × ℤ) : ℤ :=
  u.1 * (v.2.1*w.2.2 - v.2.2*w.2.1) +
  u.2.1 * (v.2.2*w.1 - v.1*w.2.2) + u.2.2 * (v.1*w.2.1 - v.2.1*w.1)

def IntModel (n : ℤ) (keep : Label → Bool) (v : Label → ℤ × ℤ × ℤ) : Prop :=
  ∀ i j : Label, i < j → ∀ k, j < k →
    (Admissible keep i j k → intDet (v i) (v j) (v k) = 0) ∧
    (¬ Admissible keep i j k → intDet (v i) (v j) (v k) ∣ n)

instance intModelDecidable (n : ℤ) (keep : Label → Bool) (v : Label → ℤ × ℤ × ℤ) :
    Decidable (IntModel n keep v) := by
  unfold IntModel
  infer_instance

def packedColumns : Fin 127 → ℕ :=
  ![
    12423671, 12776618, 24159416, 12781420, 12380454, 12733401, 32394847,
    24277066, 32308376, 30896588, 24899233, 24310988, 24190581, 12778628,
    15016703, 25134517, 32272738, 7801746, 24159759, 7806548, 32390388,
    24272607, 9335986, 12747807, 24860817, 25096115, 24865619, 25100917,
    24162112, 12750159, 24865605, 12747758, 6918178, 13600161, 6898970,
    13571006, 13321646, 13556944, 6865014, 13571007, 6896192, 13602185,
    13369631, 13604929, 26661210, 13573359, 13369617, 13570958, 26625586,
    13576151, 26630388, 13571349, 13331250, 13566548, 13336052, 13571350,
    26507903, 13566513, 13336017, 13571300, 13338404, 13573702, 26630340,
    13571301, 23977283, 23482677, 32428803, 30865409, 10987531, 35792605,
    9335643, 35806668, 24190595, 23484701, 32193471, 25134531, 32426011,
    23455875, 24899219, 24277017, 32390387, 35792261, 35454063, 36630553,
    16517377, 7801747, 3571185, 30865753, 32164659, 11919427, 14983103,
    30865703, 23338569, 24279761, 24159711, 25100903, 39741906, 13624171,
    13201595, 13604963, 39859899, 13640979, 26428362, 13621771, 33035879,
    13573373, 26546319, 13604571, 13364815, 13602171, 13218011, 13604915,
    33211529, 13566547, 13336045, 13571265, 272211, 13564147, 13218403,
    13571203, 13331215, 13546947, 13218353, 13571315, 13220755, 13566499,
    13336003]

def unpackDigits (n : ℕ) : ℤ × ℤ × ℤ :=
  (((n%7 : ℕ) : ℤ) - 3, ((n/7%7 : ℕ) : ℤ) - 3, ((n/49%7 : ℕ) : ℤ) - 3)

def intColumns (m : Fin 127) : Label → ℤ × ℤ × ℤ :=
  let z := packedColumns m
  ![(1, 0, 0), (0, 1, 0), unpackDigits z, (0, 0, 1), unpackDigits (z/343), unpackDigits (z/117649),
    (1, 1, 1)]

set_option maxHeartbeats 800000 in
theorem int_models : ∀ m : Fin 127, IntModel 360 (bitsOf m.castSucc) (intColumns m) := by
  decide +kernel

def castTriple (K : Type) [Ring K] (u : ℤ × ℤ × ℤ) : Triple K :=
  ((u.1 : K), (u.2.1 : K), (u.2.2 : K))

theorem det_castTriple {K : Type} [Field K] (u v w : ℤ × ℤ × ℤ) :
    det (castTriple K u) (castTriple K v) (castTriple K w) = ((intDet u v w : ℤ) : K) := by
  unfold det intDet castTriple
  push_cast
  ring

theorem not_dvd_720 {p : ℕ} (hp : p.Prime) (seven : 7 ≤ p) : ¬ p ∣ 720 := by
  intro d
  rw [show (720 : ℕ) = 2^4 * 3^2 * 5 by norm_num] at d
  rcases (Nat.Prime.dvd_mul hp).mp d with d | d
  · rcases (Nat.Prime.dvd_mul hp).mp d with d | d
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow d)
      omega
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow d)
      omega
  · have := Nat.le_of_dvd (by norm_num) d
    omega

theorem model_of_intModel {n : ℤ} {keep : Label → Bool} {v : Label → ℤ × ℤ × ℤ} (hn : n ∣ 720)
    (ok : IntModel n keep v) (p : ℕ) [Fact p.Prime] (seven : 7 ≤ p) :
    Model keep (fun i => castTriple (ZMod p) (v i)) := by
  apply Sorted.checked
  intro i j ij k jk
  obtain ⟨yes, no⟩ := ok i j ij k jk
  show det (castTriple (ZMod p) (v i)) (castTriple (ZMod p) (v j))
    (castTriple (ZMod p) (v k)) = 0 ↔ _
  rw [det_castTriple]
  refine ⟨fun z => ?_, fun a => by rw [yes a, Int.cast_zero]⟩
  by_contra na
  obtain ⟨c, hc⟩ := (no na).trans hn
  apply not_dvd_720 Fact.out seven
  have h : ((720 : ℤ) : ZMod p) = 0 := by rw [hc, Int.cast_mul, z, zero_mul]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd 720 p).mp h

theorem exists_bits_eq (t : Label → Bool) (ht : t ≠ fun _ => true) :
    ∃ m : Fin 127, bitsOf m.castSucc = t := by
  have full : bitsOf 127 = fun _ => true := by decide +kernel
  let pack (u : Label → Bool) := ∑ i, (u i).toNat * 2 ^ i.val
  have eq : ∀ m : Fin 128, pack (bitsOf m) = m.val := by
    unfold pack
    decide +kernel
  obtain ⟨m, rfl⟩ := ((Fintype.bijective_iff_injective_and_card bitsOf).mpr
    ⟨fun x y he => Fin.ext ((eq x).symm.trans ((congrArg pack he).trans (eq y))),
      by simp [Label]⟩).2 t
  have small : m.val < 127 := by
    by_contra big
    apply ht
    rw [show m = 127 by omega, full]
  exact ⟨⟨m.val, small⟩, rfl⟩

theorem prime_models (p : ℕ) [Fact p.Prime] (seven : 7 ≤ p) (t : Label → Bool) :
    (∃ v : Label → Triple (ZMod 2), Model t v) ∨ (∃ v : Label → Triple (ZMod p), Model t v) := by
  have full : bitsOf 127 = fun _ => true := by decide +kernel
  by_cases h : t = fun _ => true
  · rw [h, ← full]
    exact Or.inl ⟨_, full_model⟩
  obtain ⟨m, rfl⟩ := exists_bits_eq t h
  exact Or.inr ⟨_, model_of_intModel ⟨2, by norm_num⟩ (int_models m) p seven⟩

def IsMixedAt (p : ℕ) {I : Type} (h : Finset I → ℝ) : Prop :=
  ∃ f g, IsRepresentable 2 f ∧ IsRepresentable p g ∧ h = f + g

theorem mixedAt_of_binary {p : ℕ} {I : Type} {h : Finset I → ℝ} (lin : IsRepresentable 2 h) :
    IsMixedAt p h :=
  ⟨h, 0, lin, B0145.FourFactors.representable_zero p, (add_zero h).symm⟩

theorem mixedAt_of_two {p : ℕ} {I : Type} {h f g : Finset I → ℝ} (hf : IsRepresentable 2 f)
    (hg : IsRepresentable 2 g) (eq : h = f + g) : IsMixedAt p h := by
  subst eq
  exact mixedAt_of_binary (B0145.FourFactors.representable_add hf hg)

theorem mixedAt_pull {p : ℕ} {I J : Type} {h : Finset I → ℝ} (mix : IsMixedAt p h) (e : J ↪ I) :
    IsMixedAt p (fun s => h (s.map e)) := by
  obtain ⟨f, g, a, b, rfl⟩ := mix
  exact ⟨_, _, linear_pull a e, linear_pull b e, rfl⟩

theorem aligned_mixedAt (p : ℕ) [Fact p.Prime] (seven : 7 ≤ p) {E : Type} [AddCommGroup E]
    [Finite E] (exp : ∀ t : E, t + t = 0) {H : Label → AddSubgroup (W × E)} (al : Aligned H) :
    IsMixedAt p (logIndex 2 H) := by
  by_cases full : FullPairs H
  · have bin := of_exponent (p := 2) (kerRestrict H)
      (by intro x; rw [two_smul]; exact kerRestrict_exponent exp x)
    rcases prime_models p seven (retained H) with ⟨v, ok⟩ | ⟨v, ok⟩
    · have eq := logIndex_split al full ok
      rw [Nat.card_eq_fintype_card, ZMod.card] at eq
      exact mixedAt_of_two bin (of_exponent (zeros v) (by
        intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul])) eq
    · have eq := logIndex_split al full ok
      rw [Nat.card_eq_fintype_card, ZMod.card] at eq
      exact ⟨_, _, bin, of_exponent (zeros v) (by
        intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]), eq⟩
  obtain ⟨U, matchAll⟩ := exists_binary_of_not_fullPairs exp al full
  exact mixedAt_of_binary (binary_of_counts exp U matchAll)

theorem at_most_sevenAt (p : ℕ) [Fact p.Prime] (seven : 7 ≤ p) {E : Type} [AddCommGroup E]
    [Finite E] (exp : ∀ t : E, t + t = 0) {I : Type} [Fintype I] (small : Fintype.card I ≤ 7)
    (H : I → AddSubgroup (W × E)) : IsMixedAt p (logIndex 2 H) := by
  by_cases hcov : CoversAllPlanes H
  · obtain ⟨e, he⟩ := hcov.label small
    have ok : Aligned (H ∘ e.symm) := by
      intro i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he (e.symm i)
    have h := mixedAt_pull (aligned_mixedAt p seven exp ok) e.toEmbedding
    have eq : (fun s => logIndex 2 (H ∘ e.symm) (s.map e.toEmbedding)) = logIndex 2 H := by
      funext s
      simp only [logIndex, inf_map, Function.comp_def, Equiv.coe_toEmbedding,
        Equiv.symm_apply_apply]
    exact eq ▸ h
  exact mixedAt_of_binary (isRepresentable_of_linearization (missing exp hcov))

end P0006Four

namespace P0006Four

open B0017.Statements B0017.Z4Cube B0145.Fano Finset

theorem full_mixedAt (p : ℕ) [Fact p.Prime] (seven : 7 ≤ p) {E : Type} [AddCommGroup E]
    [Finite E] (exp : ∀ t : E, t + t = 0) {H : Label → AddSubgroup (Ambient E)} (al : Aligned H)
    (full : FullPairs H) : IsMixedAt p (logIndex 2 H) := by
  have bin := (carryCompatible exp).realize (kerRestrict H)
  rcases prime_models p seven (retained H) with ⟨v, ok⟩ | ⟨v, ok⟩
  · have eq := logIndex_split al full ok
    rw [Nat.card_eq_fintype_card, ZMod.card] at eq
    exact mixedAt_of_two bin (of_exponent (zeros v) (by
      intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul])) eq
  · have eq := logIndex_split al full ok
    rw [Nat.card_eq_fintype_card, ZMod.card] at eq
    exact ⟨_, _, bin, of_exponent (zeros v) (by
      intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]), eq⟩

theorem mixed_of_digitConditionAt (p : ℕ) [Fact p.Prime] (seven : 7 ≤ p) {E : Type}
    [AddCommGroup E] [Finite E] (exp : ∀ t : E, t + t = 0) {H : Label → AddSubgroup (Ambient E)}
    (dc : DigitCondition H) : IsMixedAt p (logIndex 2 H) := by
  classical
  by_cases full : FullPairs H
  · exact full_mixedAt p seven exp dc.aligned full
  by_cases outside : ∃ i j, i ≠ j ∧ NormalNotProjected H i j ∧ point i j ≠ 6
  · obtain ⟨i, j, ij, hnp, out⟩ := outside
    exact mixedAt_of_binary (outside_representable exp dc ij hnp out)
  have allIn : ∀ i j, i ≠ j → NormalNotProjected H i j → point i j = 6 := fun i j ij hnp => by
    by_contra h
    exact outside ⟨i, j, ij, hnp, h⟩
  obtain ⟨i, j, ij, hnp⟩ : ∃ i j, i ≠ j ∧ NormalNotProjected H i j := by
    by_contra h
    apply full
    intro i j ij
    by_contra hv
    exact h ⟨i, j, ij, hv⟩
  rcases representable_or_obstruction exp dc ij hnp with rep | ⟨k, ki, kj, hk, ⟨ob⟩⟩
  · exact mixedAt_of_binary rep
  have p6 := allIn i j ij hnp
  have hi : i ∈ line 6 := p6 ▸ (on_line i j ij).1
  have hj : j ∈ line 6 := p6 ▸ (on_line i j ij).2
  have hk6 : k ∈ line 6 := p6 ▸ hk
  have r6 : retained H 6 = false := by
    rw [retained]
    apply decide_eq_false
    intro h
    apply hnp
    rw [p6]
    exact AddSubgroup.map_mono (le_inf (Finset.inf_le hi) (Finset.inf_le hj)) h
  have spec : ∀ x y, x ∈ line 6 → y ∈ line 6 → x < y →
      (pairBit (decide (NormalNotProjected H 2 4)) (decide (NormalNotProjected H 2 5))
        (decide (NormalNotProjected H 4 5)) x y = true ↔ NormalNotProjected H x y) := by
    intro x y lx ly xy
    obtain ⟨f24, f25, f45⟩ := pairBit_fixed (decide (NormalNotProjected H 2 4))
      (decide (NormalNotProjected H 2 5)) (decide (NormalNotProjected H 4 5))
    rcases ordered_in_line x y lx ly xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [f24]
      exact decide_eq_true_iff
    · rw [f25]
      exact decide_eq_true_iff
    · rw [f45]
      exact decide_eq_true_iff
  have fam : ∀ t : V × ↥ob.kernel, 2 • t = 0 := fun t => by
    rw [two_nsmul]
    exact Prod.ext (twice t.1) (Subtype.ext (digits_two exp t.2.1))
  rcases prime_models p seven (retained H) with ⟨v, ok⟩ | ⟨v, ok⟩
  · have eq := logIndex_obstructed exp dc ob hi hj hk6 ij (Ne.symm ki) (Ne.symm kj) allIn r6 ok
      spec
    rw [Nat.card_eq_fintype_card, ZMod.card] at eq
    exact mixedAt_of_two (of_exponent _ fam) (of_exponent _ (by
      intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul])) eq
  · have eq := logIndex_obstructed exp dc ob hi hj hk6 ij (Ne.symm ki) (Ne.symm kj) allIn r6 ok
      spec
    rw [Nat.card_eq_fintype_card, ZMod.card] at eq
    exact ⟨_, _, of_exponent _ fam, of_exponent _ (by
      intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]), eq⟩

end P0006Four

namespace P0006Four

open B0017.Statements B0145.Statements B0145.FourFactors Finset

theorem mixedAt_transport {p : ℕ} {E : Type} [AddCommGroup E] (A : V ≃+ V) {n : ℕ}
    {H : Fin n → AddSubgroup (W × E)}
    (h : IsMixedAt p (logIndex 2 fun i => transport A (H i))) : IsMixedAt p (logIndex 2 H) := by
  rwa [show (logIndex 2 fun i => transport A (H i)) = logIndex 2 H from logIndex_map 2 _ H] at h

theorem mixedAt_relabel {p : ℕ} {E : Type} [AddCommGroup E] {n : ℕ} (ρ : Fin 7 ≃ Fin n)
    {H : Fin n → AddSubgroup (W × E)}
    (h : IsMixedAt p (logIndex 2 fun k => H (ρ k))) : IsMixedAt p (logIndex 2 H) := by
  have m := mixedAt_pull h ρ.symm.toEmbedding
  have eq : (fun s => logIndex 2 (fun k => H (ρ k)) (s.map ρ.symm.toEmbedding)) =
      logIndex 2 H := by
    funext s
    simp only [logIndex, Finset.inf_map, Function.comp_def, Equiv.coe_toEmbedding,
      Equiv.apply_symm_apply]
  exact eq ▸ m

theorem normalForm_mixedAt (p : ℕ) [Fact p.Prime] (seven : 7 ≤ p) {E : Type} [AddCommGroup E]
    [Finite E] (exp : ∀ t : E, t + t = 0) {I : Type} [Fintype I]
    (small : Fintype.card I ≤ 7) (H : I → AddSubgroup (W × E))
    (h : ∀ i, reduction (H i) ≤ sub 7 ∨ e3 ∈ reduction (H i)) :
    IsMixedAt p (logIndex 2 H) := by
  have b : ∀ z : Fin 2, z + z = 0 := by decide
  have exp' : ∀ t : Fin 2 × E × Fin 2, t + t = 0 := fun t =>
    Prod.ext (b _) (Prod.ext (exp _) (b _))
  have mix := at_most_sevenAt p seven exp' small fun i => splitImage exp (H i) (h i)
  have eq : logIndex 2 (fun i => splitImage exp (H i) (h i)) = logIndex 2 H := by
    funext s
    have card : Nat.card ↥(s.inf H) =
        Nat.card ↥(s.inf fun i => splitImage exp (H i) (h i)) := by
      refine Nat.card_congr ((splitEquiv E).subtypeEquiv fun x => ?_)
      simp only [Finset.inf_eq_iInf, AddSubgroup.mem_iInf, mem_splitImage]
    rw [logIndex, logIndex, ← card, Nat.card_congr (splitEquiv E)]
  rw [← eq]
  exact mix

theorem mixed_of_coverAt (p : ℕ) [Fact p.Prime] (seven : 7 ≤ p) {I X F : Type} [AddCommGroup X]
    [AddCommGroup F] [Finite F] (exp : ∀ t : F, t + t = 0) (π : Cube × F →+ X)
    (hπ : Function.Surjective π) [Fintype I] (small : Fintype.card I ≤ 7)
    (K : I → AddSubgroup X) : IsMixedAt p (logIndex 2 K) := by
  rw [← logIndex_comap 2 π hπ]
  exact at_most_sevenAt p seven exp small _

theorem hyperplane_mixedAt (p : ℕ) [Fact p.Prime] (seven : 7 ≤ p) {E : Type} [AddCommGroup E]
    [Finite E] (H : Fin 7 → AddSubgroup (W × E)) (exp : ∀ t : E, t + t = 0)
    (hs : ∀ i, reduction (H i) = sub (hyperplanes i)) : IsMixedAt p (logIndex 2 H) := by
  have expP : ∀ x : ∀ i, (W × E) ⧸ H i, (4 : ℕ) • x = 0 := fun x => funext fun i => by
    obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective (x i)
    change (4 : ℕ) • x i = 0
    rw [← hg, ← QuotientAddGroup.mk_nsmul, four_smul_zero exp, QuotientAddGroup.mk_zero]
  have exp4 : ∀ ψ : dualAmbient H, (4 : ℕ) • ψ = 0 := fun ψ =>
    Subtype.ext (exponent_addChar 4 expP ψ.1)
  obtain ⟨F, _, _, expF, π, hπ⟩ := exists_cover _ exp4 (two_dual_bound H exp hs)
  have mix := mixed_of_coverAt p seven expF π hπ (by simp) (dualFamily H)
  rw [logIndex_dualFamily] at mix
  obtain ⟨e, he⟩ := linear_term_natural exp H
  have lin : IsRepresentable 2 fun s : Finset (Fin 7) =>
      ∑ i ∈ s, (logIndex 2 H Finset.univ - logIndex 2 H (Finset.univ \ {i})) := by
    simp only [he]
    exact representable_linear e
  obtain ⟨f, g, hf, hg, heq⟩ := mix
  exact ⟨_, dualFunction g, representable_add lin (representable_dual hf), representable_dual hg,
    dual_inversion _ f g (logIndex_empty 2 H) heq⟩

theorem fanoMixedAt (p : ℕ) [Fact p.Prime] (seven : 7 ≤ p) {E : Type} [AddCommGroup E]
    [Finite E] (exp : ∀ t : E, t + t = 0) (H : Fin 7 → AddSubgroup (W × E))
    (hH : ∀ i, reduction (H i) = sub (fanoIndices i)) : IsMixedAt p (logIndex 2 H) := by
  have m := mixed_of_digitConditionAt p seven exp (digitCondition_of_fano exp H hH)
  have e := logIndex_map 2 (reorder E) fun x => H (labelEquiv x)
  rw [e] at m
  exact mixedAt_relabel labelEquiv m

theorem seven_mixedAt (p : ℕ) [Fact p.Prime] (seven : 7 ≤ p) {E : Type} [AddCommGroup E]
    [Finite E] (exp : ∀ t : E, t + t = 0) {n : ℕ} (hn : n ≤ 7) (H : Fin n → AddSubgroup (W × E)) :
    IsMixedAt p (logIndex 2 H) := by
  classical
  have hc := certificateValid
  by_cases small : (reductionIndices H).card ≤ 6
  · obtain ⟨A, hA⟩ := small_chartable hc _ small
    exact mixedAt_of_binary (representable_of_linearizable (linearizable_of_chartable exp H A hA))
  have c7 : (reductionIndices H).card = 7 := by
    have := (card_reductionIndices H).trans (le_of_eq (Fintype.card_fin n))
    omega
  have n7 : n = 7 := by
    have := (card_reductionIndices H).trans (le_of_eq (Fintype.card_fin n))
    omega
  have all : ∀ i, ∃ j, reduction (H i) = sub j := by
    intro i0
    by_contra hno
    simp only [not_exists] at hno
    let idx : Fin n → Fin 50 := fun i => if h : ∃ j, reduction (H i) = sub j then h.choose else 0
    have sub_img : reductionIndices H ⊆ (Finset.univ.erase i0).image idx := by
      intro j hj
      simp only [reductionIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨i, hi⟩ := hj
      have h : ∃ j, reduction (H i) = sub j := ⟨j, hi⟩
      have ne : i ≠ i0 := fun e => hno j (e ▸ hi)
      refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩, ?_⟩
      simp only [idx, h, ↓reduceDIte]
      exact sub_injective (h.choose_spec.symm.trans hi)
    have := (Finset.card_le_card sub_img).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  choose σ hσ using all
  have image : reductionIndices H = Finset.univ.image σ := by
    ext j
    simp only [reductionIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, sub_injective ((hσ i).symm.trans hi)⟩,
      fun ⟨i, hi⟩ => ⟨i, hi ▸ hσ i⟩⟩
  obtain ⟨A, hA⟩ := seven_cases hc _ c7
  have reductionA : ∀ i, reduction (transport A (H i)) = sub (act A (σ i)) := fun i => by
    rw [reduction_transport, hσ, sub_act]
  have imA : (reductionIndices H).image (act A) = Finset.univ.image (fun i => act A (σ i)) := by
    rw [image, Finset.image_image]
    rfl
  rcases hA with ch | ⟨B, hB⟩ | gam | hyp
  · exact mixedAt_of_binary (representable_of_linearizable (linearizable_of_chartable exp H A ch))
  · apply mixedAt_transport (A.trans B)
    apply normalForm_mixedAt p seven exp (by simpa using hn)
    intro i
    show reduction (transport (A.trans B) (H i)) ≤ sub 7 ∨
      e3 ∈ reduction (transport (A.trans B) (H i))
    have mem : act A (σ i) ∈ (reductionIndices H).image (act A) := by
      rw [imA]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [reduction_transport, hσ, show (sub (σ i)).map (A.trans B).toAddMonoidHom =
      (sub (act A (σ i))).map B.toAddMonoidHom by rw [sub_act, AddSubgroup.map_map]; rfl]
    exact hB _ mem
  · rw [wordSet_fano, imA] at gam
    obtain ⟨ρ, hρ⟩ := relabel_of_image n7 _ fanoIndices fanoIndices_injective gam
    apply mixedAt_transport A
    apply mixedAt_relabel ρ
    exact fanoMixedAt p seven exp _ fun k => by
      show reduction (transport A (H (ρ k))) = _
      rw [reductionA]
      exact congrArg sub (hρ k)
  · rw [wordSet_hyperplanes, imA] at hyp
    obtain ⟨ρ, hρ⟩ := relabel_of_image n7 _ hyperplanes hyperplanes_injective hyp
    apply mixedAt_transport A
    apply mixedAt_relabel ρ
    exact hyperplane_mixedAt p seven _ exp fun k => by
      show reduction (transport A (H (ρ k))) = _
      rw [reductionA]
      exact congrArg sub (hρ k)

theorem cor_primes4 (E : Type) [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0) (p : ℕ)
    (prime : p.Prime) (seven : 7 ≤ p) (n : ℕ) (hn : n ≤ 7) (H : Fin n → AddSubgroup (Cube4 × E)) :
    ∃ f g, IsRepresentable 2 f ∧ IsRepresentable p g ∧ logIndex 2 H = f + g := by
  have : Fact p.Prime := ⟨prime⟩
  exact seven_mixedAt p seven hE hn H

end P0006Four
