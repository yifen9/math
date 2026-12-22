import P0006.Cones

namespace P0006

open B0017.Statements B0017.Threshold Finset

def intDet (u v w : ℤ × ℤ × ℤ) : ℤ :=
  u.1 * (v.2.1*w.2.2 - v.2.2*w.2.1) +
  u.2.1 * (v.2.2*w.1 - v.1*w.2.2) + u.2.2 * (v.1*w.2.1 - v.2.1*w.1)

def IntModel (n : ℤ) (keep : Label → Bool) (v : Label → ℤ × ℤ × ℤ) : Prop :=
  ∀ i j : Label, i < j → ∀ k, j < k →
    (Accept keep i j k → intDet (v i) (v j) (v k) = 0) ∧
    (¬ Accept keep i j k → intDet (v i) (v j) (v k) ∣ n)

instance (n : ℤ) (keep : Label → Bool) (v : Label → ℤ × ℤ × ℤ) :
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
theorem int_models : ∀ m : Fin 127, IntModel 360 (mask m.castSucc) (intColumns m) := by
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

def IsIntegerModel (keep : Label → Bool) (v : Label → ℤ × ℤ × ℤ) : Prop :=
  (∀ i j : Label, i ≠ j → ∀ k,
    (Accept keep i j k → intDet (v i) (v j) (v k) = 0) ∧
    (¬ Accept keep i j k → intDet (v i) (v j) (v k) ≠ 0 ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ intDet (v i) (v j) (v k) → p = 2 ∨ p = 3 ∨ p = 5)) ∧
  ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → Model keep (fun i => castTriple (ZMod p) (v i))

theorem IntModel.isIntegerModel {n : ℤ} {keep : Label → Bool} {v : Label → ℤ × ℤ × ℤ}
    (hn : n ∣ 720) (ok : IntModel n keep v) : IsIntegerModel keep v := by
  have sorted {K : Type} [Field K] (hK : ((720 : ℤ) : K) ≠ 0) :
      Model keep (fun i => castTriple K (v i)) := by
    apply Sorted.checked
    intro i j ij k jk
    obtain ⟨yes, no⟩ := ok i j ij k jk
    show det (castTriple K (v i)) (castTriple K (v j)) (castTriple K (v k)) = 0 ↔ _
    rw [det_castTriple]
    refine ⟨fun z => ?_, fun a => by rw [yes a, Int.cast_zero]⟩
    by_contra na
    obtain ⟨c, hc⟩ := (no na).trans hn
    exact hK (by rw [hc, Int.cast_mul, z, zero_mul])
  have pm (p : ℕ) [Fact p.Prime] (seven : 7 ≤ p) :
      Model keep (fun i => castTriple (ZMod p) (v i)) :=
    sorted fun h => not_dvd_720 Fact.out seven
      (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd 720 p).mp h)
  refine ⟨fun i j ij k => ?_, pm⟩
  have e := sorted (K := ℚ) (by norm_num) i j ij k
  simp only [det_castTriple, Int.cast_eq_zero] at e
  refine ⟨e.mpr, fun na => ⟨fun z => na (e.mp z), fun p hp dvd => ?_⟩⟩
  by_contra other
  have seven : 7 ≤ p := by
    by_contra small
    rw [not_le] at small
    interval_cases p <;> revert hp other <;> decide
  have : Fact p.Prime := ⟨hp⟩
  apply na
  apply (pm p seven i j ij k).mp
  show det (castTriple (ZMod p) (v i)) (castTriple (ZMod p) (v j))
    (castTriple (ZMod p) (v k)) = 0
  rw [det_castTriple, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact dvd

theorem exists_mask_eq (t : Label → Bool) (ht : t ≠ fun _ => true) :
    ∃ m : Fin 127, mask m.castSucc = t := by
  have full : mask 127 = fun _ => true := by decide +kernel
  let pack (u : Label → Bool) := ∑ i, (u i).toNat * 2 ^ i.val
  have eq : ∀ m : Fin 128, pack (mask m) = m.val := by
    unfold pack
    decide +kernel
  obtain ⟨m, rfl⟩ := ((Fintype.bijective_iff_injective_and_card mask).mpr
    ⟨fun x y he => Fin.ext ((eq x).symm.trans ((congrArg pack he).trans (eq y))),
      by simp [Label]⟩).2 t
  have small : m.val < 127 := by
    by_contra big
    apply ht
    rw [show m = 127 by omega, full]
  exact ⟨⟨m.val, small⟩, rfl⟩

theorem prop_models (t : Label → Bool) :
    (t = (fun _ => true) → Model t fullColumns) ∧
    (t ≠ (fun _ => true) → ∃ v, IsIntegerModel t v) := by
  have full : mask 127 = fun _ => true := by decide +kernel
  refine ⟨fun h => ?_, fun ht => ?_⟩
  · rw [h, ← full]
    exact full_model
  obtain ⟨m, rfl⟩ := exists_mask_eq t ht
  exact ⟨_, (int_models m).isIntegerModel ⟨2, by norm_num⟩⟩

theorem prime_models {p : ℕ} [Fact p.Prime] (seven : 7 ≤ p) (t : Label → Bool) :
    (∃ v : Label → Triple (ZMod 2), Model t v) ∨ (∃ v : Label → Triple (ZMod p), Model t v) := by
  by_cases h : t = fun _ => true
  · exact Or.inl ⟨_, (prop_models t).1 h⟩
  obtain ⟨v, -, hv⟩ := (prop_models t).2 h
  exact Or.inr ⟨_, hv p seven⟩

theorem prop_split {E : Type} [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0)
    {H : Label → AddSubgroup (W × E)} (al : Aligned H) (full : FullPairs H)
    {K : Type} [Field K] [Fintype K] {v : Label → Triple K} (ok : Model (retained H) v) :
    profile 2 H = profile 2 (ground H) + profile (Nat.card K) (zeros v) ∧
    IsProfile 2 (profile 2 (ground H)) ∧
    ((Nat.card K).Prime → IsProfile (Nat.card K) (profile (Nat.card K) (zeros v))) := by
  refine ⟨split_profile al full ok,
    of_exponent _ fun x => by rw [two_smul]; exact ground_exponent hE x,
    fun _ => of_exponent _ fun x => ?_⟩
  rw [← Nat.cast_smul_eq_nsmul K, natCard_cast_eq_zero, zero_smul]

theorem isProfile_or_add_of_aligned {E : Type} [AddCommGroup E] [Finite E]
    (hE : ∀ t : E, t + t = 0) {p : ℕ} [Fact p.Prime] (seven : 7 ≤ p)
    {H : Label → AddSubgroup (W × E)} (al : Aligned H) :
    IsProfile 2 (profile 2 H) ∨ ∃ f g, IsProfile 2 f ∧ IsProfile p g ∧ profile 2 H = f + g := by
  by_cases full : FullPairs H
  · rcases prime_models seven (retained H) with ⟨v, ok⟩ | ⟨v, ok⟩ <;>
      obtain ⟨eq, bin, lin⟩ := prop_split hE al full ok <;>
      rw [Nat.card_zmod] at eq lin
    · rw [eq]
      exact Or.inl (isProfile_add bin (lin Nat.prime_two))
    · exact Or.inr ⟨_, _, bin, lin Fact.out, eq⟩
  obtain ⟨U, matchAll⟩ := vacant hE al full
  exact Or.inl (binary_of_counts hE U matchAll)

theorem cor_primes (E : Type) [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0) (p : ℕ)
    (prime : p.Prime) (seven : 7 ≤ p) (n : ℕ) (small : n ≤ 7)
    (H : Fin n → AddSubgroup (Cube × E)) :
    IsProfile 2 (profile 2 H) ∨ ∃ f g, IsProfile 2 f ∧ IsProfile p g ∧ profile 2 H = f + g := by
  have : Fact p.Prime := ⟨prime⟩
  by_cases hit : Hits H
  · obtain ⟨e, he⟩ := hit.label (by simpa using small)
    have ok : Aligned (H ∘ e.symm) := by
      intro i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he (e.symm i)
    have eq : (fun s => profile 2 (H ∘ e.symm) (s.map e.toEmbedding)) = profile 2 H := by
      funext s
      simp only [profile, inf_map, Function.comp_def, Equiv.coe_toEmbedding,
        Equiv.symm_apply_apply]
    rw [← eq]
    rcases isProfile_or_add_of_aligned hE seven ok with lin | ⟨f, g, a, b, sum⟩
    · exact Or.inl (linear_pull lin e.toEmbedding)
    · refine Or.inr ⟨_, _, linear_pull a e.toEmbedding, linear_pull b e.toEmbedding, ?_⟩
      rw [sum]
      rfl
  exact Or.inl (recoding_profile (missing hE hit))

theorem model_iff {K : Type} [Field K] (keep : Label → Bool) (v : Label → Triple K) :
    Model keep v ↔ ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (det (v i) (v j) (v k) = 0 ↔ ∃ a, line a = {i, j, k} ∧ keep a = true) := by
  have fact : ∀ i j k : Label, i ≠ j → i ≠ k → j ≠ k →
      ∀ a, (line a = {i, j, k} ↔ (k ∈ line (point i j) ∧ a = point i j)) := by
    decide +kernel
  have acc (i j k : Label) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      Accept keep i j k ↔ ∃ a, line a = {i, j, k} ∧ keep a = true := by
    unfold Accept
    simp only [Ne.symm ik, Ne.symm jk, false_or]
    constructor
    · rintro ⟨on_, kp⟩
      exact ⟨point i j, (fact i j k ij ik jk _).mpr ⟨on_, rfl⟩, kp⟩
    · rintro ⟨a, la, ka⟩
      obtain ⟨on_, rfl⟩ := (fact i j k ij ik jk a).mp la
      exact ⟨on_, ka⟩
  constructor
  · intro ok i j k ij ik jk
    rw [ok i j ij k, acc i j k ij ik jk]
  · intro h i j ij k
    by_cases ik : i = k
    · subst k
      exact iff_of_true (by unfold det; ring) (Or.inl rfl)
    by_cases jk : j = k
    · subst k
      exact iff_of_true (by unfold det; ring) (Or.inr (Or.inl rfl))
    rw [h i j k ij ik jk, acc i j k ij ik jk]

def tableLines : Fin 9 → Finset (Finset Label) :=
  ![∅, {{0, 1, 2}}, {{0, 1, 2}, {0, 3, 4}}, {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}},
    {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}}, {{1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}},
    {{0, 5, 6}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}},
    {{0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}},
    {{0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}]

def tableKeep (r : Fin 9) (a : Label) : Bool := decide (line a ∈ tableLines r)

def tableVectors : Fin 9 → Fin 4 → ℤ × ℤ × ℤ :=
  ![![(-1, -1, -1), (-1, 1, 2), (-1, 2, 1), (1, 2, 3)],
    ![(-1, -1, 0), (-1, 1, -1), (-1, 2, 1), (-1, 3, 2)],
    ![(-1, -1, 0), (-1, 0, -1), (-1, 1, 1), (1, 2, 3)],
    ![(-1, -1, 0), (-1, 0, -1), (-1, 1, 1), (-1, 2, 2)],
    ![(-1, -1, 0), (-1, 0, -1), (0, -1, -1), (-1, 1, 3)],
    ![(-1, -1, -1), (-1, 1, 3), (0, 1, 2), (-1, -1, 3)],
    ![(-1, -1, -1), (-1, 3, 1), (3, -1, 1), (-1, -1, 1)],
    ![(-1, -1, -1), (1, 3, -1), (0, -1, 1), (-1, -1, 1)],
    ![(-1, -1, -1), (2, 0, 1), (0, 2, 1), (2, 2, 1)]]

def tableColumns (r : Fin 9) : Label → ℤ × ℤ × ℤ :=
  ![(1, 0, 0), (0, 1, 0), tableVectors r 0, (0, 0, 1), tableVectors r 1, tableVectors r 2,
    tableVectors r 3]

theorem tab_models (r : Fin 9) : IsIntegerModel (tableKeep r) (tableColumns r) :=
  IntModel.isIntegerModel dvd_rfl (by revert r; decide +kernel)

end P0006
