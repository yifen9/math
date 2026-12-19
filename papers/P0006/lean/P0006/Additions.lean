import P0006.Theorems

namespace P0006

open B0017 B0017.Statements B0017.Threshold Finset

def IsRankFunctionOn (n : ℕ) (r : Finset (Fin n) → ℝ) : Prop :=
  ∃ (K V : Type) (_ : DivisionRing K) (_ : AddCommGroup V) (_ : Module K V)
    (_ : FiniteDimensional K V) (v : Fin n → Submodule K V), r = fun s => dim (s.sup v)

def rankCone (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {r | ∃ m : ℕ, ∃ a : Fin m → ℝ, ∃ h : Fin m → Finset (Fin n) → ℝ,
    (∀ i, 0 ≤ a i ∧ IsRankFunctionOn n (h i)) ∧ r = ∑ i, a i • h i}

def idet (u v w : ℤ × ℤ × ℤ) : ℤ :=
  u.1 * (v.2.1*w.2.2 - v.2.2*w.2.1) +
  u.2.1 * (v.2.2*w.1 - v.1*w.2.2) + u.2.2 * (v.1*w.2.1 - v.2.1*w.1)

def IntModel (keep : Label → Bool) (v : Label → ℤ × ℤ × ℤ) : Prop :=
  ∀ i j : Label, i < j → ∀ k, j < k →
    (Accept keep i j k → idet (v i) (v j) (v k) = 0) ∧
    (¬ Accept keep i j k → 360 % idet (v i) (v j) (v k) = 0)

instance (keep : Label → Bool) (v : Label → ℤ × ℤ × ℤ) : Decidable (IntModel keep v) := by
  unfold IntModel
  infer_instance

def intWords : Fin 127 → ℕ :=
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

def intUnpack (n : ℕ) : ℤ × ℤ × ℤ :=
  (((n%7 : ℕ) : ℤ) - 3, ((n/7%7 : ℕ) : ℤ) - 3, ((n/49%7 : ℕ) : ℤ) - 3)

def intColumns (m : Fin 127) : Label → ℤ × ℤ × ℤ :=
  let z := intWords m
  ![(1, 0, 0), (0, 1, 0), intUnpack z, (0, 0, 1), intUnpack (z/343), intUnpack (z/117649),
    (1, 1, 1)]

set_option maxHeartbeats 800000 in
theorem int_models : ∀ m : Fin 127, IntModel (mask m.castSucc) (intColumns m) := by
  decide +kernel

def reduce (p : ℕ) (u : ℤ × ℤ × ℤ) : Triple (ZMod p) :=
  ((u.1 : ZMod p), (u.2.1 : ZMod p), (u.2.2 : ZMod p))

theorem det_reduce (p : ℕ) [Fact p.Prime] (u v w : ℤ × ℤ × ℤ) :
    det (reduce p u) (reduce p v) (reduce p w) = ((idet u v w : ℤ) : ZMod p) := by
  unfold det idet reduce
  push_cast
  ring

theorem not_dvd_360 {p : ℕ} (hp : p.Prime) (seven : 7 ≤ p) : ¬ p ∣ 360 := by
  intro d
  rw [show (360 : ℕ) = 2^3 * 3^2 * 5 by norm_num] at d
  rcases (Nat.Prime.dvd_mul hp).mp d with d | d
  · rcases (Nat.Prime.dvd_mul hp).mp d with d | d
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow d)
      omega
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow d)
      omega
  · have := Nat.le_of_dvd (by norm_num) d
    omega

theorem reduce_sorted {p : ℕ} [Fact p.Prime] (seven : 7 ≤ p) {keep : Label → Bool}
    {v : Label → ℤ × ℤ × ℤ} (ok : IntModel keep v) :
    Sorted keep (fun i => reduce p (v i)) := by
  intro i j ij k jk
  obtain ⟨yes, no⟩ := ok i j ij k jk
  show det (reduce p (v i)) (reduce p (v j)) (reduce p (v k)) = 0 ↔ _
  rw [det_reduce, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro dvd
    by_contra na
    have big : (p : ℤ) ∣ 360 := dvd.trans (Int.dvd_of_emod_eq_zero (no na))
    exact not_dvd_360 Fact.out seven (by exact_mod_cast big)
  · intro a
    rw [yes a]
    exact dvd_zero _

theorem mask_onto (t : Label → Bool) : ∃ m, mask m = t := by
  let pack (u : Label → Bool) := ∑ i, (u i).toNat * 2^i.val
  have eq : ∀ m : Fin 128, pack (mask m) = m.val := by
    unfold pack
    decide +kernel
  have inj : Function.Injective mask := by
    intro x y he
    exact Fin.ext ((eq x).symm.trans ((congrArg pack he).trans (eq y)))
  have bij : Function.Bijective mask := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by simp [Label]⟩
  exact bij.2 t

theorem prime_models {p : ℕ} [Fact p.Prime] (seven : 7 ≤ p) (t : Label → Bool) :
    (∃ v : Label → Triple (ZMod 2), Model t v) ∨ (∃ v : Label → Triple (ZMod p), Model t v) := by
  obtain ⟨m, rfl⟩ := mask_onto t
  by_cases h : m.val < 127
  · exact Or.inr ⟨_, (reduce_sorted seven (int_models ⟨m.val, h⟩)).checked⟩
  · rw [show m = 127 by omega]
    exact Or.inl ⟨_, full_model⟩

theorem prod_profile {I G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂] [Finite G₁]
    [Finite G₂] (p : ℕ) (A : I → AddSubgroup G₁) (B : I → AddSubgroup G₂) :
    profile p (fun i => (A i).prod (B i)) = profile p A + profile p B := by
  funext s
  have eq : s.inf (fun i => (A i).prod (B i)) = (s.inf A).prod (s.inf B) := by
    ext x
    simp only [mem_meet, AddSubgroup.mem_prod]
    exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
      fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩
  rw [Pi.add_apply, profile, profile, profile, eq,
    Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Nat.card_prod,
    Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (Nat.card_pos (α := G₁)).ne')
      (by exact_mod_cast (Nat.card_pos (α := G₂)).ne'),
    Real.log_mul (by exact_mod_cast (Nat.card_pos (α := ↥(s.inf A))).ne')
      (by exact_mod_cast (Nat.card_pos (α := ↥(s.inf B))).ne')]
  ring

theorem profile_add {I : Type} {p : ℕ} {f g : Finset I → ℝ} (hf : IsProfile p f)
    (hg : IsProfile p g) : IsProfile p (f + g) := by
  obtain ⟨M, addM, finM, modM, U, rfl⟩ := hf
  obtain ⟨N, addN, finN, modN, U', rfl⟩ := hg
  refine ⟨M × N, inferInstance, inferInstance, inferInstance, fun i => (U i).prod (U' i), ?_⟩
  have eq : (fun i => ((U i).prod (U' i)).toAddSubgroup) =
      fun i => (U i).toAddSubgroup.prod (U' i).toAddSubgroup :=
    funext fun i => AddSubgroup.ext fun x => Iff.rfl
  rw [eq, prod_profile]

theorem inf_toAddSubgroup {I K M : Type} [Ring K] [AddCommGroup M] [Module K M]
    (U : I → Submodule K M) (s : Finset I) :
    s.inf (fun i => (U i).toAddSubgroup) = (s.inf U).toAddSubgroup := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [inf_empty, inf_empty]; rfl
  | @insert i a hi ih => rw [inf_insert, inf_insert, ih]; rfl

theorem annihilator_inf {I K M : Type} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (U : I → Submodule K M) (s : Finset I) :
    (s.inf U).dualAnnihilator = s.sup fun i => (U i).dualAnnihilator := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [inf_empty, sup_empty]; exact Submodule.dualAnnihilator_top
  | @insert i a hi ih => rw [inf_insert, sup_insert, Subspace.dualAnnihilator_inf_eq, ih]

theorem dual_rank {I : Type} {q : ℕ} [Fact q.Prime] {h : Finset I → ℝ} (lin : IsProfile q h) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod q) V)
      (_ : FiniteDimensional (ZMod q) V) (U : I → Submodule (ZMod q) V),
      ∀ s, h s = dim (s.sup U) := by
  obtain ⟨M, addM, finM, modM, U, rfl⟩ := lin
  have : FiniteDimensional (ZMod q) M := Module.Finite.of_finite
  refine ⟨Module.Dual (ZMod q) M, inferInstance, inferInstance, inferInstance,
    fun i => (U i).dualAnnihilator, fun s => ?_⟩
  have u (X : Type) [AddCommGroup X] [Module (ZMod q) X] [Finite X] :
      Real.log (Nat.card X) / Real.log q = Module.finrank (ZMod q) X := by
    have : Fintype X := Fintype.ofFinite X
    have : FiniteDimensional (ZMod q) X := Module.Finite.of_finite
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod q) (V := X), ZMod.card]
    exact units_pow q _ (Fact.out : q.Prime).one_lt
  have card : Nat.card ↥(s.inf fun i => (U i).toAddSubgroup) = Nat.card ↥(s.inf U) := by
    rw [inf_toAddSubgroup]
    rfl
  rw [profile, sub_div, u M, card, u ↥(s.inf U), dim, ← annihilator_inf,
    ← Subspace.finrank_add_finrank_dualAnnihilator_eq (s.inf U)]
  push_cast
  ring

theorem two_or_seven {I : Type} {h : Finset I → ℝ} (mix : IsMixedProfile h) :
    IsProfile 2 h ∨ ∃ f g, IsProfile 2 f ∧ IsProfile 7 g ∧ h = f + g := by
  rcases mix with lin | ⟨f, g, a, b | b, rfl⟩
  · exact Or.inl lin
  · exact Or.inl (profile_add a b)
  · exact Or.inr ⟨f, g, a, b, rfl⟩

theorem cor_rank (E : Type) [AddCommGroup E] [Finite E] (exp : ∀ t : E, t + t = 0) (n : ℕ)
    (small : n ≤ 7) (H : Fin n → AddSubgroup (Cube × E)) :
    (IsProfile 2 (profile 2 H) ∨
      ∃ f g, IsProfile 2 f ∧ IsProfile 7 g ∧ profile 2 H = f + g) ∧
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V)
      (_ : FiniteDimensional (ZMod 2) V) (U : Fin n → Submodule (ZMod 2) V)
      (V' : Type) (_ : AddCommGroup V') (_ : Module (ZMod 7) V')
      (_ : FiniteDimensional (ZMod 7) V') (U' : Fin n → Submodule (ZMod 7) V'),
      ∀ s, profile 2 H s = dim (s.sup U) + dim (s.sup U')) ∧
    profile 2 H ∈ rankCone n := by
  have main := two_or_seven ((R0052 E exp).1 n small H)
  have split : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V)
      (_ : FiniteDimensional (ZMod 2) V) (U : Fin n → Submodule (ZMod 2) V)
      (V' : Type) (_ : AddCommGroup V') (_ : Module (ZMod 7) V')
      (_ : FiniteDimensional (ZMod 7) V') (U' : Fin n → Submodule (ZMod 7) V'),
      ∀ s, profile 2 H s = dim (s.sup U) + dim (s.sup U') := by
    rcases main with lin | ⟨f, g, a, b, eq⟩
    · obtain ⟨V, i₁, i₂, i₃, U, hU⟩ := dual_rank lin
      refine ⟨V, i₁, i₂, i₃, U, ZMod 7, inferInstance, inferInstance, inferInstance,
        fun _ => ⊥, fun s => ?_⟩
      rw [hU s]
      simp [dim]
    · obtain ⟨V, i₁, i₂, i₃, U, hU⟩ := dual_rank a
      obtain ⟨V', j₁, j₂, j₃, U', hU'⟩ := dual_rank b
      refine ⟨V, i₁, i₂, i₃, U, V', j₁, j₂, j₃, U', fun s => ?_⟩
      rw [eq, Pi.add_apply, hU, hU']
  refine ⟨main, split, ?_⟩
  obtain ⟨V, i₁, i₂, i₃, U, V', j₁, j₂, j₃, U', hs⟩ := split
  refine ⟨2, fun _ => 1, ![fun s => dim (s.sup U), fun s => dim (s.sup U')],
    Fin.forall_fin_two.mpr ⟨⟨zero_le_one, ZMod 2, V, inferInstance, i₁, i₂, i₃, U, rfl⟩,
      ⟨zero_le_one, ZMod 7, V', inferInstance, j₁, j₂, j₃, U', rfl⟩⟩, ?_⟩
  funext s
  simp [Fin.sum_univ_two, hs]

theorem aligned_primes {E : Type} [AddCommGroup E] [Finite E] (exp : ∀ t : E, t + t = 0)
    {p : ℕ} [Fact p.Prime] (seven : 7 ≤ p) {H : Label → AddSubgroup (W × E)} (al : Aligned H) :
    IsProfile 2 (profile 2 H) ∨ ∃ f g, IsProfile 2 f ∧ IsProfile p g ∧ profile 2 H = f + g := by
  by_cases full : FullPairs H
  · have bin := of_exponent (p := 2) (ground H)
      (by intro x; rw [two_smul]; exact ground_exponent exp x)
    rcases prime_models seven (retained H) with ⟨v, ok⟩ | ⟨v, ok⟩
    · have eq := split_profile al full ok
      rw [Nat.card_eq_fintype_card, ZMod.card] at eq
      rw [eq]
      exact Or.inl (profile_add bin (of_exponent _ (by
        intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul])))
    · have eq := split_profile al full ok
      rw [Nat.card_eq_fintype_card, ZMod.card] at eq
      exact Or.inr ⟨_, _, bin, of_exponent _ (by
        intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]), eq⟩
  obtain ⟨U, matchAll⟩ := vacant exp al full
  exact Or.inl (binary_of_counts exp U matchAll)

theorem seven_primes {I E : Type} [Fintype I] [AddCommGroup E] [Finite E]
    (exp : ∀ t : E, t + t = 0) {p : ℕ} [Fact p.Prime] (seven : 7 ≤ p)
    (small : Fintype.card I ≤ 7) (H : I → AddSubgroup (W × E)) :
    IsProfile 2 (profile 2 H) ∨ ∃ f g, IsProfile 2 f ∧ IsProfile p g ∧ profile 2 H = f + g := by
  by_cases hit : Hits H
  · obtain ⟨e, he⟩ := hit.label small
    have ok : Aligned (H ∘ e.symm) := by
      intro i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he (e.symm i)
    have eq : (fun s => profile 2 (H ∘ e.symm) (s.map e.toEmbedding)) = profile 2 H := by
      funext s
      simp only [profile, inf_map, Function.comp_def, Equiv.coe_toEmbedding,
        Equiv.symm_apply_apply]
    rw [← eq]
    rcases aligned_primes exp seven ok with lin | ⟨f, g, a, b, sum⟩
    · exact Or.inl (linear_pull lin e.toEmbedding)
    · refine Or.inr ⟨_, _, linear_pull a e.toEmbedding, linear_pull b e.toEmbedding, ?_⟩
      rw [sum]
      rfl
  exact Or.inl (recoding_profile (missing exp hit))

theorem cor_primes (E : Type) [AddCommGroup E] [Finite E] (exp : ∀ t : E, t + t = 0) (p : ℕ)
    (prime : p.Prime) (seven : 7 ≤ p) (n : ℕ) (small : n ≤ 7)
    (H : Fin n → AddSubgroup (Cube × E)) :
    IsProfile 2 (profile 2 H) ∨ ∃ f g, IsProfile 2 f ∧ IsProfile p g ∧ profile 2 H = f + g := by
  have : Fact p.Prime := ⟨prime⟩
  exact seven_primes exp seven (by simpa using small) H

def familyTwo {R : Type} [AddCommGroup R] (h : Subsets → R) : R :=
  let m := fun u v : Subsets => h (u ⊔ v) - h v
  let c := fun u v : Subsets => h u + h v - h (u ⊔ v)
  let A : Fin 3 → Subsets := ![{0}, {1}, {2}]
  let D : Fin 3 → Subsets := ![{5}, {4}, {3}]
  let o := fun i : Fin 3 => (univ.erase i).sup A
  let S := univ.sup D
  let G : Subsets := {6}
  let X : Subsets := {7}
  m G (X ⊔ A 2) - (m G (X ⊔ A 2 ⊔ A 0) + (m X (o 2) + m X (A 2) - h X + c (o 2) (A 2)) +
    m X S + (m G X + m X S - m G S) +
    ∑ i, (c (A i) (o i) + c G (o i) + m (D i) (o i) + m (D i) (G ⊔ A i) + m G (D i ⊔ A i)))

theorem familyTwo_bits : familyTwo Witness.bits = 1 := by
  decide +kernel

theorem prop_family_two : familyTwo witnessEntropy = 1 := by
  have eq : witnessEntropy = fun s => (Witness.bits s : ℝ) := funext Witness.witnessEntropy_eq
  have cast : familyTwo (fun s => (Witness.bits s : ℝ)) = ((familyTwo Witness.bits : ℤ) : ℝ) := by
    simp only [familyTwo, Int.cast_add, Int.cast_sub, Int.cast_sum]
  rw [eq, cast, familyTwo_bits, Int.cast_one]

end P0006
