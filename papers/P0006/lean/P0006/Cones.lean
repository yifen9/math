import B0017.Verify

namespace P0006

open B0017 B0017.Statements B0017.Threshold Finset

def IsRankFunctionOn (N : Type) (r : Finset N → ℝ) : Prop :=
  ∃ (K V : Type) (_ : DivisionRing K) (_ : AddCommGroup V) (_ : Module K V)
    (_ : FiniteDimensional K V) (v : N → Submodule K V), r = fun s => dim (s.sup v)

def rankCone (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {r | ∃ m : ℕ, ∃ a : Fin m → ℝ, ∃ h : Fin m → Finset (Fin n) → ℝ,
    (∀ i, 0 ≤ a i ∧ IsRankFunctionOn (Fin n) (h i)) ∧ r = ∑ i, a i • h i}

def closedConeOn (N : Type) (P : (Finset N → ℝ) → Prop) : Set (Finset N → ℝ) :=
  closure {r | ∃ m : ℕ, ∃ a : Fin m → ℝ, ∃ h : Fin m → Finset N → ℝ,
    (∀ i, 0 ≤ a i ∧ P (h i)) ∧ r = ∑ i, a i • h i}

def IsFiniteFieldProfileOn (N : Type) (r : Finset N → ℝ) : Prop :=
  ∃ (K V : Type) (_ : Field K) (_ : Finite K) (_ : AddCommGroup V)
    (_ : Module K V) (_ : FiniteDimensional K V) (_ : Finite V)
    (U : N → Submodule K V), r = profile 2 fun i => (U i).toAddSubgroup

def IsAbelianProfileOn (N : Type) (r : Finset N → ℝ) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (H : N → AddSubgroup G), r = profile 2 H

def IsFiniteFieldRankOn (N : Type) (r : Finset N → ℝ) : Prop :=
  ∃ (K V : Type) (_ : Field K) (_ : Finite K) (_ : AddCommGroup V) (_ : Module K V)
    (_ : FiniteDimensional K V) (v : N → Submodule K V), r = fun s => dim (s.sup v)

theorem profile_prod {I G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂] [Finite G₁]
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

theorem isProfile_add {I : Type} {p : ℕ} {f g : Finset I → ℝ} (hf : IsProfile p f)
    (hg : IsProfile p g) : IsProfile p (f + g) := by
  obtain ⟨M, _, _, _, U, rfl⟩ := hf
  obtain ⟨N, _, _, _, U', rfl⟩ := hg
  refine ⟨M × N, inferInstance, inferInstance, inferInstance, fun i => (U i).prod (U' i), ?_⟩
  rw [show (fun i => ((U i).prod (U' i)).toAddSubgroup) =
      fun i => (U i).toAddSubgroup.prod (U' i).toAddSubgroup from
    funext fun i => AddSubgroup.ext fun x => Iff.rfl, profile_prod]

theorem inf_toAddSubgroup {I K M : Type} [Ring K] [AddCommGroup M] [Module K M]
    (U : I → Submodule K M) (s : Finset I) :
    s.inf (fun i => (U i).toAddSubgroup) = (s.inf U).toAddSubgroup := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [inf_empty, inf_empty]; rfl
  | @insert i a hi ih => rw [inf_insert, inf_insert, ih]; rfl

theorem dualAnnihilator_finset_inf {I K M : Type} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (U : I → Submodule K M) (s : Finset I) :
    (s.inf U).dualAnnihilator = s.sup fun i => (U i).dualAnnihilator := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [inf_empty, sup_empty]; exact Submodule.dualAnnihilator_top
  | @insert i a hi ih => rw [inf_insert, sup_insert, Subspace.dualAnnihilator_inf_eq, ih]

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem natCard_cast_eq_zero (K : Type) [Ring K] [Finite K] : (Nat.card K : K) = 0 := by
  rw [← nsmul_one]
  exact card_nsmul_eq_zero'

theorem profile_eq_smul_profile_two {I G : Type} [AddCommGroup G] (p : ℕ)
    (H : I → AddSubgroup G) : profile p H = (Real.log 2 / Real.log p) • profile 2 H := by
  funext s
  simp only [Pi.smul_apply, smul_eq_mul, profile, Nat.cast_ofNat]
  rw [div_mul_div_comm, mul_comm (Real.log 2),
    mul_div_mul_right _ _ log_two_pos.ne']

theorem profile_two_eq {I K V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : I → Submodule K V) (s : Finset I) :
    profile 2 (fun i => (U i).toAddSubgroup) s =
      Real.log (Nat.card K) / Real.log 2 * dim (s.sup fun i => (U i).dualAnnihilator) := by
  rw [profile, inf_toAddSubgroup U s, ← dualAnnihilator_finset_inf U s]
  change (Real.log (Nat.card V) - Real.log (Nat.card ↥(s.inf U))) / Real.log ((2 : ℕ) : ℝ) = _
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V),
    Module.natCard_eq_pow_finrank (K := K) (V := ↥(s.inf U)),
    Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, dim,
    ← Subspace.finrank_add_finrank_dualAnnihilator_eq (s.inf U), Nat.cast_add]
  simp only [Nat.cast_ofNat]
  ring

theorem profile_card_eq {I K V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : I → Submodule K V) (s : Finset I) :
    profile (Nat.card K) (fun i => (U i).toAddSubgroup) s =
      dim (s.sup fun i => (U i).dualAnnihilator) := by
  have lq : Real.log (Nat.card K) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card K))).ne'
  rw [profile_eq_smul_profile_two, Pi.smul_apply, profile_two_eq, smul_eq_mul,
    ← mul_assoc, div_mul_div_comm, mul_comm (Real.log 2) (Real.log (Nat.card K)),
    div_self (mul_ne_zero lq log_two_pos.ne'), one_mul]

theorem profile_prime_eq {I M : Type} {p : ℕ} [Fact p.Prime] [AddCommGroup M] [Finite M]
    [Module (ZMod p) M] (U : I → Submodule (ZMod p) M) (s : Finset I) :
    profile p (fun i => (U i).toAddSubgroup) s = dim (s.sup fun i => (U i).dualAnnihilator) := by
  have : FiniteDimensional (ZMod p) M := Module.Finite.of_finite
  have h := profile_card_eq U s
  rwa [Nat.card_zmod] at h

theorem log_four_eq_two_mul_log_two : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

theorem zmod_four_profile :
    (∃ h : Finset (Fin 1) → ℝ, IsProfile 4 h ∧ h {0} = 1 / 2) ∧
    ∀ {I K V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Nat.card K = 4 → ∀ (U : I → Submodule K V) (s : Finset I),
        ∃ n : ℕ, profile 4 (fun i => (U i).toAddSubgroup) s = n := by
  refine ⟨⟨_, ⟨ZMod 4, inferInstance, inferInstance, inferInstance,
    fun _ => AddSubgroup.toZModSubmodule 4 (AddSubgroup.zmultiples 2), rfl⟩, ?_⟩,
    fun hK U s => ⟨_, by rw [← hK]; exact profile_card_eq U s⟩⟩
  simp only [profile, inf_singleton, AddSubgroup.toZModSubmodule_toAddSubgroup]
  rw [Nat.card_zmultiples, addOrderOf_eq_prime (p := 2) (x := (2 : ZMod 4)) (by decide +kernel)
    (by decide +kernel), Nat.card_zmod]
  simp only [Nat.cast_ofNat]
  rw [log_four_eq_two_mul_log_two, div_eq_iff (mul_pos two_pos log_two_pos).ne']
  ring

theorem exists_rank_of_isProfile {I : Type} {q : ℕ} [Fact q.Prime] {h : Finset I → ℝ}
    (lin : IsProfile q h) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod q) V)
      (_ : FiniteDimensional (ZMod q) V) (U : I → Submodule (ZMod q) V),
      ∀ s, h s = dim (s.sup U) := by
  obtain ⟨M, _, _, _, U, rfl⟩ := lin
  have : FiniteDimensional (ZMod q) M := Module.Finite.of_finite
  exact ⟨Module.Dual (ZMod q) M, inferInstance, inferInstance, inferInstance,
    fun i => (U i).dualAnnihilator, profile_prime_eq U⟩

theorem exists_smul_of_isProfile {N : Type} {p : ℕ} [Fact p.Prime] {h : Finset N → ℝ}
    (lin : IsProfile p h) : ∃ c : ℝ, 0 < c ∧ ∃ u, IsFiniteFieldProfileOn N u ∧ h = c • u := by
  obtain ⟨M, _, _, _, U, rfl⟩ := lin
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨Real.log 2 / Real.log p, div_pos log_two_pos
    (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)), _,
    ⟨ZMod p, M, inferInstance, inferInstance, inferInstance, inferInstance,
      Module.Finite.of_finite, inferInstance, U, rfl⟩, profile_eq_smul_profile_two p _⟩

theorem rank_finiteField {N K V : Type} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (v : N → Submodule K V) :
    ∃ c : ℝ, 0 < c ∧ ∃ u, IsFiniteFieldProfileOn N u ∧
      (fun s => dim (s.sup v)) = c • u := by
  have q : (1 : ℝ) < Nat.card K := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card K)
  refine ⟨Real.log 2 / Real.log (Nat.card K), div_pos log_two_pos (Real.log_pos q), _,
    ⟨K, Module.Dual K V, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Module.finite_of_finite (R := K), fun i => (v i).dualAnnihilator, rfl⟩, ?_⟩
  funext s
  have inf_eq : s.inf (fun i => (v i).dualAnnihilator) = (s.sup v).dualAnnihilator := by
    simp only [Finset.inf_eq_iInf, Finset.sup_eq_iSup, Submodule.dualAnnihilator_iSup_eq]
  rw [Pi.smul_apply, smul_eq_mul, profile, inf_toAddSubgroup (fun i => (v i).dualAnnihilator) s,
    inf_eq]
  change _ = _ * ((Real.log (Nat.card (Module.Dual K V)) -
    Real.log (Nat.card ↥((s.sup v).dualAnnihilator))) / Real.log ((2 : ℕ) : ℝ))
  rw [Module.natCard_eq_pow_finrank (K := K) (V := Module.Dual K V),
    Module.natCard_eq_pow_finrank (K := K) (V := ↥((s.sup v).dualAnnihilator)),
    Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Subspace.dual_finrank_eq,
    ← Subspace.finrank_add_finrank_dualAnnihilator_eq (s.sup v), dim, Nat.cast_add]
  have lq : Real.log (Nat.card K) ≠ 0 := (Real.log_pos q).ne'
  have l2 := log_two_pos.ne'
  simp only [Nat.cast_ofNat]
  field_simp
  ring

theorem cone_nonpos {N : Type} [Fintype N] (f : (Finset N → ℝ) →ₗ[ℝ] ℝ)
    (P : (Finset N → ℝ) → Prop) (h : ∀ r, P r → f r ≤ 0) :
    closedConeOn N P ⊆ {r | f r ≤ 0} := by
  apply closure_minimal
  · rintro _ ⟨m, a, g, valid, rfl⟩
    change f (∑ i, a i • g i) ≤ 0
    rw [map_sum]
    refine sum_nonpos fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (valid i).1 (h _ (valid i).2)
  · exact isClosed_le f.continuous_of_finiteDimensional continuous_const

theorem closedConeOn_subset_of_smul {N : Type} {P Q : (Finset N → ℝ) → Prop}
    (h : ∀ r, P r → ∃ c : ℝ, 0 ≤ c ∧ ∃ u, Q u ∧ r = c • u) :
    closedConeOn N P ⊆ closedConeOn N Q := by
  apply closure_mono
  rintro _ ⟨m, a, g, valid, rfl⟩
  choose c hc u hu eq using fun i => h (g i) (valid i).2
  exact ⟨m, fun i => a i * c i, u, fun i => ⟨mul_nonneg (valid i).1 (hc i), hu i⟩,
    sum_congr rfl fun i _ => by rw [eq i, smul_smul]⟩

theorem finiteField_cone_eq_rank (N : Type) :
    closedConeOn N (IsFiniteFieldProfileOn N) = closedConeOn N (IsFiniteFieldRankOn N) := by
  refine Set.Subset.antisymm (closedConeOn_subset_of_smul ?_) (closedConeOn_subset_of_smul ?_)
  · rintro _ ⟨K, V, _, _, _, _, _, _, U, rfl⟩
    refine ⟨Real.log (Nat.card K) / Real.log 2,
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Nat.card_pos))
        (Real.log_nonneg one_le_two), _,
      ⟨K, Module.Dual K V, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, fun i => (U i).dualAnnihilator, rfl⟩, ?_⟩
    funext s
    rw [profile_two_eq]
    rfl
  · rintro _ ⟨K, V, _, _, _, _, _, v, rfl⟩
    obtain ⟨c, pos, u, hu, eq⟩ := rank_finiteField v
    exact ⟨c, pos.le, u, hu, eq⟩

theorem finiteField_cone_subset_rank_cone (N : Type) :
    closedConeOn N (IsFiniteFieldProfileOn N) ⊆ closedConeOn N (IsRankFunctionOn N) := by
  rw [finiteField_cone_eq_rank]
  apply closure_mono
  rintro _ ⟨m, a, g, valid, rfl⟩
  refine ⟨m, a, g, fun i => ⟨(valid i).1, ?_⟩, rfl⟩
  obtain ⟨K, V, _, _, _, _, _, v, eq⟩ := (valid i).2
  exact ⟨K, V, inferInstance, inferInstance, inferInstance, inferInstance, v, eq⟩

theorem finiteField_cone_subset_abelian_cone (N : Type) :
    closedConeOn N (IsFiniteFieldProfileOn N) ⊆ closedConeOn N (IsAbelianProfileOn N) := by
  apply closure_mono
  rintro _ ⟨m, a, g, valid, rfl⟩
  refine ⟨m, a, g, fun i => ⟨(valid i).1, ?_⟩, rfl⟩
  obtain ⟨_, V, _, _, _, _, _, _, U, eq⟩ := (valid i).2
  exact ⟨V, inferInstance, inferInstance, fun j => (U j).toAddSubgroup, eq⟩

theorem profile_map {I J G : Type} [AddCommGroup G] (p : ℕ) (H : J → AddSubgroup G) (f : I ↪ J)
    (s : Finset I) : profile p H (s.map f) = profile p (H ∘ f) s := by
  simp only [profile, Finset.inf_map]

theorem closedConeOn_relabel {P : (N : Type) → (Finset N → ℝ) → Prop}
    (hP : ∀ {N N' : Type} (e : N ≃ N') (h : Finset N' → ℝ), P N' h →
      P N fun s => h (s.map e.toEmbedding))
    {N N' : Type} (e : N ≃ N') (r : Finset N' → ℝ) :
    r ∈ closedConeOn N' (P N') ↔ (fun s => r (s.map e.toEmbedding)) ∈ closedConeOn N (P N) := by
  have mono {M M' : Type} (f : M ≃ M') (q : Finset M' → ℝ) (hq : q ∈ closedConeOn M' (P M')) :
      (fun s => q (s.map f.toEmbedding)) ∈ closedConeOn M (P M) := by
    refine map_mem_closure
      (f := fun (q : Finset M' → ℝ) (s : Finset M) => q (s.map f.toEmbedding))
      (continuous_pi fun s => continuous_apply _) hq ?_
    rintro _ ⟨m, a, h, valid, rfl⟩
    refine ⟨m, a, fun i s => h i (s.map f.toEmbedding),
      fun i => ⟨(valid i).1, hP f _ (valid i).2⟩, ?_⟩
    funext s
    simp only [Finset.sum_apply, Pi.smul_apply]
  have inv (t : Finset N') : (t.map e.symm.toEmbedding).map e.toEmbedding = t :=
    e.finsetCongr.apply_symm_apply t
  refine ⟨mono e r, fun hr => ?_⟩
  simpa only [inv] using mono e.symm _ hr

theorem cones_relabel {N N' : Type} (e : N ≃ N') (r : Finset N' → ℝ) :
    (r ∈ closedConeOn N' (IsRankFunctionOn N') ↔
      (fun s => r (s.map e.toEmbedding)) ∈ closedConeOn N (IsRankFunctionOn N)) ∧
    (r ∈ closedConeOn N' (IsFiniteFieldProfileOn N') ↔
      (fun s => r (s.map e.toEmbedding)) ∈ closedConeOn N (IsFiniteFieldProfileOn N)) ∧
    (r ∈ closedConeOn N' (IsAbelianProfileOn N') ↔
      (fun s => r (s.map e.toEmbedding)) ∈ closedConeOn N (IsAbelianProfileOn N)) := by
  refine ⟨closedConeOn_relabel (P := IsRankFunctionOn) ?_ e r,
    closedConeOn_relabel (P := IsFiniteFieldProfileOn) ?_ e r,
    closedConeOn_relabel (P := IsAbelianProfileOn) ?_ e r⟩
  · rintro M M' f h ⟨K, V, _, _, _, _, v, rfl⟩
    exact ⟨K, V, inferInstance, inferInstance, inferInstance, inferInstance, fun j => v (f j),
      funext fun s => congrArg dim (Finset.sup_map s f.toEmbedding v)⟩
  · rintro M M' f h ⟨K, V, _, _, _, _, _, _, U, rfl⟩
    exact ⟨K, V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, fun j => U (f j),
      funext fun s => profile_map 2 (fun i => (U i).toAddSubgroup) f.toEmbedding s⟩
  · rintro M M' f h ⟨G, _, _, H, rfl⟩
    exact ⟨G, inferInstance, inferInstance, fun j => H (f j),
      funext fun s => profile_map 2 H f.toEmbedding s⟩

theorem zero_isProfile (p : ℕ) {I : Type} : IsProfile p (0 : Finset I → ℝ) := by
  refine ⟨PUnit, inferInstance, inferInstance, inferInstance, fun _ => ⊤, ?_⟩
  funext s
  simp [profile]

theorem mixed_iff {I : Type} (h : Finset I → ℝ) :
    IsMixedProfile h ↔ ∃ f g, IsProfile 2 f ∧ IsProfile 7 g ∧ h = f + g := by
  constructor
  · rintro (lin | ⟨f, g, a, b | b, rfl⟩)
    · exact ⟨h, 0, lin, zero_isProfile 7, (add_zero h).symm⟩
    · exact ⟨f + g, 0, isProfile_add a b, zero_isProfile 7, (add_zero _).symm⟩
    · exact ⟨f, g, a, b, rfl⟩
  · rintro ⟨f, g, a, b, rfl⟩
    exact Or.inr ⟨f, g, a, Or.inr b, rfl⟩

theorem mixed_cone {I : Type} {h : Finset I → ℝ} (mix : IsMixedProfile h) :
    h ∈ closedConeOn I (IsFiniteFieldProfileOn I) := by
  obtain ⟨f, g, a, b, rfl⟩ := (mixed_iff h).mp mix
  obtain ⟨c, hc, u, hu, rfl⟩ := exists_smul_of_isProfile a
  obtain ⟨d, hd, w, hw, rfl⟩ := exists_smul_of_isProfile b
  apply subset_closure
  refine ⟨2, ![c, d], ![u, w], Fin.forall_fin_two.mpr ⟨⟨hc.le, hu⟩, ⟨hd.le, hw⟩⟩, ?_⟩
  rw [Fin.sum_univ_two]
  rfl

theorem seven_in_mixed (E : Type) [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0)
    (n : ℕ) (small : n ≤ 7) (H : Fin n → AddSubgroup (Cube × E)) :
    profile 2 H ∈ closedConeOn (Fin n) (IsFiniteFieldProfileOn (Fin n)) :=
  mixed_cone ((R0052 E hE).1 n small H)

theorem example_outside (E : Type) [AddCommGroup E] [Finite E] :
    profile 2 (padded E kernels) ∉ closedCone IsRankFunction := by
  rw [padded_profile, profile_kernels]
  exact Witness.separated.2

theorem eight_minimum (E : Type) [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0) :
    (∀ n ≤ 7, ∀ H : Fin n → AddSubgroup (Cube × E),
      profile 2 H ∈ closedConeOn (Fin n) (IsFiniteFieldProfileOn (Fin n))) ∧
    profile 2 (padded E kernels) ∉ closedCone IsRankFunction ∧
    profile 2 (padded E kernels) ∉ closedCone IsFiniteFieldProfile :=
  ⟨seven_in_mixed E hE, example_outside E,
    fun h => example_outside E (finiteField_cone_subset_rank_cone (Fin 8) h)⟩

theorem cor_rank (E : Type) [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0) (n : ℕ)
    (small : n ≤ 7) (H : Fin n → AddSubgroup (Cube × E)) :
    (IsProfile 2 (profile 2 H) ∨
      ∃ f g, IsProfile 2 f ∧ IsProfile 7 g ∧ profile 2 H = f + g) ∧
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V)
      (_ : FiniteDimensional (ZMod 2) V) (U : Fin n → Submodule (ZMod 2) V)
      (V' : Type) (_ : AddCommGroup V') (_ : Module (ZMod 7) V')
      (_ : FiniteDimensional (ZMod 7) V') (U' : Fin n → Submodule (ZMod 7) V'),
      ∀ s, profile 2 H s = dim (s.sup U) + dim (s.sup U')) ∧
    profile 2 H ∈ rankCone n := by
  obtain ⟨f, g, a, b, eq⟩ := (mixed_iff _).mp ((R0052 E hE).1 n small H)
  obtain ⟨V, i₁, i₂, i₃, U, hU⟩ := exists_rank_of_isProfile a
  obtain ⟨V', j₁, j₂, j₃, U', hU'⟩ := exists_rank_of_isProfile b
  refine ⟨Or.inr ⟨f, g, a, b, eq⟩,
    ⟨V, i₁, i₂, i₃, U, V', j₁, j₂, j₃, U', fun s => by rw [eq, Pi.add_apply, hU, hU']⟩, ?_⟩
  refine ⟨2, fun _ => 1, ![fun s => dim (s.sup U), fun s => dim (s.sup U')],
    Fin.forall_fin_two.mpr ⟨⟨zero_le_one, ZMod 2, V, inferInstance, i₁, i₂, i₃, U, rfl⟩,
      ⟨zero_le_one, ZMod 7, V', inferInstance, j₁, j₂, j₃, U', rfl⟩⟩, ?_⟩
  funext s
  simp [Fin.sum_univ_two, eq, hU, hU']

theorem coset_entropy {I G : Type} [AddCommGroup G] [Fintype G] (H : I → AddSubgroup G)
    (s : Finset I) [DecidableEq ((i : s) → G ⧸ H i)] :
    entropy (fun (g : G) (i : s) => (g : G ⧸ H i)) = profile 2 H s := by
  have term (g : G) : -Real.log (((univ.filter fun g' : G =>
      (fun i : s => (g' : G ⧸ H i)) = fun i : s => (g : G ⧸ H i)).card : ℝ) /
        Fintype.card G) / Real.log 2 = profile 2 H s := by
    have c : (univ.filter fun g' : G =>
        (fun i : s => (g' : G ⧸ H i)) = fun i : s => (g : G ⧸ H i)).card =
          Nat.card ↥(s.inf H) := by
      classical
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine card_equiv (Equiv.subRight g) fun g' => ?_
      simp only [mem_filter, mem_univ, true_and, Equiv.subRight_apply]
      rw [mem_meet, funext_iff]
      simp only [QuotientAddGroup.eq_iff_sub_mem, Subtype.forall]
    rw [c, profile, Real.log_div (by exact_mod_cast (Nat.card_pos (α := ↥(s.inf H))).ne')
      (by exact_mod_cast Fintype.card_ne_zero), Nat.card_eq_fintype_card (α := G)]
    simp only [Nat.cast_ofNat]
    ring
  change ∑ g : G, (1 / (Fintype.card G : ℝ)) * (-Real.log (((univ.filter fun g' : G =>
      (fun i : s => (g' : G ⧸ H i)) = fun i : s => (g : G ⧸ H i)).card : ℝ) /
        Fintype.card G) / Real.log 2) = _
  simp only [term, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_one_div_cancel (by exact_mod_cast Fintype.card_ne_zero), one_mul]

theorem rank_coset_entropy {N K V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (v : N → Submodule K V) :
    ∃ c : ℝ, 0 < c ∧ ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (H : N → AddSubgroup G),
      ∀ (s : Finset N) [DecidableEq ((i : s) → G ⧸ H i)],
        dim (s.sup v) = c * entropy fun (g : G) (i : s) => (g : G ⧸ H i) := by
  obtain ⟨c, hc, _, ⟨_, G, _, _, _, _, _, _, U, rfl⟩, eq⟩ := rank_finiteField v
  have : Fintype G := Fintype.ofFinite G
  exact ⟨c, hc, G, inferInstance, this, fun i => (U i).toAddSubgroup, fun s _ =>
    (congrFun eq s).trans
      (congrArg (c * ·) (coset_entropy (fun i => (U i).toAddSubgroup) s).symm)⟩

theorem least_separating
    (h : ∀ n ≤ 5, closedConeOn (Fin n) (IsFiniteFieldProfileOn (Fin n)) =
      closedConeOn (Fin n) (IsAbelianProfileOn (Fin n))) :
    ∃ n, 6 ≤ n ∧ n ≤ 8 ∧
      closedConeOn (Fin n) (IsFiniteFieldProfileOn (Fin n)) ≠
        closedConeOn (Fin n) (IsAbelianProfileOn (Fin n)) ∧
      ∀ m < n, closedConeOn (Fin m) (IsFiniteFieldProfileOn (Fin m)) =
        closedConeOn (Fin m) (IsAbelianProfileOn (Fin m)) := by
  classical
  have ne8 : closedConeOn (Fin 8) (IsFiniteFieldProfileOn (Fin 8)) ≠
      closedConeOn (Fin 8) (IsAbelianProfileOn (Fin 8)) :=
    (Set.ssubset_iff_subset_ne.mp Subgroups.strict_eight).2
  have ex : ∃ n, closedConeOn (Fin n) (IsFiniteFieldProfileOn (Fin n)) ≠
      closedConeOn (Fin n) (IsAbelianProfileOn (Fin n)) := ⟨8, ne8⟩
  refine ⟨Nat.find ex, ?_, Nat.find_min' ex ne8, Nat.find_spec ex,
    fun m hm => not_not.mp (Nat.find_min ex hm)⟩
  by_contra small
  exact Nat.find_spec ex (h _ (by omega))

end P0006
