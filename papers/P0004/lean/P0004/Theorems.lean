module

public import B0014.Verify
public import P0004.Constants

@[expose] public section

namespace P0004

open B0014 B0014.Statements Module Topology

theorem thm_lower : FixedWidthSeparation := R0045

theorem thm_upper : WidthFactorsShort := WidthFactorsShort_holds

theorem thm_shared : SharedProductsBound := R0046

theorem prop_unsat : RandomUnsatisfiable := RandomUnsatisfiable_holds

theorem prop_complete : LinearFactorsComplete := LinearFactorsComplete_holds

theorem whp_exists {A B : ℕ → Type} [∀ n, Finite (A n)] [∀ n, Finite (B n)]
    [∀ n, Nonempty (B n)] {E : ∀ n, A n → B n → Prop}
    (h : WithHighProb (fun n => A n × B n) fun n p => E n p.1 p.2) :
    WithHighProb A fun n a => ∃ y, E n a y := by
  obtain ⟨ε, hε, hb⟩ := h
  refine ⟨ε, hε, fun n => ?_⟩
  have hinj : Nat.card {p : A n × B n // E n p.1 p.2} ≤
      Nat.card ({a : A n // ∃ y, E n a y} × B n) :=
    Nat.card_le_card_of_injective (fun p => (⟨p.1.1, p.1.2, p.2⟩, p.1.2)) fun p q h => by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2)
  have h1 := hb n
  rw [Nat.card_prod] at hinj h1
  rw [Nat.cast_mul, ← mul_assoc] at h1
  exact le_of_mul_le_mul_right (h1.trans (by exact_mod_cast hinj))
    (by exact_mod_cast Nat.card_pos)

theorem lem_degmono {n d d' : ℕ} (h : d ≤ d') :
    (∀ T : BoolFun n, IsProduct d T → IsProduct d' T) ∧
    (∀ (m : ℕ) (ax : Fin m → BoolFun n) (core : Finset (BoolFun n)),
      BinaryScalarRefutation ax d core → BinaryScalarRefutation ax d' core) ∧
    (∀ (m : ℕ) (ax : Fin m → BoolFun n) (arity clauses coeffDeg : ℕ)
      (core : Finset (BoolFun n)),
      SharedRefutation ax arity clauses d coeffDeg core →
        SharedRefutation ax arity clauses d' coeffDeg core) := by
  have hp : ∀ T : BoolFun n, IsProduct d T → IsProduct d' T := fun T ⟨gs, hg, hT⟩ =>
    ⟨gs, fun g hg' => (hg g hg').trans h, hT⟩
  exact ⟨hp, fun _ _ _ hb => ⟨fun T hT => hp T (hb.1 T hT), hb.2⟩,
    fun _ _ _ _ _ _ hs => ⟨fun T hT => hp T (hs.1 T hT), hs.2⟩⟩

theorem cor_dichotomy (b : ℕ) (hb : 3 ≤ b) (α : ℝ)
    (hα : Real.log 2 / -Real.log (1 - 1 / 2 ^ b) < α) :
    ∃ c : ℝ, 0 < c ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        (∃ σ : Signing n (clauseCount α n), Unsatisfiable (axioms S σ)) ∧
        ∀ σ : Signing n (clauseCount α n), Unsatisfiable (axioms S σ) →
          (∃ core : Finset (BoolFun n),
            BinaryScalarRefutation (axioms S σ) (factorDeg := b) core ∧
              productCount core ≤ clauseCount α n) ∧
          ∀ core : Finset (BoolFun n),
            BinaryScalarRefutation (axioms S σ) (factorDeg := b - 1) core →
              Real.exp (c * n) ≤ productCount core := by
  have hinv : 1 / (2 : ℝ) ^ b ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ one_le_two)
  have hinv0 : 0 ≤ 1 / (2 : ℝ) ^ b := by positivity
  have hlog : Real.log (1 - 1 / 2 ^ b) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  obtain ⟨c, hc, hlow⟩ := R0045 b hb α
    ((div_nonneg (Real.log_nonneg one_le_two) (neg_nonneg.mpr hlog)).trans_lt hα)
  have hun := whp_exists (E := fun n S σ => Unsatisfiable (axioms (b := b) (m := clauseCount α n)
    S σ)) (RandomUnsatisfiable_holds b hb α hα)
  exact ⟨c, hc, WithHighProb.mono (WithHighProb.and hun hlow)
    (Filter.Eventually.of_forall fun n S h =>
      ⟨h.1, fun σ hσ => ⟨WidthFactorsShort_holds n b _ S σ hσ, h.2 σ⟩⟩)⟩

theorem dichotomy_all_signings : ∀ b : ℕ, 3 ≤ b → ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧
    WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
      ∀ σ : Signing n (clauseCount α n), Unsatisfiable (axioms S σ) →
        (∃ core : Finset (BoolFun n), BinaryScalarRefutation (axioms S σ) b core ∧
          productCount core ≤ clauseCount α n) ∧
        ∀ core : Finset (BoolFun n), BinaryScalarRefutation (axioms S σ) (b - 1) core →
          Real.exp (c * n) ≤ productCount core := by
  intro b hb α hα
  obtain ⟨c, hc, h⟩ := R0045 b hb α hα
  exact ⟨c, hc, WithHighProb.mono h (Filter.Eventually.of_forall fun n S hS σ hσ =>
    ⟨WidthFactorsShort_holds n b _ S σ hσ, hS σ⟩)⟩

theorem unsatisfiable_of_refutes {n m a t : ℕ} {ax : Fin m → BoolFun n}
    {Rep : BoolFun n → Prop} (h : Refutes ax a t Rep) : Unsatisfiable ax := by
  obtain ⟨len, L, hlast, hL⟩ := h
  intro x
  by_contra hx
  have hax : ∀ i, ax i x = 0 := fun i => not_not.1 fun h => hx ⟨i, h⟩
  have key : ∀ l, L l x = 0 := fun l =>
    WellFounded.induction (C := fun l => L l x = 0) wellFounded_lt l fun l ih => by
      rcases hL l with ⟨i, hi⟩ | ⟨-, _, _, -, -, hP, himp⟩
      · rw [hi]
        exact hax i
      · exact himp x (fun p hp => ih p (hP p hp)) fun q _ => hax q
  exact one_ne_zero (show (1 : ZMod 2) = 0 from (congrFun hlast x).symm.trans (key _))

theorem lem_rank {n b m : ℕ} (S : Scopes n b m) (σ : Signing n m) {s B k : ℕ} {ξ : ℝ}
    (hξ : 0 < ξ) (hexp : Expanding S s ξ) (hk0 : 1 ≤ k) (hkB : k ≤ B) (hk : 4 * k ≤ n)
    (hW : LayerDeletion.weight (boundaryFamily S s) (4 * k / n) ≤ k / 2) :
    (n.choose k : ℝ) * Real.exp (-LayerDeletion.weight (boundaryFamily S s) (4 * k / n)) ≤
      finrank (ZMod 2) (LinearMap.range (reduceLin S σ s B k)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hV : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  have hcount := LayerDeletion.weighted Finset.univ (boundaryFamily S s)
    (boundaryFamily_card_pos S hexp hξ) k (by rw [hV]; exact hk) hk0 (4 * k / n)
    (by positivity) (by rw [hV]; field_simp) hW
  rw [hV] at hcount
  exact hcount.trans (count_le_rank S σ (s := s) hkB)

theorem lem_redid {n b m : ℕ} (S : Scopes n b m) (σ : Signing n m) (s B : ℕ)
    {A : Finset (Fin n)} (hA : A.card ≤ B) (h : ∀ e ∈ boundaryFamily S s, ¬ e ⊆ A) :
    reduce S σ s B (mono A) = mono A := by
  rw [reduce_mono S σ hA, boundaryClosure_eq_empty S h, sat_empty]
  exact normalOn_mono_of_retained (retainedOn_univ A)

theorem lem_redbasic {n b m : ℕ} (S : Scopes n b m) (σ : Signing n m) (s B : ℕ) :
    (∀ f g : BoolFun n, reduce S σ s B (f + g) = reduce S σ s B f + reduce S σ s B g) ∧
    (∀ (z : ZMod 2) (f : BoolFun n), reduce S σ s B (z • f) = z • reduce S σ s B f) ∧
    (∀ A : Finset (Fin n), A.card ≤ B →
      reduce S σ s B (mono A) = normalOn (Sat (axioms S σ) (boundaryClosure S s A)) (mono A)) ∧
    (∀ A : Finset (Fin n), B < A.card → reduce S σ s B (mono A) = 0) ∧
    (∀ f : BoolFun n, reduce S σ s B f = ∑ A, anfCoeff f A • reduce S σ s B (mono A)) ∧
    (∀ (f : BoolFun n) (K : Finset (Fin m)), degree f ≤ B →
      (∀ G, anfCoeff f G ≠ 0 →
        normalOn (Sat (axioms S σ) (boundaryClosure S s G)) (mono G) =
          normalOn (Sat (axioms S σ) K) (mono G)) →
      reduce S σ s B f = normalOn (Sat (axioms S σ) K) f) :=
  ⟨reduce_add S σ, reduce_smul S σ, fun _ hA => reduce_mono S σ hA,
    fun A hA => by
      unfold reduce
      refine Finset.sum_eq_zero fun D hD => ?_
      have hne : A ≠ D := by
        rintro rfl
        exact absurd (Finset.mem_filter.1 hD).2 (not_le.2 hA)
      rw [anfCoeff_mono, ite_eq_right hne, zero_smul],
    reduce_eq_sum S σ, fun _ _ hdeg hK => reduce_eq_normalOn S σ hdeg hK⟩

theorem lem_budget {K V W₀ I : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W₀] [Module K W₀] [FiniteDimensional K V] [Fintype I] {W : I → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (R : V →ₗ[K] W₀) (E : ∀ i, V →ₗ[K] W i) (h : ∀ f, (∀ i, E i f = 0) → R f = 0) :
    finrank K (LinearMap.range R) ≤ ∑ i, finrank K (LinearMap.range (E i)) := by
  let L : V →ₗ[K] ((i : I) → LinearMap.range (E i)) :=
    LinearMap.pi (fun i => (E i).rangeRestrict)
  have d := Submodule.finrank_mono (show LinearMap.ker L ≤ LinearMap.ker R from fun f hf =>
    LinearMap.mem_ker.mpr
      (h f fun i => congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hf) i)))
  have u := LinearMap.finrank_range_add_finrank_ker R
  have v := LinearMap.finrank_range_add_finrank_ker L
  have w := (LinearMap.range L).finrank_le
  rw [Module.finrank_pi_fintype] at w
  exact le_trans (by omega) w

def ClauseSat {n : ℕ} (s : Finset (Fin n)) (w x : Point n) : Prop := ∃ v ∈ s, x v ≠ w v

theorem clause_axiom_semantics {n b m : ℕ} (S : Scopes n b m) (σ : Signing n m) :
    (∀ i x, (axioms S σ i x = 1 ↔ ¬ ClauseSat (S i).1 (σ i) x) ∧
      (axioms S σ i x = 0 ↔ ClauseSat (S i).1 (σ i) x)) ∧
    (∀ σ' : Signing n m, (∀ i, ∀ v ∈ (S i).1, σ i v = σ' i v) → axioms S σ = axioms S σ') ∧
    (Unsatisfiable (axioms S σ) ↔ ¬ ∃ x : Point n, ∀ i, ClauseSat (S i).1 (σ i) x) ∧
    (∀ i, degree (axioms S σ i) ≤ b) ∧
    (∀ i A, anfCoeff (axioms S σ i) A ≠ 0 → A ⊆ (S i).1) := by
  have p1 : ∀ i x, (axioms S σ i x = 1 ↔ ¬ ClauseSat (S i).1 (σ i) x) ∧
      (axioms S σ i x = 0 ↔ ClauseSat (S i).1 (σ i) x) := by
    intro i x
    simp only [axioms, clauseAxiom, ClauseSat]
    split_ifs with h <;> simp_all
  refine ⟨p1, fun σ' hσ => ?_, ⟨fun hU ⟨x, hx⟩ => ?_, fun h x => ?_⟩,
    fun i => (degree_clauseAxiom _ _).trans_eq (S i).2,
    fun i A hA => anfCoeff_subset_of_depends (S i).1 (fun x y hxy => axioms_congr S σ i hxy) hA⟩
  · funext i x
    have hiff : (∀ v ∈ (S i).1, x v = σ i v) ↔ ∀ v ∈ (S i).1, x v = σ' i v :=
      ⟨fun h v hv => (h v hv).trans (hσ i v hv), fun h v hv => (h v hv).trans (hσ i v hv).symm⟩
    simp only [axioms, clauseAxiom, hiff]
  · obtain ⟨i, hi⟩ := hU x
    exact hi ((p1 i x).2.2 (hx i))
  · by_contra hx
    exact h ⟨x, fun i => (p1 i x).2.1 (not_not.1 fun hi => hx ⟨i, hi⟩)⟩

theorem scopes_isEmpty_withHighProb_of_card {b : ℕ} :
    (∀ n m : ℕ, n < b → 1 ≤ m → IsEmpty (Scopes n b m)) ∧
    ∀ {Ω : ℕ → Type} [∀ n, Finite (Ω n)] (E : ∀ n, Ω n → Prop) (ε : ℕ → ℝ),
      Filter.Tendsto ε Filter.atTop (𝓝 0) →
        (∀ᶠ n in Filter.atTop, (1 - ε n) * Nat.card (Ω n) ≤ Nat.card {ω : Ω n // E n ω}) →
          WithHighProb Ω E := by
  refine ⟨fun n m h hm => ⟨fun S => ?_⟩, fun E ε hε h => ?_⟩
  · have h1 := Finset.card_le_univ (S ⟨0, hm⟩).1
    rw [Fintype.card_fin, (S ⟨0, hm⟩).2] at h1
    omega
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
    refine ⟨fun n => if N ≤ n then ε n else 1, hε.congr' ?_, fun n => ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop N] with n hn
      exact (ite_eq_left hn).symm
    · dsimp only
      split_ifs with hn
      · exact hN n hn
      · rw [sub_self, zero_mul]
        exact Nat.cast_nonneg _

theorem lower_all_w : ∀ b : ℕ, 3 ≤ b → ∀ α : ℝ, 0 < α →
    ∃ c : ℝ, 0 < c ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        ∀ w : ℕ, w ≤ b - 1 → ∀ (σ : Signing n (clauseCount α n)) (core : Finset (BoolFun n)),
          BinaryScalarRefutation (axioms S σ) w core → Real.exp (c * n) ≤ productCount core := by
  intro b hb α hα
  obtain ⟨c, hc, h⟩ := R0045 b hb α hα
  exact ⟨c, hc, WithHighProb.mono h (Filter.Eventually.of_forall
    fun _ _ hS _ hw σ core hcore => hS σ core ((lem_degmono hw).2.1 _ _ _ hcore))⟩

theorem upper_all_d (n b m d : ℕ) (hd : b ≤ d) (S : Scopes n b m) (σ : Signing n m)
    (hU : Unsatisfiable (axioms S σ)) :
    ∃ core : Finset (BoolFun n),
      BinaryScalarRefutation (axioms S σ) d core ∧ productCount core ≤ m := by
  obtain ⟨core, h1, h2⟩ := WidthFactorsShort_holds n b m S σ hU
  exact ⟨core, (lem_degmono hd).2.1 _ _ _ h1, h2⟩

theorem consecutive_degrees (d : ℕ) (hd : 2 ≤ d) (α : ℝ)
    (hα : Real.log 2 / -Real.log (1 - 1 / 2 ^ (d + 1)) < α) :
    ∃ c : ℝ, 0 < c ∧
      WithHighProb (fun n => Scopes n (d + 1) (clauseCount α n)) fun n S =>
        (∃ σ : Signing n (clauseCount α n), Unsatisfiable (axioms S σ)) ∧
        ∀ σ : Signing n (clauseCount α n), Unsatisfiable (axioms S σ) →
          (∀ d' : ℕ, d + 1 ≤ d' → ∃ core : Finset (BoolFun n),
            BinaryScalarRefutation (axioms S σ) d' core ∧
              productCount core ≤ clauseCount α n) ∧
          ∀ d' : ℕ, d' ≤ d → ∀ core : Finset (BoolFun n),
            BinaryScalarRefutation (axioms S σ) d' core →
              Real.exp (c * n) ≤ productCount core := by
  obtain ⟨c, hc, h⟩ := cor_dichotomy (d + 1) (by omega) α hα
  refine ⟨c, hc, WithHighProb.mono h (Filter.Eventually.of_forall fun n S hS =>
    ⟨hS.1, fun σ hσ => ?_⟩)⟩
  obtain ⟨⟨core, hcore, hcard⟩, hlow⟩ := hS.2 σ hσ
  exact ⟨fun d' hd' => ⟨core, (lem_degmono hd').2.1 _ _ _ hcore, hcard⟩,
    fun d' hd' core' h' => hlow core' ((lem_degmono (show d' ≤ d + 1 - 1 by omega)).2.1 _ _ _ h')⟩

theorem formats_complete {n b m : ℕ} (S : Scopes n b m) (σ : Signing n m)
    (hU : Unsatisfiable (axioms S σ)) (d : ℕ) (hd : 1 ≤ d) :
    (∃ core : Finset (BoolFun n), BinaryScalarRefutation (axioms S σ) d core) ∧
    ∀ a t u : ℕ, 2 ≤ a →
      ∃ core : Finset (BoolFun n), SharedRefutation (axioms S σ) a t d u core := by
  obtain ⟨core, h1, -⟩ := LinearFactorsComplete_holds n b m S σ hU
  have h2 := (lem_degmono hd).2.1 _ _ _ h1
  exact ⟨⟨core, h2⟩, fun a t u ha => ⟨core, BinaryScalarRefutation.toShared a t u ha h2⟩⟩

theorem coefficientSpan_one {n : ℕ} (u : ℕ) (f : BoolFun n) :
    CoefficientSpan u {1} f ↔ degree f ≤ u := by
  constructor
  · rintro ⟨H, hH, hf⟩
    rw [Finset.sum_singleton, mul_one] at hf
    rw [hf]
    exact hH 1 (Finset.mem_singleton_self 1)
  · exact fun h => ⟨fun _ => f, fun _ _ => h, by rw [Finset.sum_singleton, mul_one]⟩

theorem productCount_pos_of_refutes {n b m : ℕ} (hb : 1 ≤ b) (S : Scopes n b m)
    (σ : Signing n m) {a t u : ℕ} {core : Finset (BoolFun n)}
    (h : Refutes (axioms S σ) a t (CoefficientSpan u core)) : 1 ≤ productCount core := by
  obtain ⟨len, L, hlast, hL⟩ := h
  rcases hL (Fin.last len) with ⟨i, hi⟩ | ⟨⟨H, -, hf⟩, -⟩
  · obtain ⟨v, hv⟩ : (S i).1.Nonempty := Finset.card_pos.1 (by rw [(S i).2]; omega)
    have h1 := congrFun (hlast.symm.trans hi) (fun w => !(σ i w))
    simp only [axioms, clauseAxiom, Pi.one_apply] at h1
    rw [ite_eq_right fun h => absurd (h v hv) (by cases σ i v <;> decide)] at h1
    exact absurd h1 one_ne_zero
  · by_contra h0
    rw [hlast, Finset.sum_eq_zero fun T hT => by
      rw [show T = 0 by by_contra hT0; exact h0 (Finset.card_pos.2 ⟨T, Finset.mem_filter.2
        ⟨hT, hT0⟩⟩), mul_zero]] at hf
    exact one_ne_zero hf

theorem thm_shared_exp_form : ∀ b : ℕ, 3 ≤ b → ∀ α : ℝ, 0 < α →
    ∃ μ c : ℝ, 0 < μ ∧ 0 < c ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        ∀ (σ : Signing n (clauseCount α n)) (a : ℕ), 2 ≤ a → a ^ b ≤ n →
          8 ≤ n ∧ 0 < c * n / a ^ b ∧
          ∀ core : Finset (BoolFun n),
            SharedRefutation (axioms S σ) a ⌊μ * n⌋₊ (b - 1) ⌊μ * n / a⌋₊ core →
              (c * n / a ^ b ≤ Real.log (2 * productCount core) ↔
                Real.exp (c * n / a ^ b) / 2 ≤ productCount core) ∧
              Real.exp (c * n / a ^ b) / 2 ≤ productCount core := by
  intro b hb α hα
  obtain ⟨μ, c, hμ, hc, h⟩ := R0046 b hb α hα
  refine ⟨μ, c, hμ, hc, WithHighProb.mono h (Filter.Eventually.of_forall
    fun n S hS σ a ha hab => ?_)⟩
  have h8 : 8 ≤ n := by
    have := (Nat.pow_le_pow_left ha 3).trans ((Nat.pow_le_pow_right (by omega) hb).trans hab)
    simpa using this
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht : 0 < c * n / a ^ b :=
    div_pos (mul_pos hc hn) (pow_pos (by exact_mod_cast (show 0 < a by omega)) b)
  refine ⟨h8, ht, fun core hR => ?_⟩
  have hiff : c * n / a ^ b ≤ Real.log (2 * productCount core) ↔
      Real.exp (c * n / a ^ b) / 2 ≤ productCount core := by
    rcases Nat.eq_zero_or_pos (productCount core) with h0 | hx
    · simp only [h0, Nat.cast_zero, mul_zero, Real.log_zero]
      constructor <;> intro <;> linarith [Real.exp_pos (c * n / a ^ b)]
    · have hx' : (0 : ℝ) < 2 * productCount core := by
        have : (0 : ℝ) < productCount core := by exact_mod_cast hx
        linarith
      rw [← Real.exp_le_exp (x := c * n / a ^ b), Real.exp_log hx']
      constructor <;> intro <;> linarith
  exact ⟨hiff, hiff.1 (hS σ a ha hab core hR)⟩

theorem no_refutation_core_one : ∀ b : ℕ, 3 ≤ b → ∀ α : ℝ, 0 < α →
    ∃ μ c : ℝ, 0 < μ ∧ 0 < c ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        ∀ (σ : Signing n (clauseCount α n)) (a : ℕ), 2 ≤ a → a ^ b ≤ n →
          (∀ f : BoolFun n, CoefficientSpan ⌊μ * n / a⌋₊ {1} f ↔ degree f ≤ ⌊μ * n / a⌋₊) ∧
          (Real.log 2 < c * n / a ^ b →
            ¬ SharedRefutation (axioms S σ) a ⌊μ * n⌋₊ (b - 1) ⌊μ * n / a⌋₊ {1}) := by
  intro b hb α hα
  obtain ⟨μ, c, hμ, hc, h⟩ := R0046 b hb α hα
  refine ⟨μ, c, hμ, hc, WithHighProb.mono h (Filter.Eventually.of_forall
    fun n S hS σ a ha hab => ⟨fun f => coefficientSpan_one _ f, fun hlt hR => ?_⟩)⟩
  have h1 := hS σ a ha hab {1} hR
  rw [productCount, Finset.filter_singleton, ite_eq_left (one_ne_zero : (1 : BoolFun n) ≠ 0),
    Finset.card_singleton,
    Nat.cast_one, mul_one] at h1
  linarith

theorem rank_random (b : ℕ) (hb : 3 ≤ b) (α : ℝ) (hα : 0 < α) :
    WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
      ∀ (σ : Signing n (clauseCount α n)) (k B : ℕ), 1 ≤ k → k ≤ B → 4 * k ≤ n →
        1 / Real.sqrt n ≤ 4 * k / n → (4 * k / n : ℝ) ≤ q0Const b α →
          nuConst b α * n * (4 * k / n) ^ b ≤ k / 2 →
            (n.choose k : ℝ) * Real.exp (-(nuConst b α * n * (4 * k / n) ^ b)) ≤
              finrank (ZMod 2)
                (LinearMap.range (reduceLin S σ ⌊gammaConst b α * n⌋₊ B k)) := by
  have hξ : (0 : ℝ) < (b : ℝ) - 9 / 4 := by
    have : (3 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  refine WithHighProb.mono (prop_random b hb α hα).2.2.2.2.2 (Filter.Eventually.of_forall
    fun n S hS σ k B hk0 hkB hk hq hq0 hν => ?_)
  have hW := hS.2 _ hq hq0
  exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hW))
    (Nat.cast_nonneg _)) (lem_rank S σ hξ hS.1 hk0 hkB hk (hW.trans hν))

theorem prop_arity (b : ℕ) (hb : 3 ≤ b) (α : ℝ) (hα : 0 < α) :
    cShared b α ≤ 1 / 16 ∧ (1 / 16 : ℝ) < Real.log 2 ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        ∀ (σ : Signing n (clauseCount α n)) (a : ℕ), 2 ≤ a →
          ∀ core : Finset (BoolFun n),
            SharedRefutation (axioms S σ) a ⌊muConst b α * n⌋₊ (b - 1)
                ⌊muConst b α * n / a⌋₊ core →
              1 ≤ productCount core ∧
                cShared b α * n / a ^ b ≤ Real.log (2 * productCount core) := by
  obtain ⟨-, hc, hev⟩ := thm_shared_explicit b hb α hα
  obtain ⟨-, -, -, -, -, -, -, -, hc1, -⟩ := constants_bounds hb α
  have hlog : (1 / 16 : ℝ) < Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith
  refine ⟨hc1, hlog, WithHighProb.mono hev (Filter.Eventually.of_forall
    fun n S hS σ a ha core hR => ?_)⟩
  have hp := productCount_pos_of_refutes (by omega) S σ hR.2
  refine ⟨hp, ?_⟩
  rcases le_or_gt (a ^ b) n with hab | hab
  · exact hS σ a ha hab core hR
  · have hp' : (2 : ℝ) ≤ 2 * productCount core := by
      have : (1 : ℝ) ≤ productCount core := by exact_mod_cast hp
      linarith
    have hl := Real.log_le_log (by norm_num) hp'
    have ha0 : (0 : ℝ) < (a : ℝ) ^ b := pow_pos (by exact_mod_cast (show 0 < a by omega)) b
    have hq : cShared b α * n / a ^ b ≤ cShared b α := by
      rw [div_le_iff₀ ha0]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hab.le) hc.le
    linarith

end P0004
