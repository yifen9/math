import P0004.Theorems

namespace P0004

open B0014 B0014.Statements Module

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
  rw [Nat.card_prod] at hinj
  have h1 : (1 - ε n) * (Nat.card (A n × B n) : ℝ) ≤ Nat.card {p : A n × B n // E n p.1 p.2} :=
    hb n
  rw [Nat.card_prod, Nat.cast_mul, ← mul_assoc] at h1
  have h2 : (Nat.card {p : A n × B n // E n p.1 p.2} : ℝ) ≤
      Nat.card {a : A n // ∃ y, E n a y} * Nat.card (B n) := by
    exact_mod_cast hinj
  have hB : (0 : ℝ) < Nat.card (B n) := by exact_mod_cast Nat.card_pos
  exact le_of_mul_le_mul_right (h1.trans h2) hB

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
  have hpow : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
  have hinv : 1 / (2 : ℝ) ^ b ≤ 1 := (div_le_one (by positivity)).mpr hpow
  have hinv0 : 0 ≤ 1 / (2 : ℝ) ^ b := by positivity
  have hlog : Real.log (1 - 1 / 2 ^ b) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hαb : 0 ≤ Real.log 2 / -Real.log (1 - 1 / 2 ^ b) :=
    div_nonneg (Real.log_nonneg one_le_two) (neg_nonneg.mpr hlog)
  obtain ⟨c, hc, hlow⟩ := R0045 b hb α (hαb.trans_lt hα)
  have hun := whp_exists (E := fun n S σ => Unsatisfiable (axioms (b := b) (m := clauseCount α n)
    S σ)) (RandomUnsatisfiable_holds b hb α hα)
  refine ⟨c, hc, B0014.WithHighProb.mono (B0014.WithHighProb.and hun hlow)
    (Filter.Eventually.of_forall fun n S h =>
      ⟨h.1, fun σ hσ => ⟨WidthFactorsShort_holds n b _ S σ hσ, h.2 σ⟩⟩)⟩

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

end P0004
