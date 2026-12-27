module

public import P0028Entropy.Theorems

@[expose] public section

namespace P0028Entropy

open MeasureTheory Finset Real Filter Topology B0116

noncomputable section

theorem negMulLog_ssa {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ν : A → B → C → ℝ) (hν : ∀ x y z, 0 ≤ ν x y z) :
    ∑ x, ∑ z, negMulLog (∑ y, ν x y z) + ∑ y, negMulLog (∑ x, ∑ z, ν x y z) ≤
      ∑ x, ∑ y, negMulLog (∑ z, ν x y z) + ∑ y, ∑ z, negMulLog (∑ x, ν x y z) := by
  have h1 : ∑ x, ∑ z, negMulLog (∑ y, ν x y z) ≤ ∑ x, ∑ z, ∑ y, negMulLog (ν x y z) :=
    sum_le_sum fun x _ => sum_le_sum fun z _ => B0039.negMulLog_sum_le _ fun y _ => hν x y z
  have h2 : ∀ y, ∑ z, entropyGap univ (fun x => ν x y z) ≤
      entropyGap univ fun x => ∑ z, ν x y z :=
    fun y => entropyGap_sum_le univ univ (fun z x => ν x y z) fun z _ x _ => hν x y z
  have h3 : ∑ y, ∑ z, entropyGap univ (fun x => ν x y z) ≤
      ∑ y, entropyGap univ fun x => ∑ z, ν x y z := sum_le_sum fun y _ => h2 y
  unfold entropyGap at h3
  simp only [sum_sub_distrib] at h3
  have e1 : ∑ x, ∑ z, ∑ y, negMulLog (ν x y z) = ∑ y, ∑ z, ∑ x, negMulLog (ν x y z) := by
    calc ∑ x, ∑ z, ∑ y, negMulLog (ν x y z) = ∑ z, ∑ x, ∑ y, negMulLog (ν x y z) := sum_comm
      _ = ∑ z, ∑ y, ∑ x, negMulLog (ν x y z) := sum_congr rfl fun z _ => sum_comm
      _ = ∑ y, ∑ z, ∑ x, negMulLog (ν x y z) := sum_comm
  have e2 : ∑ y, ∑ x, negMulLog (∑ z, ν x y z) = ∑ x, ∑ y, negMulLog (∑ z, ν x y z) :=
    sum_comm
  linarith

theorem div_sub_min_triangle {X Y Z P Q R l : ℝ} (hl : 0 < l) (h : X + Q ≤ Y + Z) :
    X / l - min (P / l) (R / l) ≤
      (Y / l - min (P / l) (Q / l)) + (Z / l - min (Q / l) (R / l)) := by
  rw [div_sub_min_div hl, div_sub_min_div hl, div_sub_min_div hl, ← add_div]
  refine div_le_div_of_nonneg_right (max_le ?_ ?_) hl.le
  · linarith [le_max_left (Y - P) (Y - Q), le_max_left (Z - Q) (Z - R)]
  · linarith [le_max_right (Y - P) (Y - Q), le_max_right (Z - Q) (Z - R)]

section Labels

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem sum_measureReal_and_right {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass (A × B)]
    {X : Ω → A} {Y : Ω → B} (hXY : Measurable fun ω => (X ω, Y ω)) (a : A) :
    ∑ b, μ.real {ω | X ω = a ∧ Y ω = b} = μ.real {ω | X ω = a} := by
  have e : ∀ b, {ω | X ω = a ∧ Y ω = b} = (fun ω => (X ω, Y ω)) ⁻¹' {(a, b)} := fun b => by
    ext ω
    simp
  calc ∑ b, μ.real {ω | X ω = a ∧ Y ω = b}
      = ∑ r ∈ univ.filter (fun r : A × B => r.1 = a),
          μ.real ((fun ω => (X ω, Y ω)) ⁻¹' {r}) := by
        rw [sum_filter_fst]
        exact sum_congr rfl fun b _ => congrArg μ.real (e b)
    _ = μ.real ((fun ω => (X ω, Y ω)) ⁻¹' ↑(univ.filter fun r : A × B => r.1 = a)) :=
        sum_measureReal_preimage_singleton _ fun r _ => hXY (measurableSet_singleton r)
    _ = μ.real {ω | X ω = a} := by
        congr 1
        ext ω
        simp

theorem sum_measureReal_and_left {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass (A × B)]
    {X : Ω → A} {Y : Ω → B} (hXY : Measurable fun ω => (X ω, Y ω)) (b : B) :
    ∑ a, μ.real {ω | X ω = a ∧ Y ω = b} = μ.real {ω | Y ω = b} := by
  have e : ∀ a, {ω | X ω = a ∧ Y ω = b} = (fun ω => (X ω, Y ω)) ⁻¹' {(a, b)} := fun a => by
    ext ω
    simp
  calc ∑ a, μ.real {ω | X ω = a ∧ Y ω = b}
      = ∑ r ∈ univ.filter (fun r : A × B => r.2 = b),
          μ.real ((fun ω => (X ω, Y ω)) ⁻¹' {r}) := by
        rw [sum_filter_snd]
        exact sum_congr rfl fun a _ => congrArg μ.real (e a)
    _ = μ.real ((fun ω => (X ω, Y ω)) ⁻¹' ↑(univ.filter fun r : A × B => r.2 = b)) :=
        sum_measureReal_preimage_singleton _ fun r _ => hXY (measurableSet_singleton r)
    _ = μ.real {ω | Y ω = b} := by
        congr 1
        ext ω
        simp

theorem sum_negMulLog_labels_le {n : ℕ} {a b c : Ω → Fin (n + 1)} (ha : Measurable a)
    (hb : Measurable b) (hc : Measurable c) :
    ∑ x, ∑ z, negMulLog (μ.real {ω | a ω = x ∧ c ω = z}) +
        ∑ y, negMulLog (μ.real (b ⁻¹' {y})) ≤
      ∑ x, ∑ y, negMulLog (μ.real {ω | a ω = x ∧ b ω = y}) +
        ∑ y, ∑ z, negMulLog (μ.real {ω | b ω = y ∧ c ω = z}) := by
  have m1 : ∀ x y, ∑ z, μ.real {ω | a ω = x ∧ b ω = y ∧ c ω = z} =
      μ.real {ω | a ω = x ∧ b ω = y} := by
    intro x y
    calc ∑ z, μ.real {ω | a ω = x ∧ b ω = y ∧ c ω = z}
        = ∑ z, μ.real {ω | (a ω, b ω) = (x, y) ∧ c ω = z} := by
          refine sum_congr rfl fun z _ => congrArg μ.real ?_
          ext ω
          simp only [Set.mem_ofPred_eq, Prod.mk.injEq, and_assoc]
      _ = μ.real {ω | (a ω, b ω) = (x, y)} :=
          sum_measureReal_and_right μ ((ha.prodMk hb).prodMk hc) (x, y)
      _ = μ.real {ω | a ω = x ∧ b ω = y} := by
          congr 1
          ext ω
          simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  have m2 : ∀ y z, ∑ x, μ.real {ω | a ω = x ∧ b ω = y ∧ c ω = z} =
      μ.real {ω | b ω = y ∧ c ω = z} := by
    intro y z
    calc ∑ x, μ.real {ω | a ω = x ∧ b ω = y ∧ c ω = z}
        = ∑ x, μ.real {ω | a ω = x ∧ (b ω, c ω) = (y, z)} := by
          refine sum_congr rfl fun x _ => congrArg μ.real ?_
          ext ω
          simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
      _ = μ.real {ω | (b ω, c ω) = (y, z)} :=
          sum_measureReal_and_left μ (ha.prodMk (hb.prodMk hc)) (y, z)
      _ = μ.real {ω | b ω = y ∧ c ω = z} := by
          congr 1
          ext ω
          simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  have m3 : ∀ x z, ∑ y, μ.real {ω | a ω = x ∧ b ω = y ∧ c ω = z} =
      μ.real {ω | a ω = x ∧ c ω = z} := by
    intro x z
    calc ∑ y, μ.real {ω | a ω = x ∧ b ω = y ∧ c ω = z}
        = ∑ y, μ.real {ω | b ω = y ∧ (a ω, c ω) = (x, z)} := by
          refine sum_congr rfl fun y _ => congrArg μ.real ?_
          ext ω
          simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
          exact and_left_comm
      _ = μ.real {ω | (a ω, c ω) = (x, z)} :=
          sum_measureReal_and_left μ (hb.prodMk (ha.prodMk hc)) (x, z)
      _ = μ.real {ω | a ω = x ∧ c ω = z} := by
          congr 1
          ext ω
          simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  have m4 : ∀ y, ∑ x, μ.real {ω | a ω = x ∧ b ω = y} = μ.real (b ⁻¹' {y}) :=
    fun y => sum_measureReal_and_left μ (ha.prodMk hb) y
  have h := negMulLog_ssa (fun x y z => μ.real {ω | a ω = x ∧ b ω = y ∧ c ω = z})
    fun _ _ _ => measureReal_nonneg
  simp only [m1, m2, m3, m4] at h
  exact h

omit [IsProbabilityMeasure μ] in
theorem truncLaw_eq_and (p q : Ω → ℕ) (n : ℕ) (x y : Fin (n + 1)) :
    truncLaw μ p q n (x, y) = μ.real {ω | truncate n (p ω) = x ∧ truncate n (q ω) = y} := by
  unfold truncLaw truncPair
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.mk.injEq]

theorem maxCondEntropy_min_triangle {p q r : Ω → ℕ} (hp : Measurable p) (hq : Measurable q)
    (hr : Measurable r) (n : ℕ) :
    maxCondEntropy μ (fun ω => min (p ω) n) (fun ω => min (r ω) n) ≤
      maxCondEntropy μ (fun ω => min (p ω) n) (fun ω => min (q ω) n) +
        maxCondEntropy μ (fun ω => min (q ω) n) (fun ω => min (r ω) n) := by
  have h := sum_negMulLog_labels_le μ (measurable_truncate_comp hp n)
    (measurable_truncate_comp hq n) (measurable_truncate_comp hr n)
  unfold maxCondEntropy
  rw [jointEntropy_min_eq_sum, jointEntropy_min_eq_sum, jointEntropy_min_eq_sum,
    entropy_min_eq_sum_fin, entropy_min_eq_sum_fin, entropy_min_eq_sum_fin]
  simp only [Fintype.sum_prod_type, truncLaw_eq_and]
  exact div_sub_min_triangle (Real.log_pos one_lt_two) (by linarith)

theorem maxCondEntropy_triangle {p q r : Ω → ℕ} (hp : Measurable p) (hq : Measurable q)
    (hr : Measurable r) (hfp : FiniteEntropy μ p) (hfq : FiniteEntropy μ q)
    (hfr : FiniteEntropy μ r) :
    maxCondEntropy μ p r ≤ maxCondEntropy μ p q + maxCondEntropy μ q r :=
  le_of_tendsto_of_tendsto' (tendsto_maxCondEntropy_min μ hp hr hfp hfr)
    ((tendsto_maxCondEntropy_min μ hp hq hfp hfq).add
      (tendsto_maxCondEntropy_min μ hq hr hfq hfr))
    fun n => maxCondEntropy_min_triangle μ hp hq hr n

omit [IsProbabilityMeasure μ] in
theorem jointEntropy_comm (p q : Ω → ℕ) : jointEntropy μ p q = jointEntropy μ q p := by
  calc jointEntropy μ p q
      = (∑' r : ℕ × ℕ, negMulLog (μ.real ((fun ω => (p ω, q ω)) ⁻¹' {r}))) / Real.log 2 :=
        jointEntropy_eq_tsum μ p q
    _ = (∑' r : ℕ × ℕ, negMulLog (μ.real ((fun ω => (q ω, p ω)) ⁻¹'
          {Equiv.prodComm ℕ ℕ r}))) / Real.log 2 := by
        congr 1
        refine tsum_congr fun r => ?_
        congr 2
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Equiv.prodComm_apply, Prod.ext_iff,
          Prod.fst_swap, Prod.snd_swap]
        exact and_comm
    _ = (∑' r : ℕ × ℕ, negMulLog (μ.real ((fun ω => (q ω, p ω)) ⁻¹' {r}))) / Real.log 2 := by
        rw [Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)
          (fun r => negMulLog (μ.real ((fun ω => (q ω, p ω)) ⁻¹' {r})))]
    _ = jointEntropy μ q p := (jointEntropy_eq_tsum μ q p).symm

omit [IsProbabilityMeasure μ] in
theorem jointEntropy_self (p : Ω → ℕ) : jointEntropy μ p p = entropy μ p := by
  have hinj : Function.Injective fun k : ℕ => (k, k) := fun a b h => (Prod.mk.inj h).1
  have hsupp : Function.support (fun r : ℕ × ℕ =>
      negMulLog (μ.real ((fun ω => (p ω, p ω)) ⁻¹' {r}))) ⊆
        Set.range fun k : ℕ => (k, k) := by
    intro r hr
    by_cases h12 : r.1 = r.2
    · exact ⟨r.1, Prod.ext rfl h12⟩
    · have he : (fun ω => (p ω, p ω)) ⁻¹' {r} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        apply h12
        subst h
        rfl
      exact absurd (by simp only [he, measureReal_empty, negMulLog_zero])
        (Function.mem_support.1 hr)
  rw [jointEntropy_eq_tsum, entropy_eq_tsum]
  congr 1
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun k => ?_
  congr 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, and_self]

omit [IsProbabilityMeasure μ] in
theorem maxCondEntropy_comm (p q : Ω → ℕ) : maxCondEntropy μ p q = maxCondEntropy μ q p := by
  unfold maxCondEntropy
  rw [jointEntropy_comm, min_comm]

omit [IsProbabilityMeasure μ] in
theorem maxCondEntropy_self (p : Ω → ℕ) : maxCondEntropy μ p p = 0 := by
  unfold maxCondEntropy
  rw [jointEntropy_self, min_self, sub_self]

omit [IsProbabilityMeasure μ] in
theorem finiteEntropy_of_finite_range {p : Ω → ℕ} (h : (Set.range p).Finite) :
    FiniteEntropy μ p := by
  obtain ⟨n, hn⟩ := h.bddAbove
  have e : (fun ω => min (p ω) n) = p := funext fun ω => min_eq_left (hn ⟨ω, rfl⟩)
  have hf := finiteEntropy_min μ p n
  rwa [e] at hf

theorem cor_pseudometric {p q r : Ω → ℕ} (hp : Measurable p) (hq : Measurable q)
    (hr : Measurable r) (hfp : FiniteEntropy μ p) (hfq : FiniteEntropy μ q)
    (hfr : FiniteEntropy μ r) :
    0 ≤ maxCondEntropy μ p q ∧ maxCondEntropy μ p p = 0 ∧
      maxCondEntropy μ p q = maxCondEntropy μ q p ∧
        maxCondEntropy μ p r ≤ maxCondEntropy μ p q + maxCondEntropy μ q r := by
  have h := maxCondEntropy_triangle μ hp hq hp hfp hfq hfp
  rw [maxCondEntropy_self, ← maxCondEntropy_comm μ p q] at h
  exact ⟨by linarith, maxCondEntropy_self μ p, maxCondEntropy_comm μ p q,
    maxCondEntropy_triangle μ hp hq hr hfp hfq hfr⟩

end Labels

theorem sqrt_bounds_of_sq {K h d : ℝ} (h1 : K⁻¹ * h ≤ d ^ 2) (h2 : d ^ 2 ≤ h) (hd : 0 ≤ d) :
    Real.sqrt (h / K) ≤ d ∧ d ≤ Real.sqrt h :=
  ⟨(Real.sqrt_le_sqrt (by rw [div_eq_inv_mul]; exact h1)).trans_eq (Real.sqrt_sq hd),
    (Real.sqrt_sq hd).symm.trans_le (Real.sqrt_le_sqrt h2)⟩

theorem cor_quotient_embedding : B0039.NoHadamardExpanders → ∃ K : ℝ, 1 ≤ K ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∃ (X : B0039.HadamardSpace) (x : (Ω → ℕ) → X), ∀ p q : Ω → ℕ, Measurable p →
        Measurable q → FiniteEntropy μ p → FiniteEntropy μ q →
          (x p = x q ↔ maxCondEntropy μ p q = 0) ∧
            Real.sqrt (maxCondEntropy μ p q / K) ≤ dist (x p) (x q) ∧
              dist (x p) (x q) ≤ Real.sqrt (maxCondEntropy μ p q) := by
  intro hH
  obtain ⟨K, hK, _, hall⟩ := thm_embedding hH
  refine ⟨K, hK, fun Ω _ μ _ => ?_⟩
  obtain ⟨X, x, hb, -, -⟩ := hall Ω μ
  refine ⟨X, x, fun p q hp hq hfp hfq => ?_⟩
  obtain ⟨h1, h2⟩ := hb p q hp hq hfp hfq
  have hK' : 0 < K⁻¹ := inv_pos.2 (by linarith)
  have hd : 0 ≤ dist (x p) (x q) := dist_nonneg
  have h0 : 0 ≤ maxCondEntropy μ p q := (sq_nonneg _).trans h2
  refine ⟨⟨fun he => ?_, fun hz => ?_⟩, sqrt_bounds_of_sq h1 h2 hd⟩
  · rw [he, dist_self] at h1
    nlinarith
  · rw [hz] at h2
    have hz' : dist (x p) (x q) = 0 := by nlinarith
    exact dist_eq_zero.1 hz'

theorem cor_hadamard_no_coarse_embedding : B0039.NoHadamardExpanders →
    ∃ X : B0039.HadamardSpace, ¬ ∃ (E : Type) (_ : NormedAddCommGroup E)
      (_ : InnerProductSpace ℝ E) (f : X → E) (ρm ρp : ℝ → ℝ),
      Monotone ρm ∧ Monotone ρp ∧ Tendsto ρm atTop atTop ∧
        ∀ y z : X, ρm (dist y z) ≤ ‖f y - f z‖ ∧ ‖f y - f z‖ ≤ ρp (dist y z) := by
  intro hH
  obtain ⟨K, hK, _, hall⟩ := thm_embedding hH
  obtain ⟨X, x, hb, -, -⟩ := hall unitInterval volume
  refine ⟨X, ?_⟩
  rintro ⟨E, i1, i2, f, ρm, ρp, hm, hpm, ht, hf⟩
  have hK0 : 0 < K := by linarith
  apply thm_no_coarse_embedding
  refine ⟨E, i1, i2, fun P => f (x P), fun t => ρm (Real.sqrt (max 0 t / K)),
    fun t => ρp (Real.sqrt (max 0 t)), ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact hm (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (max_le_max le_rfl hab) hK0.le))
  · intro a b hab
    exact hpm (Real.sqrt_le_sqrt (max_le_max le_rfl hab))
  · exact ht.comp (Real.tendsto_sqrt_atTop.comp
      ((tendsto_atTop_mono (fun t => le_max_right 0 t) tendsto_id).atTop_div_const hK0))
  · intro P Q hP hQ hPf hQf
    obtain ⟨h1, h2⟩ := hb P Q hP hQ (finiteEntropy_of_finite_range volume hPf)
      (finiteEntropy_of_finite_range volume hQf)
    have h0 : 0 ≤ maxCondEntropy volume P Q := (sq_nonneg _).trans h2
    obtain ⟨hs1, hs2⟩ := sqrt_bounds_of_sq h1 h2 dist_nonneg
    obtain ⟨hf1, hf2⟩ := hf (x P) (x Q)
    beta_reduce
    rw [max_eq_right h0]
    exact ⟨(hm hs1).trans hf1, hf2.trans (hpm hs2)⟩

end

end P0028Entropy
