module

public import P0037.Transfer

@[expose] public section

namespace P0037

noncomputable section

open B0096 Lueck Filter Topology

theorem scaled_hasLimit {k K Γ Γ' I J I' J' : Type*} [Field k] [Field K] [Group Γ] [Group Γ']
    [Fintype J] [Fintype J'] {p : ℕ} [Fact p.Prime] {M : Matrix I J (MonoidAlgebra k Γ)}
    {M' : Matrix I' J' (MonoidAlgebra K Γ')} (e : Γ ≃* Γ') {s : ℕ}
    (same : ∀ (N : Subgroup Γ') [N.Normal] [N.FiniteIndex],
      nullity M' N = s * nullity M (N.comap e.toMonoidHom))
    {c : ResidualChain Γ} {L : ℝ} (h : HasLimit M c L) (hc : c.IsPChain p) :
    HasLimit M' (c.comap e.symm.toMonoidHom e.symm.injective) (s * L) ∧
      (c.comap e.symm.toMonoidHom e.symm.injective).IsPChain p := by
  have scale (n : ℕ) : normalizedNullity M' ((c.comap e.symm.toMonoidHom e.symm.injective).term n) =
      s * normalizedNullity M (c.term n) := by
    have back : ((c.comap e.symm.toMonoidHom e.symm.injective).term n).comap e.toMonoidHom =
        c.term n :=
      Subgroup.ext fun g => by simp [ResidualChain.comap]
    rw [normalizedNullity, same,
      ← Subgroup.index_comap_of_surjective _ (f := e.toMonoidHom) e.surjective]
    simp only [back, Nat.cast_mul, mul_div_assoc, normalizedNullity]
  exact ⟨(h.const_mul (s : ℝ)).congr fun n => (scale n).symm, fun n => (hc n).comap _⟩

theorem exists_counterexample_six (p : ℕ) [Fact p.Prime] :
    ∃ (r a b : ℕ) (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r)))),
      IsCounterexample p M ∧ ∃ (c : ResidualChain (FreeGroup (Fin r))) (L : ℝ),
        HasLimit M c L ∧ c.IsPChain p ∧ 6 ≤ L := by
  let S := Setting.ofPrime p
  have : CharP (ZMod p) S.p := ZMod.charP p
  obtain ⟨e⟩ := S.nonempty_mulEquiv_freeGroup
  let basis := Module.finBasis (ZMod S.p) S.F
  obtain ⟨r, a, b, M, e', same⟩ : ∃ (r a b : ℕ)
      (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r))))
      (e' : S.H ≃* FreeGroup (Fin r)), ∀ (N : Subgroup (FreeGroup (Fin r))) [N.Normal]
        [N.FiniteIndex], nullity M N =
          Module.finrank (ZMod S.p) S.F * nullity S.M (N.comap e'.toMonoidHom) :=
    ⟨_, _, _, _, e, fun N _ _ =>
      (nullity_transport (inCoordinates basis S.M) (ZMod.castHom dvd_rfl (ZMod p)) e
        (Fintype.equivFin _).symm (Fintype.equivFin _).symm N).trans
        (nullity_inCoordinates basis S.M _)⟩
  have hs : Module.finrank (ZMod S.p) S.F = 6 := GaloisField.finrank p (by norm_num)
  obtain ⟨L, hL, large⟩ := S.large_limit
  obtain ⟨h1, h2⟩ := scaled_hasLimit (p := p) e' same hL S.isPChain_congruenceChain
  refine ⟨r, a, b, M, S.isCounterexample.of_nullity_eq e' (by rw [hs]; norm_num) same, _, _,
    h1, h2, ?_⟩
  rw [hs]
  push_cast
  linarith

theorem application_core (p : ℕ) [Fact p.Prime] {r a b : ℕ}
    {M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r)))}
    (hM : IsCounterexample p M) (c : ResidualChain (FreeGroup (Fin r))) (L₀ : ℝ)
    (hc : HasLimit M c L₀) (hcp : c.IsPChain p) (C : ℝ) :
    ∃ (X : PrecubicalSet) (v : X.cube 0), X.IsSpecial ∧ X.IsCompact ∧ X.IsConnected ∧
      X.HasDimension 5 ∧ ∃ (G : Type) (_ : Group G), Nonempty (G ≃* X.FundamentalGroup v) ∧
      (∃ c c' : ℕ → Subgroup G, IsResidualChain c ∧ IsResidualChain c' ∧ (∀ j, c' j ≤ c j) ∧
        (∀ j, ∃ e, (c j).index = p ^ e) ∧ (∀ j, ∃ e, (c' j).index = p ^ e) ∧
        ∃ (K : ℕ) (χ : ℤ), 1 ≤ K ∧ C ≤ K ∧ 0 ≤ χ ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c j) 4 : ℝ) / (c j).index) atTop
            (𝓝 (K * L₀)) ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c' j) 4 : ℝ) / (c' j).index) atTop (𝓝 0) ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c j) 3 : ℝ) / (c j).index) atTop
            (𝓝 (K * (L₀ + χ))) ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c' j) 3 : ℝ) / (c' j).index) atTop
            (𝓝 (K * χ))) ∧
      ∀ ε > 0, ∃ (c : ℕ → Subgroup G) (L : ℝ), IsResidualChain c ∧
        (∀ j, ∃ e, (c j).index = p ^ e) ∧ 0 < L ∧ L < ε ∧
        Tendsto (fun j => (groupBetti (ZMod p) (c j) 4 : ℝ) / (c j).index) atTop (𝓝 L) := by
  obtain ⟨hb, hr⟩ := nonempty_of_isCounterexample hM
  obtain ⟨-, ⟨c', hc', hc'p⟩, hsmall⟩ := hM
  obtain ⟨V, _, _, Lc, hLc, hfree, horb, hloc, hdim, χ, hβ⟩ := exists_realisation (p := p) M
  obtain ⟨S, hS1, hS⟩ := specialRealisation r V Lc hLc hfree horb hloc
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨j₀, hj₀, hjC⟩ : ∃ j₀, (∀ s ∈ S, s ∉ c.term j₀) ∧ C ≤ ((c.term j₀).index : ℝ) := by
    have h1 := (Filter.eventually_all_finset S).2 fun s _ => c.eventually_eq_one s
    have h2 := (tendsto_natCast_atTop_atTop.comp c.tendsto_index).eventually_ge_atTop C
    obtain ⟨j₀, hj, hjC⟩ := (h1.and h2).exists
    exact ⟨j₀, fun s hs hmem => hS1 (hj s hs hmem ▸ hs), hjC⟩
  let Γ' := c.term j₀
  have : Γ'.Normal := c.normal j₀
  have : Γ'.FiniteIndex := c.finiteIndex j₀
  obtain ⟨⟨X, v, -, hcpt, hconn, hdimX, ⟨e⟩, hspec⟩, -, hlift, hformula⟩ := hS Γ'
  have key := tendsto_of_lift M hLc χ hβ Γ' hformula
  have hK : (0 : ℝ) < Γ'.index := Nat.cast_pos.2 Subgroup.index_pos
  let Λ : ℕ → Subgroup (FreeGroup (Fin r)) := fun j => c.term (j₀ + j)
  let Λ' : ℕ → Subgroup (FreeGroup (Fin r)) := fun j => c.term (j₀ + j) ⊓ c'.term (j₀ + j)
  have hΛle : ∀ j, Λ j ≤ Γ' := fun j => c.antitone (Nat.le_add_right j₀ j)
  have hΛ'le : ∀ j, Λ' j ≤ Λ j := fun j => inf_le_left
  have hΛres : IsResidualChain Λ :=
    ⟨fun j => c.normal (j₀ + j), fun j => c.finiteIndex (j₀ + j),
      fun i j h => c.antitone (Nat.add_le_add_left h j₀),
      le_bot_iff.1 ((iInf_mono fun n => c.antitone (Nat.le_add_left n j₀)).trans
        c.iInf_eq_bot.le)⟩
  have hΛ'res : IsResidualChain Λ' :=
    ⟨fun j => show (c.term (j₀ + j) ⊓ c'.term (j₀ + j)).Normal from inferInstance,
      fun j => show (c.term (j₀ + j) ⊓ c'.term (j₀ + j)).FiniteIndex from inferInstance,
      fun i j h => inf_le_inf (c.antitone (Nat.add_le_add_left h j₀))
        (c'.antitone (Nat.add_le_add_left h j₀)),
      le_bot_iff.1 ((iInf_mono fun j => hΛ'le j).trans hΛres.2.2.2.le)⟩
  have hΛp : ∀ j, ∃ e, (Λ j).index = p ^ e := fun j => hcp (j₀ + j)
  have hΛ'p : ∀ j, ∃ e, (Λ' j).index = p ^ e := fun j => (hcp (j₀ + j)).inf (hc'p (j₀ + j))
  obtain ⟨U, hUres, hUcomap, hUp⟩ := hlift p Fact.out Λ hΛres hΛle hΛp
  obtain ⟨U', hU'res, hU'comap, hU'p⟩ :=
    hlift p Fact.out Λ' hΛ'res (fun j => (hΛ'le j).trans (hΛle j)) hΛ'p
  let W := fun j => U j ⊓ U' j
  have hWres : IsResidualChain W :=
    ⟨fun j => have := hUres.1 j; have := hU'res.1 j
        show (U j ⊓ U' j).Normal from inferInstance,
      fun j => have := hUres.2.1 j; have := hU'res.2.1 j
        show (U j ⊓ U' j).FiniteIndex from inferInstance,
      fun i j h => inf_le_inf (hUres.2.2.1 h) (hU'res.2.2.1 h),
      le_bot_iff.1 ((iInf_mono fun j => inf_le_left).trans hUres.2.2.2.le)⟩
  have hWp : ∀ j, ∃ e, (W j).index = p ^ e := fun j => by
    have := hUres.1 j
    have := hU'res.1 j
    exact HasPowerIndex.inf (p := p) (hUp j) (hU'p j)
  have hWcomap : ∀ j, (W j).comap SemidirectProduct.inr = (Λ' j).subgroupOf Γ' := fun j => by
    ext x
    have h1 := SetLike.ext_iff.1 (hUcomap j) x
    have h2 := SetLike.ext_iff.1 (hU'comap j) x
    simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf] at h1 h2 ⊢
    rw [Subgroup.mem_inf, h1, h2]
    exact ⟨fun h => h.2, fun h => ⟨hΛ'le j h, h⟩⟩
  have hνΛ : Tendsto (fun j => normalizedNullity M (c.term (j₀ + j))) atTop (𝓝 L₀) :=
    hc.comp (tendsto_atTop_atTop_of_monotone (fun i j h => Nat.add_le_add_left h j₀)
      fun b => ⟨b, Nat.le_add_left b j₀⟩)
  have hνΛ' : Tendsto (fun j => normalizedNullity M (c.term (j₀ + j) ⊓ c'.term (j₀ + j))) atTop
      (𝓝 0) := by
    have hc'' : Tendsto (fun j => normalizedNullity M (c'.term (j₀ + j))) atTop (𝓝 0) :=
      hc'.comp (tendsto_atTop_atTop_of_monotone (fun i j h => Nat.add_le_add_left h j₀)
        fun b => ⟨b, Nat.le_add_left b j₀⟩)
    refine squeeze_zero (fun j => normalizedNullity_nonneg _ _) (fun j => ?_) hc''
    have := hΛ'res.1 j
    have := hΛ'res.2.1 j
    exact normalizedNullity_le_of_hasPowerIndex M inf_le_right (hΛ'p j)
  obtain ⟨hU4, hU3⟩ := key U Λ hΛres.1 hUres hΛres hΛle hUcomap L₀ hνΛ
  obtain ⟨hW4, hW3⟩ := key W Λ' hΛ'res.1 hWres hΛ'res (fun j => (hΛ'le j).trans (hΛle j))
    hWcomap 0 hνΛ'
  rw [mul_zero] at hW4
  rw [zero_add] at hW3
  have hχ : 0 ≤ χ := by
    have h0 : (0 : ℝ) ≤ Γ'.index * χ :=
      ge_of_tendsto' hW3 fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast (mul_nonneg_iff_of_pos_left hK).1 h0
  refine ⟨X, v, hspec hj₀, hcpt, hconn, hdimX hr 3 hdim, _, inferInstance, ⟨e⟩,
    ⟨U, W, hUres, hWres, fun j => inf_le_left, hUp, hWp, Γ'.index, χ,
      (Subgroup.index_pos : 0 < Γ'.index), hjC, hχ, hU4, hW4, hU3, hW3⟩, fun ε hε => ?_⟩
  obtain ⟨c'', L'', h'', hp'', hpos, hlt⟩ := hsmall (ε / Γ'.index) (div_pos hε hK)
  have h''t : Tendsto (fun j => normalizedNullity M (c''.term j)) atTop (𝓝 L'') := h''
  let Ξ : ℕ → Subgroup (FreeGroup (Fin r)) := fun j => c''.term j ⊓ Γ'
  have hΞres : IsResidualChain Ξ :=
    ⟨fun j => show (c''.term j ⊓ Γ').Normal from inferInstance,
      fun j => show (c''.term j ⊓ Γ').FiniteIndex from inferInstance,
      fun i j h => inf_le_inf_right Γ' (c''.antitone h),
      le_bot_iff.1 ((iInf_mono fun j => inf_le_left).trans c''.iInf_eq_bot.le)⟩
  have hΞn : ∀ j, (Ξ j).Normal := hΞres.1
  have hΞp : ∀ j, HasPowerIndex p (Ξ j) := fun j => (hp'' j).inf (hcp j₀)
  have hanti : Antitone fun j => normalizedNullity M (Ξ j) := fun i j h => by
    have := hΞres.2.1 j
    exact normalizedNullity_le_of_hasPowerIndex M (hΞres.2.2.1 h) (hΞp j)
  obtain ⟨ν₀, hν⟩ : ∃ ν₀, Tendsto (fun j => normalizedNullity M (Ξ j)) atTop (𝓝 ν₀) :=
    ⟨_, tendsto_atTop_ciInf hanti ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact normalizedNullity_nonneg M _⟩⟩
  have hup : ∀ j, normalizedNullity M (Ξ j) ≤ normalizedNullity M (c''.term j) := fun j => by
    have := hΞres.2.1 j
    exact normalizedNullity_le_of_hasPowerIndex M inf_le_left (hΞp j)
  have hlow : ∀ j, normalizedNullity M (c''.term j) / Γ'.index ≤ normalizedNullity M (Ξ j) :=
    fun j => by
      have := hΞres.2.1 j
      have hnull : nullity M (c''.term j) ≤ nullity M (Ξ j) :=
        nullity_mono M (c''.term j) inf_le_left
      have hidx : (Ξ j).index ≤ (c''.term j).index * Γ'.index :=
        (Subgroup.index_inf_le : (c''.term j ⊓ Γ').index ≤ _)
      rw [normalizedNullity, normalizedNullity, div_div,
        div_le_div_iff₀ (mul_pos (Lueck.index_cast_pos _) hK) (Lueck.index_cast_pos _)]
      exact_mod_cast Nat.mul_le_mul hnull hidx
  have hν0up : ν₀ ≤ L'' := le_of_tendsto_of_tendsto' hν h''t hup
  have hν0low : L'' / Γ'.index ≤ ν₀ := le_of_tendsto_of_tendsto' (h''t.div_const _) hν hlow
  have hν0pos : 0 < ν₀ := lt_of_lt_of_le (div_pos hpos hK) hν0low
  obtain ⟨Y, hYres, hYcomap, hYp⟩ := hlift p Fact.out Ξ hΞres (fun j => inf_le_right) hΞp
  obtain ⟨hY4, -⟩ := key Y Ξ hΞn hYres hΞres (fun j => inf_le_right) hYcomap ν₀ hν
  refine ⟨Y, Γ'.index * ν₀, hYres, hYp, mul_pos hK hν0pos, ?_, hY4⟩
  calc (Γ'.index : ℝ) * ν₀ ≤ Γ'.index * L'' := mul_le_mul_of_nonneg_left hν0up hK.le
    _ < Γ'.index * (ε / Γ'.index) := mul_lt_mul_of_pos_left hlt hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

theorem cor_application (p : ℕ) [Fact p.Prime] :
    ∃ (X : PrecubicalSet) (v : X.cube 0), X.IsSpecial ∧ X.IsCompact ∧ X.IsConnected ∧
      X.HasDimension 5 ∧ ∃ (G : Type) (_ : Group G), Nonempty (G ≃* X.FundamentalGroup v) ∧
      (∃ c c' : ℕ → Subgroup G, IsResidualChain c ∧ IsResidualChain c' ∧ (∀ j, c' j ≤ c j) ∧
        (∀ j, ∃ e, (c j).index = p ^ e) ∧ (∀ j, ∃ e, (c' j).index = p ^ e) ∧
        ∃ (K : ℕ) (L₀ : ℝ) (χ : ℤ), 1 ≤ K ∧ 6 ≤ L₀ ∧ 0 ≤ χ ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c j) 4 : ℝ) / (c j).index) atTop
            (𝓝 (K * L₀)) ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c' j) 4 : ℝ) / (c' j).index) atTop (𝓝 0) ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c j) 3 : ℝ) / (c j).index) atTop
            (𝓝 (K * (L₀ + χ))) ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c' j) 3 : ℝ) / (c' j).index) atTop
            (𝓝 (K * χ)) ∧
          1 ≤ (K : ℝ) * L₀ ∧ 6 * (K : ℝ) ≤ K * L₀ ∧
          (K : ℝ) * (L₀ + χ) - K * χ = K * L₀ - 0) ∧
      (∀ ε > 0, ∃ (c : ℕ → Subgroup G) (L : ℝ), IsResidualChain c ∧
        (∀ j, ∃ e, (c j).index = p ^ e) ∧ 0 < L ∧ L < ε ∧
        Tendsto (fun j => (groupBetti (ZMod p) (c j) 4 : ℝ) / (c j).index) atTop (𝓝 L)) ∧
      ∃ (c : ℕ → Subgroup G) (L : ℝ), IsResidualChain c ∧
        (∀ j, ∃ e, (c j).index = p ^ e) ∧ 0 < L ∧ (∀ n : ℤ, (n : ℝ) ≠ L) ∧
        Tendsto (fun j => (groupBetti (ZMod p) (c j) 4 : ℝ) / (c j).index) atTop (𝓝 L) := by
  obtain ⟨r, a, b, M, hM, c₁, L₀, h₁, hp₁, h6⟩ := exists_counterexample_six p
  obtain ⟨X, v, h1, h2, h3, h4, G, _, he, ⟨c, c', hc, hc', hle, hp, hp', K, χ, hK, -, hχ,
    t1, t2, t3, t4⟩, hsmall⟩ := application_core p hM c₁ L₀ h₁ hp₁ 0
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨X, v, h1, h2, h3, h4, G, inferInstance, he, ⟨c, c', hc, hc', hle, hp, hp', K, L₀, χ,
    hK, h6, hχ, t1, t2, t3, t4, by nlinarith, by nlinarith, by ring⟩, hsmall, ?_⟩
  obtain ⟨c₂, L, hc₂, hp₂, hpos, hlt, hL⟩ := hsmall 1 one_pos
  refine ⟨c₂, L, hc₂, hp₂, hpos, fun n hn => ?_, hL⟩
  have hn0 : (0 : ℝ) < n := by rw [hn]; exact hpos
  have hn1 : (n : ℝ) < 1 := by rw [hn]; exact hlt
  have h0' : (0 : ℤ) < n := by exact_mod_cast hn0
  have h1' : n < 1 := by exact_mod_cast hn1
  omega

theorem cor_application_large (p : ℕ) [Fact p.Prime] (C : ℝ) :
    ∃ (X : PrecubicalSet) (v : X.cube 0), X.IsSpecial ∧ X.IsCompact ∧ X.IsConnected ∧
      X.HasDimension 5 ∧ ∃ (G : Type) (_ : Group G), Nonempty (G ≃* X.FundamentalGroup v) ∧
      ∃ c c' : ℕ → Subgroup G, IsResidualChain c ∧ IsResidualChain c' ∧ (∀ j, c' j ≤ c j) ∧
        (∀ j, ∃ e, (c j).index = p ^ e) ∧ (∀ j, ∃ e, (c' j).index = p ^ e) ∧
        ∃ (K : ℕ) (L₀ : ℝ) (χ : ℤ), 1 ≤ K ∧ 1 ≤ L₀ ∧ 0 ≤ χ ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c j) 4 : ℝ) / (c j).index) atTop
            (𝓝 (K * L₀)) ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c' j) 4 : ℝ) / (c' j).index) atTop (𝓝 0) ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c j) 3 : ℝ) / (c j).index) atTop
            (𝓝 (K * (L₀ + χ))) ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c' j) 3 : ℝ) / (c' j).index) atTop
            (𝓝 (K * χ)) ∧
          C ≤ (K : ℝ) * L₀ := by
  obtain ⟨r, a, b, M, hM, c₁, L₀, h₁, hp₁, h6⟩ := exists_counterexample_six p
  obtain ⟨X, v, h1, h2, h3, h4, G, _, he, ⟨c, c', hc, hc', hle, hp, hp', K, χ, hK, hC, hχ,
    t1, t2, t3, t4⟩, -⟩ := application_core p hM c₁ L₀ h₁ hp₁ C
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  refine ⟨X, v, h1, h2, h3, h4, G, inferInstance, he, c, c', hc, hc', hle, hp, hp', K, L₀, χ,
    hK, by linarith, hχ, t1, t2, t3, t4, ?_⟩
  nlinarith

end

end P0037
