module

public import P0009Chain.Theorems

@[expose] public section

namespace P0009Chain

open Matrix B0085 B0085.Statements B0031.Statements B0048.Statements Filter
open scoped ComplexOrder Kronecker Topology

theorem overlap_smul_of_entropy (n : ℕ) (K : Matrix (Fin n → Word) (Fin n → Word) ℂ)
    (hK : K.PosSemidef) (htr : K.trace.re ≤ 1)
    (hAB : ((n * conditionalRate : ℝ) : EReal) ≤
      condMinEntropy ((marginal cutAB K).submatrix (pairEquiv n) (pairEquiv n)))
    (hAC : ((n * conditionalRate : ℝ) : EReal) ≤
      condMinEntropy ((marginal cutAC K).submatrix (pairEquiv n) (pairEquiv n)))
    (η : ℝ) (hη : 0 < η) :
    Real.exp (-η) * (star (statePow n) ⬝ᵥ (K *ᵥ statePow n)).im = 0 ∧
      0 ≤ Real.exp (-η) * (star (statePow n) ⬝ᵥ (K *ᵥ statePow n)).re ∧
      Real.exp (-η) * (star (statePow n) ⬝ᵥ (K *ᵥ statePow n)).re ≤
        Real.exp (-(n : ℝ) / 2000000) := by
  obtain ⟨μ, hμ, hμtr, hμpos⟩ := mem_minEntropyFeasible_of_le_condMinEntropy hAB hη
  obtain ⟨μ', hμ', hμ'tr, hμ'pos⟩ := mem_minEntropyFeasible_of_le_condMinEntropy hAC hη
  have he := Real.exp_pos (-η)
  have e : ∀ M : Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ,
      ∀ ν : Matrix (Bits n) (Bits n) ℂ,
      Real.exp (-η) • (Real.exp (-(n * conditionalRate - η)) •
        (ν ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) - M) =
      Real.exp (-(n * conditionalRate)) • (ν ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) -
        Real.exp (-η) • M := by
    intro M ν
    rw [smul_sub, smul_smul, ← Real.exp_add,
      show -η + -(n * conditionalRate - η) = -(n * conditionalRate) by ring]
  have hKs : (Real.exp (-η) • K).PosSemidef := hK.smul he.le
  have hKstr : (Real.exp (-η) • K).trace.re ≤ 1 := by
    rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    have h1 : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [re_trace_nonneg hK]
  have h1 : (Real.exp (-(n * conditionalRate)) • tensorOne μ -
      marginal cutAB (Real.exp (-η) • K)).PosSemidef := by
    rw [B0048.marginal_smul, tensorOne_eq]
    have h := (posSemidef_submatrix_equiv (pairEquiv n).symm).mpr (hμpos.smul he.le)
    rw [e] at h
    convert h using 1
    ext x y
    simp [Matrix.submatrix_apply]
  have h2 : (Real.exp (-(n * conditionalRate)) • tensorOne μ' -
      marginal cutAC (Real.exp (-η) • K)).PosSemidef := by
    rw [B0048.marginal_smul, tensorOne_eq]
    have h := (posSemidef_submatrix_equiv (pairEquiv n).symm).mpr (hμ'pos.smul he.le)
    rw [e] at h
    convert h using 1
    ext x y
    simp [Matrix.submatrix_apply]
  have h3 := B0048.no_conditional_smoothing n (Real.exp (-η) • K) μ μ' hKs hKstr hμ hμtr hμ'
    hμ'tr h1 h2
  rw [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul] at h3
  exact h3

theorem cor_cond_rate_four (n : ℕ) (K : Matrix (Fin n → Word) (Fin n → Word) ℂ)
    (hK : K.PosSemidef) (htr : K.trace.re ≤ 1)
    (hAB : ((n * conditionalRate : ℝ) : EReal) ≤
      condMinEntropy ((marginal cutAB K).submatrix (pairEquiv n) (pairEquiv n)))
    (hAC : ((n * conditionalRate : ℝ) : EReal) ≤
      condMinEntropy ((marginal cutAC K).submatrix (pairEquiv n) (pairEquiv n))) :
    (star (statePow n) ⬝ᵥ (K *ᵥ statePow n)).im = 0 ∧
      0 ≤ (star (statePow n) ⬝ᵥ (K *ᵥ statePow n)).re ∧
      (star (statePow n) ⬝ᵥ (K *ᵥ statePow n)).re ≤ Real.exp (-(n : ℝ) / 2000000) := by
  set x := (star (statePow n) ⬝ᵥ (K *ᵥ statePow n)).re
  have key := overlap_smul_of_entropy n K hK htr hAB hAC
  obtain ⟨hi, hr, -⟩ := key 1 one_pos
  have he1 := Real.exp_pos (-1)
  refine ⟨?_, ?_, ?_⟩
  · rcases mul_eq_zero.mp hi with h | h
    · exact absurd h he1.ne'
    · exact h
  · by_contra hcon
    have hneg := not_le.mp hcon
    nlinarith
  · by_contra hcon
    have hcon' := not_le.mp hcon
    have hE := Real.exp_pos (-(n : ℝ) / 2000000)
    have hxpos : 0 < x := hE.trans hcon'
    set E := Real.exp (-(n : ℝ) / 2000000)
    set η := (x - E) / (2 * x) with hη
    have hη0 : 0 < η := div_pos (by linarith) (by linarith)
    have h1 := (key η hη0).2.2
    have h2 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
    have h3 := le_trans (mul_le_mul_of_nonneg_right h2 hxpos.le) h1
    have hηx : η * x = (x - E) / 2 := by
      rw [hη, div_mul_eq_mul_div, mul_div_mul_right _ _ hxpos.ne']
    have h4 : (1 - η) * x = x - η * x := by ring
    linarith

theorem cor_incomparable_subnormalized (κ : Type) [Fintype κ] [DecidableEq κ] (normalized : Bool)
    (S T : Finset κ) (hST : ¬ S ⊆ T) (hTS : ¬ T ⊆ S) (ε γ L : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hγ : γ < 1) :
    ∃ (d : κ → ℕ) (dE : ℕ) (ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ),
      ρ.PosSemidef ∧ ρ.trace.re = 1 ∧
      ∀ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ, σ.PosSemidef → σ.trace.re ≤ 1 →
        purifiedDistance ρ σ ≤ γ →
        ¬ (smoothMinEntropy normalized ε (marginalOn S ρ) - (L : EReal) ≤
            condMinEntropy (marginalOn S σ) ∧
          smoothMinEntropy normalized ε (marginalOn T ρ) - (L : EReal) ≤
            condMinEntropy (marginalOn T σ)) := by
  obtain ⟨b₀, hb₁, hb₂⟩ := Finset.not_subset.mp hST
  obtain ⟨c₀, hc₂, hc₁⟩ := Finset.not_subset.mp hTS
  have hbc : b₀ ≠ c₀ := fun h => hc₁ (h ▸ hb₁)
  set g := max γ 0
  have hg1 : g < 1 := max_lt hγ one_pos
  have hg0 : 0 ≤ g := le_max_right _ _
  have hg2 : 0 < 1 - g ^ 2 := by nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max (2000000 * Real.log 3 ^ 2 * Real.log (2 / ε ^ 2))
    (2000 * (L + if normalized then Real.log 2 else 0)))
    (2000000 * Real.log (1 / (1 - g ^ 2))))
  have hn1 : 2000000 * Real.log 3 ^ 2 * Real.log (2 / ε ^ 2) ≤ n :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hn.le
  have hn2 : 2000 * (L + if normalized then Real.log 2 else 0) ≤ n :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hn.le
  have hn3 : 2000000 * Real.log (1 / (1 - g ^ 2)) < n := (le_max_right _ _).trans_lt hn
  have hexp : Real.exp (-(n : ℝ) / 2000000) < 1 - g ^ 2 := by
    rw [← Real.exp_log hg2]
    apply Real.exp_lt_exp.mpr
    have e : Real.log (1 - g ^ 2) = -Real.log (1 / (1 - g ^ 2)) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [e]
    linarith
  have hρpsd : ((rhoPow n).submatrix (embedEquiv (n := n) hbc) (embedEquiv hbc)).PosSemidef :=
    (posSemidef_submatrix_equiv _).mpr (posSemidef_rhoPow n)
  have hρ1 : ((rhoPow n).submatrix (embedEquiv (n := n) hbc) (embedEquiv hbc)).trace.re = 1 := by
    rw [trace_submatrix_equiv]
    exact trace_rhoPow n
  refine ⟨embedDim (2 ^ n) b₀ c₀, 2 ^ n, _, hρpsd, hρ1, ?_⟩
  rintro σ hσ hσ1 hP ⟨hAB, hAC⟩
  have hσσ : (σ.submatrix (embedEquiv (n := n) hbc).symm (embedEquiv hbc).symm).submatrix
      (embedEquiv hbc) (embedEquiv hbc) = σ := by
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have hσ' : (σ.submatrix (embedEquiv (n := n) hbc).symm (embedEquiv hbc).symm).PosSemidef :=
    (posSemidef_submatrix_equiv _).mpr hσ
  have hσ'1 : (σ.submatrix (embedEquiv (n := n) hbc).symm (embedEquiv hbc).symm).trace.re ≤ 1 := by
    rw [trace_submatrix_equiv]
    exact hσ1
  rw [marginalOn_embed_left hbc hb₁ hc₁, ← hσσ, marginalOn_embed_left hbc hb₁ hc₁,
    smoothMinEntropy_submatrix _ _ (posSemidef_marginalAB_rhoPow n),
    condMinEntropy_submatrix] at hAB
  have hACpsd : (marginalAC (rhoPow n)).PosSemidef := by
    rw [marginalAC_rhoPow_eq]
    exact posSemidef_marginalAB_rhoPow n
  rw [marginalOn_embed_right hbc hc₂ hb₂, ← hσσ, marginalOn_embed_right hbc hc₂ hb₂,
    smoothMinEntropy_submatrix _ _ hACpsd, condMinEntropy_submatrix] at hAC
  have hF := fidelity_bound_of_smoothed normalized ε L n hε0 hε1 hn1 hn2 _ hσ' hσ'1 hAB hAC
  have hP' : purifiedDistance (rhoPow n)
      (σ.submatrix (embedEquiv (n := n) hbc).symm (embedEquiv hbc).symm) ≤ γ := by
    rw [← purifiedDistance_submatrix (embedEquiv hbc) (posSemidef_rhoPow n) hσ', hσσ]
    exact hP
  have hlow : Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ purifiedDistance (rhoPow n)
      (σ.submatrix (embedEquiv (n := n) hbc).symm (embedEquiv hbc).symm) := by
    rw [purifiedDistance_eq_of_trace (trace_rhoPow n)]
    apply Real.sqrt_le_sqrt
    have h1 := pow_le_pow_left₀ (fidelity_nonneg (posSemidef_rhoPow n) hσ') hF 2
    rw [exp_quarter_sq] at h1
    linarith
  have hgl : g < Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) := by
    rw [← Real.sqrt_sq hg0]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hγg : γ ≤ g := le_max_left _ _
  linarith

noncomputable def binaryCondMinEntropy {E X : Type} [Fintype E] [DecidableEq E] [Fintype X]
    [DecidableEq X] (M : Matrix (E × X) (E × X) ℂ) : EReal :=
  sSup ((fun l : ℝ => (l : EReal)) '' {l : ℝ | ∃ μ : Matrix E E ℂ, μ.PosSemidef ∧
    μ.trace.re = 1 ∧ ((2 : ℝ) ^ (-l) • (μ ⊗ₖ (1 : Matrix X X ℂ)) - M).PosSemidef})

noncomputable def binarySmoothMinEntropy {E X : Type} [Fintype E] [DecidableEq E] [Fintype X]
    [DecidableEq X] (ε : ℝ) (M : Matrix (E × X) (E × X) ℂ) : EReal :=
  sSup {h : EReal | ∃ M', SmoothingBall true ε M M' ∧ h = binaryCondMinEntropy M'}

noncomputable def scaleEReal (c : ℝ) (hc : 0 < c) : EReal ≃o EReal :=
  ((OrderIso.mulLeft₀ c hc).withTopCongr).withBotCongr

theorem scaleEReal_coe (c : ℝ) (hc : 0 < c) (r : ℝ) :
    scaleEReal c hc (r : EReal) = ((c * r : ℝ) : EReal) :=
  rfl

theorem scaleEReal_sub (c : ℝ) (hc : 0 < c) (a : EReal) (h : ℝ) :
    scaleEReal c hc (a - (h : EReal)) = scaleEReal c hc a - ((c * h : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot => rw [EReal.bot_sub, OrderIso.map_bot, EReal.bot_sub]
  | top => rw [EReal.top_sub_coe, OrderIso.map_top, EReal.top_sub_coe]
  | coe x => rw [← EReal.coe_sub, scaleEReal_coe, scaleEReal_coe, ← EReal.coe_sub, mul_sub]

theorem mem_minEntropyFeasible_iff_normalized {E X : Type} [Fintype E] [DecidableEq E]
    [Nonempty E] [Fintype X] [DecidableEq X] (M : Matrix (E × X) (E × X) ℂ) (l : ℝ) :
    l ∈ minEntropyFeasible M ↔ ∃ μ : Matrix E E ℂ, μ.PosSemidef ∧ μ.trace.re = 1 ∧
      (Real.exp (-l) • (μ ⊗ₖ (1 : Matrix X X ℂ)) - M).PosSemidef := by
  constructor
  · rintro ⟨μ, hμ, htr, hM⟩
    have hN : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
    set c := (1 - μ.trace.re) / Fintype.card E with hc
    have hc0 : 0 ≤ c := div_nonneg (by linarith) hN.le
    refine ⟨μ + c • (1 : Matrix E E ℂ), hμ.add (PosSemidef.one.smul hc0), ?_, ?_⟩
    · rw [trace_add, trace_smul, trace_one, Complex.add_re, Complex.real_smul,
        Complex.re_ofReal_mul, Complex.natCast_re, hc, div_mul_cancel₀ _ hN.ne']
      ring
    · have hone : (1 : Matrix E E ℂ).PosSemidef := PosSemidef.one
      have h2 := hM.add ((posSemidef_kronecker_one (X := X) hone).smul
        (mul_nonneg (Real.exp_pos (-l)).le hc0))
      convert h2 using 1
      rw [add_kronecker, smul_kronecker, smul_add, smul_smul]
      abel
  · rintro ⟨μ, hμ, htr, hM⟩
    exact ⟨μ, hμ, htr.le, hM⟩

theorem binaryCondMinEntropy_scale {E X : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype X] [DecidableEq X] (M : Matrix (E × X) (E × X) ℂ) :
    scaleEReal (Real.log 2) (Real.log_pos one_lt_two) (binaryCondMinEntropy M) =
      condMinEntropy M := by
  have hl := Real.log_pos (one_lt_two : (1 : ℝ) < 2)
  have h2 : ∀ l : ℝ, (2 : ℝ) ^ (-l) = Real.exp (-(Real.log 2 * l)) := fun l => by
    rw [Real.rpow_def_of_pos two_pos, mul_neg]
  rw [binaryCondMinEntropy, OrderIso.map_sSup, ← sSup_image, Set.image_image, condMinEntropy_eq]
  congr 1
  ext h
  simp only [Set.mem_image, scaleEReal_coe]
  constructor
  · rintro ⟨l, ⟨μ, hμ, htr, hM⟩, rfl⟩
    refine ⟨Real.log 2 * l, (mem_minEntropyFeasible_iff_normalized M _).mpr ⟨μ, hμ, htr, ?_⟩, rfl⟩
    rw [← h2]
    exact hM
  · rintro ⟨l, hlM, rfl⟩
    obtain ⟨μ, hμ, htr, hM⟩ := (mem_minEntropyFeasible_iff_normalized M l).mp hlM
    refine ⟨l / Real.log 2, ⟨μ, hμ, htr, ?_⟩, ?_⟩
    · rw [h2, mul_div_cancel₀ _ hl.ne']
      exact hM
    · rw [mul_div_cancel₀ _ hl.ne']

theorem binarySmoothMinEntropy_scale {E X : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype X] [DecidableEq X] (ε : ℝ) (M : Matrix (E × X) (E × X) ℂ) :
    scaleEReal (Real.log 2) (Real.log_pos one_lt_two) (binarySmoothMinEntropy ε M) =
      smoothMinEntropy true ε M := by
  rw [binarySmoothMinEntropy, OrderIso.map_sSup, ← sSup_image, smoothMinEntropy]
  congr 1
  ext h
  constructor
  · rintro ⟨_, ⟨M', hM', rfl⟩, rfl⟩
    exact ⟨M', hM', binaryCondMinEntropy_scale M'⟩
  · rintro ⟨M', hM', rfl⟩
    exact ⟨_, ⟨M', hM', rfl⟩, binaryCondMinEntropy_scale M'⟩

theorem cor_binary_requirement {E X : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype X] [DecidableEq X] (ε h : ℝ) (ρ σ : Matrix (E × X) (E × X) ℂ) :
    binarySmoothMinEntropy ε ρ - (h : EReal) ≤ binaryCondMinEntropy σ ↔
      smoothMinEntropy true ε ρ - ((h * Real.log 2 : ℝ) : EReal) ≤ condMinEntropy σ := by
  rw [← (scaleEReal (Real.log 2) (Real.log_pos one_lt_two)).le_iff_le, scaleEReal_sub,
    binarySmoothMinEntropy_scale, binaryCondMinEntropy_scale, mul_comm (Real.log 2) h]

theorem exists_antitone_enum (κ : Type) (F : Finset (Finset κ))
    (hF : IsChain (· ⊆ ·) (F : Set (Finset κ))) :
    ∃ S : Fin F.card → Finset κ, Antitone S ∧ (∀ j, S j ∈ F) ∧ ∀ T ∈ F, ∃ j, S j = T := by
  have hcomp : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A := by
    intro A hA B hB
    by_cases h : A = B
    · subst h
      exact Or.inl (Finset.Subset.refl A)
    · exact hF (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hB) h
  have heq : ∀ A ∈ F, ∀ B ∈ F, A.card = B.card → A = B := by
    intro A hA B hB hc
    rcases hcomp A hA B hB with h | h
    · exact Finset.eq_of_subset_of_card_le h hc.ge
    · exact (Finset.eq_of_subset_of_card_le h hc.le).symm
  have hinj : Set.InjOn Finset.card (F : Set (Finset κ)) := fun A hA B hB hc => heq A hA B hB hc
  have hcard : (F.image Finset.card).card = F.card := Finset.card_image_of_injOn hinj
  set e := (F.image Finset.card).orderEmbOfFin hcard
  have hmem : ∀ j : Fin F.card, ∃ T ∈ F, T.card = e j.rev := fun j =>
    Finset.mem_image.mp ((F.image Finset.card).orderEmbOfFin_mem hcard j.rev)
  choose S hSF hScard using hmem
  refine ⟨S, fun i j hij => ?_, hSF, fun T hT => ?_⟩
  · have hle : (S j).card ≤ (S i).card := by
      rw [hScard, hScard]
      exact e.monotone (Fin.rev_le_rev.mpr hij)
    rcases hcomp (S i) (hSF i) (S j) (hSF j) with h | h
    · exact le_of_eq (Finset.eq_of_subset_of_card_le h hle).symm
    · exact h
  · have hT' : T.card ∈ (((F.image Finset.card : Finset ℕ)) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hT)
    rw [← Finset.range_orderEmbOfFin _ hcard] at hT'
    obtain ⟨j, hj⟩ : ∃ j, e j = T.card := hT'
    refine ⟨j.rev, heq _ (hSF _) T hT ?_⟩
    rw [hScard, Fin.rev_rev, hj]

theorem cor_chain_family (κ : Type) [Fintype κ] [DecidableEq κ] (F : Finset (Finset κ))
    (hF : IsChain (· ⊆ ·) (F : Set (Finset κ))) (hk : 0 < F.card) :
    Tendsto (fun ε => if chainSlack ε F.card ≤ 1 / 8 then
        Real.sqrt (2 * chainSlack ε F.card - chainSlack ε F.card ^ 2) else 1) (𝓝[>] 0) (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (d : κ → ℕ) (dE : ℕ)
      (ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ), ρ.PosSemidef → ρ.trace.re = 1 →
      ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ, σ.PosSemidef ∧ σ.trace.re = 1 ∧
        purifiedDistance ρ σ ≤ (if chainSlack ε F.card ≤ 1 / 8 then
          Real.sqrt (2 * chainSlack ε F.card - chainSlack ε F.card ^ 2) else 1) ∧
        ∀ S ∈ F, smoothMinEntropy true ε (marginalOn S ρ) -
            ((Real.log (2 * F.card) : ℝ) : EReal) ≤ condMinEntropy (marginalOn S σ) := by
  obtain ⟨S, hS, -, hcov⟩ := exists_antitone_enum κ F hF
  obtain ⟨h1, h2⟩ := cor_chain_constant κ F.card hk S hS
  refine ⟨h1, fun ε hε0 hε1 d dE ρ hρ hρ1 => ?_⟩
  obtain ⟨σ, hσ, hσ1, hP, hH⟩ := h2 ε hε0 hε1 d dE ρ hρ hρ1
  refine ⟨σ, hσ, hσ1, hP, fun T hT => ?_⟩
  obtain ⟨j, rfl⟩ := hcov T hT
  exact hH j

end P0009Chain
