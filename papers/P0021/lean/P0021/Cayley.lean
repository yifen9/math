module

public import P0021.Rank

@[expose] public section

namespace P0021

open Filter Topology MonoidAlgebra B0080 B0080.Statements

theorem cor_cayley_infinite {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {S : Finset Γ}
    {N N' : ℕ → Subgroup Γ} {L : ℝ} (hgen : Subgroup.closure (S : Set Γ) = ⊤)
    (hS : S.Nonempty) (hN : IsResidualChain N) (hN' : IsResidualChain N')
    (hL : Tendsto (fun j => normalizedAdjacencyRank (ZMod p) (N j) S) atTop (𝓝 L))
    (h' : ∀ j, normalizedAdjacencyRank (ZMod p) (N' j) S ≤ L - 1 / (S.card : ℝ)) :
    Group.FG Γ ∧ Infinite Γ :=
  ⟨Group.fg_iff'.mpr ⟨_, S, rfl, hgen⟩,
    infinite_of_gap (fun H => normalizedAdjacencyRank (ZMod p) H S) hN hN'
    (one_div_pos.mpr (Nat.cast_pos.mpr hS.card_pos)) hL h'⟩

theorem cayley_witness_index {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {S : Finset Γ}
    {N N' : ℕ → Subgroup Γ} {L : ℝ} (hgen : Subgroup.closure (S : Set Γ) = ⊤)
    (hS : S.Nonempty) (hN : IsResidualChain N) (hN' : IsResidualChain N')
    (hL : Tendsto (fun j => normalizedAdjacencyRank (ZMod p) (N j) S) atTop (𝓝 L))
    (h' : ∀ j, normalizedAdjacencyRank (ZMod p) (N' j) S ≤ L - 1 / (S.card : ℝ)) :
    Tendsto (fun j => (N j).index) atTop atTop ∧ Tendsto (fun j => (N' j).index) atTop atTop := by
  have : Infinite Γ := (cor_cayley_infinite hgen hS hN hN' hL h').2
  exact ⟨tendsto_index_of_infinite hN, tendsto_index_of_infinite hN'⟩

theorem normalizedAdjacencyRank_eq_normalizedRank (k : Type*) [Field k] {Γ : Type*} [Group Γ]
    (N : Subgroup Γ) [N.FiniteIndex] (S : Finset Γ) :
    normalizedAdjacencyRank k N S = normalizedRank
      (Matrix.of fun (_ : Unit) (_ : Unit) => ∑ s ∈ S, MonoidAlgebra.single s (1 : k)) N := by
  let := Fintype.ofFinite (Γ ⧸ N)
  rw [normalizedAdjacencyRank, normalizedRank, cayleyAdjacency_eq]
  congr 2
  have e := Matrix.rank_submatrix (permutationImage
    (Matrix.of fun (_ : Unit) (_ : Unit) => ∑ s ∈ S, MonoidAlgebra.single s (1 : k)) N)
    (Equiv.punitProd (Γ ⧸ N)).symm (Equiv.punitProd (Γ ⧸ N)).symm
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols] at e
  exact e

theorem normalizedAdjacencyRank_eq_one_sub (k : Type*) [Field k] {Γ : Type*} [Group Γ]
    (N : Subgroup Γ) [N.Normal] [N.FiniteIndex] (S : Finset Γ) :
    normalizedAdjacencyRank k N S = 1 - Lueck.normalizedNullity
      (Matrix.of fun (_ : Unit) (_ : Unit) => ∑ s ∈ S, MonoidAlgebra.single s (1 : k)) N := by
  rw [normalizedAdjacencyRank_eq_normalizedRank, normalizedRank_eq_sub, Fintype.card_unit,
    Nat.cast_one]

theorem normalizedAdjacencyRank_le_one (k : Type*) [Field k] {Γ : Type*} [Group Γ]
    (N : Subgroup Γ) [N.Normal] [N.FiniteIndex] (S : Finset Γ) :
    normalizedAdjacencyRank k N S ≤ 1 := by
  rw [normalizedAdjacencyRank_eq_one_sub]
  linarith [Lueck.normalizedNullity_nonneg
    (Matrix.of fun (_ : Unit) (_ : Unit) => ∑ s ∈ S, MonoidAlgebra.single s (1 : k)) N]

theorem normalizedAdjacencyRank_mono {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ]
    (S : Finset Γ) {N K : Subgroup Γ} [N.Normal] [K.Normal] [K.FiniteIndex] (hle : K ≤ N)
    (hp : ∃ e, K.relIndex N = p ^ e) :
    normalizedAdjacencyRank (ZMod p) N S ≤ normalizedAdjacencyRank (ZMod p) K S := by
  have := Subgroup.finiteIndex_of_le hle
  rw [normalizedAdjacencyRank_eq_one_sub, normalizedAdjacencyRank_eq_one_sub]
  linarith [Lueck.normalizedNullity_le
    (Matrix.of fun (_ : Unit) (_ : Unit) => ∑ s ∈ S, MonoidAlgebra.single s (1 : ZMod p)) hle hp]

theorem relIndex_pow_of_le {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] {A B C : Subgroup G}
    (hAB : A ≤ B) (hBC : B ≤ C) (hA : ∃ e, A.relIndex C = p ^ e) :
    ∃ e, A.relIndex B = p ^ e := by
  obtain ⟨e, he⟩ := hA
  have hd : A.relIndex B ∣ p ^ e := by
    rw [← he]
    exact Dvd.intro _ (Subgroup.relIndex_mul_relIndex A B C hAB hBC)
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact ⟨c, hc⟩

theorem chain_monotone {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] (S : Finset Γ)
    {N : ℕ → Subgroup Γ} {K : Subgroup Γ} (hN : IsResidualChain N) (hle : ∀ j, N j ≤ K)
    (hrel : ∀ j, ∃ e, (N j).relIndex K = p ^ e) :
    Monotone fun j => normalizedAdjacencyRank (ZMod p) (N j) S := by
  intro i j hij
  have := hN.1 i
  have := hN.1 j
  have := hN.2.1 j
  exact normalizedAdjacencyRank_mono S (hN.2.2.1 hij)
    (relIndex_pow_of_le Fact.out (hN.2.2.1 hij) (hle i) (hrel j))

theorem chain_converges {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] (S : Finset Γ)
    {N : ℕ → Subgroup Γ} {K : Subgroup Γ} (hN : IsResidualChain N) (hle : ∀ j, N j ≤ K)
    (hrel : ∀ j, ∃ e, (N j).relIndex K = p ^ e) :
    ∃ L, Tendsto (fun j => normalizedAdjacencyRank (ZMod p) (N j) S) atTop (𝓝 L) :=
  ⟨_, tendsto_atTop_ciSup (chain_monotone S hN hle hrel) ⟨1, by
    rintro _ ⟨j, rfl⟩
    have := hN.1 j
    have := hN.2.1 j
    exact normalizedAdjacencyRank_le_one (ZMod p) (N j) S⟩⟩

theorem cayley_witness_monotone {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] (S : Finset Γ)
    {N N' : ℕ → Subgroup Γ} (hN : IsResidualChain N) (hN' : IsResidualChain N')
    (hle : ∀ j, N j ≤ N' 0) (hrel : ∀ j, ∃ e, (N j).relIndex (N' 0) = p ^ e)
    (hrel' : ∀ j, ∃ e, (N' j).relIndex (N' 0) = p ^ e) :
    (Monotone fun j => normalizedAdjacencyRank (ZMod p) (N j) S) ∧
    (Monotone fun j => normalizedAdjacencyRank (ZMod p) (N' j) S) ∧
    (∃ L, Tendsto (fun j => normalizedAdjacencyRank (ZMod p) (N j) S) atTop (𝓝 L)) ∧
    (∃ L', Tendsto (fun j => normalizedAdjacencyRank (ZMod p) (N' j) S) atTop (𝓝 L')) ∧
    ∀ L L' : ℝ, Tendsto (fun j => normalizedAdjacencyRank (ZMod p) (N j) S) atTop (𝓝 L) →
      (∀ j, normalizedAdjacencyRank (ZMod p) (N' j) S ≤ L - 1 / (S.card : ℝ)) →
      Tendsto (fun j => normalizedAdjacencyRank (ZMod p) (N' j) S) atTop (𝓝 L') →
      L' ≤ L - 1 / (S.card : ℝ) := by
  have hle' : ∀ j, N' j ≤ N' 0 := fun j => hN'.2.2.1 (Nat.zero_le j)
  exact ⟨chain_monotone S hN hle hrel, chain_monotone S hN' hle' hrel',
    chain_converges S hN hle hrel, chain_converges S hN' hle' hrel',
    fun _ _ _ hb hL' => le_of_tendsto' hL' hb⟩

def alternate {Γ : Type*} [Group Γ] (N N' : ℕ → Subgroup Γ) (j : ℕ) : Subgroup Γ :=
  if j % 2 = 0 then N (j / 2) else N' (j / 2)

theorem alternate_even {Γ : Type*} [Group Γ] (N N' : ℕ → Subgroup Γ) (j : ℕ) :
    alternate N N' (2 * j) = N j := by
  have h1 : 2 * j % 2 = 0 := by omega
  have h2 : 2 * j / 2 = j := by omega
  unfold alternate
  rw [ite_eq_left h1, h2]

theorem alternate_odd {Γ : Type*} [Group Γ] (N N' : ℕ → Subgroup Γ) (j : ℕ) :
    alternate N N' (2 * j + 1) = N' j := by
  have h1 : ¬(2 * j + 1) % 2 = 0 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  unfold alternate
  rw [ite_eq_right h1, h2]

theorem alternate_cases {Γ : Type*} [Group Γ] (N N' : ℕ → Subgroup Γ) (j : ℕ) :
    alternate N N' j = N (j / 2) ∨ alternate N N' j = N' (j / 2) := by
  unfold alternate
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem cor_alternating : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∃ (Γ : Type) (_ : Group Γ) (S : Finset Γ) (K : ℕ → Subgroup Γ) (L : ℝ),
      HasPropertyT Γ ∧ Subgroup.closure (S : Set Γ) = ⊤ ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ (1 : Γ) ∉ S ∧
      S.Nonempty ∧ (∀ j, (K j).Normal) ∧ (∀ j, (K j).FiniteIndex) ∧ ⨅ j, K j = ⊥ ∧
      (∀ j, K j ≤ K 1) ∧ (∀ j, ∃ e, (K j).relIndex (K 1) = p ^ e) ∧
      (∀ j, Set.InjOn (fun g : Γ => (g : Γ ⧸ K j)) (insert 1 (S : Set Γ))) ∧
      (∀ r, ∀ᶠ j in atTop, Set.InjOn (fun g : Γ => (g : Γ ⧸ K j)) (wordBall S r)) ∧
      Tendsto (fun j => normalizedAdjacencyRank (ZMod p) (K (2 * j)) S) atTop (𝓝 L) ∧
      (∀ j, normalizedAdjacencyRank (ZMod p) (K (2 * j + 1)) S ≤ L - 1 / (S.card : ℝ)) ∧
      ¬ ∃ L' : ℝ, Tendsto (fun j => normalizedAdjacencyRank (ZMod p) (K j) S) atTop (𝓝 L') := by
  intro p _ hp2
  obtain ⟨Γ, _, S, N, N', L, hT, hgen, hinv, h1, hne, hN, hN', hle, hrel, hrel', hinj, hinj',
    hball, hL, hbd⟩ := thm_cayley p hp2
  have hK1 : alternate N N' 1 = N' 0 := alternate_odd N N' 0
  have hcases := alternate_cases N N'
  refine ⟨Γ, inferInstance, S, alternate N N', L, hT, hgen, hinv, h1, hne, fun j => ?_,
    fun j => ?_, ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun k => ?_, ?_, fun j => ?_, ?_⟩
  · rcases hcases j with h | h <;> rw [h]
    exacts [hN.1 _, hN'.1 _]
  · rcases hcases j with h | h <;> rw [h]
    exacts [hN.2.1 _, hN'.2.1 _]
  · exact eq_bot_iff.mpr ((le_iInf fun j => (iInf_le _ (2 * j)).trans_eq
      (alternate_even N N' j)).trans hN.2.2.2.le)
  · rw [hK1]
    rcases hcases j with h | h <;> rw [h]
    exacts [hle _, hN'.2.2.1 (Nat.zero_le _)]
  · rw [hK1]
    rcases hcases j with h | h <;> rw [h]
    exacts [hrel _, hrel' _]
  · rcases hcases j with h | h <;> rw [h]
    exacts [hinj _, hinj' _]
  · obtain ⟨J, hJ⟩ := eventually_atTop.mp (hball k)
    refine eventually_atTop.mpr ⟨2 * J, fun j hj => ?_⟩
    have hj' : J ≤ j / 2 := by omega
    rcases hcases j with h | h <;> rw [h]
    exacts [(hJ _ hj').1, (hJ _ hj').2]
  · simp only [alternate_even]
    exact hL
  · rw [alternate_odd]
    exact hbd j
  · rintro ⟨L', hL'⟩
    have hev : Tendsto (fun j : ℕ => 2 * j) atTop atTop :=
      tendsto_atTop_atTop.mpr fun n => ⟨n, fun i hi => by omega⟩
    have hod : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun n => ⟨n, fun i hi => by omega⟩
    have he : Tendsto (fun j => normalizedAdjacencyRank (ZMod p) (N j) S) atTop (𝓝 L') := by
      have h := hL'.comp hev
      simpa only [Function.comp_def, alternate_even] using h
    have ho : Tendsto (fun j => normalizedAdjacencyRank (ZMod p) (N' j) S) atTop (𝓝 L') := by
      have h := hL'.comp hod
      simpa only [Function.comp_def, alternate_odd] using h
    have hLL : L = L' := tendsto_nhds_unique hL he
    have hle' : L' ≤ L - 1 / (S.card : ℝ) := le_of_tendsto' ho hbd
    have hpos : (0 : ℝ) < 1 / (S.card : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hne.card_pos)
    linarith

theorem cor_encoding : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (r a b : ℕ)
    (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin (r + 1)))))
    (G : Type) [Group G] [Group.FG G] (ι : FreeGroup (Fin (r + 1)) →* G), Function.Injective ι →
    ∃ (P : Type) (_ : Group P) (n m : ℕ) (S : Finset (G × P)),
      Nat.card P = 2 ^ (2 * n + 1) ∧ Subgroup.closure (S : Set (G × P)) = ⊤ ∧
      (∀ s ∈ S, s⁻¹ ∈ S) ∧ (1 : G × P) ∉ S ∧ 2 ^ n ≤ S.card ∧
      ∀ H : Subgroup G, H.Normal → (∃ e, H.index = p ^ e) →
        normalizedAdjacencyRank (ZMod p) (H.prod (⊥ : Subgroup P)) S =
          1 / 2 + (normalizedRank (M.map fun x => x.mapDomain ι) H + m) / 2 ^ n := by
  intro p _ hp2 r a b M G _ _ ι hι
  have hp : p.Prime := Fact.out
  obtain ⟨D, hD⟩ := exists_monomialDecomposition M
  have hτ : Function.Injective fun m : ℕ => ι (FreeGroup.of 0 ^ (m + 1)) := fun m m' h => by
    have h' := congrArg exponentSum (hι h)
    simp only [exponentSum_pow, Nat.cast_add, Nat.cast_one] at h'
    omega
  have hτ2 : ∀ m : ℕ, ι (FreeGroup.of 0 ^ (m + 1)) * ι (FreeGroup.of 0 ^ (m + 1)) ≠ 1 := by
    intro m h
    rw [← map_mul, ← map_one ι] at h
    have h' := congrArg exponentSum (hι h)
    rw [exponentSum_mul, exponentSum_pow, exponentSum, map_one, toAdd_one] at h'
    omega
  obtain ⟨Λ, hΛgen, hΛinv, hΛ1, hΛp⟩ := exists_symmetric_generators p hp2 _ hτ hτ2
  have hrank : ∀ H : Subgroup G, H.Normal → (∃ e, H.index = p ^ e) →
      normalizedAdjacencyRank (ZMod p)
        (H.prod (⊥ : Subgroup (HeisenbergGroup (Coordinate (Fin a) (Fin b) D.index))))
        (cayleyGeneratingSet D Λ p hι) =
      1 / 2 + (normalizedRank (M.map fun x => x.mapDomain ι) H + Fintype.card D.index) /
        Fintype.card (Coordinate (Fin a) (Fin b) D.index → ZMod 2) := by
    intro H _ hHi
    have : H.FiniteIndex := ⟨by
      obtain ⟨e, he⟩ := hHi
      rw [he]
      exact pow_ne_zero _ hp.ne_zero⟩
    classical
    let := Fintype.ofFinite (G ⧸ H)
    have hQ : IsPGroup p (G ⧸ H) := by
      obtain ⟨e, he⟩ := hHi
      exact IsPGroup.of_card he
    have hker : ((QuotientGroup.mk' H).prodMap
        (MonoidHom.id (HeisenbergGroup (Coordinate (Fin a) (Fin b) D.index)))).ker =
        H.prod ⊥ := by
      rw [MonoidHom.ker_prodMap, QuotientGroup.ker_mk', MonoidHom.ker_id]
    have h1 := normalizedRank_ker (k := ZMod p) (QuotientGroup.mk' H)
      (QuotientGroup.mk'_surjective H) (M.map fun x => x.mapDomain ι)
    rw [QuotientGroup.ker_mk'] at h1
    rw [← hker, normalizedAdjacencyRank_cayleyGeneratingSet ι D Λ p (QuotientGroup.mk' H) hι hp2
      (QuotientGroup.mk'_surjective H) hQ hΛp, h1, hD, entryMatrix_mapDomain,
      entryMatrix_mapDomain]
    simp only [mapDomain_single]
  have hV : Fintype.card (Coordinate (Fin a) (Fin b) D.index → ZMod 2) =
      2 ^ Fintype.card (Coordinate (Fin a) (Fin b) D.index) := by
    rw [Fintype.card_fun, ZMod.card]
  have hV' : (Fintype.card (Coordinate (Fin a) (Fin b) D.index → ZMod 2) : ℝ) =
      2 ^ Fintype.card (Coordinate (Fin a) (Fin b) D.index) := by
    exact_mod_cast hV
  refine ⟨HeisenbergGroup (Coordinate (Fin a) (Fin b) D.index), inferInstance,
    Fintype.card (Coordinate (Fin a) (Fin b) D.index), Fintype.card D.index,
    cayleyGeneratingSet D Λ p hι, ?_, closure_cayleyGeneratingSet D Λ p hι hΛgen hp.pos,
    inv_mem_cayleyGeneratingSet D Λ p hι hΛinv, one_notMem_cayleyGeneratingSet D Λ p hι hΛ1,
    ?_, fun H hH hHi => ?_⟩
  · rw [Nat.card_eq_fintype_card, HeisenbergGroup.card_eq, hV]
    ring
  · rw [← hV]
    exact card_le_card_cayleyGeneratingSet D Λ p hι hp.pos
  · rw [hrank H hH hHi, hV']

theorem cor_cayley_construction : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∃ (G : Type) (_ : Group G) (P : Type) (_ : Group P) (n m : ℕ) (S : Finset (G × P))
      (d d' : ℕ → Subgroup G) (L' : ℝ),
      Group.FG G ∧ HasPropertyT G ∧ HasPropertyT (G × P) ∧ Nat.card P = 2 ^ (2 * n + 1) ∧
      Subgroup.closure (S : Set (G × P)) = ⊤ ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ (1 : G × P) ∉ S ∧
      2 ^ n ≤ S.card ∧ IsResidualChain d ∧ IsResidualChain d' ∧
      (∀ j, ∃ e, (d j).index = p ^ e) ∧ (∀ j, ∃ e, (d' j).index = p ^ e) ∧
      (∀ j, ∃ e, ((d j).prod (⊥ : Subgroup P)).index = p ^ e * 2 ^ (2 * n + 1)) ∧
      (∀ j, ∃ e, ((d' j).prod (⊥ : Subgroup P)).index = p ^ e * 2 ^ (2 * n + 1)) ∧
      (∀ j, d j ≤ d' j) ∧
      (∀ j, Set.InjOn (fun g : G × P => (g : (G × P) ⧸ (d j).prod (⊥ : Subgroup P)))
        (insert 1 (S : Set (G × P)))) ∧
      (∀ j, Set.InjOn (fun g : G × P => (g : (G × P) ⧸ (d' j).prod (⊥ : Subgroup P)))
        (insert 1 (S : Set (G × P)))) ∧
      (∀ k, ∀ᶠ j in atTop,
        Set.InjOn (fun g : G × P => (g : (G × P) ⧸ (d j).prod (⊥ : Subgroup P)))
          (wordBall S k) ∧
        Set.InjOn (fun g : G × P => (g : (G × P) ⧸ (d' j).prod (⊥ : Subgroup P)))
          (wordBall S k)) ∧
      Tendsto (fun j => normalizedAdjacencyRank (ZMod p) ((d j).prod (⊥ : Subgroup P)) S) atTop
        (𝓝 (1 / 2 + (m : ℝ) / 2 ^ n)) ∧
      Tendsto (fun j => normalizedAdjacencyRank (ZMod p) ((d' j).prod (⊥ : Subgroup P)) S)
        atTop (𝓝 L') ∧
      L' ≤ 1 / 2 + (m : ℝ) / 2 ^ n - 1 / 2 ^ n ∧
      ∀ j, normalizedAdjacencyRank (ZMod p) ((d' j).prod (⊥ : Subgroup P)) S ≤
        1 / 2 + (m : ℝ) / 2 ^ n - 1 / 2 ^ n := by
  intro p _ hp2
  have hp : p.Prime := Fact.out
  have : CharP (ZMod p) (Lueck.Setting.ofPrime p).p := ZMod.charP p
  obtain ⟨r, a, b, M, ⟨c₁, L₁, h₁, p₁, hL₁, terms⟩, ⟨c₂, h₂, p₂⟩, -⟩ :=
    (Lueck.Setting.ofPrime p).exists_counterexample (ZMod p)
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := by
    rcases r with _ | r
    · exfalso
      have hall : ∀ (H : Subgroup (FreeGroup (Fin 0))) (y : FreeGroup (Fin 0)), y ∈ H := by
        intro H y
        induction y using FreeGroup.induction_on with
        | one => exact H.one_mem
        | of i => exact i.elim0
        | inv_of i _ => exact i.elim0
        | mul x y hx hy => exact H.mul_mem hx hy
      have htop : ∀ H : Subgroup (FreeGroup (Fin 0)), H = ⊤ := fun H =>
        eq_top_iff.mpr fun y _ => hall H y
      have h0 := ge_of_tendsto' h₂ fun j =>
        show (1 : ℝ) ≤ Lueck.normalizedNullity M (c₂.term j) by
          convert terms j using 2
          exact (htop _).trans (htop _).symm
      norm_num at h0
    · exact ⟨r, rfl⟩
  obtain ⟨G, _, ι, hfg, hT, hι, hchain⟩ := exists_kazhdan_embedding p (FreeGroup (Fin (r + 1)))
  have : Group.FG G := hfg
  obtain ⟨d₁, hd₁, hi₁, hc₁, -⟩ := hchain c₁.term (isResidualChain_term c₁) p₁
  obtain ⟨d₂, hd₂, hi₂, hc₂, -⟩ := hchain c₂.term (isResidualChain_term c₂) p₂
  obtain ⟨P, _, n, m, S, hP, hgen, hinv, h1S, hSn, hrank⟩ := cor_encoding p hp2 r a b M G ι hι
  have : Finite P := Nat.finite_of_card_ne_zero (by rw [hP]; exact pow_ne_zero _ two_ne_zero)
  have hV : (0 : ℝ) < 2 ^ n := by positivity
  have hnrk₁ := normalizedRank_map_chain ι M c₁ d₁ hd₁ hc₁
  have hnrk₂ : ∀ j, normalizedRank (M.map fun x => x.mapDomain ι) (d₁ j ⊓ d₂ j) =
      b - Lueck.normalizedNullity M (c₁.term j ⊓ c₂.term j) := by
    intro j
    have := hd₁.1 j
    have := hd₂.1 j
    have := hd₁.2.1 j
    have := hd₂.2.1 j
    rw [normalizedRank_map, Subgroup.comap_inf, hc₁, hc₂, normalizedRank_eq_sub, Fintype.card_fin]
  have hν : Tendsto (fun j => Lueck.normalizedNullity M (c₁.term j ⊓ c₂.term j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
      (fun j => Lueck.normalizedNullity_nonneg _ _) fun j => ?_
    exact Lueck.normalizedNullity_le M inf_le_right
      (exists_relIndex_of_le hp inf_le_right (exists_index_inf hp (p₁ j) (p₂ j)))
  have he₂ : IsResidualChain fun j => d₁ j ⊓ d₂ j := hd₁.inf hd₂
  have hi₂' : ∀ j, ∃ e, (d₁ j ⊓ d₂ j).index = p ^ e := fun j => by
    have := hd₁.1 j
    exact exists_index_inf hp (hi₁ j) (hi₂ j)
  have hfin : (insert 1 (S : Set (G × P))).Finite := S.finite_toSet.insert 1
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    (((he₂.prod_bot (P := P) 0).eventually_injOn hfin).and
      ((hd₁.prod_bot (P := P) 0).eventually_injOn hfin))
  have hN := he₂.prod_bot (P := P) j₀
  have hN' := hd₁.prod_bot (P := P) j₀
  have hval₂ : ∀ j, normalizedAdjacencyRank (ZMod p) ((d₁ j ⊓ d₂ j).prod (⊥ : Subgroup P)) S =
      1 / 2 + ((b - Lueck.normalizedNullity M (c₁.term j ⊓ c₂.term j)) + m) / 2 ^ n := by
    intro j
    have := hd₁.1 j
    have := hd₂.1 j
    rw [hrank _ inferInstance (hi₂' j), hnrk₂]
  have hval₁ : ∀ j, normalizedAdjacencyRank (ZMod p) ((d₁ j).prod (⊥ : Subgroup P)) S =
      1 / 2 + ((b - Lueck.normalizedNullity M (c₁.term j)) + m) / 2 ^ n := by
    intro j
    have := hd₁.1 j
    rw [hrank _ inferInstance (hi₁ j), hnrk₁]
  have hidx : ∀ H : Subgroup G, (∃ e, H.index = p ^ e) →
      ∃ e, (H.prod (⊥ : Subgroup P)).index = p ^ e * 2 ^ (2 * n + 1) := by
    rintro H ⟨e, he⟩
    exact ⟨e, by rw [Subgroup.index_prod, Subgroup.index_bot, hP, he]⟩
  have hdres : IsResidualChain fun j => d₁ (j + j₀) ⊓ d₂ (j + j₀) := isResidualChain_shift he₂ j₀
  have hd'res : IsResidualChain fun j => d₁ (j + j₀) := isResidualChain_shift hd₁ j₀
  have hinjd : ∀ j, Set.InjOn
      (fun g : G × P => (g : (G × P) ⧸ (d₁ (j + j₀) ⊓ d₂ (j + j₀)).prod (⊥ : Subgroup P)))
      (insert 1 (S : Set (G × P))) := fun j => (hj₀ (j + j₀) (by omega)).1
  have hinjd' : ∀ j, Set.InjOn
      (fun g : G × P => (g : (G × P) ⧸ (d₁ (j + j₀)).prod (⊥ : Subgroup P)))
      (insert 1 (S : Set (G × P))) := fun j => (hj₀ (j + j₀) (by omega)).2
  have hball : ∀ k, ∀ᶠ j in atTop,
      Set.InjOn (fun g : G × P => (g : (G × P) ⧸ (d₁ (j + j₀) ⊓ d₂ (j + j₀)).prod
        (⊥ : Subgroup P))) (wordBall S k) ∧
      Set.InjOn (fun g : G × P => (g : (G × P) ⧸ (d₁ (j + j₀)).prod (⊥ : Subgroup P)))
        (wordBall S k) := fun k =>
    (hN.eventually_injOn (wordBall_finite S k)).and (hN'.eventually_injOn (wordBall_finite S k))
  have hm : ((b + m : ℕ) : ℝ) = (b : ℝ) - 0 + m := by rw [Nat.cast_add, sub_zero]
  have hlim : Tendsto (fun j => normalizedAdjacencyRank (ZMod p)
      ((d₁ (j + j₀) ⊓ d₂ (j + j₀)).prod (⊥ : Subgroup P)) S) atTop
      (𝓝 (1 / 2 + ((b + m : ℕ) : ℝ) / 2 ^ n)) := by
    rw [hm]
    exact Tendsto.congr (fun j => (hval₂ (j + j₀)).symm)
      (((((hν.comp (tendsto_add_atTop_nat j₀)).const_sub (b : ℝ)).add_const (m : ℝ)).div_const
        ((2 : ℝ) ^ n)).const_add (1 / 2 : ℝ))
  have h₁' : Tendsto (fun j => Lueck.normalizedNullity M (c₁.term j)) atTop (𝓝 L₁) := h₁
  have hlim' : Tendsto (fun j => normalizedAdjacencyRank (ZMod p)
      ((d₁ (j + j₀)).prod (⊥ : Subgroup P)) S) atTop
      (𝓝 (1 / 2 + ((b : ℝ) - L₁ + m) / 2 ^ n)) :=
    Tendsto.congr (fun j => (hval₁ (j + j₀)).symm)
      (((((h₁'.comp (tendsto_add_atTop_nat j₀)).const_sub (b : ℝ)).add_const (m : ℝ)).div_const
        ((2 : ℝ) ^ n)).const_add (1 / 2 : ℝ))
  have hLle : 1 / 2 + ((b : ℝ) - L₁ + m) / 2 ^ n ≤
      1 / 2 + ((b + m : ℕ) : ℝ) / 2 ^ n - 1 / 2 ^ n := by
    rw [Nat.cast_add]
    exact half_add_div_le hL₁ hV
  have hbd : ∀ j, normalizedAdjacencyRank (ZMod p) ((d₁ (j + j₀)).prod (⊥ : Subgroup P)) S ≤
      1 / 2 + ((b + m : ℕ) : ℝ) / 2 ^ n - 1 / 2 ^ n := by
    intro j
    rw [hval₁ (j + j₀), Nat.cast_add]
    exact half_add_div_le (terms (j + j₀)) hV
  exact ⟨G, inferInstance, P, inferInstance, n, b + m, S, fun j => d₁ (j + j₀) ⊓ d₂ (j + j₀),
    fun j => d₁ (j + j₀), 1 / 2 + ((b : ℝ) - L₁ + m) / 2 ^ n, hfg, hasPropertyT_of_real hT,
    hasPropertyT_prod hT, hP, hgen, hinv, h1S, hSn, hdres, hd'res, fun j => hi₂' (j + j₀),
    fun j => hi₁ (j + j₀), fun j => hidx _ (hi₂' (j + j₀)), fun j => hidx _ (hi₁ (j + j₀)),
    fun j => inf_le_left, hinjd, hinjd', hball, hlim, hlim', hLle, hbd⟩

theorem cor_cayley_second_limit : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∃ (G : Type) (_ : Group G) (P : Type) (_ : Group P) (n m : ℕ) (S : Finset (G × P))
      (d d' : ℕ → Subgroup G) (r a b : ℕ)
      (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r))))
      (ι : FreeGroup (Fin r) →* G) (c : Lueck.ResidualChain (FreeGroup (Fin r))) (L₁ : ℝ),
      Group.FG G ∧ HasPropertyT G ∧ HasPropertyT (G × P) ∧ Nat.card P = 2 ^ (2 * n + 1) ∧
      Subgroup.closure (S : Set (G × P)) = ⊤ ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ (1 : G × P) ∉ S ∧
      2 ^ n ≤ S.card ∧ IsResidualChain d ∧ IsResidualChain d' ∧
      (∀ j, ∃ e, (d j).index = p ^ e) ∧ (∀ j, ∃ e, (d' j).index = p ^ e) ∧
      (∀ j, ∃ e, ((d j).prod (⊥ : Subgroup P)).index = p ^ e * 2 ^ (2 * n + 1)) ∧
      (∀ j, ∃ e, ((d' j).prod (⊥ : Subgroup P)).index = p ^ e * 2 ^ (2 * n + 1)) ∧
      (∀ j, d j ≤ d' j) ∧
      (∀ j, Set.InjOn (fun g : G × P => (g : (G × P) ⧸ (d j).prod (⊥ : Subgroup P)))
        (insert 1 (S : Set (G × P)))) ∧
      (∀ j, Set.InjOn (fun g : G × P => (g : (G × P) ⧸ (d' j).prod (⊥ : Subgroup P)))
        (insert 1 (S : Set (G × P)))) ∧
      (∀ k, ∀ᶠ j in atTop,
        Set.InjOn (fun g : G × P => (g : (G × P) ⧸ (d j).prod (⊥ : Subgroup P)))
          (wordBall S k) ∧
        Set.InjOn (fun g : G × P => (g : (G × P) ⧸ (d' j).prod (⊥ : Subgroup P)))
          (wordBall S k)) ∧
      Tendsto (fun j => normalizedAdjacencyRank (ZMod p) ((d j).prod (⊥ : Subgroup P)) S) atTop
        (𝓝 (1 / 2 + (m : ℝ) / 2 ^ n)) ∧
      Function.Injective ι ∧ (∀ j, ∃ e, (c.term j).index = p ^ e) ∧
      (∀ j, (d' j).comap ι = c.term j) ∧
      Tendsto (fun j => Lueck.normalizedNullity M (c.term j)) atTop (𝓝 L₁) ∧ 1 ≤ L₁ ∧
      (∀ j, normalizedAdjacencyRank (ZMod p) ((d' j).prod (⊥ : Subgroup P)) S =
        1 / 2 + (m : ℝ) / 2 ^ n - Lueck.normalizedNullity M (c.term j) / 2 ^ n) ∧
      Tendsto (fun j => normalizedAdjacencyRank (ZMod p) ((d' j).prod (⊥ : Subgroup P)) S)
        atTop (𝓝 (1 / 2 + (m : ℝ) / 2 ^ n - L₁ / 2 ^ n)) ∧
      ∀ j, normalizedAdjacencyRank (ZMod p) ((d' j).prod (⊥ : Subgroup P)) S ≤
        1 / 2 + (m : ℝ) / 2 ^ n - 1 / 2 ^ n := by
  intro p _ hp2
  have hp : p.Prime := Fact.out
  have : CharP (ZMod p) (Lueck.Setting.ofPrime p).p := ZMod.charP p
  obtain ⟨r, a, b, M, ⟨c₁, L₁, h₁, p₁, hL₁, terms⟩, ⟨c₂, h₂, p₂⟩, -⟩ :=
    (Lueck.Setting.ofPrime p).exists_counterexample (ZMod p)
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := by
    rcases r with _ | r
    · exfalso
      have hall : ∀ (H : Subgroup (FreeGroup (Fin 0))) (y : FreeGroup (Fin 0)), y ∈ H := by
        intro H y
        induction y using FreeGroup.induction_on with
        | one => exact H.one_mem
        | of i => exact i.elim0
        | inv_of i _ => exact i.elim0
        | mul x y hx hy => exact H.mul_mem hx hy
      have htop : ∀ H : Subgroup (FreeGroup (Fin 0)), H = ⊤ := fun H =>
        eq_top_iff.mpr fun y _ => hall H y
      have h0 := ge_of_tendsto' h₂ fun j =>
        show (1 : ℝ) ≤ Lueck.normalizedNullity M (c₂.term j) by
          convert terms j using 2
          exact (htop _).trans (htop _).symm
      norm_num at h0
    · exact ⟨r, rfl⟩
  obtain ⟨G, _, ι, hfg, hT, hι, hchain⟩ := exists_kazhdan_embedding p (FreeGroup (Fin (r + 1)))
  have : Group.FG G := hfg
  obtain ⟨d₁, hd₁, hi₁, hc₁, -⟩ := hchain c₁.term (isResidualChain_term c₁) p₁
  obtain ⟨d₂, hd₂, hi₂, hc₂, -⟩ := hchain c₂.term (isResidualChain_term c₂) p₂
  obtain ⟨P, _, n, m, S, hP, hgen, hinv, h1S, hSn, hrank⟩ := cor_encoding p hp2 r a b M G ι hι
  have : Finite P := Nat.finite_of_card_ne_zero (by rw [hP]; exact pow_ne_zero _ two_ne_zero)
  have hV : (0 : ℝ) < 2 ^ n := by positivity
  have hnrk₁ := normalizedRank_map_chain ι M c₁ d₁ hd₁ hc₁
  have hnrk₂ : ∀ j, normalizedRank (M.map fun x => x.mapDomain ι) (d₁ j ⊓ d₂ j) =
      b - Lueck.normalizedNullity M (c₁.term j ⊓ c₂.term j) := by
    intro j
    have := hd₁.1 j
    have := hd₂.1 j
    have := hd₁.2.1 j
    have := hd₂.2.1 j
    rw [normalizedRank_map, Subgroup.comap_inf, hc₁, hc₂, normalizedRank_eq_sub, Fintype.card_fin]
  have hν : Tendsto (fun j => Lueck.normalizedNullity M (c₁.term j ⊓ c₂.term j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
      (fun j => Lueck.normalizedNullity_nonneg _ _) fun j => ?_
    exact Lueck.normalizedNullity_le M inf_le_right
      (exists_relIndex_of_le hp inf_le_right (exists_index_inf hp (p₁ j) (p₂ j)))
  have he₂ : IsResidualChain fun j => d₁ j ⊓ d₂ j := hd₁.inf hd₂
  have hi₂' : ∀ j, ∃ e, (d₁ j ⊓ d₂ j).index = p ^ e := fun j => by
    have := hd₁.1 j
    exact exists_index_inf hp (hi₁ j) (hi₂ j)
  have hfin : (insert 1 (S : Set (G × P))).Finite := S.finite_toSet.insert 1
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    (((he₂.prod_bot (P := P) 0).eventually_injOn hfin).and
      ((hd₁.prod_bot (P := P) 0).eventually_injOn hfin))
  have hN := he₂.prod_bot (P := P) j₀
  have hN' := hd₁.prod_bot (P := P) j₀
  have hval₂ : ∀ j, normalizedAdjacencyRank (ZMod p) ((d₁ j ⊓ d₂ j).prod (⊥ : Subgroup P)) S =
      1 / 2 + ((b - Lueck.normalizedNullity M (c₁.term j ⊓ c₂.term j)) + m) / 2 ^ n := by
    intro j
    have := hd₁.1 j
    have := hd₂.1 j
    rw [hrank _ inferInstance (hi₂' j), hnrk₂]
  have hval₁ : ∀ j, normalizedAdjacencyRank (ZMod p) ((d₁ j).prod (⊥ : Subgroup P)) S =
      1 / 2 + ((b - Lueck.normalizedNullity M (c₁.term j)) + m) / 2 ^ n := by
    intro j
    have := hd₁.1 j
    rw [hrank _ inferInstance (hi₁ j), hnrk₁]
  have hidx : ∀ H : Subgroup G, (∃ e, H.index = p ^ e) →
      ∃ e, (H.prod (⊥ : Subgroup P)).index = p ^ e * 2 ^ (2 * n + 1) := by
    rintro H ⟨e, he⟩
    exact ⟨e, by rw [Subgroup.index_prod, Subgroup.index_bot, hP, he]⟩
  have hdres : IsResidualChain fun j => d₁ (j + j₀) ⊓ d₂ (j + j₀) := isResidualChain_shift he₂ j₀
  have hd'res : IsResidualChain fun j => d₁ (j + j₀) := isResidualChain_shift hd₁ j₀
  have hinjd : ∀ j, Set.InjOn
      (fun g : G × P => (g : (G × P) ⧸ (d₁ (j + j₀) ⊓ d₂ (j + j₀)).prod (⊥ : Subgroup P)))
      (insert 1 (S : Set (G × P))) := fun j => (hj₀ (j + j₀) (by omega)).1
  have hinjd' : ∀ j, Set.InjOn
      (fun g : G × P => (g : (G × P) ⧸ (d₁ (j + j₀)).prod (⊥ : Subgroup P)))
      (insert 1 (S : Set (G × P))) := fun j => (hj₀ (j + j₀) (by omega)).2
  have hball : ∀ k, ∀ᶠ j in atTop,
      Set.InjOn (fun g : G × P => (g : (G × P) ⧸ (d₁ (j + j₀) ⊓ d₂ (j + j₀)).prod
        (⊥ : Subgroup P))) (wordBall S k) ∧
      Set.InjOn (fun g : G × P => (g : (G × P) ⧸ (d₁ (j + j₀)).prod (⊥ : Subgroup P)))
        (wordBall S k) := fun k =>
    (hN.eventually_injOn (wordBall_finite S k)).and (hN'.eventually_injOn (wordBall_finite S k))
  have hm : ((b + m : ℕ) : ℝ) = (b : ℝ) - 0 + m := by rw [Nat.cast_add, sub_zero]
  have hlim : Tendsto (fun j => normalizedAdjacencyRank (ZMod p)
      ((d₁ (j + j₀) ⊓ d₂ (j + j₀)).prod (⊥ : Subgroup P)) S) atTop
      (𝓝 (1 / 2 + ((b + m : ℕ) : ℝ) / 2 ^ n)) := by
    rw [hm]
    exact Tendsto.congr (fun j => (hval₂ (j + j₀)).symm)
      (((((hν.comp (tendsto_add_atTop_nat j₀)).const_sub (b : ℝ)).add_const (m : ℝ)).div_const
        ((2 : ℝ) ^ n)).const_add (1 / 2 : ℝ))
  have h₁' : Tendsto (fun j => Lueck.normalizedNullity M (c₁.term j)) atTop (𝓝 L₁) := h₁
  have hlim' : Tendsto (fun j => normalizedAdjacencyRank (ZMod p)
      ((d₁ (j + j₀)).prod (⊥ : Subgroup P)) S) atTop
      (𝓝 (1 / 2 + ((b : ℝ) - L₁ + m) / 2 ^ n)) :=
    Tendsto.congr (fun j => (hval₁ (j + j₀)).symm)
      (((((h₁'.comp (tendsto_add_atTop_nat j₀)).const_sub (b : ℝ)).add_const (m : ℝ)).div_const
        ((2 : ℝ) ^ n)).const_add (1 / 2 : ℝ))
  have hLle : 1 / 2 + ((b : ℝ) - L₁ + m) / 2 ^ n ≤
      1 / 2 + ((b + m : ℕ) : ℝ) / 2 ^ n - 1 / 2 ^ n := by
    rw [Nat.cast_add]
    exact half_add_div_le hL₁ hV
  have hbd : ∀ j, normalizedAdjacencyRank (ZMod p) ((d₁ (j + j₀)).prod (⊥ : Subgroup P)) S ≤
      1 / 2 + ((b + m : ℕ) : ℝ) / 2 ^ n - 1 / 2 ^ n := by
    intro j
    rw [hval₁ (j + j₀), Nat.cast_add]
    exact half_add_div_le (terms (j + j₀)) hV
  have hpt : ∀ j, normalizedAdjacencyRank (ZMod p) ((d₁ (j + j₀)).prod (⊥ : Subgroup P)) S =
      1 / 2 + ((b + m : ℕ) : ℝ) / 2 ^ n - Lueck.normalizedNullity M (c₁.term (j + j₀)) / 2 ^ n := by
    intro j
    rw [hval₁ (j + j₀), Nat.cast_add]
    ring
  have hL'eq : 1 / 2 + ((b : ℝ) - L₁ + m) / 2 ^ n =
      1 / 2 + ((b + m : ℕ) : ℝ) / 2 ^ n - L₁ / 2 ^ n := by
    rw [Nat.cast_add]
    ring
  rw [hL'eq] at hlim'
  exact ⟨G, inferInstance, P, inferInstance, n, b + m, S, fun j => d₁ (j + j₀) ⊓ d₂ (j + j₀),
    fun j => d₁ (j + j₀), r + 1, a, b, M, ι, c₁.drop j₀, L₁, hfg,
    hasPropertyT_of_real hT, hasPropertyT_prod hT, hP, hgen, hinv, h1S, hSn, hdres, hd'res,
    fun j => hi₂' (j + j₀), fun j => hi₁ (j + j₀), fun j => hidx _ (hi₂' (j + j₀)),
    fun j => hidx _ (hi₁ (j + j₀)), fun j => inf_le_left, hinjd, hinjd', hball, hlim, hι,
    fun j => p₁ (j + j₀),
    fun j => hc₁ (j + j₀), h₁'.comp (tendsto_add_atTop_nat j₀), hL₁, hpt, hlim', hbd⟩

end P0021
