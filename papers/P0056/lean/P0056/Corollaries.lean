module

public import P0056.Dimension

@[expose] public section

noncomputable section

namespace P0056

open B0166 Module

theorem genericSet_nonempty_of_infinite {F A : Type} [Field F] [Infinite F] [AddCommGroup A]
    [Module F A] [FiniteDimensional F A] (μ : BilinearProduct F A) (hμ : IsCommAssocProduct μ)
    (n : ℕ) : (genericSet μ hμ n).Nonempty :=
  LineOpen.inter_nonempty ((lineOpen_maxRankSet (isLineFamily_socleMap μ hμ _)).inter
    (lineOpen_maxRankSet (isLineFamily_socleMap μ hμ _)))
    (lineOpen_maxRankSet (isLineFamily_mulMap μ hμ LinearMap.id LinearMap.id _))
    (LineOpen.inter_nonempty (lineOpen_maxRankSet (isLineFamily_socleMap μ hμ _))
      (lineOpen_maxRankSet (isLineFamily_socleMap μ hμ _)) (maxRankSet_nonempty _)
      (maxRankSet_nonempty _))
    (maxRankSet_nonempty _)

section Layers

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]

theorem layer_ker_eq (T : ℕ → M →ₗ[F] M) (hTr : ∀ j a, T (j + 1) a = T j (T 1 a)) (j : ℕ) :
    LinearMap.ker ((LinearMap.range (T (j + 1))).mkQ ∘ₗ T j) =
      LinearMap.range (T 1) ⊔ LinearMap.ker (T j) := by
  apply le_antisymm
  · intro a ha
    have : T j a ∈ LinearMap.range (T (j + 1)) := by
      simpa [Submodule.Quotient.mk_eq_zero] using ha
    obtain ⟨b, hb⟩ := this
    have hab : a - T 1 b ∈ LinearMap.ker (T j) := by
      rw [LinearMap.mem_ker, map_sub, ← hTr, hb, sub_self]
    rw [show a = T 1 b + (a - T 1 b) by abel]
    exact Submodule.add_mem_sup ⟨b, rfl⟩ hab
  · rw [sup_le_iff]
    constructor
    · rintro _ ⟨b, rfl⟩
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      rw [← hTr]
      exact ⟨b, rfl⟩
    · intro a ha
      have ha' : T j a = 0 := ha
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      rw [ha']
      exact Submodule.zero_mem _

variable [FiniteDimensional F M]

theorem layer_finrank_eq (T : ℕ → M →ₗ[F] M) (hTl : ∀ j a, T (j + 1) a = T 1 (T j a))
    (hTr : ∀ j a, T (j + 1) a = T j (T 1 a)) (j : ℕ) :
    finrank F M = finrank F ↥(LinearMap.range (T 1) ⊔ LinearMap.ker (T j)) + kernelLayer T j := by
  let Φ := (LinearMap.range (T (j + 1))).mkQ ∘ₗ T j
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 := finrank_map_add_finrank_inf_ker (LinearMap.range (T (j + 1))).mkQ
    (LinearMap.range (T j))
  rw [Submodule.ker_mkQ, inf_eq_right.mpr (range_succ_le T hTr j)] at h2
  have h3 : LinearMap.range Φ = (LinearMap.range (T j)).map (LinearMap.range (T (j + 1))).mkQ :=
    LinearMap.range_comp _ _
  have h4 := finrank_range_succ T hTl j
  have h5 : LinearMap.ker Φ = LinearMap.range (T 1) ⊔ LinearMap.ker (T j) := layer_ker_eq T hTr j
  rw [h3, h5] at h1
  omega

theorem layer_finrank_add_eq (T : ℕ → M →ₗ[F] M) (hTl : ∀ j a, T (j + 1) a = T 1 (T j a))
    (hTr : ∀ j a, T (j + 1) a = T j (T 1 a)) (j : ℕ) :
    finrank F M +
        finrank F ↥((LinearMap.ker (T j)).map ((LinearMap.range (T (j + 1))).mkQ ∘ₗ T j)) =
      finrank F ↥(LinearMap.range (T 1) ⊔ LinearMap.ker (T j)) + kernelLayer T j := by
  have h : (LinearMap.ker (T j)).map ((LinearMap.range (T (j + 1))).mkQ ∘ₗ T j) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨a, ha, rfl⟩
    have ha' : T j a = 0 := ha
    simp [ha']
  rw [h, finrank_bot, add_zero]
  exact layer_finrank_eq T hTl hTr j

end Layers

theorem cor_power_kernel (F : Type) [Field F] (p : ℕ) [CharP F p] (hp : p.Prime) (a : ℕ)
    (ha : 0 < a) :
    (∀ (A : Type) [AddCommGroup A] [Module F A] (μ : BilinearProduct F A),
      IsCommAssocProduct μ → ∃ S : Submodule F A, ∀ x : A, x ∈ S ↔ power μ (p ^ a) x = 0) ∧
    (PowerSubspaceInequality F (p ^ a) ↔
      ∀ (A : Type) [AddCommGroup A] [Module F A] [FiniteDimensional F A]
        (μ : BilinearProduct F A), IsCommAssocProduct μ → IsNilpotentProduct (binaryProduct μ) →
        ∀ S : Submodule F A, (∀ x : A, x ∈ S ↔ power μ (p ^ a) x = 0) →
          p ^ a * finrank F (A ⧸ S) ≤ finrank F A) ∧
    (PowerSubspaceInequality F (p ^ a) ↔ Function.Surjective (fun t : F => t ^ p)) := by
  have := Fact.mk hp
  have h1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.pos
  have hS0 : ∀ (A : Type) [AddCommGroup A] [Module F A] (μ : BilinearProduct F A),
      IsCommAssocProduct μ → ∃ S : Submodule F A, ∀ x : A, x ∈ S ↔ power μ (p ^ a) x = 0 := by
    intro A _ _ μ hμ
    exact ⟨{ carrier := {x | power μ (p ^ a) x = 0}
             add_mem' := fun {x y} hx hy => by
               simp only [Set.mem_ofPred_eq] at hx hy ⊢
               rw [power_add_char μ hμ p a x y, hx, hy, add_zero]
             zero_mem' := power_zero_vector μ _
             smul_mem' := fun c {x} hx => by
               simp only [Set.mem_ofPred_eq] at hx ⊢
               rw [power_smul μ h1, hx, smul_zero] }, fun x => Iff.rfl⟩
  refine ⟨hS0, ⟨?_, ?_⟩, perfectFieldCriterion F p hp a ha⟩
  · intro h A _ _ _ μ hμ hnil S hS
    obtain ⟨V, hV⟩ := S.exists_isCompl
    have hN : NonzeroPowers μ (p ^ a) V := by
      intro v hv hv0 hpow
      apply hv0
      have hmem : v ∈ S ⊓ V := ⟨(hS v).mpr hpow, hv⟩
      rw [hV.inf_eq_bot] at hmem
      exact (Submodule.mem_bot F).mp hmem
    have hb := h A μ hμ hnil V hN
    rwa [(Submodule.quotientEquivOfIsCompl S V hV).finrank_eq]
  · intro h A _ _ _ μ hμ hnil V hV
    obtain ⟨S, hS⟩ := hS0 A μ hμ
    have hq := h A μ hμ hnil S hS
    have hinf : V ⊓ S = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨hv, hvS⟩
      rw [Submodule.mem_bot]
      by_contra hv0
      exact hV v hv hv0 ((hS v).mp hvS)
    have h2 := finrank_map_add_finrank_inf_ker S.mkQ V
    rw [Submodule.ker_mkQ, hinf, finrank_bot, add_zero] at h2
    have h3 := Submodule.finrank_le (V.map S.mkQ)
    calc p ^ a * finrank F V ≤ p ^ a * finrank F (A ⧸ S) :=
          Nat.mul_le_mul_left _ (by rw [← h2]; exact h3)
      _ ≤ finrank F A := hq

theorem chainLevel_linearIndependent {F : Type*} [Field F] {d n : ℕ} (i : Fin n) :
    LinearIndependent F (fun k : Fin d =>
      (contractedOf F (ChainSemigroup.mk k i) :
        ContractedSemigroupAlgebra F (ChainSemigroup d n))) := by
  have := (Finsupp.basisSingleOne (R := F)
    (ι := {s : ChainSemigroup d n // s ≠ 0})).linearIndependent
  have hinj : Function.Injective fun k : Fin d =>
      (⟨ChainSemigroup.mk k i, ChainSemigroup.mk_ne_zero _ _⟩ :
        {s : ChainSemigroup d n // s ≠ 0}) := by
    intro k k' h
    have := congrArg Subtype.val h
    simp only [ChainSemigroup.mk.injEq] at this
    exact this.1
  convert this.comp _ hinj using 1
  funext k
  simp only [Function.comp_apply, Finsupp.coe_basisSingleOne]
  exact contractedOf_val ⟨_, ChainSemigroup.mk_ne_zero k _⟩

theorem cor_root_sharp (F : Type) [Field F] [IsAlgClosed F] (m n d : ℕ) (hm : 1 ≤ m)
    (hmn : m ≤ n) :
    ∃ (μ : BilinearProduct F (Fin (n * d) → F)) (U : Submodule F (Fin (n * d) → F))
      (g : Fin d → Fin (n * d) → F),
      IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) (n + 1) ∧
      U = Submodule.span F (Set.range fun k => power μ m (g k)) ∧ finrank F U = d ∧
      HasRootsWithNonzeroPower μ m n U ∧ n * finrank F U = finrank F (Fin (n * d) → F) := by
  have hn0 : 0 < n := by omega
  let S := ChainSemigroup d n
  let μ := contractedProduct F S
  let i : Fin n := ⟨m - 1, by omega⟩
  let e₀ : Fin d → ContractedSemigroupAlgebra F S := fun k => contractedOf F (ChainSemigroup.mk k i)
  let U₀ := Submodule.span F (Set.range e₀)
  have hpow : ∀ c : Fin d → F,
      power μ m (∑ k, c k • chainGenerator (F := F) hn0 k) = ∑ k, c k ^ m • e₀ k :=
    fun c => chain_power_sum hn0 c hm hmn
  have hgen : ∀ k, power μ m (chainGenerator (F := F) hn0 k) = e₀ k := by
    intro k
    rw [chainGenerator, ← contractedOf_power, ChainSemigroup.semigroupPower_mk k hn0 hm hmn]
  have hroots : HasRootsWithNonzeroPower μ m n U₀ := by
    intro u hu hu0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hu
    have hs : ∀ k, ∃ s : F, s ^ m = c k := fun k => IsAlgClosed.exists_pow_nat_eq (c k) (by omega)
    choose s hs using hs
    have hk : ∃ k, c k ≠ 0 := by
      by_contra h
      push Not at h
      apply hu0
      simp [h]
    obtain ⟨k, hk⟩ := hk
    refine ⟨∑ k, s k • chainGenerator (F := F) hn0 k, ?_, chain_power_ne_zero hn0 s k ?_⟩
    · rw [hpow]
      simp only [hs]
    · intro h0
      apply hk
      rw [← hs k, h0, zero_pow (by omega)]
  have hdim : finrank F (ContractedSemigroupAlgebra F S) = n * d := by
    rw [chain_finrank, mul_comm]
  let e := LinearEquiv.ofFinrankEq (ContractedSemigroupAlgebra F S) (Fin (n * d) → F)
    (by rw [hdim, Module.finrank_fin_fun])
  have hfin : finrank F ↥(U₀.map e.toLinearMap) = d := by
    rw [LinearEquiv.finrank_map_eq]
    exact (finrank_span_eq_card (chainLevel_linearIndependent (F := F) (d := d) i)).trans
      (Fintype.card_fin d)
  refine ⟨transportProduct e μ, U₀.map e.toLinearMap, fun k => e (chainGenerator (F := F) hn0 k),
    transport_commAssoc e μ contractedProduct_commAssoc,
    transport_productsVanish e μ (contracted_productsVanish ChainSemigroup.productsVanish),
    ?_, hfin, ?_, ?_⟩
  · show Submodule.map e.toLinearMap (Submodule.span F (Set.range e₀)) = _
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    congr 1
    funext k
    show e (e₀ k) = power (transportProduct e μ) m (e (chainGenerator (F := F) hn0 k))
    rw [← transport_power, hgen]
  · rintro _ ⟨u, hu, rfl⟩ hne
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hne
    obtain ⟨r, hr, hr0⟩ := hroots u hu hu0
    refine ⟨e r, ?_, ?_⟩
    · rw [← transport_power, hr]
      rfl
    · rw [← transport_power]
      exact fun h => hr0 ((LinearEquiv.map_eq_zero_iff e).mp h)
  · rw [hfin, Module.finrank_fin_fun]

def piProduct {F A : Type*} [Field F] [AddCommGroup A] [Module F A] (ι : Type*)
    (μ : BilinearProduct F A) : BilinearProduct F (ι → A) :=
  LinearMap.mk₂ F (fun x y i => μ (x i) (y i))
    (fun x x' y => by
      funext i
      simp)
    (fun r x y => by
      funext i
      simp)
    (fun x y y' => by
      funext i
      simp)
    (fun r x y => by
      funext i
      simp)

section Pi

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] {ι : Type*}
  (μ : BilinearProduct F A)

theorem piProduct_apply (x y : ι → A) (i : ι) : piProduct ι μ x y i = μ (x i) (y i) := rfl

theorem pi_commAssoc (h : IsCommAssocProduct μ) : IsCommAssocProduct (piProduct ι μ) := by
  refine ⟨fun x y z => ?_, fun x y => ?_⟩
  · funext i
    simp only [piProduct_apply]
    exact h.1 _ _ _
  · funext i
    simp only [piProduct_apply]
    exact h.2 _ _

theorem pi_power (n : ℕ) (x : ι → A) (i : ι) :
    power (piProduct ι μ) n x i = power μ n (x i) :=
  power_map (piProduct ι μ) μ (fun x => x i) (fun _ _ => rfl) n x

theorem pi_productsVanish {k : ℕ} (h : ProductsVanish (binaryProduct μ) k) :
    ProductsVanish (binaryProduct (piProduct ι μ)) k := by
  refine ⟨h.1, fun xs z hlen => funext fun i => ?_⟩
  have hm := foldr_map (binaryProduct (piProduct ι μ)) (binaryProduct μ) (fun x : ι → A => x i)
    (fun _ _ => rfl) xs z
  rw [Pi.zero_apply]
  refine hm.trans (h.2 _ _ ?_)
  rw [List.length_map]
  exact hlen

end Pi

theorem pi_transport (F : Type) [Field F] {A : Type} [AddCommGroup A] [Module F A]
    [FiniteDimensional F A] (k N j n : ℕ) (hN : finrank F A * k = N) (μ : BilinearProduct F A)
    (W : Submodule F A) (hμ : IsCommAssocProduct μ) (hv : ProductsVanish (binaryProduct μ) j)
    (hW : ConsistsOfPowers μ n W) :
    ∃ (ν : BilinearProduct F (Fin N → F)) (W' : Submodule F (Fin N → F)),
      IsCommAssocProduct ν ∧ ProductsVanish (binaryProduct ν) j ∧ ConsistsOfPowers ν n W' ∧
      finrank F W' = k * finrank F W := by
  have hB : finrank F (Fin k → A) = finrank F (Fin N → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_fin_fun, ← hN, Nat.mul_comm]
  let e := LinearEquiv.ofFinrankEq (Fin k → A) (Fin N → F) hB
  let L : (Fin k → W) →ₗ[F] Fin k → A := LinearMap.pi fun i => W.subtype ∘ₗ LinearMap.proj i
  have hL : Function.Injective L := by
    intro v w h
    funext i
    exact Subtype.ext (congrFun h i)
  have hP : ConsistsOfPowers (piProduct (Fin k) μ) n (LinearMap.range L) := by
    rintro _ ⟨v, rfl⟩
    choose r hr using fun i => hW (v i) (v i).2
    exact ⟨r, funext fun i => (pi_power μ n r i).trans (hr i)⟩
  refine ⟨transportProduct e (piProduct (Fin k) μ), (LinearMap.range L).map e.toLinearMap,
    transport_commAssoc e _ (pi_commAssoc μ hμ),
    transport_productsVanish e _ (pi_productsVanish μ hv),
    transport_consistsOfPowers e _ n _ hP, ?_⟩
  rw [LinearEquiv.finrank_map_eq, LinearMap.finrank_range_of_inj hL, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem cor_target_multiple (F : Type) [Field F] [IsAlgClosed F] (k : ℕ) :
    ((2 : F) ≠ 0 →
      ∃ (μ : BilinearProduct F (Fin (7 * k) → F)) (W : Submodule F (Fin (7 * k) → F)),
        IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) 4 ∧ ConsistsOfPowers μ 2 W ∧
        2 * finrank F W = finrank F (Fin (7 * k) → F) + k) ∧
    (∀ n : ℕ, 3 ≤ n → (n : F) ≠ 0 →
      ∃ (μ : BilinearProduct F (Fin (k * (3 * n - 1)) → F))
        (W : Submodule F (Fin (k * (3 * n - 1)) → F)),
        IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) (n + 2) ∧
        ConsistsOfPowers μ n W ∧ n * finrank F W = finrank F (Fin (k * (3 * n - 1)) → F) + k) := by
  refine ⟨fun h2 => ?_, fun n hn hnF => ?_⟩
  · obtain ⟨μ, W, hμ, hv, hd, hW, -⟩ := thm_target_seven F h2
    obtain ⟨ν, W', h1, h2', h3, h4⟩ := pi_transport F k (7 * k) 4 2
      (by rw [Module.finrank_fin_fun]) μ W hμ hv hW
    refine ⟨ν, W', h1, h2', h3, ?_⟩
    rw [h4, hd, Module.finrank_fin_fun]
    ring
  · obtain ⟨μ, W, hμ, hv, hd, hW, -⟩ := thm_target_three F n hn hnF
    obtain ⟨ν, W', h1, h2', h3, h4⟩ := pi_transport F k (k * (3 * n - 1)) (n + 2) n
      (by rw [Module.finrank_fin_fun]; exact Nat.mul_comm _ _) μ W hμ hv hW
    refine ⟨ν, W', h1, h2', h3, ?_⟩
    rw [h4, hd, Module.finrank_fin_fun]
    have ht : 3 * n - 1 + 1 = 3 * n := by omega
    calc n * (k * 3) = k * (3 * n - 1 + 1) := by rw [ht]; ring
      _ = k * (3 * n - 1) + k := Nat.mul_succ k (3 * n - 1)

end P0056
