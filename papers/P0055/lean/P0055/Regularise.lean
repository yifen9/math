module

public import P0055.Split

public section

namespace P0055

open B0169

section

open Module LinearMap

variable {E : Type*} [Field E] [Fintype E] {E₃ : Type*} [Field E₃] [Fintype E₃] [Algebra E E₃]
  {W : Type} [AddCommGroup W] [Module E W] [FiniteDimensional E W]

theorem exists_hasSlopeGT_le_of_drop (hE₃ : finrank E E₃ = 3)
    (B₀ : Submodule E (W →ₗ[E] W →ₗ[E] E)) (L : ℕ) :
    ∀ n : ℕ, ∀ U : Submodule E W, finrank E (B₀.map (bilinComp U.subtype)) ≤ n →
      ∃ U' : Submodule E W, U' ≤ U ∧
        finrank E (B₀.map (bilinComp U'.subtype)) ≤ finrank E (B₀.map (bilinComp U.subtype)) ∧
        finrank E U + 8 * L * finrank E (B₀.map (bilinComp U'.subtype)) ≤
          finrank E U' + 8 * L * finrank E (B₀.map (bilinComp U.subtype)) ∧
        HasSlopeGT (B₀.map (bilinComp U'.subtype)) L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hU
  by_cases h : HasSlopeGT (B₀.map (bilinComp U.subtype)) L
  · exact ⟨U, le_rfl, le_rfl, le_rfl, h⟩
  simp only [HasSlopeGT] at h
  push Not at h
  obtain ⟨D, hDB, hD0, hD⟩ := h
  obtain ⟨X', Y', h1, h2, h0⟩ :=
    exists_vanishing_restriction_submodule hE₃ D (L * finrank E D) hD
  set Z : Submodule E U := X' ⊓ Y'
  have hZ : finrank E U + finrank E U ≤ finrank E Z + finrank E U + 8 * (L * finrank E D) := by
    have e : finrank E ↥(X' ⊔ Y') + finrank E Z = finrank E X' + finrank E Y' :=
      Submodule.finrank_sup_add_finrank_inf_eq X' Y'
    have f := Submodule.finrank_le (X' ⊔ Y')
    omega
  set U₁ : Submodule E W := Z.map U.subtype
  have hU₁ : U₁ ≤ U := Submodule.map_subtype_le U Z
  have hrank : finrank E Z = finrank E U₁ :=
    (Submodule.equivMapOfInjective U.subtype Subtype.val_injective Z).finrank_eq
  set ι := Submodule.inclusion hU₁
  have hsub : U.subtype ∘ₗ ι = U₁.subtype := Submodule.subtype_comp_inclusion U₁ U hU₁
  have hmap : B₀.map (bilinComp U₁.subtype) =
      (B₀.map (bilinComp U.subtype)).map (bilinComp ι) := by
    rw [← hsub, bilinComp_comp, Submodule.map_comp]
  have hker : D ≤ ker (bilinComp ι) := by
    intro β hβ
    rw [LinearMap.mem_ker]
    refine LinearMap.ext₂ fun x y => ?_
    have hmemZ : ∀ x : U₁, ι x ∈ Z := by
      intro x
      obtain ⟨z, hz, e⟩ := x.2
      have hx : ι x = z := Subtype.ext ((Submodule.coe_inclusion hU₁ x).trans e.symm)
      rw [hx]
      exact hz
    rw [bilinComp_apply]
    exact h0 β hβ (ι x) (Submodule.mem_inf.1 (hmemZ x)).1 (ι y) (Submodule.mem_inf.1 (hmemZ y)).2
  have : Module.Finite E (↥U →ₗ[E] ↥U →ₗ[E] E) := Module.Finite.linearMap E E _ _
  have hdim := finrank_map_add_finrank_le (bilinComp ι) hDB hker
  rw [← hmap] at hdim
  have hpos : 0 < finrank E D := Nat.pos_of_ne_zero fun h => hD0 (eq_bot_of_finrank_eq_zero D h)
  obtain ⟨U', hU'U₁, hb', hc, hs⟩ :=
    ih (finrank E (B₀.map (bilinComp U₁.subtype))) (by omega) U₁ le_rfl
  refine ⟨U', hU'U₁.trans hU₁, by omega, ?_, hs⟩
  have hm := Nat.mul_le_mul_left (8 * L) hdim
  rw [mul_add] at hm
  have e : 8 * (L * finrank E D) = 8 * L * finrank E D := by ring
  rw [e] at hZ
  linarith

theorem exists_hasSlopeGT_of_drop (hE₃ : finrank E E₃ = 3)
    (B₀ : Submodule E (W →ₗ[E] W →ₗ[E] E)) (L : ℕ) :
    ∃ U : Submodule E W, finrank E (B₀.map (bilinComp U.subtype)) ≤ finrank E B₀ ∧
      finrank E W ≤
        finrank E U + 8 * L * (finrank E B₀ - finrank E (B₀.map (bilinComp U.subtype))) ∧
      HasSlopeGT (B₀.map (bilinComp U.subtype)) L := by
  obtain ⟨U, -, hb, hc, hs⟩ := exists_hasSlopeGT_le_of_drop hE₃ B₀ L _ ⊤ le_rfl
  have h1 := Submodule.finrank_map_le (bilinComp (⊤ : Submodule E W).subtype) B₀
  rw [finrank_top] at hc
  refine ⟨U, hb.trans h1, ?_, hs⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hb.trans h1)
  have h1' : finrank E (B₀.map (bilinComp (⊤ : Submodule E W).subtype)) ≤
      finrank E (B₀.map (bilinComp U.subtype)) + k := by
    rw [← hk]
    exact h1
  rw [hk, Nat.add_sub_cancel_left]
  have h2 := Nat.mul_le_mul_left (8 * L) h1'
  rw [mul_add] at h2
  linarith

end

section

open Module Finset Function B0055.Statements

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V]

theorem hasSymmetrisedProducts_of_pairTerms_drop {n : ℕ}
    (F : Fin n → V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (J : Fin n → Fin 10)
    (G : Fin n → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p) (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p)
    (hT : ∀ h, T h = ∑ t, F t (h (pairFirst (J t))) (h (pairSecond (J t))) *
      G t (h ∘ pairComplement (J t)))
    (hTs : ∀ (σ : Equiv.Perm (Fin 5)) h, T (h ∘ σ) = T h) :
    ∃ b₀ b : ℕ, b ≤ b₀ ∧ b₀ ≤ 2 * n ∧
      HasSymmetrisedProducts T (10240 * (b₀ - b) + 5 * b) := by
  let B₀ := Submodule.span (ZMod p) (Set.range (Fin.append F fun t => (F t).flip))
  have hB₀ : finrank (ZMod p) B₀ ≤ n + n := by
    have h := finrank_range_le_card (R := ZMod p) (Fin.append F fun t => (F t).flip)
    rw [Fintype.card_fin] at h
    exact h
  let _ : Fintype (GaloisField p 3) := Fintype.ofFinite _
  obtain ⟨U, hBU, hU, hslope⟩ :=
    exists_hasSlopeGT_of_drop (E₃ := GaloisField p 3) (GaloisField.finrank p (by norm_num))
      B₀ 1280
  have h1 := hasSymmetrisedProducts_of_slope freeCoordinates hslope
    ((isFlipStable_span_append F).map_bilinComp U.subtype) (fun t => bilinComp U.subtype (F t))
    (fun t => Submodule.mem_map_of_mem (Submodule.subset_span ⟨Fin.castAdd n t,
      by rw [Fin.append_left]⟩)) J (fun t => (G t).compLinearMap fun _ => U.subtype)
    (T.compLinearMap fun _ => U.subtype) (fun h => hT fun j => (h j : V))
    (fun σ h => hTs σ fun j => (h j : V))
  refine ⟨finrank (ZMod p) B₀, finrank (ZMod p) (B₀.map (bilinComp U.subtype)), hBU,
    by omega, ?_⟩
  exact (HasSymmetrisedProducts.of_subspace T U hU h1).mono (by omega)

end

section

open Finset Function B0055.Statements

theorem cor_split_cost_drop (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V]
    [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p)
    (r : ℕ) (A : Fin r → Finset (Fin 5)) (a : (j : Fin r) → (A j → V) →ₘₗ[ZMod p] ZMod p)
    (b : (j : Fin r) → (((A j)ᶜ : Finset (Fin 5)) → V) →ₘₗ[ZMod p] ZMod p)
    (hA : ∀ j, (A j).Nonempty ∧ (A j)ᶜ.Nonempty)
    (hT : ∀ h, T h = ∑ j, a j (fun i => h i) * b j (fun i => h i))
    (hTs : ∀ (σ : Equiv.Perm (Fin 5)) (h : Fin 5 → V), T (h ∘ σ) = T h) :
    ∃ b₀ b₁ : ℕ, b₁ ≤ b₀ ∧
      b₀ ≤ 2 * (univ.filter fun j => (A j).card = 2 ∨ (A j).card = 3).card ∧
      HasSymmetrisedProducts T ((univ.filter fun j => (A j).card = 1 ∨ (A j).card = 4).card +
        (10240 * (b₀ - b₁) + 5 * b₁)) := by
  let U := univ.filter fun j : Fin r => (A j).card = 1 ∨ (A j).card = 4
  let W := univ.filter fun j : Fin r => (A j).card = 2 ∨ (A j).card = 3
  have hcard : ∀ j, 1 ≤ (A j).card ∧ (A j).card ≤ 4 := fun j => by
    have h1 := (hA j).1.card_pos
    have h2 := (hA j).2.card_pos
    rw [card_compl, Fintype.card_fin] at h2
    omega
  have hUW : univ.filter (fun j : Fin r => ¬((A j).card = 1 ∨ (A j).card = 4)) = W :=
    filter_congr fun j _ => by
      have := hcard j
      constructor <;> intro hh <;> omega
  have hsplit : ∀ h : Fin 5 → V, T h = ∑ j ∈ U, a j (fun i => h i) * b j (fun i => h i) +
      ∑ j ∈ W, a j (fun i => h i) * b j (fun i => h i) := fun h => by
    rw [hT h, ← hUW]
    exact (sum_filter_add_sum_filter_not univ _ _).symm
  have key₁ : ∀ j, j ∈ U → ∃ (i : Fin 5) (ψ : Module.Dual (ZMod p) V), ∀ h : Fin 5 → V,
      ψ (h i) = 0 → a j (fun x => h x) * b j (fun x => h x) = 0 := by
    intro j hj
    rcases (mem_filter.1 hj).2 with h1 | h4
    · obtain ⟨i, ψ, hψ⟩ := exists_dual_of_card_eq_one h1 (a j)
      exact ⟨i, ψ, fun h hh => by rw [hψ, hh, zero_mul]⟩
    · have hc : (A j)ᶜ.card = 1 := by rw [card_compl, Fintype.card_fin, h4]
      obtain ⟨i, ψ, hψ⟩ := exists_dual_of_card_eq_one hc (b j)
      exact ⟨i, ψ, fun h hh => by rw [hψ, hh, mul_zero]⟩
  have key₂ : ∀ j, j ∈ W → ∃ (J : Fin 10) (F : LinearMap.BilinForm (ZMod p) V)
      (G : (Fin 3 → V) →ₘₗ[ZMod p] ZMod p), ∀ h : Fin 5 → V,
        a j (fun x => h x) * b j (fun x => h x) =
          F (h (pairFirst J)) (h (pairSecond J)) * G (h ∘ pairComplement J) := by
    intro j hj
    rcases (mem_filter.1 hj).2 with h2 | h3
    · obtain ⟨J, hJ⟩ := exists_pairSet_of_card_eq_two (A j) h2
      obtain ⟨F, hF⟩ :=
        exists_bilinForm_of_eq_pair (a j) (ne_of_lt (pairFirst_lt_pairSecond J)) hJ
      obtain ⟨G, hG⟩ := exists_trilinear_of_eq_compl_pairSet (b j) J (by rw [hJ])
      exact ⟨J, F, G, fun h => by rw [hF, hG]⟩
    · have hc : (A j)ᶜ.card = 2 := by rw [card_compl, Fintype.card_fin, h3]
      obtain ⟨J, hJ⟩ := exists_pairSet_of_card_eq_two (A j)ᶜ hc
      obtain ⟨F, hF⟩ :=
        exists_bilinForm_of_eq_pair (b j) (ne_of_lt (pairFirst_lt_pairSecond J)) hJ
      obtain ⟨G, hG⟩ :=
        exists_trilinear_of_eq_compl_pairSet (a j) J (by rw [← hJ, compl_compl])
      exact ⟨J, F, G, fun h => by rw [hF, hG, mul_comm]⟩
  choose! i ψ hψ using key₁
  choose! J F G hFG using key₂
  let eU := U.equivFin
  let eW := W.equivFin
  let ψ' : Fin U.card → Module.Dual (ZMod p) V := fun t => ψ (eU.symm t)
  let W₀ := B0066.commonKernel ψ'
  have hker : ∀ h : Fin 5 → V, (∀ x, h x ∈ W₀) →
      T h = ∑ t : Fin W.card, F (eW.symm t) (h (pairFirst (J (eW.symm t))))
        (h (pairSecond (J (eW.symm t)))) * G (eW.symm t) (h ∘ pairComplement (J (eW.symm t))) := by
    intro h hh
    rw [hsplit h]
    have h0 : ∑ j ∈ U, a j (fun x => h x) * b j (fun x => h x) = 0 := by
      refine sum_eq_zero fun j hj => hψ j hj h ?_
      have := B0066.mem_commonKernel.1 (hh (i j)) (eU ⟨j, hj⟩)
      simpa [ψ'] using this
    rw [h0, zero_add, ← sum_coe_sort W]
    rw [← Equiv.sum_comp eW.symm]
    exact sum_congr rfl fun t _ => hFG _ (eW.symm t).2 h
  obtain ⟨b₀, b₁, hb, hb₀, h1⟩ := hasSymmetrisedProducts_of_pairTerms_drop
    (fun t => bilinComp W₀.subtype (F (eW.symm t))) (fun t => J (eW.symm t))
    (fun t => (G (eW.symm t)).compLinearMap fun _ => W₀.subtype)
    (T.compLinearMap fun _ => W₀.subtype) (fun h => hker (fun j => (h j : V)) fun x => (h x).2)
    (fun σ h => hTs σ fun j => (h j : V))
  exact ⟨b₀, b₁, hb, hb₀, HasSymmetrisedProducts.of_commonKernel T ψ' h1⟩

theorem symmetrisedProductsBound_five_drop :
    B0169.Statements.SymmetrisedProductsBound 5 (fun r => 20480 * r) := by
  refine symmetrisedProductsBound_of_fixedLength (fun p _ V _ _ _ T r hTs hT => ?_)
    (by intro x y hxy; exact Nat.mul_le_mul_left 20480 hxy)
  obtain ⟨A, a, b, hA, hTe⟩ := hT
  obtain ⟨b₀, b₁, hb, hb₀, m, M, ℓ, k, S, c, hc, hrest⟩ :=
    cor_split_cost_drop p V T r A a b hA hTe hTs
  refine ⟨m, M, ℓ, k, S, c, hc.trans ?_, hrest⟩
  have hsub : (univ.filter fun j : Fin r => (A j).card = 1 ∨ (A j).card = 4).card ≤
      (univ.filter fun j : Fin r => ¬((A j).card = 2 ∨ (A j).card = 3)).card :=
    card_le_card fun j hj => by
      simp only [mem_filter] at hj ⊢
      exact ⟨hj.1, by omega⟩
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
    fun j : Fin r => (A j).card = 2 ∨ (A j).card = 3
  rw [card_univ, Fintype.card_fin] at hsum
  show _ ≤ 20480 * r
  omega

end

end P0055
