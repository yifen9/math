module

public import P0051.Theorems

@[expose] public section

namespace P0051

open B0162 B0162.Statements Finset Module

noncomputable section

variable {n : ℕ}

theorem finite_submodule (n : ℕ) : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  Finite.of_injective (fun U : Submodule (ZMod 2) (Fin n → ZMod 2) => (U : Set (Fin n → ZMod 2)))
    SetLike.coe_injective

theorem finite_linearMap (n k : ℕ) :
    Finite ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) :=
  Finite.of_injective (fun π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) =>
    (π : (Fin n → ZMod 2) → (Fin k → ZMod 2))) DFunLike.coe_injective

theorem exists_linearMap_ker_eq {k : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hk : finrank (ZMod 2) U + k = n) :
    ∃ π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2),
      LinearMap.ker π = U ∧ Function.Surjective π := by
  have hdim : finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ U) = finrank (ZMod 2) (Fin k → ZMod 2) := by
    have := Submodule.finrank_quotient_add_finrank U
    rw [finrank_fin_fun] at this ⊢
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hdim
  exact ⟨e.toLinearMap.comp U.mkQ, by rw [LinearEquiv.ker_comp, Submodule.ker_mkQ],
    e.surjective.comp U.mkQ_surjective⟩

theorem map_eq_map_iff {k : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)} (h : LinearMap.ker π = U)
    (x y : Fin n → ZMod 2) : π x = π y ↔ x - y ∈ U := by
  rw [← h, LinearMap.mem_ker, map_sub, sub_eq_zero]

theorem cor_quotient (C : Finset (Fin n → ZMod 2)) (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hU : ∀ x, ∃ c ∈ C, x - c ∈ U) :
    ∃ π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - finrank (ZMod 2) U) → ZMod 2),
      LinearMap.ker π = U ∧ Function.Surjective π ∧ ∀ y, ∃ c ∈ C, π c = y := by
  have hle : finrank (ZMod 2) U ≤ n := by
    have := Submodule.finrank_le U
    rwa [finrank_fin_fun] at this
  obtain ⟨π, hker, hsurj⟩ := exists_linearMap_ker_eq (k := n - finrank (ZMod 2) U) U (by omega)
  refine ⟨π, hker, hsurj, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨c, hc, hxc⟩ := hU x
  refine ⟨c, hc, (map_eq_map_iff hker c x).2 ?_⟩
  rw [← neg_sub]
  exact U.neg_mem hxc

theorem cor_least_cover (d : ℕ) (C : Finset (Fin n → ZMod 2)) (hd : 1 ≤ d)
    (hC : IsCommonZeroSet d C) (hne : C.Nonempty) :
    ∃ k : ℕ, (∃ U : Submodule (ZMod 2) (Fin n → ZMod 2), finrank (ZMod 2) U = k ∧
        ∀ x, ∃ c ∈ C, x - c ∈ U) ∧
      (∀ U : Submodule (ZMod 2) (Fin n → ZMod 2), (∀ x, ∃ c ∈ C, x - c ∈ U) →
        k ≤ finrank (ZMod 2) U) ∧
      ⌈(n : ℝ) - Real.logb 2 C.card⌉₊ ≤ k ∧
      k ≤ min n ⌈(n : ℝ) - Real.logb 2 C.card +
        32 * d * Real.logb 2 (2 + ((n : ℝ) - Real.logb 2 C.card) / d)⌉₊ := by
  classical
  have h := thm_cover n d C hd hC hne
  dsimp only at h
  obtain ⟨h1, h2, h3⟩ := h
  have htop : ∀ x, ∃ c ∈ C, x - c ∈ (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) :=
    fun _ => ⟨hne.choose, hne.choose_spec, Submodule.mem_top⟩
  have hex : ∃ k, ∃ U : Submodule (ZMod 2) (Fin n → ZMod 2), finrank (ZMod 2) U = k ∧
      ∀ x, ∃ c ∈ C, x - c ∈ U := ⟨n, ⊤, by simp, htop⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun U hU => Nat.find_min' hex ⟨U, rfl, hU⟩, ?_, ?_⟩
  · obtain ⟨U, hU1, hU2⟩ := Nat.find_spec hex
    rw [← hU1]
    exact Nat.ceil_le.2 (h2 U hU2)
  · refine le_min (Nat.find_min' hex ⟨⊤, by simp, htop⟩) ?_
    obtain ⟨U, hU1, hU2⟩ := h1 _ h3
    exact (Nat.find_min' hex ⟨U, rfl, hU2⟩).trans hU1

theorem exists_submodule_finrank_eq {t : ℕ} (htn : t ≤ n) :
    ∃ U : Submodule (ZMod 2) (Fin n → ZMod 2), finrank (ZMod 2) U = t := by
  let b : Fin t → Fin n → ZMod 2 := fun i => Pi.basisFun (ZMod 2) (Fin n) (Fin.castLE htn i)
  have hb : LinearIndependent (ZMod 2) b :=
    (Pi.basisFun (ZMod 2) (Fin n)).linearIndependent.comp _ (Fin.castLE_injective htn)
  exact ⟨Submodule.span (ZMod 2) (Set.range b), by rw [finrank_span_eq_card hb, Fintype.card_fin]⟩

open Classical in
theorem cor_good_subspace (d t : ℕ) (ε δ : ℝ) (C : Finset (Fin n → ZMod 2)) (hd : 1 ≤ d)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : IsCommonZeroSet d C)
    (hne : C.Nonempty)
    (ht : (n : ℝ) - Real.logb 2 C.card + 32 * (d * Real.logb 2 (2 + ((n : ℝ) -
      Real.logb 2 C.card) / d) + Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ)) ≤ t)
    (htn : t ≤ n) :
    ∃ U : Submodule (ZMod 2) (Fin n → ZMod 2), finrank (ZMod 2) U = t ∧
      ∃ π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - t) → ZMod 2), LinearMap.ker π = U ∧
        Function.Surjective π ∧ (∀ y, ∃ c ∈ C, π c = y) ∧
        ∀ y, (1 - ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) ≤
            ((C.filter fun c => π c = y).card : ℝ) ∧
          ((C.filter fun c => π c = y).card : ℝ) ≤
            (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) := by
  have := finite_submodule n
  have hR := thm_hashing n d t ε δ C hd hε hε' hδ hδ' hC hne
  dsimp only at hR
  have hbad := hR ht htn
  obtain ⟨U₀, hU₀⟩ := exists_submodule_finrank_eq htn
  have : Nonempty {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U = t} :=
    ⟨⟨U₀, hU₀⟩⟩
  have hpos : (0 : ℝ) <
      Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U = t} := by
    exact_mod_cast Nat.card_pos
  have hgood : ∃ U : Submodule (ZMod 2) (Fin n → ZMod 2), finrank (ZMod 2) U = t ∧
      ∀ x, (1 - ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) ≤
          ((C.filter fun c => c - x ∈ U).card : ℝ) ∧
        ((C.filter fun c => c - x ∈ U).card : ℝ) ≤
          (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) := by
    by_contra hno
    have hall : ∀ U : Submodule (ZMod 2) (Fin n → ZMod 2), finrank (ZMod 2) U = t →
        ∃ x, ¬ ((1 - ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) ≤
          ((C.filter fun c => c - x ∈ U).card : ℝ) ∧
        ((C.filter fun c => c - x ∈ U).card : ℝ) ≤
          (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card))) := by
      intro U hU
      by_contra hx
      exact hno ⟨U, hU, fun x => by
        by_contra hq
        exact hx ⟨x, hq⟩⟩
    have hle := Nat.card_le_card_of_injective
      (fun U : {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U = t} =>
        (⟨U.1, U.2, hall U.1 U.2⟩ : {U : Submodule (ZMod 2) (Fin n → ZMod 2) //
          finrank (ZMod 2) U = t ∧ ∃ x, ¬ ((1 - ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) -
            Real.logb 2 C.card)) ≤ ((C.filter fun c => c - x ∈ U).card : ℝ) ∧
          ((C.filter fun c => c - x ∈ U).card : ℝ) ≤
            (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)))}))
      fun U V h => Subtype.ext (by
        have h' := Subtype.ext_iff.1 h
        exact h')
    have hle' := (Nat.cast_le (α := ℝ)).2 hle
    nlinarith
  obtain ⟨U, hUt, hload⟩ := hgood
  obtain ⟨π, hker, hsurj⟩ := exists_linearMap_ker_eq (k := n - t) U (by omega)
  have hfib : ∀ x, C.filter (fun c => π c = π x) = C.filter (fun c => c - x ∈ U) := fun x =>
    Finset.filter_congr fun c _ => map_eq_map_iff hker c x
  have hμ : 0 < (1 - ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
  have hloads : ∀ y, (1 - ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) ≤
        ((C.filter fun c => π c = y).card : ℝ) ∧
      ((C.filter fun c => π c = y).card : ℝ) ≤
        (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [hfib x]
    exact hload x
  refine ⟨U, hUt, π, hker, hsurj, fun y => ?_, hloads⟩
  have hcard : 0 < (C.filter fun c => π c = y).card := by
    exact_mod_cast hμ.trans_le (hloads y).1
  obtain ⟨c, hc⟩ := Finset.card_pos.1 hcard
  rw [Finset.mem_filter] at hc
  exact ⟨c, hc.1, hc.2⟩

theorem natCard_surj_ker_eq {k : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hk : finrank (ZMod 2) U + k = n) :
    Nat.card {π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) //
        Function.Surjective π ∧ LinearMap.ker π = U} =
      Nat.card ((Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2)) := by
  have hdim : finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ U) = finrank (ZMod 2) (Fin k → ZMod 2) := by
    have := Submodule.finrank_quotient_add_finrank U
    rw [finrank_fin_fun] at this ⊢
    omega
  let g := LinearEquiv.ofFinrankEq _ _ hdim
  let e₁ : {π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) //
      Function.Surjective π ∧ LinearMap.ker π = U} ≃
      (((Fin n → ZMod 2) ⧸ U) ≃ₗ[ZMod 2] (Fin k → ZMod 2)) :=
    { toFun := fun π => (Submodule.quotEquivOfEq U (LinearMap.ker π.1) π.2.2.symm).trans
        (π.1.quotKerEquivOfSurjective π.2.1)
      invFun := fun e => ⟨e.toLinearMap.comp U.mkQ, e.surjective.comp U.mkQ_surjective,
        by rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]⟩
      left_inv := fun π => by
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        simp [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
      right_inv := fun e => by
        apply LinearEquiv.ext
        intro q
        obtain ⟨x, rfl⟩ := U.mkQ_surjective q
        simp [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk] }
  let e₂ : (((Fin n → ZMod 2) ⧸ U) ≃ₗ[ZMod 2] (Fin k → ZMod 2)) ≃
      ((Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2)) :=
    { toFun := fun e => g.symm.trans e
      invFun := fun σ => g.trans σ
      left_inv := fun e => by
        apply LinearEquiv.ext
        intro q
        simp
      right_inv := fun σ => by
        apply LinearEquiv.ext
        intro w
        simp }
  exact Nat.card_congr (e₁.trans e₂)

theorem natCard_surj_filter {k : ℕ} (R : Submodule (ZMod 2) (Fin n → ZMod 2) → Prop) :
    Nat.card {π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) //
        Function.Surjective π ∧ R (LinearMap.ker π)} =
      Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U + k = n ∧ R U} *
        Nat.card ((Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2)) := by
  classical
  have := finite_submodule n
  have := finite_linearMap n k
  let _ : Fintype {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U + k = n ∧ R U} :=
    Fintype.ofFinite _
  have hdim : ∀ π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2), Function.Surjective π →
      finrank (ZMod 2) (LinearMap.ker π) + k = n := by
    intro π hπ
    have h1 := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.2 hπ, finrank_top, finrank_fin_fun, finrank_fin_fun] at h1
    omega
  let F : {π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) //
      Function.Surjective π ∧ R (LinearMap.ker π)} →
      {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U + k = n ∧ R U} :=
    fun π => ⟨LinearMap.ker π.1, hdim π.1 π.2.1, π.2.2⟩
  have hfib : ∀ U : {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U + k = n ∧ R U},
      Nat.card {π // F π = U} = Nat.card ((Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2)) := by
    intro U
    rw [← natCard_surj_ker_eq U.1 U.2.1]
    exact Nat.card_congr
      { toFun := fun π => ⟨π.1.1, π.1.2.1, congrArg Subtype.val π.2⟩
        invFun := fun π => ⟨⟨π.1, π.2.1, by rw [π.2.2]; exact U.2.2⟩, Subtype.ext π.2.2⟩
        left_inv := fun π => rfl
        right_inv := fun π => rfl }
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv F), Nat.card_sigma]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

open Classical in
theorem cor_surjections (d t : ℕ) (ε δ : ℝ) (C : Finset (Fin n → ZMod 2)) (hd : 1 ≤ d)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : IsCommonZeroSet d C)
    (hne : C.Nonempty)
    (ht : (n : ℝ) - Real.logb 2 C.card + 32 * (d * Real.logb 2 (2 + ((n : ℝ) -
      Real.logb 2 C.card) / d) + Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ)) ≤ t)
    (htn : t ≤ n) :
    (Nat.card {π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - t) → ZMod 2) //
        Function.Surjective π ∧ ∃ y, ¬ ((1 - ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) -
          Real.logb 2 C.card)) ≤ ((C.filter fun c => π c = y).card : ℝ) ∧
          ((C.filter fun c => π c = y).card : ℝ) ≤
            (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)))} : ℝ) ≤
      δ * Nat.card {π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - t) → ZMod 2) //
        Function.Surjective π} := by
  have hR := thm_hashing n d t ε δ C hd hε hε' hδ hδ' hC hne
  dsimp only at hR
  have hbad := hR ht htn
  set μ := (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) with hμ
  have hiff : ∀ π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - t) → ZMod 2), Function.Surjective π →
      ((∃ y, ¬ ((1 - ε) * μ ≤ ((C.filter fun c => π c = y).card : ℝ) ∧
          ((C.filter fun c => π c = y).card : ℝ) ≤ (1 + ε) * μ)) ↔
        ∃ x, ¬ ((1 - ε) * μ ≤ ((C.filter fun c => c - x ∈ LinearMap.ker π).card : ℝ) ∧
          ((C.filter fun c => c - x ∈ LinearMap.ker π).card : ℝ) ≤ (1 + ε) * μ)) := by
    intro π hπ
    have hfib : ∀ x, C.filter (fun c => π c = π x) =
        C.filter (fun c => c - x ∈ LinearMap.ker π) := fun x =>
      Finset.filter_congr fun c _ => map_eq_map_iff rfl c x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hπ y
      exact ⟨x, by rwa [← hfib x]⟩
    · rintro ⟨x, hx⟩
      exact ⟨π x, by rwa [hfib x]⟩
  have e1 := natCard_surj_filter (k := n - t) (fun U => ∃ x, ¬ ((1 - ε) * μ ≤
    ((C.filter fun c => c - x ∈ U).card : ℝ) ∧
      ((C.filter fun c => c - x ∈ U).card : ℝ) ≤ (1 + ε) * μ))
  have e2 := natCard_surj_filter (n := n) (k := n - t) (fun _ => True)
  have c1 : Nat.card {π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - t) → ZMod 2) //
        Function.Surjective π ∧ ∃ y, ¬ ((1 - ε) * μ ≤ ((C.filter fun c => π c = y).card : ℝ) ∧
          ((C.filter fun c => π c = y).card : ℝ) ≤ (1 + ε) * μ)} =
      Nat.card {π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - t) → ZMod 2) //
        Function.Surjective π ∧ ∃ x, ¬ ((1 - ε) * μ ≤
          ((C.filter fun c => c - x ∈ LinearMap.ker π).card : ℝ) ∧
          ((C.filter fun c => c - x ∈ LinearMap.ker π).card : ℝ) ≤ (1 + ε) * μ)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun π =>
      ⟨fun h => ⟨h.1, (hiff π h.1).1 h.2⟩, fun h => ⟨h.1, (hiff π h.1).2 h.2⟩⟩)
  have c2 : Nat.card {π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - t) → ZMod 2) //
        Function.Surjective π} =
      Nat.card {π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - t) → ZMod 2) //
        Function.Surjective π ∧ True} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun π => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩)
  have c3 : Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) //
        finrank (ZMod 2) U + (n - t) = n ∧ True} =
      Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U = t} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun U =>
      ⟨fun h => by
        have h1 := h.1
        have := Submodule.finrank_le U
        rw [finrank_fin_fun] at this
        omega,
        fun h => ⟨by omega, trivial⟩⟩)
  have c4 : Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) //
        finrank (ZMod 2) U + (n - t) = n ∧ ∃ x, ¬ ((1 - ε) * μ ≤
          ((C.filter fun c => c - x ∈ U).card : ℝ) ∧
          ((C.filter fun c => c - x ∈ U).card : ℝ) ≤ (1 + ε) * μ)} =
      Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U = t ∧
        ∃ x, ¬ ((1 - ε) * μ ≤ ((C.filter fun c => c - x ∈ U).card : ℝ) ∧
          ((C.filter fun c => c - x ∈ U).card : ℝ) ≤ (1 + ε) * μ)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun U =>
      ⟨fun h => ⟨by
          have h1 := h.1
          have := Submodule.finrank_le U
          rw [finrank_fin_fun] at this
          omega, h.2⟩,
        fun h => ⟨by have h1 := h.1; omega, h.2⟩⟩)
  rw [c1, e1, c4, c2, e2, c3]
  push_cast
  have hm : (0 : ℝ) ≤ Nat.card ((Fin (n - t) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - t) → ZMod 2)) :=
    Nat.cast_nonneg _
  nlinarith

end

end P0051
