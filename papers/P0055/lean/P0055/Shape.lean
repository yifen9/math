module

public import P0055.Split

public section

namespace P0055

open Module Finset Function B0055 B0055.Statements B0169 B0169.FixedLength

section

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

def HasPairShape (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p) (n b₀ : ℕ) : Prop :=
  ∃ (m b : ℕ) (ℓ : Fin m → Module.Dual (ZMod p) V) (S : Fin b → LinearMap.BilinForm (ZMod p) V)
    (C : Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p),
    b ≤ b₀ ∧ m + 2 * b ≤ n ∧ (∀ i x y, S i x y = S i y x) ∧
    (∀ i (ρ : Equiv.Perm (Fin 3)) (h : Fin 3 → V), C i (h ∘ ρ) = C i h) ∧
    (IsClassical p T → ∀ i, IsClassical p (B0066.bilinFormMultilinear (S i)) ∧
      IsClassical p (C i)) ∧
    ∀ h : Fin 5 → V, (∀ j t, ℓ t (h j) = 0) →
      T h = ∑ j : Fin 10, ∑ i, S i (h (pairFirst j)) (h (pairSecond j)) *
        C i (h ∘ pairComplement j)

theorem HasPairShape.mono {T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p} {n n' b₀ b₀' : ℕ}
    (h : HasPairShape T n b₀) (hn : n ≤ n') (hb : b₀ ≤ b₀') : HasPairShape T n' b₀' := by
  obtain ⟨m, b, ℓ, S, C, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨m, b, ℓ, S, C, h1.trans hb, h2.trans hn, h3, h4, h5, h6⟩

theorem HasPairShape.of_subspace [FiniteDimensional (ZMod p) V]
    (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p) (U : Submodule (ZMod p) V) {c n b₀ : ℕ}
    (hc : finrank (ZMod p) V ≤ finrank (ZMod p) U + c)
    (hU : HasPairShape (T.compLinearMap fun _ => U.subtype) n b₀) :
    HasPairShape T (c + n) b₀ := by
  obtain ⟨m, b, ℓ, S, C, hb, hcount, hS, hC, hcl, heq⟩ := hU
  let e := Module.finBasis (ZMod p) (V ⧸ U)
  have ha : finrank (ZMod p) (V ⧸ U) ≤ c := by
    have := Submodule.finrank_quotient_add_finrank U
    omega
  obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have hπU : ∀ u : U, π u = u := fun u => LinearMap.congr_fun hπ u
  refine ⟨finrank (ZMod p) (V ⧸ U) + m, b,
    Fin.append (fun t => e.coord t ∘ₗ U.mkQ) (fun t => ℓ t ∘ₗ π),
    fun i => (S i).compl₁₂ π π, fun i => (C i).compLinearMap fun _ => π, hb, by omega,
    fun i x y => hS i (π x) (π y), fun i ρ h => hC i ρ fun j => π (h j),
    fun hT i => ?_, fun h hh => ?_⟩
  · have hT' := isClassical_compLinearMap hT U.subtype
    refine ⟨?_, isClassical_compLinearMap (hcl hT' i).2 π⟩
    intro A y hA hy
    exact (hcl hT' i).1 A (fun j => π (y j)) hA fun a ha b hb => by rw [hy a ha b hb]
  · have hmem : ∀ j, h j ∈ U := by
      intro j
      have h0 : ∀ t, e.repr (U.mkQ (h j)) t = 0 := fun t => by
        simpa using hh j (Fin.castAdd m t)
      have h1 : e.repr (U.mkQ (h j)) = 0 := Finsupp.ext h0
      rw [LinearEquiv.map_eq_zero_iff] at h1
      exact (Submodule.Quotient.mk_eq_zero U).1 h1
    let w : Fin 5 → U := fun j => ⟨h j, hmem j⟩
    have hw : ∀ j, π (h j) = w j := fun j => hπU (w j)
    have hker : ∀ j t, ℓ t (w j) = 0 := fun j t => by
      have := hh j (Fin.natAdd (finrank (ZMod p) (V ⧸ U)) t)
      simpa [hw] using this
    have hT1 : T h = (T.compLinearMap fun _ => U.subtype) w := rfl
    rw [hT1, heq w hker]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    have hc' : (fun x => π ((h ∘ pairComplement j) x)) = w ∘ pairComplement j :=
      funext fun x => hw _
    show S i (w (pairFirst j)) (w (pairSecond j)) * C i (w ∘ pairComplement j) =
      S i (π (h (pairFirst j))) (π (h (pairSecond j))) *
        C i (fun x => π ((h ∘ pairComplement j) x))
    rw [hc', hw, hw]

theorem HasPairShape.of_commonKernel [FiniteDimensional (ZMod p) V]
    (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p) {c n b₀ : ℕ} (ψ : Fin c → Module.Dual (ZMod p) V)
    (hU : HasPairShape (T.compLinearMap fun _ => (B0066.commonKernel ψ).subtype) n b₀) :
    HasPairShape T (c + n) b₀ :=
  HasPairShape.of_subspace T _ (finrank_le_finrank_commonKernel_add ψ) hU

theorem pairShape_of_expansion {b s : ℕ} (β : Fin b → V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hβs : ∀ i : Fin b, i.val < s → (β i).flip = β i)
    (C : Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p)
    (hC : ∀ i ρ, permAction (ZMod p) V 3 ρ (C i) = C i) (hCs : ∀ i : Fin b, s ≤ i.val → C i = 0)
    (ν : Fin b → Fin b → Dual (ZMod p) V) (hν : ∀ a c, ν a c = ν c a)
    (hνs : ∀ a c : Fin b, s ≤ a.val ∨ s ≤ c.val → ν a c = 0)
    (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p)
    (hT : ∀ h, T h = pairExpansion β (fun _ => C) h + matchingExpansion β (fun _ => ν) h)
    (hcl : p = 2 → IsClassical p T → ∀ i x z,
      (∀ k : Fin b, k.val < s → β k x x = 0) → C i ![x, x, z] = 0) :
    HasPairShape T (5 * b) b := by
  let C'' : Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p :=
    fun i => C i + pairSum β fun _ l => if i < l then ν i l else 0
  have hC'' : ∀ i ρ, permAction (ZMod p) V 3 ρ (C'' i) = C'' i := fun i ρ => by
    show permAction (ZMod p) V 3 ρ (C i + pairSum β fun _ l => if i < l then ν i l else 0) =
      C i + pairSum β fun _ l => if i < l then ν i l else 0
    rw [map_add, hC i ρ, permAction_grouping hβs ν hνs i ρ]
  have hC''s : ∀ i : Fin b, s ≤ i.val → C'' i = 0 := fun i hi => by
    show C i + (pairSum β fun _ l => if i < l then ν i l else 0) = 0
    rw [hCs i hi, grouping_eq_zero ν hνs i hi, add_zero]
  let σ' : Fin b → LinearMap.BilinForm (ZMod p) V := fun i => if i.val < s then β i else 0
  have hσ' : ∀ i x y, σ' i x y = σ' i y x := fun i x y => by
    by_cases hi : i.val < s
    · have e := LinearMap.congr_fun₂ (hβs i hi) y x
      rw [LinearMap.flip_apply] at e
      simp only [σ', hi, ↓reduceIte]
      exact e
    · simp [σ', hi]
  let δ : Fin b → Dual (ZMod p) V := fun i => diagonalForm (σ' i) (hσ' i)
  let κ : Fin b → Dual (ZMod p) V := fun i => cubicForm (C'' i) (hC'' i)
  let ℓ : Fin (b + b + b) → Dual (ZMod p) V := Fin.append (Fin.append (fun k => ν k k) δ) κ
  have hνk : ∀ v ∈ B0066.commonKernel ℓ, ∀ k, ν k k v = 0 := fun v hv k => by
    have := B0066.mem_commonKernel.1 hv (Fin.castAdd b (Fin.castAdd b k))
    simpa only [ℓ, Fin.append_left, Fin.append_right] using this
  have hδk : ∀ v ∈ B0066.commonKernel ℓ, ∀ k, δ k v = 0 := fun v hv k => by
    have := B0066.mem_commonKernel.1 hv (Fin.castAdd b (Fin.natAdd b k))
    simpa only [ℓ, Fin.append_left, Fin.append_right] using this
  have hκk : ∀ v ∈ B0066.commonKernel ℓ, ∀ k, κ k v = 0 := fun v hv k => by
    have := B0066.mem_commonKernel.1 hv (Fin.natAdd (b + b) k)
    simpa only [ℓ, Fin.append_left, Fin.append_right] using this
  obtain ⟨π, hπU, hπ⟩ := B0066.exists_projection_onto (B0066.commonKernel ℓ)
  let σ'' : Fin b → LinearMap.BilinForm (ZMod p) V := fun i => (σ' i).compl₁₂ π π
  have hσ'' : ∀ i x y, σ'' i x y = σ'' i y x := fun i x y => hσ' i (π x) (π y)
  let C''' : Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p := fun i => (C'' i).compLinearMap fun _ => π
  refine ⟨b + b + b, b, ℓ, σ'', C''', le_rfl, by omega, hσ'', fun i ρ h => ?_,
    fun hTc i => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · show C''' i (h ∘ ρ) = C''' i h
    exact multilinear_comp_perm_eq (C'' i) (hC'' i) ρ fun j => π (h j)
  · show IsClassical p (B0066.bilinFormMultilinear (σ'' i))
    by_cases hp : 2 < p
    · exact isClassical_of_lt _ hp
    have hp2 : p = 2 := by
      have := (Fact.out : p.Prime).two_le
      omega
    intro A y hA hy
    have hAu : A = univ := eq_univ_of_card A (by simp [hA, hp2])
    have hy01 : y 1 = y 0 := hy 1 (by simp [hAu]) 0 (by simp [hAu])
    show σ'' i (y 0) (y 1) = 0
    rw [hy01]
    show σ' i (π (y 0)) (π (y 0)) = 0
    rw [← diagonalForm_apply (σ' i) (hσ' i) hp2]
    exact hδk _ (hπU _) i
  · show IsClassical p (C''' i)
    by_cases hp : 3 < p
    · exact isClassical_of_lt _ hp
    have hp23 : p = 2 ∨ p = 3 := by
      have := (Fact.out : p.Prime).two_le
      omega
    rcases hp23 with hp2 | hp3
    · intro A y hA hy
      show (C'' i) (fun j => π (y j)) = 0
      refine apply_eq_zero_of_two (hC'' i) (U := B0066.commonKernel ℓ) (fun x hx z _ => ?_)
        (hA.trans hp2) _ (fun j => hπU _) (fun a' ha c' hc' => congrArg π (hy a' ha c' hc'))
      have hxs : ∀ k : Fin b, k.val < s → β k x x = 0 := fun k hk => by
        have := hδk x hx k
        rw [diagonalForm_apply _ _ hp2] at this
        simpa [σ', hk] using this
      show C i ![x, x, z] + (pairSum β fun _ l => if i < l then ν i l else 0) ![x, x, z] = 0
      rw [hcl hp2 hTc i x z hxs, zero_add]
      refine pairSum_const_diagonal (two_eq_zero_of_eq_two hp2) β _ x z fun l hl => ?_
      by_cases hls : l.val < s
      · exact hxs l hls
      · exfalso
        apply hl
        rw [hνs i l (Or.inr (not_lt.1 hls)), ite_self]
    · intro A y hA hy
      have hAu : A = univ := eq_univ_of_card A (by simp [hA, hp3])
      have hy0 : ∀ j, y j = y 0 := fun j => hy j (by simp [hAu]) 0 (by simp [hAu])
      have e : (fun j => π (y j)) = fun _ => π (y 0) := funext fun j => by rw [hy0 j]
      have e2 : (fun _ : Fin 3 => π (y 0)) = ![π (y 0), π (y 0), π (y 0)] := by
        funext j
        fin_cases j <;> rfl
      show (C'' i) (fun j => π (y j)) = 0
      rw [e, e2, ← cubicForm_apply (C'' i) (hC'' i) hp3]
      exact hκk _ (hπU _) i
  · have hhk : ∀ j, h j ∈ B0066.commonKernel ℓ := fun j => B0066.mem_commonKernel.2 (hh j)
    have hπh : ∀ j, π (h j) = h j := fun j => hπ _ (hhk j)
    rw [hT h, pairExpansion_add_matchingExpansion_eq C ν hν h fun a i => hνk _ (hhk i) a]
    simp only [pairExpansion]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    have e : (fun x => π ((h ∘ pairComplement j) x)) = h ∘ pairComplement j :=
      funext fun x => hπh _
    show β i (h (pairFirst j)) (h (pairSecond j)) * C'' i (h ∘ pairComplement j) =
      σ' i (π (h (pairFirst j))) (π (h (pairSecond j))) *
        C'' i (fun x => π ((h ∘ pairComplement j) x))
    rw [e, hπh, hπh]
    by_cases hi : i.val < s
    · simp only [σ', hi, ↓reduceIte]
    · rw [hC''s i (not_lt.1 hi)]
      simp

theorem pairShape_of_pairExpansion [FiniteDimensional (ZMod p) V]
    {B : Submodule (ZMod p) (V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)} {L b : ℕ}
    {β : Fin b → V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p}
    (hB : HasSlopeGT B L) (hL : 2 ≤ L) (hflip : IsFlipStable B) (hβB : ∀ i, β i ∈ B)
    (hβ : LinearIndependent (ZMod p) β)
    (hspan : ∀ γ ∈ B, ∃ c : Fin b → ZMod p, γ = ∑ i, c i • β i) (hfree : FreeCoordinates β)
    (τ : Fin b → Fin b → ZMod p) (hτ : ∀ i, (β i).flip = ∑ k, τ i k • β k) {s a : ℕ}
    (has : a ≤ s) (hβs : ∀ i : Fin b, i.val < s → (β i).flip = β i)
    (hsym : ∀ c : Fin b → ZMod p, (∑ i, c i • β i).flip = ∑ i, c i • β i →
      ∃ c' : Fin b → ZMod p, (∀ j : Fin b, s ≤ j.val → c' j = 0) ∧
        ∑ i, c i • β i = ∑ i, c' i • β i)
    (hβa : ∀ i : Fin b, i.val < a → ∀ x, β i x x = 0)
    (halt : ∀ c : Fin b → ZMod p, (∑ i, c i • β i).flip = ∑ i, c i • β i →
      (∀ x, (∑ i, c i • β i) x x = 0) →
      ∃ c' : Fin b → ZMod p, (∀ j : Fin b, a ≤ j.val → c' j = 0) ∧
        ∑ i, c i • β i = ∑ i, c' i • β i)
    {G : Fin 10 → Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p}
    (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p) (hT : ∀ h, T h = pairExpansion β G h)
    (hTs : ∀ (σ : Equiv.Perm (Fin 5)) h, T (h ∘ σ) = T h) :
    HasPairShape T (5 * b) b := by
  have hG : ∀ (σ : Equiv.Perm (Fin 5)) h, pairExpansion β G (h ∘ σ) = pairExpansion β G h :=
    fun σ h => by rw [← hT, ← hT, hTs]
  obtain ⟨C, hC, hCs, hGC⟩ :=
    exists_symmetric_lifts hB hL hflip hβB hβ hspan hfree τ hτ hβs hsym hG
  have hdiag : ∀ {C' : Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p}
      {ν : Fin b → Fin b → Dual (ZMod p) V}, (∀ h, pairExpansion β G h =
        pairExpansion β (fun _ => C') h + matchingExpansion β (fun _ => ν) h) →
      p = 2 → IsClassical p T → ∀ x y₀ y₁ y₂ : V,
        pairExpansion β (fun _ => C') ![x, x, y₀, y₁, y₂] +
          matchingExpansion β (fun _ => ν) ![x, x, y₀, y₁, y₂] = 0 := by
    intro C' ν hCν hp2 hTc x y₀ y₁ y₂
    rw [← hCν, ← hT]
    refine hTc {0, 1} _ (by rw [hp2]; decide) ?_
    intro i hi j hj
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rfl
  by_cases hc : p = 2 ∧ IsClassical p T
  · obtain ⟨ν, hν, -, hGν⟩ := exists_remainder hfree τ hτ hβ hβs hsym hG C hC hCs hGC
    have hmem : ∀ i : Fin b, a ≤ i.val → C i ∈ LinearMap.range (pairSum β) :=
      lift_mem_of_classical (two_eq_zero_of_eq_two hc.1) hβ hβs halt C hCs ν hν
        (hdiag hGν hc.1 hc.2)
    let C' : Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p := fun i => if i.val < a then C i else 0
    have hC' : ∀ i ρ, permAction (ZMod p) V 3 ρ (C' i) = C' i := fun i ρ => by
      by_cases hi : i.val < a
      · simp only [C', hi, ↓reduceIte]
        exact hC i ρ
      · simp only [C', hi, ↓reduceIte, map_zero]
    have hC'a : ∀ i : Fin b, a ≤ i.val → C' i = 0 := fun i hi => by
      simp [C', not_lt.2 hi]
    have hC's : ∀ i : Fin b, s ≤ i.val → C' i = 0 := fun i hi => hC'a i (has.trans hi)
    have hGC' : ∀ j i, G j i - C' i ∈ LinearMap.range (pairSum β) := fun j i => by
      by_cases hi : i.val < a
      · simp only [C', hi, ↓reduceIte]
        exact hGC j i
      · have e : G j i - C' i = (G j i - C i) + C i := by simp [C', hi]
        rw [e]
        exact add_mem (hGC j i) (hmem i (not_lt.1 hi))
    obtain ⟨ν', hν', hν's, hGν'⟩ :=
      exists_remainder hfree τ hτ hβ hβs hsym hG C' hC' hC's hGC'
    refine pairShape_of_expansion β hβs C' hC' hC's ν' hν' hν's T
      (fun h => (hT h).trans (hGν' h)) fun hp2 hTc i x z hx => ?_
    exact diagonal_eq_zero_of_classical (two_eq_zero_of_eq_two hp2) hB hL hβB hβ hβa C' hC'a ν'
      hν' (fun k l hk => hν's k l (Or.inl hk)) (hdiag hGν' hp2 hTc) i x hx z
  · obtain ⟨ν, hν, hνs, hGν⟩ := exists_remainder hfree τ hτ hβ hβs hsym hG C hC hCs hGC
    exact pairShape_of_expansion β hβs C hC hCs ν hν hνs T
      (fun h => (hT h).trans (hGν h)) fun hp2 hTc => absurd ⟨hp2, hTc⟩ hc

theorem pairShape_of_slope [FiniteDimensional (ZMod p) V] (hfree : FreeCoordinatesOfSlope)
    {B : Submodule (ZMod p) (V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)} (hB : HasSlopeGT B 1280)
    (hflip : IsFlipStable B) {n : ℕ} (F : Fin n → V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hF : ∀ t, F t ∈ B) (J : Fin n → Fin 10) (G : Fin n → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p)
    (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p)
    (hT : ∀ h, T h = ∑ t, F t (h (pairFirst (J t))) (h (pairSecond (J t))) *
      G t (h ∘ pairComplement (J t)))
    (hTs : ∀ (σ : Equiv.Perm (Fin 5)) h, T (h ∘ σ) = T h) :
    HasPairShape T (5 * finrank (ZMod p) B) (finrank (ZMod p) B) := by
  have hPQ : alternatingForms B ≤ symmetricForms B := fun _ hβ => (mem_alternatingForms.1 hβ).1
  have hQR : symmetricForms B ≤ B := fun _ hβ => (mem_symmetricForms.1 hβ).1
  obtain ⟨b, s, a, β, hβB, hβ, hspan, hβQ, hQ, hβP, hP, has, -, hb⟩ :=
    exists_adapted_family (M := V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (alternatingForms B)
      (symmetricForms B) B hPQ hQR
  choose τ hτ using fun i => hspan _ (hflip _ (hβB i))
  have hβs : ∀ i : Fin b, i.val < s → (β i).flip = β i :=
    fun i hi => (mem_symmetricForms.1 (hβQ i hi)).2
  have hβa : ∀ i : Fin b, i.val < a → ∀ x, β i x x = 0 :=
    fun i hi => (mem_alternatingForms.1 (hβP i hi)).2
  have hsum : ∀ c : Fin b → ZMod p, ∑ i, c i • β i ∈ B :=
    fun c => B.sum_mem fun i _ => B.smul_mem _ (hβB i)
  have hfr := hfree p V B b β hB hflip hβB hβ hspan
  choose cF hcF using fun t => hspan _ (hF t)
  let G' : Fin 10 → Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p :=
    fun j i => ∑ t, (if J t = j then cF t i else 0) • G t
  have hT' : ∀ h, T h = pairExpansion β G' h := by
    intro h
    have e₁ : ∀ t, F t (h (pairFirst (J t))) (h (pairSecond (J t))) *
        G t (h ∘ pairComplement (J t)) = ∑ j, ∑ i, β i (h (pairFirst j)) (h (pairSecond j)) *
          ((if J t = j then cF t i else 0) * G t (h ∘ pairComplement j)) := by
      intro t
      rw [Finset.sum_eq_single (J t) (fun j _ hj => sum_eq_zero fun i _ => by
        rw [ite_eq_right (fun h' => absurd h'.symm hj), zero_mul, mul_zero])
        (fun h' => absurd (mem_univ _) h'), hcF t]
      simp only [↓reduceIte, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    rw [hT h, sum_congr rfl fun t _ => e₁ t, sum_comm]
    simp only [pairExpansion, G', _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul]
    refine sum_congr rfl fun j _ => ?_
    refine sum_comm.trans ?_
    exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
  exact (pairShape_of_pairExpansion hB (by norm_num) hflip hβB hβ hspan hfr τ hτ has
    hβs (fun c hc => hQ _ (mem_symmetricForms.2 ⟨hsum c, hc⟩)) hβa
    (fun c hc hd => hP _ (mem_alternatingForms.2 ⟨mem_symmetricForms.2 ⟨hsum c, hc⟩, hd⟩)) T hT'
    hTs).mono (Nat.mul_le_mul_left 5 hb) hb

theorem pairShape_of_pairTerms [FiniteDimensional (ZMod p) V] (hfree : FreeCoordinatesOfSlope)
    {n : ℕ} (F : Fin n → V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (J : Fin n → Fin 10)
    (G : Fin n → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p) (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p)
    (hT : ∀ h, T h = ∑ t, F t (h (pairFirst (J t))) (h (pairSecond (J t))) *
      G t (h ∘ pairComplement (J t)))
    (hTs : ∀ (σ : Equiv.Perm (Fin 5)) h, T (h ∘ σ) = T h) :
    HasPairShape T (20490 * n) (2 * n) := by
  let B₀ := Submodule.span (ZMod p) (Set.range (Fin.append F fun t => (F t).flip))
  have hB₀ : finrank (ZMod p) B₀ ≤ n + n := by
    have h := finrank_range_le_card (R := ZMod p) (Fin.append F fun t => (F t).flip)
    rw [Fintype.card_fin] at h
    exact h
  let _ : Fintype (GaloisField p 3) := Fintype.ofFinite _
  obtain ⟨U, hU, hslope⟩ :=
    exists_hasSlopeGT (E₃ := GaloisField p 3) (GaloisField.finrank p (by norm_num)) B₀ 1280
  have hBU : finrank (ZMod p) (B₀.map (bilinComp U.subtype)) ≤ finrank (ZMod p) B₀ :=
    Submodule.finrank_map_le _ _
  have h1 := pairShape_of_slope hfree hslope
    ((isFlipStable_span_append F).map_bilinComp U.subtype) (fun t => bilinComp U.subtype (F t))
    (fun t => Submodule.mem_map_of_mem (Submodule.subset_span ⟨Fin.castAdd n t,
      by rw [Fin.append_left]⟩)) J (fun t => (G t).compLinearMap fun _ => U.subtype)
    (T.compLinearMap fun _ => U.subtype) (fun h => hT fun j => (h j : V))
    (fun σ h => hTs σ fun j => (h j : V))
  exact (HasPairShape.of_subspace T U hU h1).mono (by omega) (by omega)

end

theorem cor_split_shape (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p) (r : ℕ)
    (A : Fin r → Finset (Fin 5)) (a : (j : Fin r) → (A j → V) →ₘₗ[ZMod p] ZMod p)
    (b : (j : Fin r) → (((A j)ᶜ : Finset (Fin 5)) → V) →ₘₗ[ZMod p] ZMod p)
    (hA : ∀ j, (A j).Nonempty ∧ (A j)ᶜ.Nonempty)
    (hT : ∀ h, T h = ∑ j, a j (fun i => h i) * b j (fun i => h i))
    (hTs : ∀ (σ : Equiv.Perm (Fin 5)) (h : Fin 5 → V), T (h ∘ σ) = T h) :
    ∃ (m b' : ℕ) (ℓ : Fin m → Module.Dual (ZMod p) V)
      (S : Fin b' → LinearMap.BilinForm (ZMod p) V) (C : Fin b' → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p),
      b' ≤ 2 * (univ.filter fun j => (A j).card = 2 ∨ (A j).card = 3).card ∧
      m + 2 * b' ≤ (univ.filter fun j => (A j).card = 1 ∨ (A j).card = 4).card +
        20490 * (univ.filter fun j => (A j).card = 2 ∨ (A j).card = 3).card ∧
      (∀ i x y, S i x y = S i y x) ∧
      (∀ i (ρ : Equiv.Perm (Fin 3)) (h : Fin 3 → V), C i (h ∘ ρ) = C i h) ∧
      (IsClassical p T → ∀ i, IsClassical p (B0066.bilinFormMultilinear (S i)) ∧
        IsClassical p (C i)) ∧
      ∀ h : Fin 5 → V, (∀ j t, ℓ t (h j) = 0) →
        T h = ∑ j : Fin 10, ∑ i, S i (h (pairFirst j)) (h (pairSecond j)) *
          C i (h ∘ pairComplement j) := by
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
  have h1 := pairShape_of_pairTerms freeCoordinates
    (fun t => bilinComp W₀.subtype (F (eW.symm t))) (fun t => J (eW.symm t))
    (fun t => (G (eW.symm t)).compLinearMap fun _ => W₀.subtype)
    (T.compLinearMap fun _ => W₀.subtype) (fun h => hker (fun j => (h j : V)) fun x => (h x).2)
    (fun σ h => hTs σ fun j => (h j : V))
  obtain ⟨m, b', ℓ, S, C, h2, h3, h4, h5, h6, h7⟩ := HasPairShape.of_commonKernel T ψ' h1
  exact ⟨m, b', ℓ, S, C, h2, h3, h4, h5, h6, h7⟩

end P0055
