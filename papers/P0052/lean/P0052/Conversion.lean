module

public import P0052.Basic

@[expose] public section

namespace P0052

open B0163.Statements Matrix Module

variable {k : Type*} [Field k]

theorem codim_comap_le {X Y : Type*} [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y] (φ : X →ₗ[k] Y)
    (E : Submodule k Y) :
    finrank k X - finrank k (E.comap φ) ≤ finrank k Y - finrank k E := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (E.mkQ ∘ₗ φ)
  have h2 : LinearMap.ker (E.mkQ ∘ₗ φ) = E.comap φ := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h3 := Submodule.finrank_quotient_add_finrank E
  have h4 := Submodule.finrank_le (LinearMap.range (E.mkQ ∘ₗ φ))
  rw [h2] at h1
  omega

theorem codim_inf_le {X : Type*} [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    (A B : Submodule k X) :
    finrank k X - finrank k ↥(A ⊓ B) ≤
      (finrank k X - finrank k A) + (finrank k X - finrank k B) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h2 := Submodule.finrank_le (A ⊔ B)
  have h3 := Submodule.finrank_le A
  have h4 := Submodule.finrank_le B
  omega

theorem exists_invariant_of_commute [IsAlgClosed k] {ι V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (T : ι → Module.End k V) (hT : ∀ i j, Commute (T i) (T j))
    (e : ℕ) (he : e ≤ finrank k V) :
    ∃ E : Submodule k V, finrank k E = e ∧ ∀ i, ∀ x ∈ E, T i x ∈ E := by
  obtain ⟨b, hbT, hspan, hli⟩ := exists_linearIndependent k (Set.range T)
  have : Finite b := hli.setFinite.to_subtype
  have hb : ∀ x : b, ∃ i, T i = x := fun x => hbT x.2
  let S : b → Module.End k V := fun x => x
  have hS : ∀ x y, Commute (S x) (S y) := by
    intro x y
    obtain ⟨i, hi⟩ := hb x
    obtain ⟨j, hj⟩ := hb y
    show Commute (x : Module.End k V) y
    rw [← hi, ← hj]
    exact hT i j
  obtain ⟨E, hE, hES⟩ :=
    B0163.exists_invariant_submodule_finrank (finrank k V) V rfl S hS e he
  have key : ∀ A ∈ Submodule.span k b, ∀ x ∈ E, A x ∈ E := by
    intro A hA
    induction hA using Submodule.span_induction with
    | mem A hA => exact hES ⟨A, hA⟩
    | zero =>
      intro x _
      rw [LinearMap.zero_apply]
      exact E.zero_mem
    | add A B _ _ hA hB =>
      intro x hx
      rw [LinearMap.add_apply]
      exact E.add_mem (hA x hx) (hB x hx)
    | smul a A _ hA =>
      intro x hx
      rw [LinearMap.smul_apply]
      exact E.smul_mem a (hA x hx)
  refine ⟨E, hE, fun i => key _ ?_⟩
  rw [hspan]
  exact Submodule.subset_span ⟨i, rfl⟩

noncomputable def padAction {N : ℕ} (p : ℕ) (A : Matrix (Fin N) (Fin N) k) :
    Module.End k ((Fin N → k) × (Fin p → k)) :=
  LinearMap.prodMap A.mulVecLin LinearMap.id

theorem padAction_apply {N : ℕ} (p : ℕ) (A : Matrix (Fin N) (Fin N) k)
    (v : (Fin N → k) × (Fin p → k)) : padAction p A v = (A *ᵥ v.1, v.2) :=
  rfl

theorem rank_zpow_sub_one_le {m : ℕ} (U : GL (Fin m) k) (j : ℤ) :
    (((U ^ j : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) - 1).rank ≤
      ((U : Matrix (Fin m) (Fin m) k) - 1).rank := by
  have hfix : ∀ v, (U : Matrix (Fin m) (Fin m) k) *ᵥ v = v →
      ∀ i : ℤ, ((U ^ i : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) *ᵥ v = v := by
    intro v hv i
    induction i using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, Matrix.one_mulVec]
    | succ i ih => rw [_root_.zpow_add_one, Units.val_mul, ← Matrix.mulVec_mulVec, hv, ih]
    | pred i ih =>
      have hinv : ((U⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) *ᵥ v = v :=
        calc ((U⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) *ᵥ v
            = ((U⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) *ᵥ
              ((U : Matrix (Fin m) (Fin m) k) *ᵥ v) := by rw [hv]
          _ = v := by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      rw [_root_.zpow_sub_one, Units.val_mul, ← Matrix.mulVec_mulVec, hinv, ih]
  have h := B0163.finrank_range_le_of_eq_zero
    (((U ^ j : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) - 1).mulVecLin
    (LinearMap.ker ((U : Matrix (Fin m) (Fin m) k) - 1).mulVecLin) fun v hv => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        sub_eq_zero] at hv
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, hfix v hv j, sub_self]
  have h2 := LinearMap.finrank_range_add_finrank_ker
    ((U : Matrix (Fin m) (Fin m) k) - 1).mulVecLin
  rw [Module.finrank_fin_fun] at h h2
  unfold Matrix.rank
  omega

theorem cor_conversion [IsAlgClosed k] {Γ : Type*} [CommGroup Γ] (m N r : ℕ)
    (H : Γ →* GL (Fin N) k) (T : Γ → GL (Fin m) k) (J : Matrix (Fin N) (Fin m) k)
    (hdim : N ≤ m + 136 * r)
    (hker : finrank k (LinearMap.ker J.mulVecLin) ≤ 136 * r)
    (hint : ∀ g, ((H g : Matrix (Fin N) (Fin N) k) * J -
      J * (T g : Matrix (Fin m) (Fin m) k)).rank ≤ 1090 * r) :
    ∃ ρ : Γ →* GL (Fin m) k, ∀ g, ((T g : Matrix (Fin m) (Fin m) k) - ρ g).rank ≤ 1634 * r := by
  classical
  have hHmul : ∀ g h (x : Fin N → k), (H g : Matrix (Fin N) (Fin N) k) *ᵥ
      ((H h : Matrix (Fin N) (Fin N) k) *ᵥ x) = (H (g * h) : Matrix (Fin N) (Fin N) k) *ᵥ x := by
    intro g h x
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul]
  obtain ⟨σ, hσ⟩ : ∃ σ : Γ → Module.End k ((Fin N → k) × (Fin (m - N) → k)),
      ∀ g v, σ g v = ((H g : Matrix (Fin N) (Fin N) k) *ᵥ v.1, v.2) :=
    ⟨fun g => padAction (m - N) (H g : Matrix (Fin N) (Fin N) k), fun g v => rfl⟩
  have hcomm : ∀ g h, Commute (σ g) (σ h) := by
    intro g h
    show σ g * σ h = σ h * σ g
    refine LinearMap.ext fun v => ?_
    show σ g (σ h v) = σ h (σ g v)
    simp only [hσ, hHmul, mul_comm g h]
  have hσmul : ∀ g h v, σ (g * h) v = σ g (σ h v) := by
    intro g h v
    simp only [hσ, hHmul]
  have hσone : ∀ v, σ 1 v = v := by
    intro v
    simp only [hσ, map_one, Units.val_one, Matrix.one_mulVec, Prod.mk.eta]
  have hVdim : finrank k ((Fin N → k) × (Fin (m - N) → k)) = N + (m - N) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  obtain ⟨E, hE, hEinv⟩ := exists_invariant_of_commute σ hcomm m (by rw [hVdim]; omega)
  obtain ⟨J', hJ'⟩ : ∃ J' : (Fin m → k) →ₗ[k] (Fin N → k) × (Fin (m - N) → k),
      ∀ v, J' v = (J *ᵥ v, 0) := ⟨LinearMap.inl k _ _ ∘ₗ J.mulVecLin, fun v => rfl⟩
  have hkerJ' : LinearMap.ker J' = LinearMap.ker J.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, hJ', Prod.mk_eq_zero, Matrix.mulVecLin_apply, and_true]
  have hP := codim_comap_le J' E
  rw [hVdim, hE, Module.finrank_fin_fun] at hP
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker J')
  have hCdim := Submodule.finrank_add_eq_of_isCompl hC
  rw [Module.finrank_fin_fun, hkerJ'] at hCdim
  obtain ⟨Q, hQdef⟩ : ∃ Q : Submodule k (Fin m → k), Q = E.comap J' ⊓ C := ⟨_, rfl⟩
  have hQmem : ∀ v, v ∈ Q ↔ J' v ∈ E ∧ v ∈ C := by
    intro v
    rw [hQdef]
    rfl
  have hQ : m - finrank k Q ≤ 272 * r := by
    have := codim_inf_le (E.comap J') C
    rw [Module.finrank_fin_fun, ← hQdef] at this
    omega
  let j : Q →ₗ[k] E := LinearMap.codRestrict E (J'.domRestrict Q) fun v => ((hQmem _).1 v.2).1
  have hj : Function.Injective j := by
    intro u w huw
    have h1 : J' ((u : Fin m → k) - w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val huw
    have h2 : (u : Fin m → k) - w ∈ LinearMap.ker J' ⊓ C :=
      ⟨h1, C.sub_mem ((hQmem _).1 u.2).2 ((hQmem _).1 w.2).2⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at h2
    exact Subtype.ext h2
  obtain ⟨e, he⟩ := B0163.exists_linearEquiv_eq_on Q j hj
    (by rw [Module.finrank_fin_fun, hE])
  have heQ : ∀ v, v ∈ Q → (e v : (Fin N → k) × (Fin (m - N) → k)) = J' v := fun v hv =>
    congrArg Subtype.val (he ⟨v, hv⟩)
  let τ : Γ → Module.End k E := fun g => (σ g).restrict (hEinv g)
  have hτ : ∀ g (x : E), (τ g x : (Fin N → k) × (Fin (m - N) → k)) = σ g x := fun g x => rfl
  let ρ' : Γ → Module.End k (Fin m → k) := fun g =>
    (e.symm : E →ₗ[k] (Fin m → k)) ∘ₗ τ g ∘ₗ (e : (Fin m → k) →ₗ[k] E)
  have hρ' : ∀ g v, ρ' g v = e.symm (τ g (e v)) := fun g v => rfl
  let ρ : Γ →* Module.End k (Fin m → k) :=
    { toFun := ρ'
      map_one' := LinearMap.ext fun v => by
        show ρ' 1 v = v
        rw [hρ']
        have h1 : τ 1 (e v) = e v := Subtype.ext (by rw [hτ, hσone])
        rw [h1, LinearEquiv.symm_apply_apply]
      map_mul' := fun g h => LinearMap.ext fun v => by
        show ρ' (g * h) v = ρ' g (ρ' h v)
        rw [hρ', hρ', hρ', LinearEquiv.apply_symm_apply]
        have h1 : τ (g * h) (e v) = τ g (τ h (e v)) :=
          Subtype.ext (by rw [hτ, hτ, hτ, hσmul])
        rw [h1] }
  refine ⟨endHomToGL ρ, fun g => ?_⟩
  rw [rank_sub_endHomToGL]
  obtain ⟨Z, hZdef⟩ : ∃ Z : Submodule k (Fin m → k),
      Z = Q ⊓ Q.comap (T g : Matrix (Fin m) (Fin m) k).mulVecLin ⊓
        LinearMap.ker ((H g : Matrix (Fin N) (Fin N) k) * J -
          J * (T g : Matrix (Fin m) (Fin m) k)).mulVecLin := ⟨_, rfl⟩
  have hZ : ∀ v ∈ Z, ρ g v = (T g : Matrix (Fin m) (Fin m) k) *ᵥ v := by
    intro v hv
    rw [hZdef, Submodule.mem_inf, Submodule.mem_inf] at hv
    obtain ⟨⟨hv1, hv2⟩, hv3⟩ := hv
    have hv2' : (T g : Matrix (Fin m) (Fin m) k) *ᵥ v ∈ Q := hv2
    have hv3' : (H g : Matrix (Fin N) (Fin N) k) *ᵥ (J *ᵥ v) =
        J *ᵥ ((T g : Matrix (Fin m) (Fin m) k) *ᵥ v) := by
      have h3 := LinearMap.mem_ker.1 hv3
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec] at h3
      exact h3
    have key : τ g (e v) = e ((T g : Matrix (Fin m) (Fin m) k) *ᵥ v) := by
      refine Subtype.ext ?_
      rw [hτ, heQ v hv1, heQ _ hv2']
      simp only [hσ, hJ', hv3']
    show ρ' g v = _
    rw [hρ', key, LinearEquiv.symm_apply_apply]
  have h := B0163.finrank_range_le_of_eq_zero
    (ρ g - (T g : Matrix (Fin m) (Fin m) k).mulVecLin) Z fun v hv => by
      rw [LinearMap.sub_apply, sub_eq_zero, Matrix.mulVecLin_apply]
      exact hZ v hv
  have hc1 := codim_comap_le (T g : Matrix (Fin m) (Fin m) k).mulVecLin Q
  have hc2 := codim_inf_le Q (Q.comap (T g : Matrix (Fin m) (Fin m) k).mulVecLin)
  have hc3 := codim_inf_le (Q ⊓ Q.comap (T g : Matrix (Fin m) (Fin m) k).mulVecLin)
    (LinearMap.ker ((H g : Matrix (Fin N) (Fin N) k) * J -
      J * (T g : Matrix (Fin m) (Fin m) k)).mulVecLin)
  have hc4 := LinearMap.finrank_range_add_finrank_ker ((H g : Matrix (Fin N) (Fin N) k) * J -
    J * (T g : Matrix (Fin m) (Fin m) k)).mulVecLin
  have hc5 : finrank k (LinearMap.range ((H g : Matrix (Fin N) (Fin N) k) * J -
      J * (T g : Matrix (Fin m) (Fin m) k)).mulVecLin) ≤ 1090 * r := hint g
  rw [← hZdef] at hc3
  simp only [Module.finrank_fin_fun] at h hc1 hc2 hc3 hc4
  omega

theorem cor_conversion_int [IsAlgClosed k] (m N r : ℕ) (H : Multiplicative ℤ →* GL (Fin N) k)
    (T : Multiplicative ℤ → GL (Fin m) k) (J : Matrix (Fin N) (Fin m) k)
    (hdim : N ≤ m + 136 * r)
    (hker : finrank k (LinearMap.ker J.mulVecLin) ≤ 136 * r)
    (hint : ∀ g, ((H g : Matrix (Fin N) (Fin N) k) * J -
      J * (T g : Matrix (Fin m) (Fin m) k)).rank ≤ 1090 * r)
    (h1 : ((T (Multiplicative.ofAdd 1) : Matrix (Fin m) (Fin m) k) - 1).rank ≤ r) :
    ∀ j : ℤ, ((T (Multiplicative.ofAdd j) : Matrix (Fin m) (Fin m) k) - 1).rank ≤ 3269 * r := by
  obtain ⟨ρ, hρ⟩ := cor_conversion m N r H T J hdim hker hint
  have hU : ((ρ (Multiplicative.ofAdd 1) : Matrix (Fin m) (Fin m) k) - 1).rank ≤ 1635 * r := by
    have h2 := B0163.rank_sub_le_sub_add_sub (ρ (Multiplicative.ofAdd 1) : Matrix (Fin m) (Fin m) k)
      (T (Multiplicative.ofAdd 1)) 1
    have h3 := hρ (Multiplicative.ofAdd 1)
    rw [B0163.rank_sub_comm] at h3
    omega
  intro j
  have hj : ρ (Multiplicative.ofAdd j) = ρ (Multiplicative.ofAdd 1) ^ j := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hpow := rank_zpow_sub_one_le (ρ (Multiplicative.ofAdd 1)) j
  have h2 := B0163.rank_sub_le_sub_add_sub (T (Multiplicative.ofAdd j) : Matrix (Fin m) (Fin m) k)
    (ρ (Multiplicative.ofAdd j)) 1
  have h3 := hρ (Multiplicative.ofAdd j)
  rw [hj] at h2 h3
  omega

theorem finrank_range_le_comp_add {X Y W : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y] [AddCommGroup W] [Module k W]
    (D : X →ₗ[k] Y) (L : Y →ₗ[k] W) :
    finrank k (LinearMap.range D) ≤
      finrank k (LinearMap.range (L ∘ₗ D)) + finrank k (LinearMap.ker L) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (L.domRestrict (LinearMap.range D))
  have h2 : LinearMap.range (L.domRestrict (LinearMap.range D)) = LinearMap.range (L ∘ₗ D) := by
    rw [LinearMap.range_domRestrict, LinearMap.range_comp]
  have h3 : finrank k (LinearMap.ker (L.domRestrict (LinearMap.range D))) ≤
      finrank k (LinearMap.ker L) := by
    rw [← Submodule.finrank_map_subtype_eq]
    exact Submodule.finrank_mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact hx)
  rw [h2] at h1
  omega

theorem cor_conversion_general [IsAlgClosed k] {Γ : Type*} [CommGroup Γ] (m N r a b c : ℕ)
    (H : Γ →* GL (Fin N) k) (T : Γ → GL (Fin m) k) (J : Matrix (Fin N) (Fin m) k)
    (hdim : N ≤ m + a * r)
    (hker : finrank k (LinearMap.ker J.mulVecLin) ≤ b * r)
    (hint : ∀ g, ((H g : Matrix (Fin N) (Fin N) k) * J -
      J * (T g : Matrix (Fin m) (Fin m) k)).rank ≤ c * r) :
    ∃ ρ : Γ →* GL (Fin m) k,
      ∀ g, ((T g : Matrix (Fin m) (Fin m) k) - ρ g).rank ≤ (a + 2 * b + c) * r := by
  classical
  have hHmul : ∀ g h (x : Fin N → k), (H g : Matrix (Fin N) (Fin N) k) *ᵥ
      ((H h : Matrix (Fin N) (Fin N) k) *ᵥ x) = (H (g * h) : Matrix (Fin N) (Fin N) k) *ᵥ x := by
    intro g h x
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul]
  obtain ⟨σ, hσ⟩ : ∃ σ : Γ → Module.End k ((Fin N → k) × (Fin (m - N) → k)),
      ∀ g v, σ g v = ((H g : Matrix (Fin N) (Fin N) k) *ᵥ v.1, v.2) :=
    ⟨fun g => padAction (m - N) (H g : Matrix (Fin N) (Fin N) k), fun g v => rfl⟩
  have hcomm : ∀ g h, Commute (σ g) (σ h) := by
    intro g h
    show σ g * σ h = σ h * σ g
    refine LinearMap.ext fun v => ?_
    show σ g (σ h v) = σ h (σ g v)
    simp only [hσ, hHmul, mul_comm g h]
  have hσmul : ∀ g h v, σ (g * h) v = σ g (σ h v) := by
    intro g h v
    simp only [hσ, hHmul]
  have hσone : ∀ v, σ 1 v = v := by
    intro v
    simp only [hσ, map_one, Units.val_one, Matrix.one_mulVec, Prod.mk.eta]
  have hVdim : finrank k ((Fin N → k) × (Fin (m - N) → k)) = N + (m - N) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  obtain ⟨E, hE, hEinv⟩ := exists_invariant_of_commute σ hcomm m (by rw [hVdim]; omega)
  obtain ⟨J', hJ'⟩ : ∃ J' : (Fin m → k) →ₗ[k] (Fin N → k) × (Fin (m - N) → k),
      ∀ v, J' v = (J *ᵥ v, 0) := ⟨LinearMap.inl k _ _ ∘ₗ J.mulVecLin, fun v => rfl⟩
  have hkerJ' : LinearMap.ker J' = LinearMap.ker J.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, hJ', Prod.mk_eq_zero, Matrix.mulVecLin_apply, and_true]
  have hP := codim_comap_le J' E
  rw [hVdim, hE, Module.finrank_fin_fun] at hP
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker J')
  have hCdim := Submodule.finrank_add_eq_of_isCompl hC
  rw [Module.finrank_fin_fun, hkerJ'] at hCdim
  obtain ⟨Q, hQdef⟩ : ∃ Q : Submodule k (Fin m → k), Q = E.comap J' ⊓ C := ⟨_, rfl⟩
  have hQmem : ∀ v, v ∈ Q ↔ J' v ∈ E ∧ v ∈ C := by
    intro v
    rw [hQdef]
    rfl
  have hQ : m - finrank k Q ≤ (a + b) * r := by
    have := codim_inf_le (E.comap J') C
    rw [Module.finrank_fin_fun, ← hQdef] at this
    have hmul : (a + b) * r = a * r + b * r := Nat.add_mul a b r
    omega
  let j : Q →ₗ[k] E := LinearMap.codRestrict E (J'.domRestrict Q) fun v => ((hQmem _).1 v.2).1
  have hj : Function.Injective j := by
    intro u w huw
    have h1 : J' ((u : Fin m → k) - w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val huw
    have h2 : (u : Fin m → k) - w ∈ LinearMap.ker J' ⊓ C :=
      ⟨h1, C.sub_mem ((hQmem _).1 u.2).2 ((hQmem _).1 w.2).2⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at h2
    exact Subtype.ext h2
  obtain ⟨e, he⟩ := B0163.exists_linearEquiv_eq_on Q j hj
    (by rw [Module.finrank_fin_fun, hE])
  have heQ : ∀ v, v ∈ Q → (e v : (Fin N → k) × (Fin (m - N) → k)) = J' v := fun v hv =>
    congrArg Subtype.val (he ⟨v, hv⟩)
  let τ : Γ → Module.End k E := fun g => (σ g).restrict (hEinv g)
  have hτ : ∀ g (x : E), (τ g x : (Fin N → k) × (Fin (m - N) → k)) = σ g x := fun g x => rfl
  let ρ' : Γ → Module.End k (Fin m → k) := fun g =>
    (e.symm : E →ₗ[k] (Fin m → k)) ∘ₗ τ g ∘ₗ (e : (Fin m → k) →ₗ[k] E)
  have hρ' : ∀ g v, ρ' g v = e.symm (τ g (e v)) := fun g v => rfl
  let ρ : Γ →* Module.End k (Fin m → k) :=
    { toFun := ρ'
      map_one' := LinearMap.ext fun v => by
        show ρ' 1 v = v
        rw [hρ']
        have h1 : τ 1 (e v) = e v := Subtype.ext (by rw [hτ, hσone])
        rw [h1, LinearEquiv.symm_apply_apply]
      map_mul' := fun g h => LinearMap.ext fun v => by
        show ρ' (g * h) v = ρ' g (ρ' h v)
        rw [hρ', hρ', hρ', LinearEquiv.apply_symm_apply]
        have h1 : τ (g * h) (e v) = τ g (τ h (e v)) :=
          Subtype.ext (by rw [hτ, hτ, hτ, hσmul])
        rw [h1] }
  refine ⟨endHomToGL ρ, fun g => ?_⟩
  rw [rank_sub_endHomToGL]
  obtain ⟨Z, hZdef⟩ : ∃ Z : Submodule k (Fin m → k),
      Z = Q ⊓ LinearMap.ker ((H g : Matrix (Fin N) (Fin N) k) * J -
        J * (T g : Matrix (Fin m) (Fin m) k)).mulVecLin := ⟨_, rfl⟩
  have hZ : ∀ v ∈ Z, J' ((ρ g - (T g : Matrix (Fin m) (Fin m) k).mulVecLin) v) = 0 := by
    intro v hv
    rw [hZdef, Submodule.mem_inf] at hv
    obtain ⟨hv1, hv3⟩ := hv
    have hv3' : (H g : Matrix (Fin N) (Fin N) k) *ᵥ (J *ᵥ v) =
        J *ᵥ ((T g : Matrix (Fin m) (Fin m) k) *ᵥ v) := by
      have h3 := LinearMap.mem_ker.1 hv3
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec] at h3
      exact h3
    have hw : J' ((T g : Matrix (Fin m) (Fin m) k) *ᵥ v) = σ g (J' v) := by
      simp only [hσ, hJ', hv3']
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1
      (show (T g : Matrix (Fin m) (Fin m) k) *ᵥ v ∈ LinearMap.ker J' ⊔ C by
        rw [hC.sup_eq_top]
        exact Submodule.mem_top)
    have hJy : J' y = J' ((T g : Matrix (Fin m) (Fin m) k) *ᵥ v) := by
      rw [← hxy, map_add, LinearMap.mem_ker.1 hx, zero_add]
    have hyQ : y ∈ Q := (hQmem y).2 ⟨by
      rw [hJy, hw]
      exact hEinv g _ ((hQmem v).1 hv1).1, hy⟩
    have key : τ g (e v) = e y := Subtype.ext (by rw [hτ, heQ v hv1, heQ y hyQ, hJy, hw])
    have hρv : ρ g v = y := by
      show ρ' g v = y
      rw [hρ', key, LinearEquiv.symm_apply_apply]
    rw [LinearMap.sub_apply, hρv, Matrix.mulVecLin_apply, map_sub, hJy, sub_self]
  have h := B0163.finrank_range_le_of_eq_zero
    (J' ∘ₗ (ρ g - (T g : Matrix (Fin m) (Fin m) k).mulVecLin)) Z fun v hv => hZ v hv
  have hc := finrank_range_le_comp_add (ρ g - (T g : Matrix (Fin m) (Fin m) k).mulVecLin) J'
  have hc3 := codim_inf_le Q (LinearMap.ker ((H g : Matrix (Fin N) (Fin N) k) * J -
    J * (T g : Matrix (Fin m) (Fin m) k)).mulVecLin)
  have hc4 := LinearMap.finrank_range_add_finrank_ker ((H g : Matrix (Fin N) (Fin N) k) * J -
    J * (T g : Matrix (Fin m) (Fin m) k)).mulVecLin
  have hc5 : finrank k (LinearMap.range ((H g : Matrix (Fin N) (Fin N) k) * J -
      J * (T g : Matrix (Fin m) (Fin m) k)).mulVecLin) ≤ c * r := hint g
  rw [← hZdef] at hc3
  rw [hkerJ'] at hc
  simp only [Module.finrank_fin_fun] at h hc3 hc4
  have e1 : (a + 2 * b + c) * r = a * r + 2 * (b * r) + c * r := by ring
  have e2 : (a + b) * r = a * r + b * r := by ring
  omega

theorem rank_zpow_sub_one_mul_le {m N : ℕ} (U : GL (Fin N) k) (J : Matrix (Fin N) (Fin m) k)
    (j : ℤ) :
    ((((U ^ j : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) - 1) * J).rank ≤
      (((U : Matrix (Fin N) (Fin N) k) - 1) * J).rank := by
  have hfix : ∀ v, (U : Matrix (Fin N) (Fin N) k) *ᵥ v = v →
      ∀ i : ℤ, ((U ^ i : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) *ᵥ v = v := by
    intro v hv i
    induction i using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, Matrix.one_mulVec]
    | succ i ih => rw [_root_.zpow_add_one, Units.val_mul, ← Matrix.mulVec_mulVec, hv, ih]
    | pred i ih =>
      have hinv : ((U⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) *ᵥ v = v :=
        calc ((U⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) *ᵥ v
            = ((U⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) *ᵥ
              ((U : Matrix (Fin N) (Fin N) k) *ᵥ v) := by rw [hv]
          _ = v := by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      rw [_root_.zpow_sub_one, Units.val_mul, ← Matrix.mulVec_mulVec, hinv, ih]
  have h := B0163.finrank_range_le_of_eq_zero
    ((((U ^ j : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) - 1) * J).mulVecLin
    (LinearMap.ker (((U : Matrix (Fin N) (Fin N) k) - 1) * J).mulVecLin) fun v hv => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
        Matrix.one_mulVec, sub_eq_zero] at hv
      rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        hfix _ hv j, sub_self]
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (((U : Matrix (Fin N) (Fin N) k) - 1) * J).mulVecLin
  rw [Module.finrank_fin_fun] at h h2
  unfold Matrix.rank
  omega

theorem cor_conversion_int_general (m N r b c : ℕ) (H : Multiplicative ℤ →* GL (Fin N) k)
    (T : Multiplicative ℤ → GL (Fin m) k) (J : Matrix (Fin N) (Fin m) k)
    (hker : finrank k (LinearMap.ker J.mulVecLin) ≤ b * r)
    (hint : ∀ g, ((H g : Matrix (Fin N) (Fin N) k) * J -
      J * (T g : Matrix (Fin m) (Fin m) k)).rank ≤ c * r)
    (h1 : ((T (Multiplicative.ofAdd 1) : Matrix (Fin m) (Fin m) k) - 1).rank ≤ r) :
    ∀ j : ℤ, ((T (Multiplicative.ofAdd j) : Matrix (Fin m) (Fin m) k) - 1).rank ≤
      (2 * c + b + 1) * r := by
  intro j
  set U := H (Multiplicative.ofAdd 1) with hU
  have hUJ : (((U : Matrix (Fin N) (Fin N) k) - 1) * J).rank ≤ c * r + r := by
    have e : ((U : Matrix (Fin N) (Fin N) k) - 1) * J =
        ((U : Matrix (Fin N) (Fin N) k) * J - J * (T (Multiplicative.ofAdd 1) :
          Matrix (Fin m) (Fin m) k)) +
        J * ((T (Multiplicative.ofAdd 1) : Matrix (Fin m) (Fin m) k) - 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [e]
    have h2 := B0163.rank_add_le ((U : Matrix (Fin N) (Fin N) k) * J -
      J * (T (Multiplicative.ofAdd 1) : Matrix (Fin m) (Fin m) k))
      (J * ((T (Multiplicative.ofAdd 1) : Matrix (Fin m) (Fin m) k) - 1))
    have h3 := Matrix.rank_mul_le_right J
      ((T (Multiplicative.ofAdd 1) : Matrix (Fin m) (Fin m) k) - 1)
    have h4 : ((U : Matrix (Fin N) (Fin N) k) * J -
        J * (T (Multiplicative.ofAdd 1) : Matrix (Fin m) (Fin m) k)).rank ≤ c * r :=
      hint (Multiplicative.ofAdd 1)
    omega
  have hj : H (Multiplicative.ofAdd j) = U ^ j := by
    rw [hU, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hpow := rank_zpow_sub_one_mul_le U J j
  rw [← hj] at hpow
  have e : J * ((T (Multiplicative.ofAdd j) : Matrix (Fin m) (Fin m) k) - 1) =
      ((H (Multiplicative.ofAdd j) : Matrix (Fin N) (Fin N) k) - 1) * J -
        ((H (Multiplicative.ofAdd j) : Matrix (Fin N) (Fin N) k) * J -
          J * (T (Multiplicative.ofAdd j) : Matrix (Fin m) (Fin m) k)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hJT : (J * ((T (Multiplicative.ofAdd j) : Matrix (Fin m) (Fin m) k) - 1)).rank ≤
      (c * r + r) + c * r := by
    rw [e]
    have h2 := B0163.rank_sub_le
      (((H (Multiplicative.ofAdd j) : Matrix (Fin N) (Fin N) k) - 1) * J)
      ((H (Multiplicative.ofAdd j) : Matrix (Fin N) (Fin N) k) * J -
        J * (T (Multiplicative.ofAdd j) : Matrix (Fin m) (Fin m) k))
    have h4 := hint (Multiplicative.ofAdd j)
    omega
  have hc := finrank_range_le_comp_add
    ((T (Multiplicative.ofAdd j) : Matrix (Fin m) (Fin m) k) - 1).mulVecLin J.mulVecLin
  rw [← Matrix.mulVecLin_mul] at hc
  have hc' : ((T (Multiplicative.ofAdd j) : Matrix (Fin m) (Fin m) k) - 1).rank ≤
      (J * ((T (Multiplicative.ofAdd j) : Matrix (Fin m) (Fin m) k) - 1)).rank +
        finrank k (LinearMap.ker J.mulVecLin) := hc
  have e3 : (2 * c + b + 1) * r = c * r + r + c * r + b * r := by ring
  omega

theorem cor_conversion_sharp [IsAlgClosed k] {Γ : Type*} [CommGroup Γ] (m N r : ℕ)
    (H : Γ →* GL (Fin N) k) (T : Γ → GL (Fin m) k) (J : Matrix (Fin N) (Fin m) k)
    (hdim : N ≤ m + 136 * r)
    (hker : finrank k (LinearMap.ker J.mulVecLin) ≤ 136 * r)
    (hint : ∀ g, ((H g : Matrix (Fin N) (Fin N) k) * J -
      J * (T g : Matrix (Fin m) (Fin m) k)).rank ≤ 1090 * r) :
    ∃ ρ : Γ →* GL (Fin m) k, ∀ g, ((T g : Matrix (Fin m) (Fin m) k) - ρ g).rank ≤ 1498 * r := by
  obtain ⟨ρ, hρ⟩ := cor_conversion_general m N r 136 136 1090 H T J hdim hker hint
  exact ⟨ρ, fun g => by have := hρ g; omega⟩

theorem cor_conversion_int_sharp (m N r : ℕ) (H : Multiplicative ℤ →* GL (Fin N) k)
    (T : Multiplicative ℤ → GL (Fin m) k) (J : Matrix (Fin N) (Fin m) k)
    (hker : finrank k (LinearMap.ker J.mulVecLin) ≤ 136 * r)
    (hint : ∀ g, ((H g : Matrix (Fin N) (Fin N) k) * J -
      J * (T g : Matrix (Fin m) (Fin m) k)).rank ≤ 1090 * r)
    (h1 : ((T (Multiplicative.ofAdd 1) : Matrix (Fin m) (Fin m) k) - 1).rank ≤ r) :
    ∀ j : ℤ, ((T (Multiplicative.ofAdd j) : Matrix (Fin m) (Fin m) k) - 1).rank ≤ 2317 * r := by
  intro j
  have := cor_conversion_int_general m N r 136 1090 H T J hker hint h1 j
  omega

end P0052
