module

public import P0052.Conversion
public import P0052.Degrees
public import P0052.FiniteGroups

@[expose] public section

namespace P0052

open B0163 B0163.Statements Matrix Module

variable {k : Type*} [Field k] {m : ℕ} {Γ : Type*} [Group Γ]

theorem exists_compression_one (π : Γ →* GL (Fin (m + 1)) k) :
    ∃ f : Γ → GL (Fin m) k,
      (∀ x y, ((f (x * y) : Matrix (Fin m) (Fin m) k) - f x * f y).rank ≤ 2) ∧
      ∀ g, ((π g : Matrix (Fin (m + 1)) (Fin (m + 1)) k) * inclusionMatrix k m -
        inclusionMatrix k m * (f g : Matrix (Fin m) (Fin m) k)).rank ≤ 1 := by
  set J := inclusionMatrix k m with hJ
  set P := projectionMatrix k m with hP
  set Q := 1 - J * P with hQ
  have hQ1 : Q.rank ≤ 1 := rank_one_sub_inclusionMatrix_mul_le
  let c : Γ → Matrix (Fin m) (Fin m) k := fun g => P * (π g).val * J
  have hsplit : ∀ g, (π g).val * J = J * c g + Q * (π g).val * J :=
    fun g => by
      simp only [c, hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      abel
  have hdef : ∀ g h, c (g * h) - c g * c h = P * (π g).val * Q * (π h).val * J := fun g h => by
    simp only [c, hQ, map_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  let K : Γ → Submodule k (Fin m → k) := fun g =>
    LinearMap.ker (Q * (π g).val * J).mulVecLin
  have hKmem : ∀ g v, v ∈ K g ↔ (Q * (π g).val * J) *ᵥ v = 0 := fun g v => by
    show (Q * (π g).val * J).mulVecLin v = 0 ↔ _
    rw [Matrix.mulVecLin_apply]
  have hK : ∀ g v, v ∈ K g → (π g).val *ᵥ (J *ᵥ v) = J *ᵥ (c g *ᵥ v) := by
    intro g v hv
    rw [Matrix.mulVec_mulVec, hsplit g, Matrix.add_mulVec, (hKmem g v).1 hv, add_zero,
      Matrix.mulVec_mulVec]
  have hKcodim : ∀ g, m - finrank k (K g) ≤ 1 := by
    intro g
    have h1 := LinearMap.finrank_range_add_finrank_ker (Q * (π g).val * J).mulVecLin
    have h2 : (Q * (π g).val * J).rank ≤ 1 :=
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans hQ1
    rw [Module.finrank_fin_fun] at h1
    unfold Matrix.rank at h2
    show m - finrank k (LinearMap.ker (Q * (π g).val * J).mulVecLin) ≤ 1
    omega
  let jg : ∀ g, K g →ₗ[k] (Fin m → k) := fun g => (c g).mulVecLin.domRestrict (K g)
  have hjg : ∀ g (x : K g), jg g x = c g *ᵥ (x : Fin m → k) := fun g x => rfl
  have hinj : ∀ g, Function.Injective (jg g) := by
    intro g x y hxy
    rw [hjg, hjg] at hxy
    have h1 := hK g x x.2
    have h2 := hK g y y.2
    rw [hxy, ← h2] at h1
    exact Subtype.ext (inclusionMatrix_mulVec_injective (mulVec_injective_units (π g) h1))
  choose e he using fun g => exists_linearEquiv_eq_on (K g) (jg g) (hinj g) rfl
  let f : Γ → GL (Fin m) k := fun g => linearEquivToGL (e g)
  have hfv : ∀ g v, (f g : Matrix (Fin m) (Fin m) k) *ᵥ v = e g v := fun g v =>
    LinearMap.toMatrix'_mulVec _ v
  have hfK : ∀ g v, v ∈ K g → (f g : Matrix (Fin m) (Fin m) k) *ᵥ v = c g *ᵥ v := by
    intro g v hv
    rw [hfv]
    exact he g ⟨v, hv⟩
  refine ⟨f, fun x y => ?_, fun g => ?_⟩
  · have hvan : ∀ v ∈ K y ⊓ K (x * y),
        (((f (x * y) : Matrix (Fin m) (Fin m) k) - f x * f y).mulVecLin) v = 0 := by
      intro v hv
      have hxy : (Q * (π x).val * J) *ᵥ (c y *ᵥ v) = (Q * (π (x * y)).val * J) *ᵥ v := by
        calc (Q * (π x).val * J) *ᵥ (c y *ᵥ v) = Q *ᵥ ((π x).val *ᵥ (J *ᵥ (c y *ᵥ v))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = Q *ᵥ ((π x).val *ᵥ ((π y).val *ᵥ (J *ᵥ v))) := by rw [← hK y v hv.1]
          _ = (Q * (π (x * y)).val * J) *ᵥ v := by
              rw [map_mul, Units.val_mul]
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hcy : c y *ᵥ v ∈ K x := (hKmem x _).2 (hxy.trans ((hKmem (x * y) v).1 hv.2))
      have hz : (P * (π x).val * Q * (π y).val * J) *ᵥ v =
          (P * (π x).val) *ᵥ ((Q * (π y).val * J) *ᵥ v) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hfK y v hv.1,
        hfK x _ hcy, hfK (x * y) v hv.2, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, hdef, hz,
        (hKmem y v).1 hv.1, Matrix.mulVec_zero]
    have h := B0163.finrank_range_le_of_eq_zero
      ((f (x * y) : Matrix (Fin m) (Fin m) k) - f x * f y).mulVecLin (K y ⊓ K (x * y)) hvan
    have h2 := codim_inf_le (K y) (K (x * y))
    have h3 := hKcodim y
    have h4 := hKcodim (x * y)
    rw [Module.finrank_fin_fun] at h h2
    unfold Matrix.rank
    omega
  · have hvan : ∀ v ∈ K g, (((π g : Matrix (Fin (m + 1)) (Fin (m + 1)) k) * J -
        J * (f g : Matrix (Fin m) (Fin m) k)).mulVecLin) v = 0 := by
      intro v hv
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hfK g v hv, hK g v hv, sub_self]
    have h := B0163.finrank_range_le_of_eq_zero
      ((π g : Matrix (Fin (m + 1)) (Fin (m + 1)) k) * J -
        J * (f g : Matrix (Fin m) (Fin m) k)).mulVecLin (K g) hvan
    have h3 := hKcodim g
    rw [Module.finrank_fin_fun] at h
    unfold Matrix.rank
    omega

theorem le_of_near_representation_one (π : Γ →* GL (Fin (m + 1)) k)
    (hirr : ∀ S : Submodule k (Fin (m + 1) → k),
      (∀ g, S.map (toLin' (π g).val) ≤ S) → S = ⊥ ∨ S = ⊤)
    (ρ : Γ →* GL (Fin m) k) (f : Γ → GL (Fin m) k) (l : ℕ)
    (hπ : ∀ g, ((π g).val * inclusionMatrix k m -
      inclusionMatrix k m * (f g).val).rank ≤ 1)
    (hρ : ∀ g, ((f g).val - ρ g).rank ≤ l) : m ≤ 2 * l + 2 := by
  set J := inclusionMatrix k m with hJ
  let τ : Γ → ((Fin (m + 1) → k) × (Fin m → k)) ≃ₗ[k] ((Fin (m + 1) → k) × (Fin m → k)) :=
    fun g => (unitsToLinearEquiv (π g)).prodCongr (unitsToLinearEquiv (ρ g))
  have hτ : ∀ g h, ∃ c : k, c ≠ 0 ∧ ∀ x, τ (g * h) x = c • τ g (τ h x) := fun g h =>
    ⟨1, one_ne_zero, fun x => by
      simp only [τ, one_smul, LinearEquiv.prodCongr_apply, unitsToLinearEquiv_apply, map_mul,
        Units.val_mul, Matrix.mulVec_mulVec]⟩
  have ha := isSubspaceAction_of_proportional τ hτ
  let φ : (Fin m → k) →ₗ[k] (Fin (m + 1) → k) × (Fin m → k) := J.mulVecLin.prod LinearMap.id
  have hφ : Function.Injective φ := fun x y hxy => congrArg Prod.snd hxy
  set W := LinearMap.range φ with hW
  have hWrank : finrank k W = m := by
    rw [hW, LinearMap.finrank_range_of_inj hφ, Module.finrank_fin_fun]
  have hd : ∀ g, finrank k W ≤
      finrank k ↥(W ⊓ W.map (τ g : _ →ₗ[k] _)) + (l + 1) := by
    intro g
    set A := (π g).val * J - J * (f g).val with hA
    set B := (ρ g).val - f g with hB
    have hrA : A.rank ≤ 1 := hπ g
    have hrB : B.rank ≤ l := by
      rw [hB, rank_sub_comm]
      exact hρ g
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker A.mulVecLin)
      (LinearMap.ker B.mulVecLin)
    have h4 := Submodule.finrank_le (LinearMap.ker A.mulVecLin ⊔ LinearMap.ker B.mulVecLin)
    rw [Module.finrank_fin_fun] at h1 h2 h4
    have hAr : A.rank = finrank k ↥(LinearMap.range A.mulVecLin) := rfl
    have hBr : B.rank = finrank k ↥(LinearMap.range B.mulVecLin) := rfl
    have hle : ((LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin).map φ).map
        (τ g : _ →ₗ[k] _) ≤ W ⊓ W.map (τ g : _ →ₗ[k] _) := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨?_, Submodule.mem_map_of_mem (LinearMap.mem_range_self φ x)⟩
      have hxA : A *ᵥ x = 0 := (Matrix.mulVecLin_apply A x).symm.trans (LinearMap.mem_ker.1 hx.1)
      have hxB : B *ᵥ x = 0 := (Matrix.mulVecLin_apply B x).symm.trans (LinearMap.mem_ker.1 hx.2)
      refine LinearMap.mem_range.2 ⟨(f g).val *ᵥ x, ?_⟩
      simp only [hA, Matrix.sub_mulVec, sub_eq_zero] at hxA
      simp only [hB, Matrix.sub_mulVec, sub_eq_zero] at hxB
      refine Prod.ext ?_ ?_
      · change J *ᵥ ((f g).val *ᵥ x) = (π g).val *ᵥ (J *ᵥ x)
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hxA]
      · change (f g).val *ᵥ x = (ρ g).val *ᵥ x
        exact hxB.symm
    have h5 := Submodule.finrank_mono hle
    rw [LinearEquiv.finrank_map_eq, ← LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective φ hφ (LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin))]
      at h5
    omega
  obtain ⟨L, hL, hLd⟩ := ha.exists_invariant W (l + 1) hd
  rw [hWrank] at hLd
  have hfstτ : ∀ g, (toLin' (π g).val) ∘ₗ
      LinearMap.fst k (Fin (m + 1) → k) (Fin m → k) =
      LinearMap.fst k (Fin (m + 1) → k) (Fin m → k) ∘ₗ (τ g : _ →ₗ[k] _) := fun g => by
    refine LinearMap.ext fun x => ?_
    simp [τ, Matrix.toLin'_apply', unitsToLinearEquiv_apply]
  have hinv : ∀ M : Submodule k ((Fin (m + 1) → k) × (Fin m → k)),
      (∀ g, M.map (τ g : _ →ₗ[k] _) ≤ M) →
      ∀ g, (M.map (LinearMap.fst k (Fin (m + 1) → k) (Fin m → k))).map
        (toLin' (π g).val) ≤
        M.map (LinearMap.fst k (Fin (m + 1) → k) (Fin m → k)) := fun M hM g => by
    rw [← Submodule.map_comp, hfstτ, Submodule.map_comp]
    exact Submodule.map_mono (hM g)
  have hWfst : ∀ u ∈ W, LinearMap.fst k (Fin (m + 1) → k) (Fin m → k) u = 0 → u = 0 := by
    rintro _ ⟨x, rfl⟩ hx
    have hx' : J *ᵥ x = 0 := hx
    have : x = 0 := inclusionMatrix_mulVec_injective (hx'.trans (Matrix.mulVec_zero _).symm)
    simp [φ, this]
  have hWsnd : ∀ u ∈ W, LinearMap.snd k (Fin (m + 1) → k) (Fin m → k) u = 0 → u = 0 := by
    rintro _ ⟨x, rfl⟩ hx
    have : x = 0 := hx
    simp [φ, this]
  have hWL : finrank k ↥(W ⊓ L) ≤ m := (Submodule.finrank_mono inf_le_left).trans hWrank.le
  rcases hirr _ (hinv L fun g => (hL g).le) with hS | hS
  · have hbot : W ⊓ L = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      have hu2 : LinearMap.fst k _ _ u ∈ L.map (LinearMap.fst k (Fin (m + 1) → k) (Fin m → k)) :=
        Submodule.mem_map_of_mem hu.2
      rw [hS, Submodule.mem_bot] at hu2
      exact (Submodule.mem_bot k).2 (hWfst u hu.1 hu2)
    rw [hbot, finrank_bot] at hLd
    omega
  · set Ks := LinearMap.ker (LinearMap.snd k (Fin (m + 1) → k) (Fin m → k)) with hKs
    have hKsrank : finrank k Ks = m + 1 := by
      rw [hKs, LinearMap.ker_snd, LinearMap.finrank_range_of_inj LinearMap.inl_injective,
        Module.finrank_fin_fun]
    have hUrank : finrank k ((Fin (m + 1) → k) × (Fin m → k)) = m + 1 + m := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    have hLrank : m + 1 ≤ finrank k L := by
      have h1 := Submodule.finrank_map_le (LinearMap.fst k (Fin (m + 1) → k) (Fin m → k)) L
      rw [hS, finrank_top, Module.finrank_fin_fun] at h1
      exact h1
    have hKsinv : ∀ g, Ks.map (τ g : _ →ₗ[k] _) ≤ Ks := by
      rintro g _ ⟨u, hu, rfl⟩
      have hu' : u.2 = 0 := hu
      show ((τ g) u).2 = 0
      simp [τ, LinearEquiv.prodCongr_apply, unitsToLinearEquiv_apply, hu']
    have hTinv : ∀ g, (L ⊓ Ks).map (τ g : _ →ₗ[k] _) ≤ L ⊓ Ks := fun g =>
      (Submodule.map_inf_le _).trans (inf_le_inf (hL g).le (hKsinv g))
    have hKsL : Ks ≤ L := by
      rcases hirr _ (hinv (L ⊓ Ks) hTinv) with hT | hT
      · exfalso
        have hT0 : L ⊓ Ks = ⊥ := by
          rw [eq_bot_iff]
          intro u hu
          have hu2 : LinearMap.fst k _ _ u ∈
              (L ⊓ Ks).map (LinearMap.fst k (Fin (m + 1) → k) (Fin m → k)) :=
            Submodule.mem_map_of_mem hu
          rw [hT, Submodule.mem_bot] at hu2
          have hu3 : u.2 = 0 := hu.2
          exact (Submodule.mem_bot k).2 (Prod.ext hu2 hu3)
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq L Ks
        have h2 := Submodule.finrank_le (L ⊔ Ks)
        rw [hT0, finrank_bot, hKsrank] at h1
        rw [hUrank] at h2
        omega
      · intro u hu
        have hu2 : LinearMap.fst k _ _ u ∈
            (L ⊓ Ks).map (LinearMap.fst k (Fin (m + 1) → k) (Fin m → k)) := by
          rw [hT]
          exact Submodule.mem_top
        obtain ⟨u', hu', he⟩ := hu2
        have e : u' = u := Prod.ext he ((hu'.2 : u'.2 = 0).trans (hu : u.2 = 0).symm)
        exact e ▸ hu'.1
    have hsup : (W ⊓ L) ⊔ Ks ≤ L := sup_le inf_le_right hKsL
    have hinf : (W ⊓ L) ⊓ Ks = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      exact (Submodule.mem_bot k).2 (hWsnd u hu.1.1 hu.2)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ L) Ks
    have h2 := Submodule.finrank_mono hsup
    rw [hinf, finrank_bot, hKsrank] at h1
    omega

theorem irreducible_gives_far_compression (π : Γ →* GL (Fin (m + 1)) k)
    (hπ : IsIrreducibleRep π) :
    ∃ f : Γ → GL (Fin m) k,
      (∀ x y, ((f (x * y) : Matrix (Fin m) (Fin m) k) - f x * f y).rank ≤ 2) ∧
      (∀ g, ((π g : Matrix (Fin (m + 1)) (Fin (m + 1)) k) * inclusionMatrix k m -
        inclusionMatrix k m * (f g : Matrix (Fin m) (Fin m) k)).rank ≤ 1) ∧
      ∀ ρ : Γ →* GL (Fin m) k, ∃ x,
        (m : ℝ) / 2 - 1 ≤ (((f x : Matrix (Fin m) (Fin m) k) - ρ x).rank : ℝ) := by
  obtain ⟨f, hf1, hf2⟩ := exists_compression_one π
  refine ⟨f, hf1, hf2, fun ρ => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : ∀ x, 2 * ((f x : Matrix (Fin m) (Fin m) k) - ρ x).rank + 3 ≤ m := fun x => by
    have h := hcon x
    have h2 : (2 * ((f x : Matrix (Fin m) (Fin m) k) - ρ x).rank + 2 : ℝ) < m := by linarith
    have h3 : 2 * ((f x : Matrix (Fin m) (Fin m) k) - ρ x).rank + 2 < m := by exact_mod_cast h2
    omega
  have h5 := h1 1
  have h6 := le_of_near_representation_one π hπ ρ f ((m - 3) / 2) hf2 fun g => by
    have := h1 g
    omega
  omega

end P0052
