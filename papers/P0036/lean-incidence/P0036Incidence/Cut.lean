module

public import B0082.Certificate.Circulation

@[expose] public section

namespace P0036Incidence

open B0073 B0082 Finset

variable (N : B0082.Network) (A : N.V → Bool) {K : Type*} [Field K] {k n : ℕ}

abbrev SepIndex (k : ℕ) : Type :=
  {i : N.S // A (N.src i) ≠ A (N.snk i)} × Fin k

abbrev CutSlot (n : ℕ) : Type :=
  Σ e : {e : N.E // A (N.ends e).1 ≠ A (N.ends e).2}, Fin (N.cap e.1 * n)

def sepExtend (a : SepIndex N A k → K) (j : N.S × Fin k) : K :=
  if h : A (N.src j.1) ≠ A (N.snk j.1) then a (⟨j.1, h⟩, j.2) else 0

theorem sepExtend_add (a b : SepIndex N A k → K) :
    sepExtend N A (a + b) = sepExtend N A a + sepExtend N A b := by
  funext j
  simp only [sepExtend, Pi.add_apply]
  split_ifs <;> simp

theorem sepExtend_smul (r : K) (a : SepIndex N A k → K) :
    sepExtend N A (r • a) = r • sepExtend N A a := by
  funext j
  simp only [sepExtend, Pi.smul_apply]
  split_ifs <;> simp

def sepEmbed : ((N.Slot n → K) × (SepIndex N A k → K)) →ₗ[K] (N.Coordinate k n → K) where
  toFun z := Sum.elim z.1 (Sum.elim (sepExtend N A z.2) (sepExtend N A z.2))
  map_add' z z' := by
    funext ω
    rcases ω with s | j | j <;>
      simp only [Prod.fst_add, Prod.snd_add, sepExtend_add, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply]
  map_smul' r z := by
    funext ω
    rcases ω with s | j | j <;>
      simp only [Prod.smul_fst, Prod.smul_snd, sepExtend_smul, Sum.elim_inl, Sum.elim_inr,
        Pi.smul_apply, RingHom.id_apply]

theorem bool_ne_of_or {b₁ b₂ : Bool} (h : (b₁ || b₂) = true) (h' : b₁ = false ∨ b₂ = false) :
    b₁ ≠ b₂ := by
  cases b₁ <;> cases b₂ <;> simp_all

theorem eq_zero_of_bool_ne {x : K} {b₁ b₂ : Bool} (h : b₁ ≠ b₂)
    (he : (if b₂ = true then x else 0) = if b₁ = true then x else 0) : x = 0 := by
  cases b₁ <;> cases b₂ <;> simp_all

theorem view_mem_iff (C : N.LinearCertificate K k n) (v : N.V) (x : N.Slot n → K)
    (a c : N.S × Fin k → K) :
    Sum.elim x (Sum.elim a c) ∈ C.localSpace v ↔ N.view v x a c ∈ C.check v := by
  rw [B0082.Network.LinearCertificate.localSpace, Submodule.mem_comap, N.view_eq]
  rfl

theorem card_mul_le_of_certificate (C : N.LinearCertificate K k n) :
    Fintype.card {i : N.S // A (N.src i) ≠ A (N.snk i)} * k ≤
      Fintype.card (CutSlot N A n) := by
  let W : Submodule K ((N.Slot n → K) × (SepIndex N A k → K)) :=
    ⨅ v, (C.localSpace v).comap (sepEmbed N A)
  have hW : ∀ z, z ∈ W ↔
      ∀ v, N.view v z.1 (sepExtend N A z.2) (sepExtend N A z.2) ∈ C.check v := by
    intro z
    simp only [W, Submodule.mem_iInf, Submodule.mem_comap]
    exact forall_congr' fun v => view_mem_iff N C v _ _ _
  let p : W →ₗ[K] (SepIndex N A k → K) := LinearMap.snd K _ _ ∘ₗ W.subtype
  let ψ : W →ₗ[K] (CutSlot N A n → K) :=
    LinearMap.funLeft K K (fun s : CutSlot N A n => (⟨s.1.1, s.2⟩ : N.Slot n)) ∘ₗ
      LinearMap.fst K _ _ ∘ₗ W.subtype
  have hp : LinearMap.range p = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro a
    obtain ⟨x, hx⟩ := C.complete (sepExtend N A a)
    exact ⟨⟨(x, a), (hW _).2 hx⟩, rfl⟩
  have hker : LinearMap.ker ψ ≤ LinearMap.ker p := by
    rintro ⟨⟨x, a⟩, hz⟩ hψ
    rw [LinearMap.mem_ker] at hψ ⊢
    have hx0 : ∀ s : N.Slot n, A (N.ends s.1).1 ≠ A (N.ends s.1).2 → x s = 0 := by
      intro s hs
      have h := congrFun hψ ⟨⟨s.1, hs⟩, s.2⟩
      exact h
    have hzv := (hW _).1 hz
    let x' : N.Slot n → K := fun s => if (A (N.ends s.1).1 || A (N.ends s.1).2) then x s else 0
    let a' : N.S × Fin k → K := fun j => if A (N.src j.1) then sepExtend N A a j else 0
    let c' : N.S × Fin k → K := fun j => if A (N.snk j.1) then sepExtend N A a j else 0
    have hcheck : ∀ v, N.view v x' a' c' ∈ C.check v := by
      intro v
      cases hv : A v
      · have h0 : N.view v x' a' c' = 0 := by
          funext w
          rcases w with ⟨s, hs⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
          · show x' s = 0
            simp only [x']
            split_ifs with h
            · refine hx0 s (bool_ne_of_or h ?_)
              rcases hs with hs | hs
              · exact Or.inl (by rw [hs]; exact hv)
              · exact Or.inr (by rw [hs]; exact hv)
            · rfl
          · show a' j = 0
            simp only [a', hj, hv, Bool.false_eq_true, ↓reduceIte]
          · show c' j = 0
            simp only [c', hj, hv, Bool.false_eq_true, ↓reduceIte]
        rw [h0]
        exact Submodule.zero_mem _
      · have h1 : N.view v x' a' c' = N.view v x (sepExtend N A a) (sepExtend N A a) := by
          funext w
          rcases w with ⟨s, hs⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
          · show x' s = x s
            have h2 : (A (N.ends s.1).1 || A (N.ends s.1).2) = true := by
              rcases hs with hs | hs
              · rw [hs, hv, Bool.true_or]
              · rw [hs, hv, Bool.or_true]
            simp only [x', h2, ↓reduceIte]
          · show a' j = sepExtend N A a j
            simp only [a', hj, hv, ↓reduceIte]
          · show c' j = sepExtend N A a j
            simp only [c', hj, hv, ↓reduceIte]
        rw [h1]
        exact hzv v
    have hs := C.sound x' a' c' hcheck
    show a = 0
    funext j
    obtain ⟨i, t⟩ := j
    have h := congrFun hs (i.1, t)
    have hd : sepExtend N A a (i.1, t) = a (i, t) := by
      unfold sepExtend
      split
      · rfl
      · exact absurd i.2 ‹_›
    simp only [a', c'] at h
    rw [hd] at h
    exact eq_zero_of_bool_ne i.2 h
  have h1 := LinearMap.finrank_range_add_finrank_ker p
  have h2 := LinearMap.finrank_range_add_finrank_ker ψ
  have h3 := Submodule.finrank_mono hker
  have h4 := Submodule.finrank_le (LinearMap.range ψ)
  rw [hp, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  rw [Module.finrank_fintype_fun_eq_card] at h4
  have h5 : Fintype.card (SepIndex N A k) =
      Fintype.card {i : N.S // A (N.src i) ≠ A (N.snk i)} * k := by
    rw [Fintype.card_prod, Fintype.card_fin]
  rw [← h5]
  omega

theorem card_sigma_cutSlot :
    Fintype.card (CutSlot N A n) =
      ∑ e ∈ univ.filter (fun e : N.E => A (N.ends e).1 ≠ A (N.ends e).2), N.cap e * n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.sum_subtype _ (fun e => by simp) (fun e => N.cap e * n)).symm

theorem cut_bound (C : N.LinearCertificate K k n) :
    (univ.filter fun i : N.S => A (N.src i) ≠ A (N.snk i)).card * k ≤
      ∑ e ∈ univ.filter (fun e : N.E => A (N.ends e).1 ≠ A (N.ends e).2), N.cap e * n := by
  rw [← card_sigma_cutSlot, ← Fintype.card_subtype]
  exact card_mul_le_of_certificate N A C

end P0036Incidence
