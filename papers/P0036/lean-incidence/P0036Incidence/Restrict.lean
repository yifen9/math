module

public import B0082.Certificate.Circulation

@[expose] public section

namespace P0036Incidence

open B0073 B0082 Finset

variable {N : B0082.Network} {k n d : ℕ}

def slotPair (s : N.Slot n) (t : Fin d) : N.Slot (n * d) :=
  ⟨s.1, Fin.cast (Nat.mul_assoc _ _ _) (finProdFinEquiv (s.2, t))⟩

def slotFst (s : N.Slot (n * d)) : N.Slot n :=
  ⟨s.1, (finProdFinEquiv.symm (Fin.cast (Nat.mul_assoc _ _ _).symm s.2)).1⟩

def slotSnd (s : N.Slot (n * d)) : Fin d :=
  (finProdFinEquiv.symm (Fin.cast (Nat.mul_assoc _ _ _).symm s.2)).2

theorem slotFst_pair (s : N.Slot n) (t : Fin d) : slotFst (slotPair s t) = s := by
  obtain ⟨e, i⟩ := s
  have h : Fin.cast (Nat.mul_assoc (N.cap e) n d).symm
      (Fin.cast (Nat.mul_assoc (N.cap e) n d) (finProdFinEquiv (i, t))) =
      finProdFinEquiv (i, t) := Fin.ext rfl
  simp only [slotFst, slotPair, h]
  exact congrArg (Sigma.mk e) (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, t)))

theorem slotSnd_pair (s : N.Slot n) (t : Fin d) : slotSnd (slotPair s t) = t := by
  obtain ⟨e, i⟩ := s
  have h : Fin.cast (Nat.mul_assoc (N.cap e) n d).symm
      (Fin.cast (Nat.mul_assoc (N.cap e) n d) (finProdFinEquiv (i, t))) =
      finProdFinEquiv (i, t) := Fin.ext rfl
  simp only [slotSnd, slotPair, h]
  exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, t))

def sessPair (j : N.S × Fin k) (t : Fin d) : N.S × Fin (k * d) :=
  (j.1, finProdFinEquiv (j.2, t))

def sessFst (j : N.S × Fin (k * d)) : N.S × Fin k :=
  (j.1, (finProdFinEquiv.symm j.2).1)

def sessSnd (j : N.S × Fin (k * d)) : Fin d :=
  (finProdFinEquiv.symm j.2).2

theorem sessPair_fst_snd (j : N.S × Fin (k * d)) : sessPair (sessFst j) (sessSnd j) = j :=
  Prod.ext rfl (finProdFinEquiv.apply_symm_apply j.2)

def liftView {v : N.V} : N.View k n v → Fin d → N.View (k * d) (n * d) v
  | .inl s, t => Sum.inl ⟨slotPair s.1 t, s.2⟩
  | .inr (.inl j), t => Sum.inr (Sum.inl ⟨sessPair j.1 t, j.2⟩)
  | .inr (.inr j), t => Sum.inr (Sum.inr ⟨sessPair j.1 t, j.2⟩)

variable {F L : Type*} [Field F] [Field L] [Algebra F L] (b : Module.Basis (Fin d) F L)

noncomputable def asmSlot (x : N.Slot (n * d) → F) (s : N.Slot n) : L :=
  ∑ t, x (slotPair s t) • b t

noncomputable def asmSess (a : N.S × Fin (k * d) → F) (j : N.S × Fin k) : L :=
  ∑ t, a (sessPair j t) • b t

noncomputable def asmView (v : N.V) (u : N.View (k * d) (n * d) v → F) (w : N.View k n v) : L :=
  ∑ t, u (liftView w t) • b t

theorem asmView_view (v : N.V) (x : N.Slot (n * d) → F) (a c : N.S × Fin (k * d) → F) :
    asmView b v (N.view v x a c) = N.view v (asmSlot b x) (asmSess b a) (asmSess b c) := by
  funext w
  rcases w with s | j | j <;> rfl

theorem asmView_add (v : N.V) (u u' : N.View (k * d) (n * d) v → F) :
    asmView b v (u + u') = asmView b v u + asmView b v u' := by
  funext w
  simp only [asmView, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem asmView_smul (v : N.V) (r : F) (u : N.View (k * d) (n * d) v → F) :
    asmView b v (r • u) = r • asmView b v u := by
  funext w
  simp only [asmView, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem asmView_zero (v : N.V) :
    asmView b v (0 : N.View (k * d) (n * d) v → F) = 0 := by
  funext w
  simp only [asmView, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

noncomputable def restrictCheck (C : N.LinearCertificate L k n) (v : N.V) :
    Submodule F (N.View (k * d) (n * d) v → F) where
  carrier := {u | asmView b v u ∈ C.check v}
  add_mem' {u u'} hu hu' := by
    show asmView b v (u + u') ∈ C.check v
    rw [asmView_add]
    exact Submodule.add_mem _ hu hu'
  zero_mem' := by
    show asmView b v 0 ∈ C.check v
    rw [asmView_zero]
    exact Submodule.zero_mem _
  smul_mem' r u hu := by
    show asmView b v (r • u) ∈ C.check v
    rw [asmView_smul]
    exact Submodule.smul_of_tower_mem _ r hu

noncomputable def restrictCertificate (C : N.LinearCertificate L k n) :
    N.LinearCertificate F (k * d) (n * d) where
  check := restrictCheck b C
  complete a := by
    obtain ⟨X, hX⟩ := C.complete (asmSess b a)
    refine ⟨fun s => b.repr (X (slotFst s)) (slotSnd s), fun v => ?_⟩
    have hX' : asmSlot b (fun s => b.repr (X (slotFst s)) (slotSnd s)) = X := by
      funext s
      simp only [asmSlot, slotFst_pair, slotSnd_pair]
      exact b.sum_repr (X s)
    show asmView b v _ ∈ C.check v
    rw [asmView_view, hX']
    exact hX v
  sound x a c h := by
    have h' : ∀ v, N.view v (asmSlot b x) (asmSess b a) (asmSess b c) ∈ C.check v := by
      intro v
      rw [← asmView_view]
      exact h v
    have hs := C.sound _ _ _ h'
    funext j
    have hj := congrArg (fun y => b.repr y (sessSnd j)) (congrFun hs (sessFst j))
    simp only [asmSess, Module.Basis.repr_sum_self] at hj
    rwa [sessPair_fst_snd] at hj

theorem certifiesRate_restrict (b : Module.Basis (Fin d) F L) {k n : ℕ}
    (h : N.CertifiesRate L k n) :
    N.CertifiesRate F (k * d) (n * d) :=
  ⟨restrictCertificate b h.some⟩

end P0036Incidence
