module

public import P0036.Theorems

@[expose] public section

namespace P0036

open B0073

def coord (N : B0082.Network) (K : Type*) [Field K] {k n : ℕ} (ω : N.Coordinate k n) :
    (N.Coordinate k n → K) →ₗ[K] K :=
  LinearMap.proj ω

theorem coord_apply (N : B0082.Network) (K : Type*) [Field K] {k n : ℕ} (ω : N.Coordinate k n)
    (w : N.Coordinate k n → K) : coord N K ω w = w ω :=
  rfl

def slotEdge {N : B0082.Network} {n : ℕ} (s : N.Slot n) : N.E :=
  s.1

def mkSlot {N : B0082.Network} {n : ℕ} (e : N.E) (i : Fin (N.cap e * n)) : N.Slot n :=
  ⟨e, i⟩

def slotFun {N : B0082.Network} {n : ℕ} {K : Type*} (f : ∀ e : N.E, Fin (N.cap e * n) → K)
    (s : N.Slot n) : K :=
  f s.1 s.2

theorem slotEdge_mkSlot {N : B0082.Network} {n : ℕ} (e : N.E) (i : Fin (N.cap e * n)) :
    slotEdge (mkSlot e i) = e :=
  rfl

theorem slotFun_mkSlot {N : B0082.Network} {n : ℕ} {K : Type*}
    (f : ∀ e : N.E, Fin (N.cap e * n) → K) (e : N.E) (i : Fin (N.cap e * n)) :
    slotFun f (mkSlot e i) = f e i :=
  rfl

variable {N : B0082.Network} {K : Type*} [Field K] {k n : ℕ}

theorem certifiesRate_of_local {I : Type*}
    (Φ : N.V → (N.Coordinate k n → K) →ₗ[K] (I → K))
    (hloc : ∀ (v : N.V) (g w : N.Coordinate k n → K),
      (∀ t : N.View k n v, g (N.viewIndex v t) = w (N.viewIndex v t)) → Φ v g = Φ v w)
    (hcomp : ∀ a : N.S × Fin k → K, ∃ x : N.Slot n → K,
      ∀ v, Φ v (Sum.elim x (Sum.elim a a)) = 0)
    (hsound : ∀ (x : N.Slot n → K) (a c : N.S × Fin k → K),
      (∀ v, Φ v (Sum.elim x (Sum.elim a c)) = 0) → c = a) :
    N.CertifiesRate K k n := by
  refine ⟨{ check := fun v => (LinearMap.ker (Φ v)).map (LinearMap.funLeft K K (N.viewIndex v))
            complete := fun a => ?_
            sound := fun x a c h => hsound x a c fun v => ?_ }⟩
  · obtain ⟨x, hx⟩ := hcomp a
    refine ⟨x, fun v => ?_⟩
    rw [B0082.Network.view_eq]
    exact Submodule.mem_map.2 ⟨_, LinearMap.mem_ker.2 (hx v), rfl⟩
  · obtain ⟨g, hg, hgv⟩ := Submodule.mem_map.1 (h v)
    rw [B0082.Network.view_eq] at hgv
    rw [← hloc v g (Sum.elim x (Sum.elim a c)) fun t => congrFun hgv t]
    exact LinearMap.mem_ker.1 hg

omit [Field K] in
theorem slot_visible {v : N.V} (g w : N.Coordinate k n → K)
    (h : ∀ t : N.View k n v, g (N.viewIndex v t) = w (N.viewIndex v t)) (s : N.Slot n)
    (hs : (N.ends (slotEdge s)).1 = v ∨ (N.ends (slotEdge s)).2 = v) :
    g (.inl s) = w (.inl s) :=
  h (.inl ⟨s, hs⟩)

omit [Field K] in
theorem input_visible {v : N.V} (g w : N.Coordinate k n → K)
    (h : ∀ t : N.View k n v, g (N.viewIndex v t) = w (N.viewIndex v t)) (j : N.S × Fin k)
    (hj : N.src j.1 = v) : g (.inr (.inl j)) = w (.inr (.inl j)) :=
  h (.inr (.inl ⟨j, hj⟩))

omit [Field K] in
theorem claim_visible {v : N.V} (g w : N.Coordinate k n → K)
    (h : ∀ t : N.View k n v, g (N.viewIndex v t) = w (N.viewIndex v t)) (j : N.S × Fin k)
    (hj : N.snk j.1 = v) : g (.inr (.inr j)) = w (.inr (.inr j)) :=
  h (.inr (.inr ⟨j, hj⟩))

end P0036
