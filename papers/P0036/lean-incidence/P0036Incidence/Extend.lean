module

public import B0082.Certificate.Circulation

@[expose] public section

namespace P0036Incidence

open B0073 B0082 Finset

instance instFintypeView (N : B0082.Network) (k n : ℕ) (v : N.V) : Fintype (N.View k n v) :=
  inferInstanceAs (Fintype ({s : N.Slot n // (N.ends s.1).1 = v ∨ (N.ends s.1).2 = v} ⊕
    ({j : N.S × Fin k // N.src j.1 = v} ⊕ {j : N.S × Fin k // N.snk j.1 = v})))

instance instDecidableEqView (N : B0082.Network) (k n : ℕ) (v : N.V) :
    DecidableEq (N.View k n v) :=
  inferInstanceAs (DecidableEq ({s : N.Slot n // (N.ends s.1).1 = v ∨ (N.ends s.1).2 = v} ⊕
    ({j : N.S × Fin k // N.src j.1 = v} ⊕ {j : N.S × Fin k // N.snk j.1 = v})))

def dotL {R ι : Type*} [CommRing R] [Fintype ι] (l : ι → R) : (ι → R) →ₗ[R] R where
  toFun z := ∑ i, l i * z i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem dotL_apply {R ι : Type*} [CommRing R] [Fintype ι] (l z : ι → R) :
    dotL l z = ∑ i, l i * z i := rfl

theorem dotL_single {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (l : ι → R) (ω : ι) :
    dotL l (Pi.single ω 1) = l ω := by
  simp [dotL_apply, Pi.single_apply]

theorem mem_of_forall_dot {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {P : Submodule F (ι → F)} {u : ι → F}
    (h : ∀ l : ι → F, (∀ y ∈ P, ∑ i, l i * y i = 0) → ∑ i, l i * u i = 0) : u ∈ P := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := P), Submodule.mem_dualCoannihilator]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  have key : ∀ y : ι → F, φ y = ∑ i, φ (Pi.single i 1) * y i := by
    intro y
    rw [dual_apply_eq_sum φ y]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [key]
  exact h _ fun y hy => by rw [← key]; exact hφ y hy

theorem sum_rowCoeff {R : Type*} [CommRing R] {N : B0082.Network} {k n : ℕ} (v : N.V)
    (g : N.View k n v → R) (z : N.Coordinate k n → R) :
    ∑ ω, (∑ w, g w * if N.viewIndex v w = ω then 1 else 0) * z ω =
      ∑ w, g w * z (N.viewIndex v w) := by
  calc ∑ ω, (∑ w, g w * if N.viewIndex v w = ω then 1 else 0) * z ω
      = ∑ ω, ∑ w, g w * (if N.viewIndex v w = ω then z ω else 0) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> ring
    _ = ∑ w, ∑ ω, g w * (if N.viewIndex v w = ω then z ω else 0) := Finset.sum_comm
    _ = ∑ w, g w * z (N.viewIndex v w) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.mul_sum, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]

theorem view_coordinates {N : B0082.Network} {k n : ℕ} {F : Type*} (v : N.V)
    (z : N.Coordinate k n → F) :
    N.view v (fun s => z (.inl s)) (fun j => z (.inr (.inl j))) (fun j => z (.inr (.inr j))) =
      fun w => z (N.viewIndex v w) := by
  funext w
  rcases w with s | j | j <;> rfl

variable {N : B0082.Network} {k n : ℕ} {F K : Type*} [Field F] [Finite F] [Field K] (f : F →+* K)

def extendCheck (C : N.LinearCertificate F k n) (v : N.V) : Submodule K (N.View k n v → K) :=
  Submodule.span K (Set.range fun u : C.check v => fun w => f (u.1 w))

abbrev AnnihilatorRow (C : N.LinearCertificate F k n) : Type _ :=
  Σ v : N.V, {l : N.View k n v → F // ∀ u ∈ C.check v, ∑ w, l w * u w = 0}

def rowCoeff {C : N.LinearCertificate F k n} (r : AnnihilatorRow C) : N.Coordinate k n → F :=
  fun ω => ∑ w, r.2.1 w * if N.viewIndex r.1 w = ω then 1 else 0

omit [Finite F] in
theorem extend_complete (C : N.LinearCertificate F k n) (a : N.S × Fin k → K) :
    ∃ x : N.Slot n → K, ∀ v, N.view v x a a ∈ extendCheck f C v := by
  choose X hX using fun j : N.S × Fin k => C.complete (Pi.single j 1)
  refine ⟨fun s => ∑ j, a j * f (X j s), fun v => ?_⟩
  have h : N.view v (fun s => ∑ j, a j * f (X j s)) a a =
      ∑ j, a j • fun w => f (N.view v (X j) (Pi.single j 1) (Pi.single j 1) w) := by
    funext w
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases w with s | i | i
    · rfl
    · show a i.1 = ∑ j, a j * f ((Pi.single j (1 : F) : N.S × Fin k → F) i.1)
      simp [Pi.single_apply, apply_ite f]
    · show a i.1 = ∑ j, a j * f ((Pi.single j (1 : F) : N.S × Fin k → F) i.1)
      simp [Pi.single_apply, apply_ite f]
  rw [h]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hX j v⟩, rfl⟩)

theorem extend_sound (C : N.LinearCertificate F k n) (x : N.Slot n → K)
    (a c : N.S × Fin k → K) (h : ∀ v, N.view v x a c ∈ extendCheck f C v) : c = a := by
  funext j₀
  have := Fintype.ofFinite (AnnihilatorRow C)
  let κ : N.Coordinate k n → F := Pi.single (.inr (.inr j₀)) 1 - Pi.single (.inr (.inl j₀)) 1
  have hker : ⨅ r : AnnihilatorRow C, LinearMap.ker (dotL (rowCoeff r)) ≤
      LinearMap.ker (dotL κ) := by
    intro z hz
    rw [Submodule.mem_iInf] at hz
    have hv : ∀ v, N.view v (fun s => z (.inl s)) (fun j => z (.inr (.inl j)))
        (fun j => z (.inr (.inr j))) ∈ C.check v := by
      intro v
      rw [view_coordinates]
      refine mem_of_forall_dot fun l hl => ?_
      have hr := LinearMap.mem_ker.1 (hz ⟨v, l, hl⟩)
      rw [dotL_apply] at hr
      rw [← hr]
      exact (sum_rowCoeff v l z).symm
    have hs := congrFun (C.sound _ _ _ hv) j₀
    rw [LinearMap.mem_ker, dotL_apply]
    simp only [κ, Pi.sub_apply, Pi.single_apply, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact sub_eq_zero.2 hs
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun F).1
    (mem_span_of_iInf_ker_le_ker hker)
  have hcoef : ∀ ω, ∑ r, g r * rowCoeff r ω = κ ω := by
    intro ω
    have h1 := congrArg (fun φ => φ (Pi.single ω 1)) hg
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, dotL_single,
      smul_eq_mul] using h1
  let z' : N.Coordinate k n → K := Sum.elim x (Sum.elim a c)
  have hz : ∀ r : AnnihilatorRow C, ∑ ω, f (rowCoeff r ω) * z' ω = 0 := by
    rintro ⟨v, l, hl⟩
    have hmap : ∀ ω, f (rowCoeff ⟨v, l, hl⟩ ω) =
        ∑ w, f (l w) * if N.viewIndex v w = ω then 1 else 0 := by
      intro ω
      simp only [rowCoeff, map_sum, map_mul, apply_ite f, map_one, map_zero]
    simp only [hmap]
    rw [sum_rowCoeff v (fun w => f (l w)) z']
    have hle : extendCheck f C v ≤ LinearMap.ker (dotL fun w => f (l w)) := by
      rw [extendCheck, Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, dotL_apply]
      simp only [← map_mul, ← map_sum, hl u.1 u.2, map_zero]
    have hm := LinearMap.mem_ker.1 (hle (h v))
    rw [dotL_apply, N.view_eq] at hm
    exact hm
  have h2 : ∑ ω, f (∑ r, g r * rowCoeff r ω) * z' ω = 0 := by
    simp only [map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, hz r, mul_zero]
  simp only [hcoef, κ, Pi.sub_apply, Pi.single_apply, map_sub, apply_ite f, map_one, map_zero,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, z', Sum.elim_inr, Sum.elim_inl] at h2
  exact sub_eq_zero.1 h2

def extendCertificate (C : N.LinearCertificate F k n) : N.LinearCertificate K k n where
  check := extendCheck f C
  complete := extend_complete f C
  sound := extend_sound f C

theorem certifiesRate_extend (f : F →+* K) (h : N.CertifiesRate F k n) :
    N.CertifiesRate K k n :=
  ⟨extendCertificate f h.some⟩

end P0036Incidence
