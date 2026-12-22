module

public import B0038

public section

namespace P0010

universe u

open B0038 Module Polynomial Filter

theorem thm_main : B0038.Statements.CommutingPairsRankStable.{u} := B0038.R0087

theorem thm_seq {σ : Setting.{u}} (S : System σ) (hS : S.Admissible) : S.FullyRepairable :=
  System.fully_repairable S hS

theorem prop_free {σ : Setting.{u}} (S : System σ) (η : ℝ) (hη : ∀ g : σ.PolySeq, S.kerLen g ≤ η)
    (L : ℕ) (hL : 1 ≤ L) (ε : ℝ) (hε : 0 < ε) : S.Repairable (η + 1 / L + ε) :=
  System.free_blocks S η hη L hL ε hε

theorem prop_free_core {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (A B : Module.End k V) (L κ : ℕ) (hL : 1 ≤ L)
    (hK : ∀ c : Fin L × Fin L → k, c ≠ 0 →
      finrank k (LinearMap.ker (∑ x : Fin L × Fin L, c x • (A ^ (x.1 : ℕ) * B ^ (x.2 : ℕ)))) ≤
        κ) :
    ∃ A' B' : Module.End k V, A' * B' = B' * A' ∧ IsUnit A' ∧ IsUnit B' ∧
      L * rk (A - A') ≤ finrank k V + L * (κ + L * L + L * L * (L * rk (B0038.comm A B))) ∧
      L * rk (B - B') ≤ finrank k V + L * (κ + L * L + L * L * (L * rk (B0038.comm A B))) :=
  free_level A B L κ hL hK

theorem prop_finite {σ : Setting.{u}} (S : System σ) (hS : S.Admissible) (D N h J : ℕ)
    (hh : 1 ≤ h) (g : ∀ i, (σ.k i)[X]) (P : ∀ i, (σ.k i)[X][X])
    (hgP : ∀ᶠ i in (σ.ω : Filter ℕ), (g i).Monic ∧ (g i).natDegree ≤ N ∧ (P i).Monic ∧
      1 ≤ (P i).natDegree ∧ (P i).natDegree ≤ N ∧
      Polynomial.aeval (S.A i - S.B i ^ D) (g i ^ h) = 0)
    (hPJ : σ.Negl fun i => (rk (ev2 (S.A i - S.B i ^ D) (S.B i) (P i) ^ J) : ℝ)) :
    S.FullyRepairable :=
  System.finAlg_blocks S hS D N h J hh g P hgP hPJ

theorem prop_finite_core {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (A B : Module.End k V) (D : ℕ) (g : k[X])
    (hg : g.Monic) (h J : ℕ) (hh : 1 ≤ h) (P : k[X][X]) (hP : P.Monic)
    (hJ : 2 ≤ P.natDegree * J) (hT : aeval (A - B ^ D) (g ^ h) = 0) (α β : Prop) (ka kb : ℕ)
    (hka : α → finrank k (LinearMap.ker A) ≤ ka) (hkb : β → finrank k (LinearMap.ker B) ≤ kb) :
    ∃ A' B' : Module.End k V, A' * B' = B' * A' ∧ (α → IsUnit A') ∧ (β → IsUnit B') ∧
      rk (A - A') ≤ (g.natDegree * h * (P.natDegree * J)) ^ 2 *
          (finAlgBound (g.natDegree * h) (P.natDegree * J) J * rk (B0038.comm A B) +
            rk (ev2 (A - B ^ D) B P ^ J)) + g.natDegree * h * (P.natDegree * J) * (ka + kb) ∧
      rk (B - B') ≤ (g.natDegree * h * (P.natDegree * J)) ^ 2 *
          (finAlgBound (g.natDegree * h) (P.natDegree * J) J * rk (B0038.comm A B) +
            rk (ev2 (A - B ^ D) B P ^ J)) + g.natDegree * h * (P.natDegree * J) * (ka + kb) :=
  finAlg_level A B D g hg h J hh P hP hJ hT α β ka kb hka hkb

theorem prop_monic {σ : Setting.{u}} (S : System σ) (D H Nd J : ℕ) (hD : 1 ≤ D) (γ : ℝ)
    (P : ∀ i, (σ.k i)[X][X])
    (hP : ∀ᶠ i in (σ.ω : Filter ℕ), (P i).Monic ∧ 1 ≤ (P i).natDegree ∧ (P i).natDegree ≤ Nd ∧
      (∀ b, ((P i).coeff b).natDegree ≤ H) ∧ Irreducible (P i) ∧
      (σ.α → ¬ P i ∣ C Polynomial.X + Polynomial.X ^ D) ∧ (σ.β → ¬ P i ∣ Polynomial.X))
    (hPJ : σ.Negl fun i => (rk (ev2 (S.A i - S.B i ^ D) (S.B i) (P i) ^ J) : ℝ))
    (hγ : ∀ h : σ.PolySeq1, S.kerLen1 D h ≤ γ) (L : ℕ)
    (hL : (2 * Nd + D + 1) * (H + 1) + 1 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    S.Repairable ((1 + D * H) / L + J * γ + (J + 1) * ε) :=
  System.curve_blocks S D H Nd J hD γ P hP hPJ hγ L hL ε hε

theorem prop_monic_core {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (A B : Module.End k V) (D : ℕ) (hD : 1 ≤ D)
    (P : k[X][X]) (hP : P.Monic) (hd : 0 < P.natDegree) (H : ℕ)
    (hH : ∀ b, (P.coeff b).natDegree ≤ H) (J : ℕ) (G : k[X]) (hG : G.Monic)
    (hHL : H + 1 ≤ G.natDegree) (κ : ℕ)
    (hK : ∀ f : k[X][X], f ≠ 0 → f.natDegree < P.natDegree →
      (∀ b, (f.coeff b).natDegree < G.natDegree) →
      finrank k ↥(LinearMap.ker (ev2 (A - B ^ D) B f) ⊓
        LinearMap.ker (ev2 (A - B ^ D) B P)) ≤ κ)
    (α β : Prop)
    (hα : α → ∀ j, 1 ≤ j → j ≤ J → IsUnit (AdjoinRoot.mk ((P.map (AdjoinRoot.mk G)) ^ j)
      ((C X + X ^ D : k[X][X]).map (AdjoinRoot.mk G))))
    (hβ : β → ∀ j, 1 ≤ j → j ≤ J → IsUnit (AdjoinRoot.mk ((P.map (AdjoinRoot.mk G)) ^ j)
      ((X : k[X][X]).map (AdjoinRoot.mk G)))) :
    ∃ A' B' : Module.End k V, A' * B' = B' * A' ∧ (α → IsUnit A') ∧ (β → IsUnit B') ∧
      G.natDegree * rk (A - A') ≤ (1 + D * H) * finrank k V + G.natDegree *
        (rk (ev2 (A - B ^ D) B P ^ J) + J * (seedBound J G.natDegree P.natDegree (H + P.natDegree) *
          rk (B0038.comm A B) + κ + G.natDegree * P.natDegree)) ∧
      G.natDegree * rk (B - B') ≤ (1 + D * H) * finrank k V + G.natDegree *
        (rk (ev2 (A - B ^ D) B P ^ J) + J * (seedBound J G.natDegree P.natDegree (H + P.natDegree) *
          rk (B0038.comm A B) + κ + G.natDegree * P.natDegree)) :=
  curve_repair_level A B D hD P hP hd H hH J G hG hHL κ hK α β hα hβ

theorem prop_structure {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (T U : Module.End k V) (P : k[X][X])
    (hP : P.Monic) (hd : 0 < P.natDegree) (H : ℕ) (hH : ∀ b, (P.coeff b).natDegree ≤ H)
    (J : ℕ) (G : k[X]) (hG : G.Monic) (hHL : H + 1 ≤ G.natDegree) (κ : ℕ)
    (hK : ∀ f : k[X][X], f ≠ 0 → f.natDegree < P.natDegree →
      (∀ b, (f.coeff b).natDegree < G.natDegree) →
      finrank k ↥(LinearMap.ker (ev2 T U f) ⊓ LinearMap.ker (ev2 T U P)) ≤ κ) :
    ∃ (B : Submodule k V) (T' U' : Module.End k B), T' * U' = U' * T' ∧
      rk (T ∘ₗ B.subtype - B.subtype ∘ₗ T') * G.natDegree ≤ finrank k B ∧
      rk (U ∘ₗ B.subtype - B.subtype ∘ₗ U') * (G.natDegree * P.natDegree) ≤ H * finrank k B ∧
      finrank k V ≤ finrank k B + rk (ev2 T U P ^ J) +
        J * (seedBound J G.natDegree P.natDegree (H + P.natDegree) * rk (B0038.comm T U) + κ +
          G.natDegree * P.natDegree) ∧
      ∀ r : k[X][X], (∀ j, 1 ≤ j → j ≤ J →
          IsUnit (AdjoinRoot.mk ((P.map (AdjoinRoot.mk G)) ^ j) (r.map (AdjoinRoot.mk G)))) →
        IsUnit (ev2 T' U' r) :=
  curve_one_level T U P hP hd H hH J G hG hHL κ hK

theorem prop_irreducible {σ : Setting.{u}} (S : System σ) (hS : S.Admissible) (p : σ.PolySeq)
    (hp : ∀ᶠ i in (σ.ω : Filter ℕ), Irreducible (p.1 i)) (J : ℕ) (hJ : 1 ≤ J)
    (hpJ : σ.Negl fun i => (rk (ev2 (S.A i) (S.B i) (p.1 i) ^ J) : ℝ)) : S.FullyRepairable :=
  System.thick_blocks S hS p hp J hJ hpJ

theorem prop_relation {σ : Setting.{u}} (S : System σ) (hS : S.Admissible) (q : σ.PolySeq)
    (hq : σ.Negl fun i => (rk (ev2 (S.A i) (S.B i) (q.1 i)) : ℝ)) : S.FullyRepairable :=
  System.torsion_blocks S hS q hq

theorem prop_fitting {σ : Setting.{u}} (S : System σ) (P : ∀ i, Module.End (σ.k i) (S.X i))
    (hP : σ.Negl fun i => (rk (B0038.comm (P i) (S.A i)) + rk (B0038.comm (P i) (S.B i)) : ℝ)) :
    ∃ (V : ∀ i, Submodule (σ.k i) (S.X i)) (θ : ℕ → ℝ), Tendsto θ atTop (nhds 0) ∧
      σ.Negl (fun i => (defect (S.A i) (V i) + defect (S.B i) (V i) + defect (P i) (V i) : ℝ)) ∧
      (∀ J, 1 ≤ J → ∀ᶠ i in (σ.ω : Filter ℕ), Disjoint (LinearMap.ker (P i ^ J)) (V i)) ∧
      ∀ J, 1 ≤ J → ∃ Z C : ∀ i, Submodule (σ.k i) (S.X i),
        (∀ i, IsCompl (Z i) (V i ⊔ C i)) ∧ (∀ i, IsCompl (V i) (Z i ⊔ C i)) ∧
        (∀ᶠ i in (σ.ω : Filter ℕ), Z i = LinearMap.ker (P i ^ J)) ∧
        σ.Negl (fun i => (defect (S.A i) (Z i) + defect (S.B i) (Z i) : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε →
          ∀ᶠ i in (σ.ω : Filter ℕ), (finrank (σ.k i) (C i) : ℝ) ≤ (θ J + ε) * σ.n i :=
  System.fitting_decomp S P hP

theorem prop_selection {σ : Setting.{u}} (S : System σ) (f : σ.PolySeq) (η : ℝ)
    (hf : sSup (Set.range S.kerLen) - η < S.kerLen f)
    (V C : ∀ i, Submodule (σ.k i) (S.X i)) (hVC : ∀ i, IsCompl (V i) (C i))
    (hA : σ.Negl fun i => (defect (S.A i) (V i) : ℝ))
    (hB : σ.Negl fun i => (defect (S.B i) (V i) : ℝ))
    (hdisj : ∀ᶠ i in (σ.ω : Filter ℕ),
      Disjoint (LinearMap.ker (ev2 (S.A i) (S.B i) (f.1 i))) (V i)) :
    ∀ g : σ.PolySeq, (S.restrict V C hVC hA hB).kerLen g < η :=
  System.bivariate_selection S f η hf V C hVC hA hB hdisj

theorem prop_selection_one {σ : Setting.{u}} (S : System σ) (D : ℕ) (g : σ.PolySeq1) (γ : ℝ)
    (hg : sSup (Set.range (S.kerLen1 D)) - γ < S.kerLen1 D g)
    (V C : ∀ i, Submodule (σ.k i) (S.X i)) (hVC : ∀ i, IsCompl (V i) (C i))
    (hA : σ.Negl fun i => (defect (S.A i) (V i) : ℝ))
    (hB : σ.Negl fun i => (defect (S.B i) (V i) : ℝ))
    (hdisj : ∀ᶠ i in (σ.ω : Filter ℕ),
      Disjoint (LinearMap.ker (Polynomial.aeval (S.A i - S.B i ^ D) (g.1 i))) (V i)) :
    ∀ h : σ.PolySeq1, (S.restrict V C hVC hA hB).kerLen1 D h < γ :=
  System.univariate_selection S D g γ hg V C hVC hA hB hdisj

theorem prop_blocksum {σ : Setting.{u}} (S : System σ) (Z₁ Z₂ C : ∀ i, Submodule (σ.k i) (S.X i))
    (h₁ : ∀ i, IsCompl (Z₁ i) (Z₂ i ⊔ C i)) (h₂ : ∀ i, IsCompl (Z₂ i) (Z₁ i ⊔ C i))
    (hA₁ : σ.Negl fun i => (defect (S.A i) (Z₁ i) : ℝ))
    (hB₁ : σ.Negl fun i => (defect (S.B i) (Z₁ i) : ℝ))
    (hA₂ : σ.Negl fun i => (defect (S.A i) (Z₂ i) : ℝ))
    (hB₂ : σ.Negl fun i => (defect (S.B i) (Z₂ i) : ℝ)) (τ₁ τ₂ θ : ℝ)
    (r₁ : (S.restrict Z₁ (fun i => Z₂ i ⊔ C i) h₁ hA₁ hB₁).Repairable τ₁)
    (r₂ : (S.restrict Z₂ (fun i => Z₁ i ⊔ C i) h₂ hA₂ hB₂).Repairable τ₂)
    (hC : ∀ᶠ i in (σ.ω : Filter ℕ), (finrank (σ.k i) (C i) : ℝ) ≤ θ * σ.n i)
    (ε : ℝ) (hε : 0 < ε) : S.Repairable (τ₁ + τ₂ + θ + ε) :=
  System.repairable_glue S Z₁ Z₂ C h₁ h₂ hA₁ hB₁ hA₂ hB₂ τ₁ τ₂ θ r₁ r₂ hC ε hε

theorem lem_indep {k : Type u} [Field k] {U Q : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup Q] [Module k Q] [FiniteDimensional k U] [FiniteDimensional k Q] {m : ℕ}
    (T : Fin m → U →ₗ[k] Q) (W : Submodule k Q)
    (hT : ∀ c : Fin m → k, c ≠ 0 → m + finrank k W ≤ rk (∑ j, c j • T j)) :
    ∃ u : U, LinearIndependent k fun j => W.mkQ (T j u) :=
  exists_seed T W hT

theorem lem_indep_greedy {k : Type u} [Field k] {U Q : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup Q] [Module k Q] [FiniteDimensional k U] [FiniteDimensional k Q] {ι : Type*}
    [Fintype ι] (hι : 0 < Fintype.card ι) (T : ι → U →ₗ[k] Q) (R : ℕ)
    (hT : ∀ c : ι → k, c ≠ 0 → R ≤ rk (∑ j, c j • T j)) :
    ∃ (s : ℕ) (v : Fin s → U), LinearIndependent k (fun x : Fin s × ι => T x.2 (v x.1)) ∧
      R < (s + 1) * Fintype.card ι :=
  exists_seeds hι T R hT

theorem lem_rotation {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (A B : Module.End k V) (L' s : ℕ)
    (W : Submodule k V) (b : Basis (Fin s × (Fin (L' + 1) × Fin (L' + 1))) k W)
    (hA : ∀ x, x.2.1 ≠ Fin.last L' → A (b x) = b (shiftA s (L' + 1) x))
    (hB : ∀ x, x.2.2 ≠ Fin.last L' → B (b x) = b (shiftB s (L' + 1) x)) :
    ∃ A' B' : Module.End k V, A' * B' = B' * A' ∧ IsUnit A' ∧ IsUnit B' ∧
      rk (A - A') ≤ s * (L' + 1) + (finrank k V - finrank k W) ∧
      rk (B - B') ≤ s * (L' + 1) + (finrank k V - finrank k W) :=
  exists_box_repair A B L' s W b hA hB

theorem lem_leading {k : Type u} [Field k] (D N : ℕ) (hD : N < D) (p : k[X][X]) (hp : BoxLE N p)
    (hp0 : p ≠ 0) (hpc : ∀ c : k, p ≠ C (C c)) :
    ∃ c : k, c ≠ 0 ∧ (C (C c) * shear D p).Monic ∧ 1 ≤ (shear D p).natDegree ∧
      (shear D p).natDegree ≤ D * N + N ∧ ∀ b, ((shear D p).coeff b).natDegree ≤ N :=
  shear_lead D N hD p hp hp0 hpc

theorem lem_subst_eval {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (F G : Module.End k V) (D N : ℕ) (f : k[X][X]) (hf : BoxLE N f) :
    rk (ev2 F G f - ev2 (F - G ^ D) G (shear D f)) ≤
      (N + 1) * ((N + 1) * (N * (N * (D + 1) * (N * (D + 1) + 1) ^ 4 *
        rk (B0038.comm F G)))) :=
  rk_ev2_shear_sub_le F G D N f hf

theorem lem_resultant_kernel {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (T U : Module.End k V) (Q₁ Q₂ : k[X][X])
    (h : Q₁.natDegree ≠ 0 ∨ Q₂.natDegree ≠ 0) :
    finrank k ↥(LinearMap.ker (ev2 T U Q₁) ⊓ LinearMap.ker (ev2 T U Q₂)) ≤
      finrank k (LinearMap.ker (aeval T (Q₁.resultant Q₂))) +
      ∑ j ∈ Finset.range Q₁.natDegree, rk (B0038.comm (ev2 T U Q₂) (U ^ j)) +
      ∑ j ∈ Finset.range Q₂.natDegree, rk (B0038.comm (ev2 T U Q₁) (U ^ j)) :=
  finrank_ker_inf_le_resultant T U Q₁ Q₂ h

theorem lem_units {k : Type u} [Field k] (h : k[X]) (L : ℕ) (P r : k[X][X])
    (hd : 0 < P.natDegree) (hres : P.resultant r ∣ h) (j : ℕ) :
    IsUnit (AdjoinRoot.mk ((P.map (AdjoinRoot.mk (bdry h L))) ^ j)
      (r.map (AdjoinRoot.mk (bdry h L)))) :=
  isUnit_model h L P r hd hres j

theorem lem_exact_rep {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (T U : Module.End k V) (g : k[X])
    (hg : g.Monic) (hg1 : 0 < g.natDegree) (h J : ℕ) (hh : 1 ≤ h) (P : k[X][X]) (hP : P.Monic)
    (hJ : 2 ≤ P.natDegree * J) (hT : aeval T (g ^ h) = 0) :
    ∃ (W : Submodule k V) (ρ : FinAlg g h P J →ₐ[k] Module.End k W),
      finrank k V ≤ finrank k W + finrank k (FinAlg g h P J) ^ 2 *
        (finAlgBound (g.natDegree * h) (P.natDegree * J) J * rk (B0038.comm T U) +
          rk (ev2 T U P ^ J)) ∧
      (∀ w : W, (ρ (algebraMap _ _ (AdjoinRoot.root (g ^ h))) w : V) = T w) ∧
      (∀ w : W, (ρ (AdjoinRoot.root _) w : V) = U w) :=
  exists_invariant_rep T U g hg hg1 h J hh P hP hJ hT

theorem lem_invertible_part {k : Type u} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W] {R : Type*}
    [CommRing R] [Algebra k R] [FiniteDimensional k R] (ι : W →ₗ[k] V)
    (hι : Function.Injective ι) (ρ : R →ₐ[k] Module.End k W) (x : R) (Xt : Module.End k V) :
    ∃ W' : Submodule k W, (∀ r : R, ∀ w ∈ W', ρ r w ∈ W') ∧
      Set.BijOn (ρ x) (W' : Set W) (W' : Set W) ∧
      finrank k W ≤ finrank k W' + finrank k R *
        (finrank k (LinearMap.ker Xt) + rk (Xt ∘ₗ ι - ι ∘ₗ ρ x)) :=
  exists_invertible_part ι hι ρ x Xt

theorem lem_blocksum_rank {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    {Z₁ Z₂ C : Submodule k V} (h₁ : IsCompl Z₁ (Z₂ ⊔ C)) (h₂ : IsCompl Z₂ (Z₁ ⊔ C))
    (hC : IsCompl C (Z₁ ⊔ Z₂)) [FiniteDimensional k V] (A : Module.End k V)
    (A₁ : Module.End k Z₁) (A₂ : Module.End k Z₂) :
    rk (A - glue h₁ h₂ hC A₁ A₂) ≤ defect A Z₁ + rk (compress h₁ A - A₁) +
      defect A Z₂ + rk (compress h₂ A - A₂) + finrank k C :=
  rk_sub_glue_le h₁ h₂ hC A A₁ A₂

theorem lem_compression_comm {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    {Z C : Submodule k V} (h : IsCompl Z C) [FiniteDimensional k V] (F G : Module.End k V) :
    rk (B0038.comm (compress h F) (compress h G)) ≤
      rk (B0038.comm F G) + defect F Z + defect G Z :=
  rk_comm_compress_le h F G

theorem lem_matrices {k : Type u} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k) :
    rk (Matrix.toLinAlgEquiv' M) = M.rank :=
  rk_toLinAlgEquiv' M

end P0010
