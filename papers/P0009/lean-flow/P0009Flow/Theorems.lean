module

public import B0042

public section

namespace P0009Flow

open B0042 B0042.Statements Matrix Complex
open scoped ComplexOrder

theorem rem_gcomm {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (X Y : Finset κ)
    (ψ : Idx d → ℂ) :
    modularCommutator X Y ψ =
      -I * (star ψ ⬝ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ (tensorOne X (logReduced X ψ) *ᵥ ψ)) -
        star ψ ⬝ᵥ (tensorOne X (logReduced X ψ) *ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ ψ))) ∧
    (modularCommutator X Y ψ).im = 0 :=
  ⟨modularCommutator_eq X Y ψ, modularCommutator_im X Y ψ⟩

theorem thm_flow : Statements.EntropyDropDefeatsSmoothing := B0042.R0095

theorem thm_commutator : Statements.ModularCommutatorDefeatsSmoothing := B0042.R0096

theorem lem_gmeasured {V T₁ T₂ T₃ T₄ : Type*} [Fintype V] [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] [DecidableEq T₂] [Fintype T₃] [DecidableEq T₃] [Fintype T₄] [DecidableEq T₄]
    (e : T₁ × T₂ ≃ V) (eY : T₃ × T₄ ≃ V) {ψ : V → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {K t₀ Δ h : ℝ} (hKpos : 0 < K) (hK : LogRatioLE (eig e ψ) K)
    {b : T₃ → T₃ → ℂ} (hb : IsONB b) (hΔ : 0 < Δ) (ht₀ : t₀ ≠ 0)
    (hdrop : shannon (bornProb eY b (modularFlow e ψ t₀)) ≤ h - Δ) (n : ℕ)
    (σ : Matrix (Fin n → V) (Fin n → V) ℂ) (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1)
    (hX : (B0031.margOf (piProdEquiv e n) σ * B0031.margOf (piProdEquiv e n) σ).trace.re ≤
      Real.exp (-(n * (vnEntropy e ψ - gap K t₀ Δ (Fintype.card T₃)))))
    (hY : (B0031.margOf (piProdEquiv eY n) σ * B0031.margOf (piProdEquiv eY n) σ).trace.re ≤
      Real.exp (-(n * (h - gap K t₀ Δ (Fintype.card T₃))))) :
    (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).im = 0 ∧
      0 ≤ (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re ∧
      (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re ≤
        Real.exp (-(decayRate K t₀ Δ (Fintype.card T₃) * n)) :=
  overlap_decay e eY hψ hKpos hK hb hΔ ht₀ hdrop n σ hσ htr hX hY

theorem lem_gshannon {V T₁ T₂ : Type*} [Fintype V] [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] (e : T₁ × T₂ ≃ V) (φ : V → ℂ) :
    shannon (bornProb e (eigv e φ) φ) = vnEntropy e φ :=
  shannon_bornProb_eigv e φ

theorem lem_gtest {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (S : Finset κ)
    {n : ℕ} {σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ} (hσ : σ.PosSemidef)
    (htr : σ.trace.re ≤ 1) {R : ℝ} (h : MarginalBound S σ R) :
    (marginal S σ * marginal S σ).trace.re ≤ Real.exp (-(n * R)) :=
  purity_le_of_bound S hσ htr h

theorem lem_gholder {T₁ T₂ W ι : Type*} [Fintype T₁] [Fintype ι] [DecidableEq ι] [Fintype T₂]
    [Fintype W] (e : T₁ × T₂ ≃ W) {σ : Matrix W W ℂ}
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1 / 4)
    (b : ι → T₁ → ℂ) (hb : ∀ J K, star (b J) ⬝ᵥ b K = if J = K then 1 else 0)
    (w : ι → T₂ → ℂ) (hw : ∀ J, star (w J) ⬝ᵥ w J = 1) (c : ι → ℂ) (φ : W → ℂ)
    (hφ : ∀ a v, φ (e (a, v)) = ∑ J, c J * b J a * w J v) (x : W → ℂ) :
    ‖star x ⬝ᵥ (σ *ᵥ φ)‖ ≤ Real.sqrt (star x ⬝ᵥ (σ *ᵥ x)).re *
      (B0031.margOf e σ * B0031.margOf e σ).trace.re ^ s *
      (∑ J, ‖c J‖ ^ (2 / (1 + 2 * s))) ^ ((1 + 2 * s) / 2) :=
  holder_bipartite e hσ htr hs₀ hs₁ b hb w hw c φ hφ x

theorem lem_ginterval {V T₁ T₂ T₃ T₄ : Type*} [Fintype V] [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] [Fintype T₃] [DecidableEq T₃] [Fintype T₄]
    (e : T₁ × T₂ ≃ V) (eY : T₃ × T₄ ≃ V) {ψ : V → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {K t₀ Δ : ℝ} (hKpos : 0 < K) (hK : LogRatioLE (eig e ψ) K)
    {b : T₃ → T₃ → ℂ} (hb : IsONB b) (h : ℝ) (hΔ : 0 < Δ)
    (hdrop : shannon (bornProb eY b (modularFlow e ψ t₀)) ≤ h - Δ) (t : ℝ)
    (ht : |t - t₀| ≤ tau K t₀ Δ (Fintype.card T₃)) :
    Real.log (B0042.lpNorm (sExp Δ (Fintype.card T₃))
      fun j => Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j)) ≤
      sExp Δ (Fintype.card T₃) * (h - Δ / 2) :=
  log_lpNorm_interval e eY hψ hKpos hK hb h hΔ hdrop t ht

theorem lem_gquarter {V T₁ T₂ : Type*} [Fintype V] [Fintype T₁] [DecidableEq T₁] [Fintype T₂]
    [DecidableEq T₂] (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {n : ℕ}
    {σ : Matrix (Fin n → V) (Fin n → V) ℂ} (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1) {δ : ℝ}
    (hX : (B0031.margOf (piProdEquiv e n) σ * B0031.margOf (piProdEquiv e n) σ).trace.re ≤
      Real.exp (-(n * (vnEntropy e ψ - δ)))) (y : ℝ) :
    ‖overlap e ψ σ (1 / 4 + y * I)‖ ≤ Real.sqrt (overlap e ψ σ 0).re * Real.exp (n * δ / 4) :=
  norm_overlap_quarter e hψ hσ htr hX y

theorem lem_gaxis {V T₁ T₂ T₃ T₄ : Type*} [Fintype V] [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] [Fintype T₃] [DecidableEq T₃] [Fintype T₄] [DecidableEq T₄]
    (e : T₁ × T₂ ≃ V) (eY : T₃ × T₄ ≃ V) {ψ : V → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {K t₀ Δ h δ : ℝ} (hKpos : 0 < K) (hK : LogRatioLE (eig e ψ) K)
    {b : T₃ → T₃ → ℂ} (hb : IsONB b) (hΔ : 0 < Δ)
    (hdrop : shannon (bornProb eY b (modularFlow e ψ t₀)) ≤ h - Δ) {n : ℕ}
    {σ : Matrix (Fin n → V) (Fin n → V) ℂ} (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1)
    (hY : (B0031.margOf (piProdEquiv eY n) σ * B0031.margOf (piProdEquiv eY n) σ).trace.re ≤
      Real.exp (-(n * (h - δ)))) (hδ : δ ≤ Δ / 4) (t : ℝ)
    (ht : |t - t₀| ≤ tau K t₀ Δ (Fintype.card T₃)) :
    ‖overlap e ψ σ (t * I)‖ ≤ Real.sqrt (overlap e ψ σ 0).re *
      Real.exp (-(n * (sExp Δ (Fintype.card T₃) * Δ / 4))) :=
  norm_overlap_axis e eY hψ hKpos hK hb hΔ hdrop hσ htr hY hδ t ht

theorem lem_ggrowth {V T₁ T₂ : Type*} [Fintype V] [Fintype T₁] [DecidableEq T₁] [Fintype T₂]
    (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K : ℝ}
    (hK : LogRatioLE (eig e ψ) K) {x : ℝ} (hx : 2 * |x| * K ≤ 1) :
    ∑ k, eig e ψ k * Real.exp (2 * x * centeredLogEig e ψ k) ≤ Real.exp (2 * (K ^ 2 * x ^ 2)) :=
  sum_eig_exp_le_quad e hψ hK hx

theorem lem_gpl (n : ℕ) (K g δ t₀ τ r γ : ℝ) (hK : 0 < K) (hg : 0 < g)
    (ht₀ : t₀ ≠ 0) (hτ : 0 < τ) (hτ₁ : τ ≤ |t₀| / 2) (hτ₂ : τ ≤ 1 / (4 * Real.pi))
    (hγ : γ = 5 * g * τ * Real.exp (-(4 * Real.pi * |t₀|))) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ γ / 2)
    (hr : 0 < r) (hr₁ : r ≤ τ / 16) (hr₂ : r * K ^ 2 ≤ γ / 4) (hr₃ : 2 * r * K ≤ 1) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hlin : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ Real.exp (n * K * z.re))
    (hquad : ∀ z : ℂ, z.re ≤ 0 → 2 * |z.re| * K ≤ 1 → ‖f z‖ ≤ Real.exp (n * K ^ 2 * z.re ^ 2))
    (hright : ∀ y : ℝ, ‖f (1 / 4 + y * I)‖ ≤ Real.exp (n * δ / 4))
    (hint : ∀ t : ℝ, |t - t₀| ≤ τ → ‖f (t * I)‖ ≤ Real.exp (-(n * g))) :
    ‖f 0‖ ≤ Real.exp (-(n * (γ * r / 32))) :=
  phragmen_lindelof_bound n K g δ t₀ τ r γ hK hg ht₀ hτ hτ₁ hτ₂ hγ hδ₀ hδ hr hr₁ hr₂ hr₃ f hf
    hlin hquad hright hint

theorem lem_gcross {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (X Y : Finset κ)
    {ψ : Idx d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K L : ℝ}
    (hK : LogRatioLE (eig (idxEquiv X) ψ) K) (hL0 : 0 ≤ L)
    (hLabs : ∀ j, |Real.log (eig (idxEquiv Y) ψ j)| ≤ L) (t : ℝ) (ht : K * |t| ≤ 1) :
    ∑ j, -Real.log (eig (idxEquiv Y) ψ j) *
      bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ) (complexModularFlow (idxEquiv X) ψ (t * I)) j ≤
      entropy Y ψ + t * (modularCommutator X Y ψ).re +
        K ^ 2 * t ^ 2 * (L * Fintype.card (IdxIn d X)) :=
  cross_entropy_le X Y hψ hK hL0 hLabs t ht

theorem lem_gnull {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (X Y : Finset κ)
    {ψ : Idx d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K : ℝ}
    (hK : LogRatioLE (eig (idxEquiv X) ψ) K) (t : ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j => eig (idxEquiv Y) ψ j = 0),
      bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ) (complexModularFlow (idxEquiv X) ψ (t * I)) j ≤
      K ^ 2 * t ^ 2 / 2 :=
  null_mass_le X Y hψ hK t

theorem lem_gdrop {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (X Y : Finset κ)
    {ψ : Idx d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {K L : ℝ} (hKpos : 0 < K) (hK : LogRatioLE (eigval X ψ) K)
    (hL : ∀ j, eigval Y ψ j ≠ 0 → -Real.log (eigval Y ψ j) ≤ L)
    (hJ : (modularCommutator X Y ψ).re ≠ 0) :
    t0 K L (modularCommutator X Y ψ).re (Fintype.card (IdxIn d X)) (Fintype.card (IdxIn d Y)) ≠ 0 ∧
    0 < Delta K L (modularCommutator X Y ψ).re (Fintype.card (IdxIn d X))
      (Fintype.card (IdxIn d Y)) ∧
    shannon (bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ) (modularFlow (idxEquiv X) ψ
      (t0 K L (modularCommutator X Y ψ).re (Fintype.card (IdxIn d X))
        (Fintype.card (IdxIn d Y))))) ≤
      entropy Y ψ - Delta K L (modularCommutator X Y ψ).re (Fintype.card (IdxIn d X))
        (Fintype.card (IdxIn d Y)) :=
  entropy_drop_of_commutator X Y hψ hKpos hK hL hJ

theorem exists_pos_forall_log_sub_log_le {T : Type*} [Fintype T] (l : T → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j k, l j ≠ 0 → l k ≠ 0 → Real.log (l j) - Real.log (l k) ≤ K := by
  refine ⟨1 + ∑ j, ∑ k, |Real.log (l j) - Real.log (l k)|,
    add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _),
    fun j k _ _ => ?_⟩
  have h₁ : |Real.log (l j) - Real.log (l k)| ≤ ∑ k', |Real.log (l j) - Real.log (l k')| :=
    Finset.single_le_sum (f := fun k' => |Real.log (l j) - Real.log (l k')|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  have h₂ : ∑ k', |Real.log (l j) - Real.log (l k')| ≤
      ∑ j', ∑ k', |Real.log (l j') - Real.log (l k')| :=
    Finset.single_le_sum (f := fun j' => ∑ k', |Real.log (l j') - Real.log (l k')|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  linarith [le_abs_self (Real.log (l j) - Real.log (l k))]

theorem cor_flow {κ : Type} [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (ψ : Idx d → ℂ)
    (X Y : Finset κ) (t₀ : ℝ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hdrop : entropy Y (flow X ψ t₀) < entropy Y ψ) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ (n : ℕ) (σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ), σ.PosSemidef →
        σ.trace.re ≤ 1 →
        MarginalBound X σ (entropy X ψ - δ) →
        MarginalBound Y σ (entropy Y ψ - δ) →
        (star (tensorPow ψ n) ⬝ᵥ (σ *ᵥ tensorPow ψ n)).im = 0 ∧
          0 ≤ (star (tensorPow ψ n) ⬝ᵥ (σ *ᵥ tensorPow ψ n)).re ∧
          (star (tensorPow ψ n) ⬝ᵥ (σ *ᵥ tensorPow ψ n)).re ≤ Real.exp (-(c * n)) := by
  obtain ⟨K, hK0, hK⟩ := exists_pos_forall_log_sub_log_le (eigval X ψ)
  have ht₀ : t₀ ≠ 0 := by
    rintro rfl
    rw [flow_eq, modularFlow_zero] at hdrop
    exact lt_irrefl _ hdrop
  have hΔ : 0 < entropy Y ψ - entropy Y (flow X ψ t₀) := sub_pos.mpr hdrop
  have hD := card_pos_of_unit (idxEquiv Y) hψ
  have hle : entropy Y (flow X ψ t₀) ≤ entropy Y ψ - (entropy Y ψ - entropy Y (flow X ψ t₀)) :=
    (sub_sub_cancel _ _).ge
  have h := B0042.R0095 κ d ψ X Y K t₀ _ hψ hK0 hK hΔ hle
  refine ⟨_, _, ?_, ?_, fun n σ hσ htr hX hY => h n σ hσ htr hX hY⟩
  · exact half_pos (B0042.gamma_pos hK0 ht₀ hΔ hD)
  · exact div_pos (mul_pos (B0042.gamma_pos hK0 ht₀ hΔ hD) (B0042.radius_pos hK0 ht₀ hΔ hD))
      (by norm_num)

theorem cor_commutator {κ : Type} [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (ψ : Idx d → ℂ)
    (X Y : Finset κ) (hψ : star ψ ⬝ᵥ ψ = 1) (hJ : (modularCommutator X Y ψ).re ≠ 0) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ (n : ℕ) (σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ), σ.PosSemidef →
        σ.trace.re ≤ 1 →
        MarginalBound X σ (entropy X ψ - δ) →
        MarginalBound Y σ (entropy Y ψ - δ) →
        (star (tensorPow ψ n) ⬝ᵥ (σ *ᵥ tensorPow ψ n)).im = 0 ∧
          0 ≤ (star (tensorPow ψ n) ⬝ᵥ (σ *ᵥ tensorPow ψ n)).re ∧
          (star (tensorPow ψ n) ⬝ᵥ (σ *ᵥ tensorPow ψ n)).re ≤ Real.exp (-(c * n)) := by
  obtain ⟨K, hK0, hK⟩ := exists_pos_forall_log_sub_log_le (eigval X ψ)
  have hL : ∀ j, eigval Y ψ j ≠ 0 → -Real.log (eigval Y ψ j) ≤
      ∑ j', |Real.log (eigval Y ψ j')| := fun j _ =>
    (neg_le_abs _).trans (Finset.single_le_sum (f := fun j' => |Real.log (eigval Y ψ j')|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  obtain ⟨ht₀, hΔ, -⟩ := B0042.entropy_drop_of_commutator X Y hψ hK0 hK hL hJ
  have hD := card_pos_of_unit (idxEquiv Y) hψ
  have h := (B0042.R0096 κ d ψ X Y K _ hψ hK0 hK hL).2 hJ
  refine ⟨_, _, ?_, ?_, fun n σ hσ htr hX hY => h n σ hσ htr hX hY⟩
  · exact half_pos (B0042.gamma_pos hK0 ht₀ hΔ hD)
  · exact div_pos (mul_pos (B0042.gamma_pos hK0 ht₀ hΔ hD) (B0042.radius_pos hK0 ht₀ hΔ hD))
      (by norm_num)

theorem cor_antisym {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (X Y : Finset κ)
    (ψ : Idx d → ℂ) :
    modularCommutator Y X ψ = -modularCommutator X Y ψ := by
  rw [modularCommutator_eq, modularCommutator_eq]
  ring

theorem tensorOne_mul_tensorOne_apply {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}
    {X Y : Finset κ} (h : Disjoint X Y) (A : Matrix (IdxIn d X) (IdxIn d X) ℂ)
    (B : Matrix (IdxIn d Y) (IdxIn d Y) ℂ) (x y : Idx d) :
    (tensorOne X A * tensorOne Y B) x y =
      if ∀ i, i ∉ X → i ∉ Y → x i = y i then
        A (projIn X x) (projIn X y) * B (projIn Y x) (projIn Y y) else 0 := by
  have hXY : ∀ i, i ∈ X → i ∉ Y := fun _ hi => Finset.disjoint_left.mp h hi
  have h₁ : projOut X (fun i => if i ∈ X then y i else x i) = projOut X x :=
    funext fun i => ite_eq_right i.2
  have h₂ : projIn X (fun i => if i ∈ X then y i else x i) = projIn X y :=
    funext fun i => ite_eq_left i.2
  have h₃ : projIn Y (fun i => if i ∈ X then y i else x i) = projIn Y x :=
    funext fun i => ite_eq_right fun hi => hXY i hi i.2
  have h₄ : projOut Y (fun i => if i ∈ X then y i else x i) = projOut Y y ↔
      ∀ i, i ∉ X → i ∉ Y → x i = y i := by
    refine ⟨fun hc i hiX hiY => ?_, fun hc => funext fun i => ?_⟩
    · have hi := congrFun hc ⟨i, hiY⟩
      exact (ite_eq_right hiX).symm.trans hi
    · by_cases hi : i.1 ∈ X
      · exact ite_eq_left hi
      · exact (ite_eq_right hi).trans (hc i.1 hi i.2)
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i => if i ∈ X then y i else x i)]
  · unfold tensorOne
    rw [h₁, ite_eq_left (rfl : projOut X x = projOut X x), h₂, h₃]
    by_cases hc : ∀ i, i ∉ X → i ∉ Y → x i = y i
    · rw [ite_eq_left hc, ite_eq_left (h₄.mpr hc)]
    · rw [ite_eq_right hc, ite_eq_right (mt h₄.mp hc), mul_zero]
  · intro z _ hz
    unfold tensorOne
    by_cases ha : projOut X x = projOut X z
    · by_cases hb : projOut Y z = projOut Y y
      · refine (hz (funext fun i => ?_)).elim
        by_cases hi : i ∈ X
        · exact (congrFun hb ⟨i, hXY i hi⟩).trans (ite_eq_left hi).symm
        · exact (congrFun ha ⟨i, hi⟩).symm.trans (ite_eq_right hi).symm
      · rw [ite_eq_right hb, mul_zero]
    · rw [ite_eq_right ha, zero_mul]
  · exact fun hw => absurd (Finset.mem_univ _) hw

theorem cor_disjoint {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {X Y : Finset κ}
    (h : Disjoint X Y) (ψ : Idx d → ℂ) :
    modularCommutator X Y ψ = 0 := by
  have hc : tensorOne Y (logReduced Y ψ) * tensorOne X (logReduced X ψ) =
      tensorOne X (logReduced X ψ) * tensorOne Y (logReduced Y ψ) := by
    ext x y
    rw [tensorOne_mul_tensorOne_apply h.symm, tensorOne_mul_tensorOne_apply h]
    exact if_congr ⟨fun hc i hX hY => hc i hY hX, fun hc i hY hX => hc i hX hY⟩
      (mul_comm _ _) rfl
  rw [modularCommutator_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc, sub_self, mul_zero]

end P0009Flow
