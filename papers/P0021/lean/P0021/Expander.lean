module

public import P0021.Theorems
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace P0021

open B0080

noncomputable section

section Permutation

variable {Γ : Type} [Group Γ] (N : Subgroup Γ)

def permAction (g : Γ) (F : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) : PiLp 2 (fun _ : Γ ⧸ N => ℂ) :=
  WithLp.toLp 2 (fun c => F (g⁻¹ • c))

theorem permAction_apply (g : Γ) (F : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) (c : Γ ⧸ N) :
    permAction N g F c = F (g⁻¹ • c) :=
  rfl

theorem permAction_mul (g₁ g₂ : Γ) (F : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) :
    permAction N (g₁ * g₂) F = permAction N g₁ (permAction N g₂ F) := by
  refine PiLp.ext fun c => ?_
  rw [permAction_apply, permAction_apply, permAction_apply, mul_inv_rev, mul_smul]

theorem permAction_one (F : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) : permAction N 1 F = F := by
  refine PiLp.ext fun c => ?_
  rw [permAction_apply, inv_one, one_smul]

theorem permAction_add (g : Γ) (F F' : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) :
    permAction N g (F + F') = permAction N g F + permAction N g F' := by
  refine PiLp.ext fun c => ?_
  rw [PiLp.add_apply, permAction_apply, permAction_apply, permAction_apply, PiLp.add_apply]

theorem permAction_smul (g : Γ) (r : ℂ) (F : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) :
    permAction N g (r • F) = r • permAction N g F := by
  refine PiLp.ext fun c => ?_
  rw [PiLp.smul_apply, permAction_apply, permAction_apply, PiLp.smul_apply]

variable [Fintype (Γ ⧸ N)]

theorem norm_permAction (g : Γ) (F : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) :
    ‖permAction N g F‖ = ‖F‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [permAction_apply]
  exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun c => rfl)

theorem sum_permAction (g : Γ) (F : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) :
    ∑ c, permAction N g F c = ∑ c, F c := by
  simp only [permAction_apply]
  exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun c => rfl)

def permRepresentation :
    Γ →* (PiLp 2 (fun _ : Γ ⧸ N => ℂ) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Γ ⧸ N => ℂ)) where
  toFun g :=
    { toFun := permAction N g
      invFun := permAction N g⁻¹
      left_inv := fun F => by rw [← permAction_mul, inv_mul_cancel, permAction_one]
      right_inv := fun F => by rw [← permAction_mul, mul_inv_cancel, permAction_one]
      map_add' := permAction_add N g
      map_smul' := permAction_smul N g
      norm_map' := norm_permAction N g }
  map_one' := LinearIsometryEquiv.ext fun F => permAction_one N F
  map_mul' g₁ g₂ := LinearIsometryEquiv.ext fun F => permAction_mul N g₁ g₂ F

def meanZero : Submodule ℂ (PiLp 2 (fun _ : Γ ⧸ N => ℂ)) where
  carrier := {F | ∑ c, F c = 0}
  add_mem' := by
    intro F F' hF hF'
    change ∑ c, F c = 0 at hF
    change ∑ c, F' c = 0 at hF'
    change ∑ c, (F c + F' c) = 0
    rw [Finset.sum_add_distrib, hF, hF', add_zero]
  zero_mem' := by
    change ∑ c, (0 : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) c = 0
    exact Finset.sum_eq_zero fun c _ => rfl
  smul_mem' := by
    intro r F hF
    change ∑ c, F c = 0 at hF
    change ∑ c, r * F c = 0
    rw [← Finset.mul_sum, hF, mul_zero]

theorem mem_meanZero (F : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) : F ∈ meanZero N ↔ ∑ c, F c = 0 :=
  Iff.rfl

def meanZeroAction (g : Γ) (F : meanZero N) : meanZero N :=
  ⟨permAction N g F,
    (mem_meanZero N _).mpr ((sum_permAction N g F).trans ((mem_meanZero N _).mp F.2))⟩

def meanZeroRepresentation : Γ →* (meanZero N ≃ₗᵢ[ℂ] meanZero N) where
  toFun g :=
    { toFun := meanZeroAction N g
      invFun := meanZeroAction N g⁻¹
      left_inv := fun F => Subtype.ext (by
        show permAction N g⁻¹ (permAction N g F) = F
        rw [← permAction_mul, inv_mul_cancel, permAction_one])
      right_inv := fun F => Subtype.ext (by
        show permAction N g (permAction N g⁻¹ F) = F
        rw [← permAction_mul, mul_inv_cancel, permAction_one])
      map_add' := fun F F' => Subtype.ext (permAction_add N g F F')
      map_smul' := fun r F => Subtype.ext (permAction_smul N g r F)
      norm_map' := fun F => norm_permAction N g F }
  map_one' := LinearIsometryEquiv.ext fun F => Subtype.ext (permAction_one N F)
  map_mul' g₁ g₂ := LinearIsometryEquiv.ext fun F => Subtype.ext (permAction_mul N g₁ g₂ F)

theorem meanZeroRepresentation_apply (g : Γ) (F : meanZero N) (c : Γ ⧸ N) :
    ((meanZeroRepresentation N g F : meanZero N) : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) c =
      (F : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) (g⁻¹ • c) :=
  rfl

theorem norm_meanZero (F : meanZero N) : ‖F‖ = ‖(F : PiLp 2 (fun _ : Γ ⧸ N => ℂ))‖ :=
  rfl

theorem norm_meanZeroRepresentation_sub (g : Γ) (F : meanZero N) :
    ‖meanZeroRepresentation N g F - F‖ =
      ‖permAction N g (F : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) - (F : PiLp 2 (fun _ : Γ ⧸ N => ℂ))‖ :=
  rfl

theorem eq_zero_of_invariant (η : meanZero N) (hinv : ∀ g, meanZeroRepresentation N g η = η) :
    η = 0 := by
  have hsm : ∀ a : Γ, a • ((1 : Γ) : Γ ⧸ N) = (a : Γ ⧸ N) := fun a => by
    show ((a * 1 : Γ) : Γ ⧸ N) = _
    rw [mul_one]
  have hconst : ∀ a : Γ, (η : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) (a : Γ ⧸ N) =
      (η : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) ((1 : Γ) : Γ ⧸ N) := by
    intro a
    have h1 := meanZeroRepresentation_apply N a⁻¹ η ((1 : Γ) : Γ ⧸ N)
    rw [hinv a⁻¹, inv_inv, hsm] at h1
    exact h1.symm
  have hall : ∀ c : Γ ⧸ N, (η : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) c =
      (η : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) ((1 : Γ) : Γ ⧸ N) := by
    intro c
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    exact hconst a
  have hsum0 : ∑ c, (η : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) c = 0 := (mem_meanZero N _).mp η.2
  have hsum1 : ∑ c, (η : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) c =
      ∑ _c : Γ ⧸ N, (η : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) ((1 : Γ) : Γ ⧸ N) :=
    Finset.sum_congr rfl fun c _ => hall c
  rw [hsum1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum0
  have h1 : (η : PiLp 2 (fun _ : Γ ⧸ N => ℂ)) ((1 : Γ) : Γ ⧸ N) = 0 := by
    rcases mul_eq_zero.mp hsum0 with h | h
    · exact absurd h (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨((1 : Γ) : Γ ⧸ N)⟩).ne')
    · exact h
  refine Submodule.coe_eq_zero.mp (PiLp.ext fun c => ?_)
  rw [hall c, h1, PiLp.zero_apply]

end Permutation

theorem moved_le_of_closure {Γ : Type} [Group Γ] {S : Finset Γ}
    (hS : Subgroup.closure (S : Set Γ) = ⊤) (g : Γ) :
    ∃ n : ℕ, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (π : Γ →* (V ≃ₗᵢ[ℂ] V))
      (v : V), ‖π g v - v‖ ≤ n * ∑ s ∈ S, ‖π s v - v‖ := by
  have hg : g ∈ Subgroup.closure (S : Set Γ) := by
    rw [hS]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    refine ⟨1, fun V _ _ π v => ?_⟩
    rw [Nat.cast_one, one_mul]
    exact Finset.single_le_sum (fun s _ => norm_nonneg (π s v - v)) (Finset.mem_coe.mp hx)
  | one =>
    refine ⟨0, fun V _ _ π v => ?_⟩
    simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, fun V _ _ π v => ?_⟩
    have e : π (x * y) v - v = π x (π y v - v) + (π x v - v) := by
      rw [map_sub, map_mul]
      change π x (π y v) - v = π x (π y v) - π x v + (π x v - v)
      abel
    rw [e, Nat.cast_add, add_mul]
    calc ‖π x (π y v - v) + (π x v - v)‖ ≤ ‖π x (π y v - v)‖ + ‖π x v - v‖ :=
          norm_add_le _ _
      _ = ‖π y v - v‖ + ‖π x v - v‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ b * ∑ s ∈ S, ‖π s v - v‖ + a * ∑ s ∈ S, ‖π s v - v‖ :=
          add_le_add (hb V π v) (ha V π v)
      _ = a * ∑ s ∈ S, ‖π s v - v‖ + b * ∑ s ∈ S, ‖π s v - v‖ := add_comm _ _
  | inv x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨a, fun V _ _ π v => ?_⟩
    have e : π x (π x⁻¹ v) = v := by
      change (π x * π x⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    calc ‖π x⁻¹ v - v‖ = ‖π x (π x⁻¹ v - v)‖ := (LinearIsometryEquiv.norm_map _ _).symm
      _ = ‖π x v - v‖ := by rw [map_sub, e, norm_sub_rev]
      _ ≤ a * ∑ s ∈ S, ‖π s v - v‖ := ha V π v

theorem exists_moved_of_noInvariant {Γ : Type} [Group Γ] {Q : Finset Γ} {κ : ℝ}
    (hQ : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : Γ →* (H ≃ₗᵢ[ℂ] H)) (ξ : H), ‖ξ‖ = 1 → (∀ q ∈ Q, ‖π q ξ - ξ‖ < κ) →
        ∃ η : H, η ≠ 0 ∧ ∀ g, π g η = η)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Γ →* (H ≃ₗᵢ[ℂ] H)) (hno : ∀ η : H, (∀ g, π g η = η) → η = 0) (v : H) (hv : v ≠ 0) :
    ∃ q ∈ Q, κ * ‖v‖ ≤ ‖π q v - v‖ := by
  by_contra hcon
  have hlt : ∀ q ∈ Q, ‖π q v - v‖ < κ * ‖v‖ :=
    fun q hq => lt_of_not_ge fun h => hcon ⟨q, hq, h⟩
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hξ : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact inv_mul_cancel₀ hpos.ne'
  have hnear : ∀ q ∈ Q, ‖π q (((‖v‖⁻¹ : ℝ) : ℂ) • v) - ((‖v‖⁻¹ : ℝ) : ℂ) • v‖ < κ := by
    intro q hq
    rw [map_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos)]
    calc ‖v‖⁻¹ * ‖π q v - v‖ < ‖v‖⁻¹ * (κ * ‖v‖) :=
          mul_lt_mul_of_pos_left (hlt q hq) (inv_pos.mpr hpos)
      _ = κ := by rw [mul_comm κ, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  obtain ⟨η, hη, hinv⟩ := hQ H π _ hξ hnear
  exact hη (hno η hinv)

theorem exists_moved_of_meanZero {Γ : Type} [Group Γ] {Q : Finset Γ} {κ : ℝ}
    (hQ : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : Γ →* (H ≃ₗᵢ[ℂ] H)) (ξ : H), ‖ξ‖ = 1 → (∀ q ∈ Q, ‖π q ξ - ξ‖ < κ) →
        ∃ η : H, η ≠ 0 ∧ ∀ g, π g η = η)
    (N : Subgroup Γ) [Fintype (Γ ⧸ N)] (F : PiLp 2 (fun _ : Γ ⧸ N => ℂ))
    (hFK : F ∈ meanZero N) (hF0 : F ≠ 0) :
    ∃ q ∈ Q, κ * ‖F‖ ≤ ‖permAction N q F - F‖ := by
  have : CompleteSpace (meanZero N) := FiniteDimensional.completeSpace ℂ _
  have hne : (⟨F, hFK⟩ : meanZero N) ≠ 0 := fun h => hF0 (congrArg Subtype.val h)
  obtain ⟨q, hq, h⟩ := exists_moved_of_noInvariant hQ (meanZeroRepresentation N)
    (eq_zero_of_invariant N) (⟨F, hFK⟩ : meanZero N) hne
  rw [norm_meanZeroRepresentation_sub, norm_meanZero] at h
  exact ⟨q, hq, h⟩

theorem cor_expander {Γ : Type} [Group Γ] (hT : HasPropertyT Γ) (S : Finset Γ)
    (hS : Subgroup.closure (S : Set Γ) = ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (N : Subgroup Γ) [Fintype (Γ ⧸ N)] (f : Γ ⧸ N → ℂ),
      ∑ x, f x = 0 → f ≠ 0 →
        ∃ s ∈ S, ε ^ 2 * ∑ x, ‖f x‖ ^ 2 ≤ ∑ x, ‖f (s⁻¹ • x) - f x‖ ^ 2 := by
  obtain ⟨Q, κ, hκ, hQ⟩ := hT
  choose n hn using moved_le_of_closure hS
  obtain ⟨M, hMpos, hnM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ q ∈ Q, (n q : ℝ) ≤ M :=
    ⟨(∑ q ∈ Q, n q + 1 : ℕ), Nat.cast_pos.mpr (Nat.succ_pos _), fun q hq => by
      exact_mod_cast (Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) hq).trans
        (Nat.le_add_right _ 1)⟩
  have hpos2 : 0 < M * ((S.card : ℝ) + 1) := mul_pos hMpos (by positivity)
  refine ⟨κ / (M * ((S.card : ℝ) + 1)), div_pos hκ hpos2, ?_⟩
  intro N _ f hsum hf
  obtain ⟨F, hFapp⟩ : ∃ F : PiLp 2 (fun _ : Γ ⧸ N => ℂ), ∀ c, F c = f c :=
    ⟨WithLp.toLp 2 f, fun c => rfl⟩
  have hF0 : F ≠ 0 := by
    intro h
    apply hf
    funext c
    exact (hFapp c).symm.trans (congrArg (fun G : PiLp 2 (fun _ : Γ ⧸ N => ℂ) => G c) h)
  have hFK : F ∈ meanZero N :=
    (mem_meanZero N F).mpr ((Finset.sum_congr rfl fun c _ => hFapp c).trans hsum)
  have hpos : 0 < ‖F‖ := norm_pos_iff.mpr hF0
  obtain ⟨q, hq, hqmove⟩ := exists_moved_of_meanZero hQ N F hFK hF0
  have hbound := hn q (PiLp 2 (fun _ : Γ ⧸ N => ℂ)) (permRepresentation N) F
  have hperm : ∀ g : Γ, permRepresentation N g F = permAction N g F := fun g => rfl
  simp only [hperm] at hbound
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ∑ s ∈ S, ‖permAction N s F - F‖ := ⟨_, rfl⟩
  rw [← hTdef] at hbound
  have hT0 : 0 ≤ T := by
    rw [hTdef]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hT : κ * ‖F‖ ≤ M * T :=
    hqmove.trans (hbound.trans (mul_le_mul_of_nonneg_right (hnM q hq) hT0))
  have hTpos : 0 < T := by nlinarith [mul_pos hκ hpos]
  have hne : ∑ s ∈ S, ‖permAction N s F - F‖ ≠ 0 := by
    rw [← hTdef]
    exact hTpos.ne'
  obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_max_image S (fun s => ‖permAction N s F - F‖)
    (Finset.nonempty_of_sum_ne_zero hne)
  have hTle : T ≤ S.card * ‖permAction N s₀ F - F‖ := by
    rw [hTdef, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul S _ _ hmax
  have hD : κ / (M * ((S.card : ℝ) + 1)) * ‖F‖ ≤ ‖permAction N s₀ F - F‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos2]
    nlinarith [mul_le_mul_of_nonneg_left hTle hMpos.le, norm_nonneg (permAction N s₀ F - F),
      mul_nonneg hMpos.le (norm_nonneg (permAction N s₀ F - F))]
  have hFn : ‖F‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [hFapp]
  have hDn : ‖permAction N s₀ F - F‖ ^ 2 = ∑ x, ‖f (s₀⁻¹ • x) - f x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, permAction_apply, hFapp]
  refine ⟨s₀, hs₀, ?_⟩
  rw [← hFn, ← hDn, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (div_pos hκ hpos2).le (norm_nonneg _)) hD 2

theorem cayleyAdjacency_mulVec {Γ : Type*} [Group Γ] (N : Subgroup Γ) [Fintype (Γ ⧸ N)]
    (S : Finset Γ) (f : Γ ⧸ N → ℂ) (x : Γ ⧸ N) :
    (cayleyAdjacency ℂ N S).mulVec f x = ∑ s ∈ S, f (s⁻¹ • x) := by
  classical
  simp only [Matrix.mulVec, dotProduct, cayleyAdjacency, Matrix.of_apply, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (s⁻¹ • x)]
  · simp
  · intro y _ hy
    exact ite_eq_right_iff.mpr fun h => absurd (by rw [← h, inv_smul_smul]) hy
  · intro h
    exact absurd (Finset.mem_univ _) h

def correlation {Γ : Type*} [Group Γ] (N : Subgroup Γ) [Fintype (Γ ⧸ N)] (f : Γ ⧸ N → ℂ)
    (s : Γ) : ℂ :=
  ∑ x, (starRingEnd ℂ) (f x) * f (s⁻¹ • x)

theorem conj_correlation {Γ : Type*} [Group Γ] (N : Subgroup Γ) [Fintype (Γ ⧸ N)]
    (f : Γ ⧸ N → ℂ) (s : Γ) :
    (starRingEnd ℂ) (correlation N f s) = correlation N f s⁻¹ := by
  rw [correlation, correlation, map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm s⁻¹) _ _ fun x => ?_
  show (starRingEnd ℂ) ((starRingEnd ℂ) (f x) * f (s⁻¹ • x)) =
    (starRingEnd ℂ) (f (s⁻¹ • x)) * f (s⁻¹⁻¹ • s⁻¹ • x)
  rw [map_mul, starRingEnd_self_apply, inv_inv, smul_inv_smul, mul_comm]

theorem sum_correlation_inv {Γ : Type*} [Group Γ] (N : Subgroup Γ) [Fintype (Γ ⧸ N)]
    (S : Finset Γ) (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (f : Γ ⧸ N → ℂ) :
    ∑ s ∈ S, correlation N f s⁻¹ = ∑ s ∈ S, correlation N f s :=
  Finset.sum_nbij' (fun s => s⁻¹) (fun s => s⁻¹) (fun s hs => hinv s hs) (fun s hs => hinv s hs)
    (fun s _ => inv_inv s) (fun s _ => inv_inv s) (fun _ _ => rfl)

theorem sum_norm_sub_sq {Γ : Type*} [Group Γ] (N : Subgroup Γ) [Fintype (Γ ⧸ N)]
    (f : Γ ⧸ N → ℂ) (s : Γ) :
    ∑ x, ‖f (s⁻¹ • x) - f x‖ ^ 2 = 2 * ∑ x, ‖f x‖ ^ 2 - 2 * (correlation N f s).re := by
  have hperm : ∑ x, ‖f (s⁻¹ • x)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 :=
    Fintype.sum_equiv (MulAction.toPerm s⁻¹) _ _ fun _ => rfl
  have hterm : ∀ x, ‖f (s⁻¹ • x) - f x‖ ^ 2 = ‖f (s⁻¹ • x)‖ ^ 2 + ‖f x‖ ^ 2 -
      2 * ((starRingEnd ℂ) (f x) * f (s⁻¹ • x)).re := by
    intro x
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub,
      mul_comm (f (s⁻¹ • x))]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hperm, ← Finset.mul_sum,
    correlation, Complex.re_sum]
  ring

theorem quadratic_identity {Γ : Type*} [Group Γ] (N : Subgroup Γ) [Fintype (Γ ⧸ N)]
    (S : Finset Γ) (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (f : Γ ⧸ N → ℂ) :
    ∑ x, (starRingEnd ℂ) (f x) * ((S.card : ℂ) * f x - (cayleyAdjacency ℂ N S).mulVec f x) =
      ((1 / 2 * ∑ s ∈ S, ∑ x, ‖f (s⁻¹ • x) - f x‖ ^ 2 : ℝ) : ℂ) := by
  have hsq : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  have hL : ∑ x, (starRingEnd ℂ) (f x) * ((S.card : ℂ) * f x -
      (cayleyAdjacency ℂ N S).mulVec f x) =
      (S.card : ℂ) * ((∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) - ∑ s ∈ S, correlation N f s := by
    simp only [cayleyAdjacency_mulVec, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
      correlation]
    congr 1
    · rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hsq]
      ring
    · exact Finset.sum_comm
  have hreal : (((∑ s ∈ S, correlation N f s).re : ℝ) : ℂ) = ∑ s ∈ S, correlation N f s := by
    refine Complex.conj_eq_iff_re.mp ?_
    rw [map_sum]
    simp only [conj_correlation]
    exact sum_correlation_inv N S hinv f
  have hR : ∑ s ∈ S, ∑ x, ‖f (s⁻¹ • x) - f x‖ ^ 2 =
      ∑ s ∈ S, (2 * ∑ x, ‖f x‖ ^ 2 - 2 * (correlation N f s).re) :=
    Finset.sum_congr rfl fun s _ => sum_norm_sub_sq N f s
  rw [hL, ← hreal, Complex.re_sum, hR, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
    nsmul_eq_mul]
  push_cast
  ring

theorem cor_expander_quadratic {Γ : Type} [Group Γ] (hT : HasPropertyT Γ) (S : Finset Γ)
    (hS : Subgroup.closure (S : Set Γ) = ⊤) (hinv : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (N : Subgroup Γ) [Fintype (Γ ⧸ N)] (f : Γ ⧸ N → ℂ), ∑ x, f x = 0 →
      ∑ x, (starRingEnd ℂ) (f x) * ((S.card : ℂ) * f x - (cayleyAdjacency ℂ N S).mulVec f x) =
        ((1 / 2 * ∑ s ∈ S, ∑ x, ‖f (s⁻¹ • x) - f x‖ ^ 2 : ℝ) : ℂ) ∧
      ε ^ 2 / 2 * ∑ x, ‖f x‖ ^ 2 ≤ 1 / 2 * ∑ s ∈ S, ∑ x, ‖f (s⁻¹ • x) - f x‖ ^ 2 := by
  obtain ⟨ε, hε, hexp⟩ := cor_expander hT S hS
  refine ⟨ε, hε, ?_⟩
  intro N _ f hf
  refine ⟨quadratic_identity N S hinv f, ?_⟩
  by_cases h0 : f = 0
  · subst h0
    simp
  · obtain ⟨s, hs, hle⟩ := hexp N f hf h0
    have hnn : ∀ t ∈ S, 0 ≤ ∑ x, ‖f (t⁻¹ • x) - f x‖ ^ 2 :=
      fun t _ => Finset.sum_nonneg fun x _ => sq_nonneg _
    have h1 := Finset.single_le_sum hnn hs
    nlinarith

end

end P0021
