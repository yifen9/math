module

public import P0052.Basic

@[expose] public section

namespace P0052

open B0163.Statements Matrix Cardinal

universe u v

theorem cor_family_fg (b : ℕ) (k : Type u) [Field k] [IsAlgClosed k] (Γ : Type v) [Group Γ]
    (H : Subgroup Γ) (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) (hfg : H.FG)
    (hidx : H.index ≠ 0) (hb : H.index ≤ b) :
    LinearRankStable k Γ (1337564 * b) ∧
      (CharZero k ∨ (Nat.card {x : H // IsOfFinOrder x} : k) ≠ 0 →
        LinearRankStable k Γ (445862 * b)) := by
  obtain ⟨h1, h2⟩ := thm_transfer.{u, v}.2.1 k Γ H hcomm hfg hidx
  exact ⟨linearRankStable_mono (Nat.mul_le_mul_left _ hb) h1,
    fun h => linearRankStable_mono (Nat.mul_le_mul_left _ hb) (h2 h)⟩

theorem cor_family_fg_group (b : ℕ) (k : Type u) [Field k] [IsAlgClosed k] (Γ : Type v)
    [Group Γ] [Group.FG Γ] (H : Subgroup Γ) (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
    (hidx : H.index ≠ 0) (hb : H.index ≤ b) :
    LinearRankStable k Γ (1337564 * b) ∧
      (CharZero k ∨ (Nat.card {x : H // IsOfFinOrder x} : k) ≠ 0 →
        LinearRankStable k Γ (445862 * b)) := by
  have : H.FiniteIndex := ⟨hidx⟩
  exact cor_family_fg b k Γ H hcomm ((Group.fg_iff_subgroup_fg H).1 inferInstance) hidx hb

theorem cor_family_countable (b : ℕ) (k : Type u) [Field k] [IsAlgClosed k] (Γ : Type u)
    [Group Γ] (H : Subgroup Γ) (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) (hc : Countable H)
    (hidx : H.index ≠ 0) (hk : ℵ₀ < #k) (hb : H.index ≤ b) :
    LinearRankStable k Γ (1337564 * b) ∧ (CharZero k → LinearRankStable k Γ (445862 * b)) := by
  obtain ⟨h1, h2⟩ := thm_transfer.{u, u}.2.2 k Γ H hcomm hc hidx hk
  exact ⟨linearRankStable_mono (Nat.mul_le_mul_left _ hb) h1,
    fun h => linearRankStable_mono (Nat.mul_le_mul_left _ hb) (h2 h)⟩

theorem cor_finite_abelian (k : Type u) [Field k] [IsAlgClosed k] (G : Type v) [AddCommGroup G]
    [Finite G] :
    AddLinearRankStable k G 148616 ∧ ((Nat.card G : k) ≠ 0 → AddLinearRankStable k G 49538) := by
  have : AddGroup.FG G := AddGroup.fg_iff_addMonoid_fg.2 AddMonoid.fg_of_finite
  have ht : AddCommGroup.torsion G = ⊤ :=
    eq_top_iff.2 fun x _ => isOfFinAddOrder_of_finite x
  have hc : Nat.card (AddCommGroup.torsion G) = Nat.card G := by
    rw [ht, AddSubgroup.card_top]
  obtain ⟨h1, h2⟩ := thm_abelian.{u, v}.1 k G
  exact ⟨h1, fun h => h2 (by rw [hc]; exact h)⟩

theorem cor_modulus {k : Type*} [Field k] {Γ : Type*} [Group Γ] (C : ℕ)
    (h : LinearRankStable k Γ C) (ε : ℝ) (hε : 0 < ε) (d : ℕ) (f : Γ → GL (Fin d) k)
    (hf : ∀ x y, (((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank : ℝ) ≤
      ε / (C + 1) * d) :
    ∃ ρ : Γ →* GL (Fin d) k, ∀ x, (((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank : ℝ) ≤ ε * d := by
  have hC1 : (0 : ℝ) < C + 1 := by positivity
  have hnn : (0 : ℝ) ≤ ε / (C + 1) * d := by positivity
  set r := ⌊ε / (C + 1) * d⌋₊
  obtain ⟨ρ, hρ⟩ := h d r f fun x y => Nat.le_floor (hf x y)
  refine ⟨ρ, fun x => ?_⟩
  have h1 : (r : ℝ) ≤ ε / (C + 1) * d := Nat.floor_le hnn
  have h2 : ((((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank : ℕ) : ℝ) ≤ (C : ℝ) * r := by
    exact_mod_cast hρ x
  have h3 : (C : ℝ) * (ε / (C + 1) * d) ≤ ε * d := by
    have e : ε * d - C * (ε / (C + 1) * d) = ε * d / (C + 1) := by
      field_simp
      ring
    have h4 : 0 ≤ ε * d / (C + 1) := by positivity
    linarith
  have h5 : (C : ℝ) * r ≤ C * (ε / (C + 1) * d) :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  linarith

theorem cor_family_modulus (b : ℕ) (ε : ℝ) (hε : 0 < ε) (k : Type u) [Field k] [IsAlgClosed k]
    (Γ : Type v) [Group Γ] (H : Subgroup Γ) (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
    (hfg : H.FG) (hidx : H.index ≠ 0) (hb : H.index ≤ b) (d : ℕ) (f : Γ → GL (Fin d) k)
    (hf : ∀ x y, (((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank : ℝ) ≤
      ε / ((1337564 * b : ℕ) + 1) * d) :
    ∃ ρ : Γ →* GL (Fin d) k, ∀ x, (((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank : ℝ) ≤ ε * d :=
  cor_modulus (1337564 * b) (cor_family_fg b k Γ H hcomm hfg hidx hb).1 ε hε d f hf

end P0052
