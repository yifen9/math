module

public import P0050.Palette

@[expose] public section

namespace P0050

open Finset Real Classical B0154

noncomputable section

def copyWeight : Bool → ℝ
  | true => 2 / 3
  | false => 1 / 3

def splitLaw {Ω : Type} (μ : Ω → ℝ) : Ω × Bool → ℝ := fun q => μ q.1 * copyWeight q.2

variable {Ω S T : Type} [Fintype Ω]

theorem copyWeight_pos : ∀ t, 0 < copyWeight t
  | true => show (0 : ℝ) < 2 / 3 by norm_num
  | false => show (0 : ℝ) < 1 / 3 by norm_num

theorem isLaw_split {μ : Ω → ℝ} (hμ : IsLaw μ) : IsLaw (splitLaw μ) := by
  refine ⟨fun q => mul_nonneg (hμ.1 q.1) (copyWeight_pos q.2).le, ?_⟩
  rw [Fintype.sum_prod_type]
  calc _ = ∑ ω, μ ω := sum_congr rfl fun ω _ => by
        rw [Fintype.sum_bool]
        show μ ω * (2 / 3) + μ ω * (1 / 3) = μ ω
        ring
    _ = 1 := hμ.2

theorem law_split_fst (μ : Ω → ℝ) (F : Ω → S) (s : S) :
    law (splitLaw μ) (fun q => F q.1) s = law μ F s := by
  have e : law (splitLaw μ) (fun q => F q.1) s =
      ∑ q ∈ (univ.filter fun ω => F ω = s) ×ˢ (univ : Finset Bool), splitLaw μ q := by
    unfold law
    congr 1
    ext ⟨ω, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
  rw [e, sum_product]
  simp only [Fintype.sum_bool]
  show ∑ ω ∈ univ.filter (fun ω => F ω = s), (μ ω * (2 / 3) + μ ω * (1 / 3)) = law μ F s
  have h : ∀ ω, μ ω * (2 / 3) + μ ω * (1 / 3) = μ ω := fun ω => by ring
  simp only [h]
  rfl

theorem law_split_pair (μ : Ω → ℝ) (F : Ω → S) (s : S) (t : Bool) :
    law (splitLaw μ) (fun q => (F q.1, q.2)) (s, t) = law μ F s * copyWeight t := by
  have e : law (splitLaw μ) (fun q => (F q.1, q.2)) (s, t) =
      ∑ q ∈ (univ.filter fun ω => F ω = s) ×ˢ ({t} : Finset Bool), splitLaw μ q := by
    unfold law
    congr 1
    ext ⟨ω, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, Prod.mk.injEq]
  rw [e, sum_product]
  simp only [sum_singleton]
  show ∑ ω ∈ univ.filter (fun ω => F ω = s), μ ω * copyWeight t = law μ F s * copyWeight t
  rw [← sum_mul]
  rfl

theorem entropy_split_fst {μ : Ω → ℝ} (hμ : IsLaw μ) (F : Ω → S) :
    entropy (splitLaw μ) (fun q => F q.1) = entropy μ F := by
  rw [entropy_eq (isLaw_split hμ).1, entropy_eq hμ.1, Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  rw [Fintype.sum_bool]
  show μ ω * (2 / 3) * -log (law (splitLaw μ) (fun q => F q.1) (F ω)) +
    μ ω * (1 / 3) * -log (law (splitLaw μ) (fun q => F q.1) (F ω)) =
      μ ω * -log (law μ F (F ω))
  rw [law_split_fst]
  ring

theorem entropy_split_pair {μ : Ω → ℝ} (hμ : IsLaw μ) (F : Ω → S) :
    entropy (splitLaw μ) (fun q => (F q.1, q.2)) =
      entropy μ F + (negMulLog (2 / 3) + negMulLog (1 / 3)) := by
  rw [entropy_eq (isLaw_split hμ).1, entropy_eq hμ.1, Fintype.sum_prod_type]
  have hper : ∀ ω, ∑ t : Bool, splitLaw μ (ω, t) *
      -log (law (splitLaw μ) (fun q => (F q.1, q.2)) (F ω, t)) =
        μ ω * -log (law μ F (F ω)) + μ ω * (negMulLog (2 / 3) + negMulLog (1 / 3)) := by
    intro ω
    rw [Fintype.sum_bool, law_split_pair, law_split_pair]
    show μ ω * (2 / 3) * -log (law μ F (F ω) * (2 / 3)) +
      μ ω * (1 / 3) * -log (law μ F (F ω) * (1 / 3)) = _
    rcases (hμ.1 ω).eq_or_lt with h | h
    · rw [← h]
      ring
    · have hL := law_pos hμ.1 F h
      rw [log_mul hL.ne' (by norm_num), log_mul hL.ne' (by norm_num)]
      simp only [negMulLog]
      ring
  refine (sum_congr rfl fun ω _ => hper ω).trans ?_
  rw [sum_add_distrib, ← sum_mul, hμ.2, one_mul]

theorem entropy_split_pair_congr {μ : Ω → ℝ} (hμ : IsLaw μ) {f : Ω × Bool → T} (F : Ω → S)
    (hf : ∀ q q', f q = f q' ↔ (F q.1, q.2) = (F q'.1, q'.2)) :
    entropy (splitLaw μ) f = entropy μ F + (negMulLog (2 / 3) + negMulLog (1 / 3)) := by
  rw [← entropy_split_pair hμ F]
  exact entropy_congr (isLaw_split hμ).1 fun q q' _ _ => hf q q'

variable {α β : Type} {d : ℕ}

theorem isUniformIndep_split {μ : Ω → ℝ} {X : Ω → α} {Y : Ω → β} {Z : Ω → Fin d}
    {U : Ω → (Fin d → ZMod 2)} (hU : IsUniformIndep μ U (fun ω => (X ω, Y ω, Z ω))) :
    IsUniformIndep (splitLaw μ) (fun q => U q.1) (fun q => (X q.1, (Y q.1, q.2), Z q.1)) := by
  rintro u ⟨x, ⟨y, t⟩, z⟩
  have e1 : law (splitLaw μ) (fun q => (U q.1, X q.1, (Y q.1, q.2), Z q.1)) (u, x, (y, t), z) =
      law μ (fun ω => (U ω, X ω, Y ω, Z ω)) (u, x, y, z) * copyWeight t := by
    rw [← law_split_pair μ (fun ω => (U ω, X ω, Y ω, Z ω))]
    exact law_eq_law fun q => by simp only [Prod.mk.injEq]; tauto
  have e2 : law (splitLaw μ) (fun q => (X q.1, (Y q.1, q.2), Z q.1)) (x, (y, t), z) =
      law μ (fun ω => (X ω, Y ω, Z ω)) (x, y, z) * copyWeight t := by
    rw [← law_split_pair μ (fun ω => (X ω, Y ω, Z ω))]
    exact law_eq_law fun q => by simp only [Prod.mk.injEq]; tauto
  have e3 := hU u (x, y, z)
  rw [e1, e2, e3]
  ring

omit [Fintype Ω] in
theorem split_pos {μ : Ω → ℝ} {q : Ω × Bool} (h : 0 < splitLaw μ q) : 0 < μ q.1 :=
  lt_of_mul_lt_mul_right (by rw [zero_mul]; exact h) (copyWeight_pos q.2).le

theorem cor_split_witness {c ε τ : ℝ} (h : PaletteParityLaw c ε τ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (d : ℕ) (α β : Type) (X : Ω → α) (Y : Ω → β)
      (Z : Ω → Fin d) (U : Ω → (Fin d → ZMod 2)) (P : α → Finset (Fin d))
      (Q : β → Finset (Fin d)),
      IsLaw μ ∧ IsUniformIndep μ U (fun ω => (X ω, Y ω, Z ω)) ∧
        (∀ ω, 0 < μ ω → P (X ω) ∩ Q (Y ω) = {Z ω}) ∧ PaletteTests c ε τ μ X Y Z U P Q ∧
        ∃ ω ω', 0 < μ ω ∧ 0 < μ ω' ∧ X ω = X ω' ∧ Z ω = Z ω' ∧ Y ω ≠ Y ω' ∧
          law μ (fun ω => (X ω, Y ω, Z ω)) (X ω, Y ω, Z ω) ≠
            law μ (fun ω => (X ω, Y ω, Z ω)) (X ω', Y ω', Z ω') := by
  obtain ⟨Ω, _, μ, d, α, β, X, Y, Z, U, P, Q, hμ, hU, hPQ, hM, hE1, hE3, hΔ⟩ := h
  obtain ⟨hMI, he1, -, he3, -, hdef⟩ := paletteParityLaw_entropies hμ hU hPQ
  have hμ' := isLaw_split hμ
  have hU' := isUniformIndep_split hU
  have hPQ' : ∀ q : Ω × Bool, 0 < splitLaw μ q →
      P (X q.1) ∩ (fun b : β × Bool => Q b.1) (Y q.1, q.2) = {Z q.1} :=
    fun q hq => hPQ q.1 (split_pos hq)
  obtain ⟨hMI', he1', -, he3', -, hdef'⟩ := paletteParityLaw_entropies (P := P)
    (Q := fun b : β × Bool => Q b.1) hμ' hU' hPQ'
  have hZ : entropy (splitLaw μ) (fun q => Z q.1) = entropy μ Z := entropy_split_fst hμ Z
  have hXZ : mutualInfo (splitLaw μ) (fun q => X q.1) (fun q => Z q.1) = mutualInfo μ X Z := by
    unfold mutualInfo
    rw [entropy_split_fst hμ X, hZ, entropy_split_fst hμ (fun ω => (X ω, Z ω))]
  have hYZ : mutualInfo (splitLaw μ) (fun q => (Y q.1, q.2)) (fun q => Z q.1) =
      mutualInfo μ Y Z := by
    unfold mutualInfo
    rw [entropy_split_pair hμ Y, hZ, entropy_split_pair_congr hμ
      (f := fun q => ((Y q.1, q.2), Z q.1)) (fun ω => (Y ω, Z ω))
      fun q q' => by simp only [Prod.mk.injEq]; tauto]
    ring
  have hXY : mutualInfo (splitLaw μ) (fun q => X q.1) (fun q => (Y q.1, q.2)) =
      mutualInfo μ X Y := by
    unfold mutualInfo
    rw [entropy_split_fst hμ X, entropy_split_pair hμ Y,
      entropy_split_pair_congr hμ (f := fun q => (X q.1, (Y q.1, q.2))) (fun ω => (X ω, Y ω))
        fun q q' => by simp only [Prod.mk.injEq]; tauto]
    ring
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, 0 < μ ω := by
    by_contra hc
    have : ∑ ω, μ ω ≤ 0 := sum_nonpos fun ω _ => not_lt.1 fun h => hc ⟨ω, h⟩
    linarith [hμ.2]
  have hL := law_pos hμ.1 (fun ω => (X ω, Y ω, Z ω)) hω₀
  have ew : ∀ t, law (splitLaw μ) (fun q => (X q.1, (Y q.1, q.2), Z q.1))
      (X ω₀, (Y ω₀, t), Z ω₀) =
        law μ (fun ω => (X ω, Y ω, Z ω)) (X ω₀, Y ω₀, Z ω₀) * copyWeight t := fun t => by
    rw [← law_split_pair μ (fun ω => (X ω, Y ω, Z ω))]
    exact law_eq_law fun q => by simp only [Prod.mk.injEq]; tauto
  have hne : law (splitLaw μ) (fun q => (X q.1, (Y q.1, q.2), Z q.1))
      (X ω₀, (Y ω₀, true), Z ω₀) ≠ law (splitLaw μ) (fun q => (X q.1, (Y q.1, q.2), Z q.1))
      (X ω₀, (Y ω₀, false), Z ω₀) := by
    rw [ew, ew]
    intro hc
    have h1 : copyWeight true = 2 / 3 := rfl
    have h2 : copyWeight false = 1 / 3 := rfl
    rw [h1, h2] at hc
    linarith
  have k1 : 0 < mutualInfo (splitLaw μ) (fun q => U q.1)
      (addUnitVector (fun q => U q.1) (fun q => Z q.1)) + τ := by
    rw [hMI', hZ, ← hMI]
    exact hM
  have k2 : condMutualInfo (splitLaw μ) (fun q => U q.1) (withParity (fun q => X q.1) P
      (fun q => U q.1)) (addUnitVector (fun q => U q.1) (fun q => Z q.1)) ≤
        ε * (mutualInfo (splitLaw μ) (fun q => U q.1)
          (addUnitVector (fun q => U q.1) (fun q => Z q.1)) + τ) := by
    rw [he1', hXZ, hMI', hZ, ← hMI, ← he1]
    exact hE1
  have k3 : condMutualInfo (splitLaw μ) (fun q => U q.1) (withParity (fun q => (Y q.1, q.2))
      (fun b : β × Bool => Q b.1) (fun q => U q.1))
        (addUnitVector (fun q => U q.1) (fun q => Z q.1)) ≤
        ε * (mutualInfo (splitLaw μ) (fun q => U q.1)
          (addUnitVector (fun q => U q.1) (fun q => Z q.1)) + τ) := by
    rw [he3', hYZ, hMI', hZ, ← hMI, ← he3]
    exact hE3
  have k4 : c * ε * log (1 / ε) * (mutualInfo (splitLaw μ) (fun q => U q.1)
      (addUnitVector (fun q => U q.1) (fun q => Z q.1)) + τ) ≤
        ingletonDeficit (splitLaw μ) (fun q => U q.1)
          (addUnitVector (fun q => U q.1) (fun q => Z q.1))
          (withParity (fun q => X q.1) P (fun q => U q.1))
          (withParity (fun q => (Y q.1, q.2)) (fun b : β × Bool => Q b.1) (fun q => U q.1)) := by
    rw [hdef', hMI', hZ, hXZ, hYZ, hXY, ← hMI, ← hdef]
    exact hΔ
  refine ⟨Ω × Bool, inferInstance, splitLaw μ, d, α, β × Bool, fun q => X q.1,
    fun q => (Y q.1, q.2), fun q => Z q.1, fun q => U q.1, P, fun b => Q b.1, hμ', hU', hPQ',
    ⟨k1, k2, k3, k4⟩, (ω₀, true), (ω₀, false), ?_, ?_, rfl, rfl, by simp, hne⟩
  · show 0 < μ ω₀ * (2 / 3)
    positivity
  · show 0 < μ ω₀ * (1 / 3)
    positivity

end

end P0050
