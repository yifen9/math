module

public import P0006Four.Cones
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

namespace P0006Four

open B0017.Statements B0145.Statements

theorem exists_cover4 (X : Type) [AddCommGroup X] [Finite X] (h4 : ∀ x : X, (4 : ℕ) • x = 0)
    (h16 : Nat.card (nsmulAddMonoidHom (α := X) 2).range ≤ 16) :
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Finite F), (∀ t : F, t + t = 0) ∧
      ∃ π : Cube4 × F →+ X, Function.Surjective π := by
  let T := (nsmulAddMonoidHom (α := X) 2).range
  have hT : ∀ t : T, (2 : ℕ) • t = 0 := fun t => by
    obtain ⟨x, hx⟩ := t.2
    apply Subtype.ext
    change 2 • t.1 = 0
    rw [← hx]
    change 2 • 2 • x = 0
    rw [← mul_nsmul]
    exact h4 x
  let _ : Module (ZMod 2) T := AddCommGroup.zmodModule hT
  let _ : Module (ZMod 4) X := AddCommGroup.zmodModule h4
  have : Fintype T := Fintype.ofFinite T
  have hd : Module.finrank (ZMod 2) T ≤ 4 := by
    have c := Module.card_eq_pow_finrank (K := ZMod 2) (V := T)
    rw [ZMod.card, ← Nat.card_eq_fintype_card] at c
    have : 2 ^ Module.finrank (ZMod 2) T ≤ 2 ^ 4 := by rw [← c]; exact h16
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  set d := Module.finrank (ZMod 2) T
  let b := Module.finBasis (ZMod 2) T
  have pre : ∀ j : Fin d, ∃ y : X, 2 • y = (b j : X) := fun j => (b j).2
  choose y hy using pre
  let F := (nsmulAddMonoidHom (α := X) 2).ker
  let coord : Cube4 → Fin 4 → ZMod 4 := fun a => ![a.1, a.2.1, a.2.2.1, a.2.2.2]
  have hz : ∀ k : Fin 4, coord 0 k = 0 := by
    intro k
    fin_cases k <;> rfl
  have hc : ∀ (a a' : Cube4) (k : Fin 4), coord (a + a') k = coord a k + coord a' k := by
    intro a a' k
    fin_cases k <;> rfl
  let main : Cube4 →+ X :=
    { toFun := fun a => ∑ j : Fin d, coord a (Fin.castLE hd j) • y j
      map_zero' := Finset.sum_eq_zero fun j _ => by rw [hz, zero_smul]
      map_add' := fun a a' => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_smul, hc] }
  refine ⟨F, inferInstance, inferInstance, fun t => Subtype.ext ?_,
    main.coprod F.subtype, ?_⟩
  · change t.1 + t.1 = 0
    rw [← two_nsmul]
    exact t.2
  intro x
  let c := b.equivFun ⟨2 • x, x, rfl⟩
  let v : Fin 4 → ZMod 4 := fun k =>
    if h : (k : ℕ) < d then B0145.FourFactors.lift2 (c ⟨k, h⟩) else 0
  let a : Cube4 := (v 0, v 1, v 2, v 3)
  have ha : ∀ j : Fin d, coord a (Fin.castLE hd j) = B0145.FourFactors.lift2 (c j) := fun j => by
    have : coord a (Fin.castLE hd j) = v (Fin.castLE hd j) := by
      change ![v 0, v 1, v 2, v 3] (Fin.castLE hd j) = v (Fin.castLE hd j)
      generalize Fin.castLE hd j = k
      fin_cases k <;> rfl
    rw [this]
    exact dite_eq_left j.2
  have step : ∀ (e : ZMod 2) (j : Fin d),
      2 • (B0145.FourFactors.lift2 e • y j) = ((e • b j : T) : X) := by
    intro e j
    rw [two_nsmul, ← smul_add, ← two_nsmul, hy j]
    rcases (show ∀ e : ZMod 2, e = 0 ∨ e = 1 by decide) e with rfl | rfl
    · simp [B0145.FourFactors.lift2]
    · rw [show B0145.FourFactors.lift2 1 = 1 from rfl, one_smul, one_smul]
  have two : 2 • main a = 2 • x := by
    change 2 • ∑ j : Fin d, coord a (Fin.castLE hd j) • y j = 2 • x
    rw [Finset.smul_sum]
    simp only [ha, step]
    rw [show (∑ j, ((c j • b j : T) : X)) = ((∑ j, c j • b j : T) : X) from
      (map_sum T.subtype (fun j => c j • b j) Finset.univ).symm,
      ← Module.Basis.equivFun_symm_apply,
      show b.equivFun.symm c = ⟨2 • x, x, rfl⟩ from b.equivFun.symm_apply_apply _]
  refine ⟨(a, ⟨x - main a, ?_⟩), ?_⟩
  · rw [AddMonoidHom.mem_ker]
    change 2 • (x - main a) = 0
    rw [nsmul_sub, two, sub_self]
  · change main a + (x - main a) = x
    abel

theorem quotient_cover (F X : Type) [AddCommGroup F] [Finite F] (exp : ∀ t : F, t + t = 0)
    [AddCommGroup X] (π : Cube4 × F →+ X) (hπ : Function.Surjective π) :
    (∀ n ≤ 7, ∀ K : Fin n → AddSubgroup X, IsMixedRepresentable (logIndex 2 K)) ∧
    (∀ (I : Type) [Fintype I], Fintype.card I ≤ 6 → ∀ K : I → AddSubgroup X,
      IsRepresentable 2 (logIndex 2 K)) := by
  have R := B0145.R0355 F exp
  refine ⟨fun n hn K => ?_, fun I _ hI K => ?_⟩
  · rw [← B0145.FourFactors.logIndex_comap 2 π hπ]
    exact (R.2 inferInstance).1 n hn _
  · rw [← B0145.FourFactors.logIndex_comap 2 π hπ]
    exact B0145.FourFactors.representable_of_linearizable (R.1 I hI _)

theorem quotient_doubles (X : Type) [AddCommGroup X] [Finite X]
    (h4 : ∀ x : X, (4 : ℕ) • x = 0)
    (h16 : Nat.card (nsmulAddMonoidHom (α := X) 2).range ≤ 16) :
    (∀ n ≤ 7, ∀ K : Fin n → AddSubgroup X, IsMixedRepresentable (logIndex 2 K)) ∧
    (∀ (I : Type) [Fintype I], Fintype.card I ≤ 6 → ∀ K : I → AddSubgroup X,
      IsRepresentable 2 (logIndex 2 K)) := by
  obtain ⟨F, _, _, exp, π, hπ⟩ := exists_cover4 X h4 h16
  exact quotient_cover F X exp π hπ

theorem mixed_of_meet (Γ : Type) [AddCommGroup Γ] [Finite Γ] (n : ℕ) (hn : n ≤ 7)
    (H : Fin n → AddSubgroup Γ) (h4' : ∀ x : Γ ⧸ Finset.univ.inf H, (4 : ℕ) • x = 0)
    (h16 : Nat.card (nsmulAddMonoidHom (α := Γ ⧸ Finset.univ.inf H) 2).range ≤ 16) :
    IsMixedRepresentable (logIndex 2 H) := by
  set K := Finset.univ.inf H
  have hK : ∀ i, K ≤ H i := fun i => Finset.inf_le (Finset.mem_univ i)
  have eq : (fun i => ((H i).map (QuotientAddGroup.mk' K)).comap (QuotientAddGroup.mk' K)) =
      H := by
    funext i
    rw [AddSubgroup.comap_map_eq, QuotientAddGroup.ker_mk', sup_eq_left.mpr (hK i)]
  have e := B0145.FourFactors.logIndex_comap 2 (QuotientAddGroup.mk' K)
    (QuotientAddGroup.mk'_surjective K) (fun i => (H i).map (QuotientAddGroup.mk' K))
  rw [eq] at e
  rw [e]
  exact (quotient_doubles (Γ ⧸ K) h4' h16).1 n hn _

end P0006Four
