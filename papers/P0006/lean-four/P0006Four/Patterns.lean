module

public import B0145.Verify
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace P0006Four

open Finset B0017.Statements B0145.Statements

theorem natCard_eq_filter {α : Type} [Fintype α] (R : α → Prop) [DecidablePred R] :
    Nat.card {x // R x} = (univ.filter R).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp)

theorem card_sup_eq_sum {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (p : X → Finset I) (s : Finset I) :
    (univ.filter fun x => s ⊆ p x).card =
      ∑ T ∈ univ.filter (s ⊆ ·), (univ.filter fun x => p x = T).card := by
  rw [card_eq_sum_card_fiberwise (f := p) (t := univ.filter (s ⊆ ·))]
  · refine sum_congr rfl fun T hT => ?_
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      exact (mem_filter.mp hT).2
  · intro x hx
    rw [mem_coe, mem_filter] at hx ⊢
    exact ⟨mem_univ _, hx.2⟩

theorem fiber_card_eq {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
    (p : X → Finset I) (q : Y → Finset I)
    (h : ∀ s : Finset I,
      (univ.filter fun x => s ⊆ p x).card = (univ.filter fun y => s ⊆ q y).card)
    (T : Finset I) :
    (univ.filter fun x => p x = T).card = (univ.filter fun y => q y = T).card := by
  suffices key : ∀ k, ∀ T : Finset I, Fintype.card I - T.card = k →
      (univ.filter fun x => p x = T).card = (univ.filter fun y => q y = T).card from
    key _ T rfl
  intro k
  refine Nat.strong_induction_on k fun k ih T hT => ?_
  have hT0 : T ∈ univ.filter (T ⊆ ·) := mem_filter.mpr ⟨mem_univ T, subset_refl T⟩
  have eX := card_sup_eq_sum p T
  have eY := card_sup_eq_sum q T
  rw [← add_sum_erase _ _ hT0] at eX eY
  have rest : ∑ S ∈ (univ.filter (T ⊆ ·)).erase T, (univ.filter fun x => p x = S).card =
      ∑ S ∈ (univ.filter (T ⊆ ·)).erase T, (univ.filter fun y => q y = S).card := by
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨ne, hS'⟩ := mem_erase.mp hS
    have lt : T.card < S.card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨(mem_filter.mp hS').2, Ne.symm ne⟩)
    have le : S.card ≤ Fintype.card I := card_le_univ S
    exact ih (Fintype.card I - S.card) (by omega) S rfl
  have hc := h T
  omega

theorem exists_equiv_of_counts {X Y I : Type} [Finite X] [Finite Y] [Fintype I] [DecidableEq I]
    (P : X → I → Prop) (Q : Y → I → Prop)
    (h : ∀ s : Finset I, Nat.card {x // ∀ i ∈ s, P x i} = Nat.card {y // ∀ i ∈ s, Q y i}) :
    ∃ f : X ≃ Y, ∀ x i, Q (f x) i ↔ P x i := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let p : X → Finset I := fun x => univ.filter (P x)
  let q : Y → Finset I := fun y => univ.filter (Q y)
  have hp : ∀ x i, P x i ↔ i ∈ p x := fun x i => by simp [p]
  have hq : ∀ y i, Q y i ↔ i ∈ q y := fun y i => by simp [q]
  have sp : ∀ s x, (∀ i ∈ s, P x i) ↔ s ⊆ p x := fun s x => by simp [p, subset_iff]
  have sq : ∀ s y, (∀ i ∈ s, Q y i) ↔ s ⊆ q y := fun s y => by simp [q, subset_iff]
  have h' : ∀ s : Finset I,
      (univ.filter fun x => s ⊆ p x).card = (univ.filter fun y => s ⊆ q y).card := by
    intro s
    rw [← natCard_eq_filter, ← natCard_eq_filter,
      ← Nat.card_congr (Equiv.subtypeEquivRight (sp s)),
      ← Nat.card_congr (Equiv.subtypeEquivRight (sq s))]
    exact h s
  have hc : ∀ T : Finset I, Nat.card {x // p x = T} = Nat.card {y // q y = T} := by
    intro T
    rw [natCard_eq_filter, natCard_eq_filter]
    exact fiber_card_eq p q h' T
  let e : ∀ T : Finset I, {x // p x = T} ≃ {y // q y = T} := fun T =>
    Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc T])
  let f : X ≃ Y := (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv q))
  have key : ∀ x, q (f x) = p x := fun x => (e (p x) ⟨x, rfl⟩).2
  refine ⟨f, fun x i => ?_⟩
  rw [hq, key, ← hp]

theorem exists_equiv_of_inter_card {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I] (H : I → Finset X) (U : I → Finset Y)
    (h : ∀ s : Finset I, (s.inf H).card = (s.inf U).card) :
    ∃ f : X ≃ Y, ∀ i, (H i).map f.toEmbedding = U i := by
  have cX : ∀ s : Finset I, Nat.card {x // ∀ i ∈ s, x ∈ H i} = (s.inf H).card := fun s => by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => mem_inf.symm)
  have cY : ∀ s : Finset I, Nat.card {y // ∀ i ∈ s, y ∈ U i} = (s.inf U).card := fun s => by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y => mem_inf.symm)
  obtain ⟨f, hf⟩ := exists_equiv_of_counts (fun x i => x ∈ H i) (fun y i => y ∈ U i)
    fun s => by rw [cX, cY, h]
  refine ⟨f, fun i => ?_⟩
  ext y
  have m := hf (f.symm y) i
  rw [Equiv.apply_symm_apply] at m
  rw [mem_map_equiv]
  exact m.symm

theorem mem_finset_inf {G J : Type} [AddCommGroup G] (K : J → AddSubgroup G) (s : Finset J)
    (x : G) : x ∈ s.inf K ↔ ∀ i ∈ s, x ∈ K i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.inf_insert, AddSubgroup.mem_inf, ih, Finset.forall_mem_insert]

theorem card_mul_of_logIndex {X M I : Type} [AddCommGroup X] [Finite X] [AddCommGroup M]
    [Finite M] (H : I → AddSubgroup X) (U : I → AddSubgroup M)
    (h : logIndex 2 H = logIndex 2 U) (s : Finset I) :
    Nat.card X * Nat.card ↥(s.inf U) = Nat.card M * Nat.card ↥(s.inf H) := by
  have e := congrFun h s
  rw [logIndex, logIndex] at e
  have hl : Real.log ((2 : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e' : Real.log (Nat.card X) - Real.log (Nat.card ↥(s.inf H)) =
      Real.log (Nat.card M) - Real.log (Nat.card ↥(s.inf U)) := by
    rw [← div_mul_cancel₀ (Real.log (Nat.card X) - Real.log (Nat.card ↥(s.inf H))) hl, e,
      div_mul_cancel₀ _ hl]
  have pX : (0 : ℝ) < Nat.card X := by exact_mod_cast Nat.card_pos
  have pM : (0 : ℝ) < Nat.card M := by exact_mod_cast Nat.card_pos
  have pH : (0 : ℝ) < Nat.card ↥(s.inf H) := by exact_mod_cast Nat.card_pos
  have pU : (0 : ℝ) < Nat.card ↥(s.inf U) := by exact_mod_cast Nat.card_pos
  have key : Real.log ((Nat.card X : ℝ) * Nat.card ↥(s.inf U)) =
      Real.log ((Nat.card M : ℝ) * Nat.card ↥(s.inf H)) := by
    rw [Real.log_mul pX.ne' pU.ne', Real.log_mul pM.ne' pH.ne']
    linarith
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr (mul_pos pX pU))
    (Set.mem_Ioi.mpr (mul_pos pM pH)) key
  exact_mod_cast this

theorem card_compl_mul {M I : Type} [AddCommGroup M] [Module (ZMod 2) M]
    (U : I → Submodule (ZMod 2) M) (C : Submodule (ZMod 2) M) (hC : IsCompl (⨅ i, U i) C)
    (s : Finset I) :
    Nat.card {c : C // ∀ i ∈ s, (c : M) ∈ U i} * Nat.card ↥(⨅ i, U i) =
      Nat.card {y : M // ∀ i ∈ s, y ∈ U i} := by
  have hK : ∀ i, (⨅ i, U i) ≤ U i := fun i => iInf_le U i
  rw [← Nat.card_prod]
  refine Nat.card_eq_of_bijective
    (fun p => ⟨(p.1.1 : M) + (p.2 : M), fun i hi => add_mem (p.1.2 i hi) (hK i p.2.2)⟩)
    ⟨?_, ?_⟩
  · rintro ⟨⟨c, hc⟩, k⟩ ⟨⟨c', hc'⟩, k'⟩ e
    have e' : (c : M) + k = c' + k' := congrArg Subtype.val e
    have d : (c : M) - c' = k' - k := by
      rw [sub_eq_sub_iff_add_eq_add, e', add_comm]
    have mC : (c : M) - c' ∈ C := sub_mem c.2 c'.2
    have mK : (c : M) - c' ∈ ⨅ i, U i := by
      rw [d]
      exact sub_mem k'.2 k.2
    have z := (Submodule.disjoint_def.mp hC.disjoint) _ mK mC
    have cc : c = c' := Subtype.ext (sub_eq_zero.mp z)
    subst cc
    have kk : k = k' := Subtype.ext (add_left_cancel e')
    subst kk
    rfl
  · rintro ⟨y, hy⟩
    have top : y ∈ (⨅ i, U i) ⊔ C := by
      rw [hC.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨k, hk, c, hc, e⟩ := Submodule.mem_sup.mp top
    have hcU : ∀ i ∈ s, c ∈ U i := fun i hi => by
      have ce : c = y - k := by
        rw [← e]
        abel
      rw [ce]
      exact sub_mem (hy i hi) (hK i hk)
    exact ⟨⟨⟨⟨c, hc⟩, hcU⟩, ⟨k, hk⟩⟩, Subtype.ext (show c + k = y by rw [add_comm]; exact e)⟩

theorem recoding_of_representable {X I : Type} [AddCommGroup X] [Finite X] [Fintype I]
    (hX : ∃ a, Nat.card X = 2 ^ a) (H : I → AddSubgroup X)
    (hr : IsRepresentable 2 (logIndex 2 H)) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (ZMod 2) M) (f : X ≃ M)
      (U : I → Submodule (ZMod 2) M), Nat.card M = Nat.card X ∧ ∀ i x, f x ∈ U i ↔ x ∈ H i := by
  classical
  obtain ⟨a, ha⟩ := hX
  obtain ⟨M0, _, _, _, U0, hU⟩ := hr
  have cH : ∀ s : Finset I, Nat.card ↥(s.inf H) = Nat.card {x : X // ∀ i ∈ s, x ∈ H i} :=
    fun s => Nat.card_congr (Equiv.subtypeEquivRight fun x => mem_finset_inf H s x)
  have cU : ∀ s : Finset I, Nat.card ↥(s.inf fun i => (U0 i).toAddSubgroup) =
      Nat.card {y : M0 // ∀ i ∈ s, y ∈ U0 i} :=
    fun s => Nat.card_congr (Equiv.subtypeEquivRight fun y => mem_finset_inf _ s y)
  have hA : ∀ s : Finset I, Nat.card X * Nat.card {y : M0 // ∀ i ∈ s, y ∈ U0 i} =
      Nat.card M0 * Nat.card {x : X // ∀ i ∈ s, x ∈ H i} := fun s => by
    rw [← cH, ← cU]
    exact card_mul_of_logIndex H _ hU s
  obtain ⟨C, hC⟩ := (⨅ i, U0 i).exists_isCompl
  have dvd : Nat.card ↥((univ : Finset I).inf H) ∣ 2 ^ a := by
    rw [← ha]
    exact AddSubgroup.card_addSubgroup_dvd_card _
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  have hKc : Nat.card ↥(⨅ i, U0 i) = Nat.card {y : M0 // ∀ i ∈ (univ : Finset I), y ∈ U0 i} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun y => by
      rw [Submodule.mem_iInf]
      exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩)
  have memU : ∀ i (z : C × (Fin m → ZMod 2)),
      z ∈ ((U0 i).comap C.subtype).prod ⊤ ↔ (z.1 : M0) ∈ U0 i := fun i z =>
    ⟨fun h => (Submodule.mem_prod.mp h).1, fun h => Submodule.mem_prod.mpr ⟨h, Submodule.mem_top⟩⟩
  have hY : ∀ s : Finset I, Nat.card {z : C × (Fin m → ZMod 2) //
      ∀ i ∈ s, z ∈ ((U0 i).comap C.subtype).prod ⊤} =
      Nat.card {c : C // ∀ i ∈ s, (c : M0) ∈ U0 i} * 2 ^ m := by
    intro s
    have e : {z : C × (Fin m → ZMod 2) // ∀ i ∈ s, z ∈ ((U0 i).comap C.subtype).prod ⊤} ≃
        {c : C // ∀ i ∈ s, (c : M0) ∈ U0 i} × (Fin m → ZMod 2) :=
      { toFun := fun z => (⟨z.1.1, fun i hi => (memU i z.1).mp (z.2 i hi)⟩, z.1.2)
        invFun := fun p => ⟨(p.1.1, p.2), fun i hi => (memU i _).mpr (p.1.2 i hi)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hB := card_compl_mul U0 C hC
  have pos : 0 < Nat.card X * Nat.card ↥(⨅ i, U0 i) := Nat.mul_pos Nat.card_pos Nat.card_pos
  have hu : Nat.card M0 * 2 ^ m = Nat.card X * Nat.card ↥(⨅ i, U0 i) := by
    rw [hKc, hA univ, ← hm, cH]
  have hcount : ∀ s : Finset I, Nat.card {z : C × (Fin m → ZMod 2) //
      ∀ i ∈ s, z ∈ ((U0 i).comap C.subtype).prod ⊤} = Nat.card {x : X // ∀ i ∈ s, x ∈ H i} := by
    intro s
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [hY]
    calc Nat.card {c : C // ∀ i ∈ s, (c : M0) ∈ U0 i} * 2 ^ m *
          (Nat.card X * Nat.card ↥(⨅ i, U0 i))
        = Nat.card X * (Nat.card {c : C // ∀ i ∈ s, (c : M0) ∈ U0 i} *
          Nat.card ↥(⨅ i, U0 i)) * 2 ^ m := by ring
      _ = Nat.card M0 * Nat.card {x : X // ∀ i ∈ s, x ∈ H i} * 2 ^ m := by rw [hB, hA]
      _ = Nat.card {x : X // ∀ i ∈ s, x ∈ H i} * (Nat.card M0 * 2 ^ m) := by ring
      _ = _ := by rw [hu]
  obtain ⟨f, hf⟩ := exists_equiv_of_counts (fun x i => x ∈ H i)
    (fun z i => z ∈ ((U0 i).comap C.subtype).prod ⊤) fun s => (hcount s).symm
  exact ⟨C × (Fin m → ZMod 2), inferInstance, inferInstance, f,
    fun i => ((U0 i).comap C.subtype).prod ⊤, Nat.card_congr f.symm, fun i x => hf x i⟩

theorem card_prod_two_pow (A E : Type) [Fintype A] [AddCommGroup E] [Finite E]
    (hE : ∀ t : E, t + t = 0) {b : ℕ} (hA : Fintype.card A = 2 ^ b) :
    ∃ a, Nat.card (A × E) = 2 ^ a := by
  let _ : Module (ZMod 2) E := AddCommGroup.zmodModule fun t => by rw [two_nsmul]; exact hE t
  have : Fintype E := Fintype.ofFinite E
  have c := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
  rw [ZMod.card] at c
  refine ⟨b + Module.finrank (ZMod 2) E, ?_⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hA, c, pow_add]

theorem recoding3 (E : Type) [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0) {I : Type}
    [Fintype I] (H : I → AddSubgroup (Cube × E)) (hr : IsRepresentable 2 (logIndex 2 H)) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (ZMod 2) M) (f : Cube × E ≃ M)
      (U : I → Submodule (ZMod 2) M), Nat.card M = Nat.card (Cube × E) ∧
        ∀ i x, f x ∈ U i ↔ x ∈ H i :=
  recoding_of_representable (card_prod_two_pow Cube E hE (b := 6) (by simp)) H hr

theorem recoding4 (E : Type) [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0) {I : Type}
    [Fintype I] (H : I → AddSubgroup (Cube4 × E)) (hr : IsRepresentable 2 (logIndex 2 H)) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (ZMod 2) M) (f : Cube4 × E ≃ M)
      (U : I → Submodule (ZMod 2) M), Nat.card M = Nat.card (Cube4 × E) ∧
        ∀ i x, f x ∈ U i ↔ x ∈ H i :=
  recoding_of_representable (card_prod_two_pow Cube4 E hE (b := 8) (by simp)) H hr

end P0006Four
