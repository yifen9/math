module

public import P0025.Theorems

@[expose] public section

namespace P0025

open B0060 B0060.BI B0060.Statements B0060.Statements.BI

universe u

theorem not_isQHom_empty_power {I : ConstraintSystem} (e : Const I ≃ Fin (Nat.card (Const I)))
    {𝒜 : Type*} [CStarAlgebra 𝒜] [Nontrivial 𝒜] (orac : Bool)
    (p : ((B I e).pow Empty).Dom → (B I e).Dom → 𝒜) :
    ¬ IsQHom orac ((B I e).pow Empty) (B I e) p := by
  intro hp
  let w : ((B I e).pow Empty).Dom := fun x => x.elim
  have ht : (![w, w] : Fin 2 → Empty → Elt I) ∈ ((B I e).pow Empty).rel 0 :=
    (mem_pow_B_rel e).mpr fun ι => ι.elim
  have hz : ∀ a, p w a = 0 := by
    intro a
    have hs : (![a, a] : Fin 2 → Elt I) ∉ (B I e).rel 0 := by
      intro hm
      obtain ⟨c, c', hc, hc', hcc⟩ := chain_mem_cases e ((chain_mem_iff e a a).mp hm)
      rw [hc] at hc'
      simp only [Elt.base.injEq, Base.const.injEq] at hc'
      subst hc'
      omega
    have h0 : p w a * p w a = 0 := pair_zero e hp ht hs
    exact (hp.idem w a).symm.trans h0
  have hsum := hp.sum_eq_one w
  simp only [hz, Finset.sum_const_zero] at hsum
  exact zero_ne_one hsum

theorem isQHom_true_of_functional {S : Type} [Fintype S] {X A : Struct ⟨S, fun _ => 2⟩}
    (hA : ∀ R (s s' : Fin 2 → A.Dom), s ∈ A.rel R → s' ∈ A.rel R → s 0 = s' 0 → s = s')
    {𝒜 : Type*} [CStarAlgebra 𝒜] {p : X.Dom → A.Dom → 𝒜} (hp : IsQHom false X A p) :
    IsQHom true X A p := by
  have hd : ∀ x a b, Commute (p x a) (p x b) := fun x a b => by
    by_cases hab : a = b
    · subst hab
      exact Commute.refl _
    · exact (hp.orth x hab).trans (hp.orth x (Ne.symm hab)).symm
  have key : ∀ R (t : Fin 2 → X.Dom), t ∈ X.rel R → ∀ (i j : Fin 2) (a b : A.Dom),
      Commute (p (t i) a) (p (t j) b) := by
    intro R t ht
    have hz : ∀ a b, (![a, b] : Fin 2 → A.Dom) ∉ A.rel R → p (t 0) a * p (t 1) b = 0 :=
      fun a b hs => by
        have h := hp.forbid ht hs
        rwa [list_ofFn_prod_two_of_eq rfl] at h
    have hstar : ∀ x y a b, p x a * p y b = 0 → p y b * p x a = 0 := fun x y a b h => by
      have h' := congrArg star h
      rwa [star_mul, hp.star_eq, hp.star_eq, star_zero] at h'
    have hc : ∀ a b, Commute (p (t 0) a) (p (t 1) b) := by
      intro a b
      by_cases hdom : ∃ c, (![a, c] : Fin 2 → A.Dom) ∈ A.rel R
      · obtain ⟨c, hc⟩ := hdom
        have hne : ∀ b, b ≠ c → p (t 0) a * p (t 1) b = 0 := fun b hb => hz a b fun hm => hb (by
          simpa using congrFun (hA R _ _ hm hc rfl) 1)
        have hfix : p (t 0) a * p (t 1) c = p (t 0) a := by
          calc p (t 0) a * p (t 1) c = ∑ b, p (t 0) a * p (t 1) b :=
                (Finset.sum_eq_single c (fun b _ hb => hne b hb)
                  (fun h => absurd (Finset.mem_univ c) h)).symm
            _ = p (t 0) a := by rw [← Finset.mul_sum, hp.sum_eq_one, mul_one]
        have hfix' : p (t 1) c * p (t 0) a = p (t 0) a := by
          have h' := congrArg star hfix
          rwa [star_mul, hp.star_eq, hp.star_eq] at h'
        by_cases hb : b = c
        · subst hb
          exact hfix.trans hfix'.symm
        · exact (hne b hb).trans (hstar _ _ _ _ (hne b hb)).symm
      · push Not at hdom
        have hx : p (t 0) a = 0 := by
          calc p (t 0) a = ∑ b, p (t 0) a * p (t 1) b := by
                rw [← Finset.mul_sum, hp.sum_eq_one, mul_one]
            _ = 0 := Finset.sum_eq_zero fun b _ => hz a b (hdom b)
        rw [hx]
        exact Commute.zero_left _
    intro i j a b
    fin_cases i <;> fin_cases j
    · exact hd _ _ _
    · exact hc a b
    · exact (hc b a).symm
    · exact hd _ _ _
  exact ⟨hp.1, hp.2.1, hp.2.2.1, fun _ R t ht i j a b => key R t ht i j a b⟩

theorem isQHom_true_B {X : Struct σ₀} {I : ConstraintSystem}
    (e : Const I ≃ Fin (Nat.card (Const I))) {𝒜 : Type*} [CStarAlgebra 𝒜]
    {p : X.Dom → (B I e).Dom → 𝒜} (hp : IsQHom false X (B I e) p) :
    IsQHom true X (B I e) p := by
  refine isQHom_true_of_functional (S := Fin 5) (fun R s s' hs hs' h0 => ?_) hp
  have hs2 := (mem_B_rel e).mp hs
  have hs2' := (mem_B_rel e).mp hs'
  have h1 : s 1 = s' 1 := by
    split_ifs at hs2 hs2'
    · obtain ⟨c, c', hc, hc', hcc⟩ := chain_mem_cases e hs2
      obtain ⟨d, d', hd, hd', hdd⟩ := chain_mem_cases e hs2'
      have hcd0 : c = d := Base.const.inj (Elt.base.inj (hc.symm.trans (h0.trans hd)))
      subst hcd0
      have hcd : c' = d' := e.injective (Fin.ext (by omega))
      rw [hc', hd', hcd]
    · have h2 : s 1 = .base (coord I _ (s 0)) := hs2
      have h3 : s' 1 = .base (coord I _ (s' 0)) := hs2'
      rw [h2, h3, h0]
  funext i
  fin_cases i
  · exact h0
  · exact h1

open scoped Classical in
theorem block_formula (k : ModelClass) {I : ConstraintSystem} (hI : ¬ SolvableIn k.model.{u} I)
    (e : Const I ≃ Fin (Nat.card (Const I))) (J : Type) [Fintype J] [DecidableEq J]
    {𝒜 : Type u} [CStarAlgebra 𝒜] (h𝒜 : k.model 𝒜) (h : (J → Elt I) → Elt I → 𝒜)
    (hh : IsQHom false ((B I e).pow J) (B I e) h) (w : J → Elt I) (w' : Elt I) :
    h w w' = ∑ ι ∈ Finset.univ.filter (fun ι => w ι = w'), Qι h ι := by
  have hid : ∀ ι w c, blockEndo h ι w c = if w = c then Qι h ι else 0 := by
    intro ι w c
    have hspec := blockEndo_spec e hh ι
    have h0 : blockEndo h ι .s (.const .col) = 0 := by
      by_contra hne
      exact hI (solution_of_cornerEndo k h𝒜 hspec hne)
    exact cornerEndo_id hspec h0 w c
  have hS : ∀ (a : J → Base I) (c : Base I), h (fun ι => .base (a ι)) (.base c) =
      ∑ ι ∈ Finset.univ.filter (fun ι => a ι = c), Qι h ι := by
    intro a c
    rw [h_base_eq_sum e hh a c, Finset.sum_filter]
    exact Finset.sum_congr rfl fun ι _ => hid ι (a ι) c
  have hform : h w w' = (List.ofFn fun j : Fin 4 =>
      ∑ ι ∈ Finset.univ.filter (fun ι => coord I j (w ι) = coord I j w'), Qι h ι).prod := by
    rw [coord_prod e hh w w']
    congr 1
    exact List.ofFn_inj.mpr (funext fun j => hS _ _)
  rw [hform, prod_ofFn_sum_filter (Qι h) (Qι_idem e hh) (Qι_orth e hh) (sum_Qι e hh)
    (fun j => Finset.univ.filter fun ι => coord I j (w ι) = coord I j w')]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ι
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hc
    exact coord_injective (funext hc)
  · intro hw j
    rw [hw]

theorem power_gadget_card (k : ModelClass) (I : ConstraintSystem)
    (e : Const I ≃ Fin (Nat.card (Const I))) (orac : Bool) (J : Type) [Fintype J]
    [DecidableEq J] (w w' : J → Elt I)
    (hG : IsGadget k.model.{u} orac (B I e) ((B I e).pow J) w w') :
    Fintype.card (Elt I) ^ 2 ≤ Fintype.card J := by
  classical
  by_cases hI : SolvableIn k.model.{u} I
  · exact (not_hasGadget_of_solvable k hI e orac ⟨(B I e).pow J, w, w', hG⟩).elim
  · have hsurj : Function.Surjective fun ι : J => (w ι, w' ι) := by
      rintro ⟨a, b⟩
      obtain ⟨𝒜, _, h𝒜, p, hp, hpa, hpb⟩ := hG.1 a b
      have hp0 : IsQHom false ((B I e).pow J) (B I e) p :=
        ⟨hp.1, hp.2.1, hp.2.2.1, fun h => absurd h Bool.false_ne_true⟩
      have := k.nontrivial h𝒜
      by_contra hne
      push Not at hne
      have h1 := block_formula k hI e J h𝒜 p hp0 w a
      have h2 := block_formula k hI e J h𝒜 p hp0 w' b
      have hprod : p w a * p w' b = 1 := by rw [hpa, hpb, one_mul]
      rw [h1, h2, sum_mul_sum_of_orth _ (Qι_idem e hp0) (Qι_orth e hp0)] at hprod
      refine one_ne_zero (hprod.symm.trans (Finset.sum_eq_zero fun ι hι => ?_))
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hι
      exact absurd (by rw [hι.1, hι.2]) (hne ι)
    have hcard := Fintype.card_le_of_surjective _ hsurj
    rwa [Fintype.card_prod, ← sq] at hcard

end P0025
