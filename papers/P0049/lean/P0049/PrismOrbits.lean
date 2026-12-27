module

public import P0049.Theorems

@[expose] public section

namespace P0049

open B0155 Matrix Finset SimpleGraph

noncomputable section

def prismAut : Fin 12 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![0, 1, 4, 5, 2, 3], ![1, 0, 3, 2, 5, 4], ![1, 0, 5, 4, 3, 2],
    ![2, 3, 0, 1, 4, 5], ![2, 3, 4, 5, 0, 1], ![3, 2, 1, 0, 5, 4], ![3, 2, 5, 4, 1, 0],
    ![4, 5, 0, 1, 2, 3], ![4, 5, 2, 3, 0, 1], ![5, 4, 1, 0, 3, 2], ![5, 4, 3, 2, 1, 0]]

def prismAutInv : Fin 12 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![0, 1, 4, 5, 2, 3], ![1, 0, 3, 2, 5, 4], ![1, 0, 5, 4, 3, 2],
    ![2, 3, 0, 1, 4, 5], ![4, 5, 0, 1, 2, 3], ![3, 2, 1, 0, 5, 4], ![5, 4, 1, 0, 3, 2],
    ![2, 3, 4, 5, 0, 1], ![4, 5, 2, 3, 0, 1], ![3, 2, 5, 4, 1, 0], ![5, 4, 3, 2, 1, 0]]

def prismRepList : List (List (Fin 6)) :=
  [[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 5, 4], [0, 1, 2, 5, 4, 3], [0, 1, 2, 5, 3, 4],
   [0, 1, 3, 2, 5, 4], [0, 3, 2, 1, 5, 4], [0, 1, 2, 4, 5, 3], [0, 1, 4, 5, 2, 3],
   [0, 3, 2, 5, 4, 1], [0, 3, 4, 1, 2, 5], [0, 1, 2, 4, 3, 5], [0, 1, 3, 5, 2, 4],
   [0, 1, 4, 5, 3, 2], [0, 3, 1, 2, 5, 4], [0, 3, 1, 4, 2, 5], [0, 3, 2, 5, 1, 4],
   [0, 3, 4, 1, 5, 2], [0, 1, 3, 4, 5, 2], [1, 0, 3, 2, 5, 4], [0, 2, 3, 1, 5, 4],
   [1, 0, 4, 5, 2, 3], [0, 2, 3, 5, 4, 1], [0, 2, 4, 3, 5, 1], [0, 2, 5, 1, 4, 3],
   [0, 3, 5, 1, 2, 4], [0, 3, 4, 5, 2, 1], [0, 2, 4, 1, 3, 5], [0, 2, 1, 3, 5, 4],
   [0, 2, 1, 5, 4, 3], [0, 2, 4, 3, 1, 5], [0, 3, 1, 5, 2, 4], [0, 3, 4, 2, 5, 1],
   [1, 0, 3, 5, 2, 4], [0, 1, 5, 4, 3, 2], [0, 3, 4, 5, 1, 2], [0, 3, 5, 4, 2, 1],
   [1, 0, 4, 5, 3, 2], [0, 3, 1, 4, 5, 2], [0, 3, 5, 2, 1, 4], [1, 2, 0, 5, 3, 4],
   [0, 2, 1, 4, 3, 5], [0, 2, 3, 5, 1, 4], [1, 2, 4, 5, 0, 3], [0, 2, 4, 1, 5, 3],
   [1, 2, 0, 4, 5, 3], [1, 0, 3, 4, 5, 2], [0, 2, 3, 4, 5, 1], [0, 2, 5, 1, 3, 4],
   [1, 3, 4, 5, 2, 0], [0, 2, 4, 5, 3, 1], [2, 4, 0, 5, 3, 1], [1, 3, 5, 0, 2, 4],
   [2, 3, 4, 5, 0, 1], [2, 5, 4, 1, 0, 3], [0, 2, 1, 5, 3, 4], [0, 2, 3, 4, 1, 5],
   [0, 2, 1, 4, 5, 3], [0, 2, 4, 5, 1, 3], [2, 4, 0, 5, 1, 3], [1, 3, 0, 5, 2, 4],
   [1, 3, 4, 5, 0, 2], [2, 4, 5, 1, 0, 3], [1, 2, 3, 5, 0, 4], [1, 2, 4, 0, 5, 3],
   [0, 3, 5, 4, 1, 2], [1, 0, 5, 4, 3, 2], [2, 3, 4, 5, 1, 0], [2, 5, 1, 4, 0, 3],
   [0, 2, 5, 4, 3, 1], [1, 3, 5, 4, 2, 0], [1, 2, 4, 5, 3, 0], [1, 2, 5, 4, 0, 3],
   [2, 4, 1, 5, 3, 0], [1, 2, 3, 4, 5, 0], [1, 2, 5, 0, 3, 4], [0, 2, 5, 4, 1, 3],
   [2, 4, 5, 0, 1, 3], [1, 3, 5, 4, 0, 2], [2, 5, 1, 4, 3, 0], [2, 4, 5, 1, 3, 0],
   [2, 3, 5, 4, 1, 0], [1, 2, 5, 4, 3, 0], [3, 4, 5, 0, 1, 2], [3, 2, 5, 4, 1, 0]]

def prismRep (m : ℕ) (i : Fin 6) : Fin 6 := (prismRepList.getD m []).getD i.val 0

def prismConj (i : Fin 12) (x : Fin 6 → Fin 6) : Fin 6 → Fin 6 :=
  fun j => prismAut i (x (prismAutInv i j))

def prismOrbitCheck (x : Fin 6 → Fin 6) : Bool :=
  ((List.finRange 12).all fun i => prismClassIndex (prismConj i x) == prismClassIndex x) &&
    ((List.finRange 12).any fun i => decide (prismConj i (prismRep (prismClassIndex x)) = x))

def prismAutCheck (g : Fin 6 → Fin 6) : Bool :=
  !decide (∀ u v : Fin 6, triangularPrism.Adj (g u) (g v) ↔ triangularPrism.Adj u v) ||
    (List.finRange 12).any fun i => decide (g = prismAut i)

def prismOrbitCheckAll : Bool :=
  (List.finRange 6).all fun a₀ => (List.finRange 6).all fun a₁ => (List.finRange 6).all fun a₂ =>
    (List.finRange 6).all fun a₃ => (List.finRange 6).all fun a₄ => (List.finRange 6).all fun a₅ =>
      !distinctList [a₀, a₁, a₂, a₃, a₄, a₅] ||
        (prismOrbitCheck ![a₀, a₁, a₂, a₃, a₄, a₅] && prismAutCheck ![a₀, a₁, a₂, a₃, a₄, a₅])

theorem prismOrbitCheckAll_eq : prismOrbitCheckAll = true := by
  decide +kernel

theorem prismOrbitCheck_all (a₀ a₁ a₂ a₃ a₄ a₅ : Fin 6) (h : [a₀, a₁, a₂, a₃, a₄, a₅].Nodup) :
    prismOrbitCheck ![a₀, a₁, a₂, a₃, a₄, a₅] = true ∧
      prismAutCheck ![a₀, a₁, a₂, a₃, a₄, a₅] = true := by
  have hc := prismOrbitCheckAll_eq
  simp only [prismOrbitCheckAll, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hc
  refine (hc a₀ a₁ a₂ a₃ a₄ a₅).resolve_left ?_
  simp [distinctList_of_nodup h]

theorem prismOrbitCheck_of_injective {x : Fin 6 → Fin 6} (hx : Function.Injective x) :
    prismOrbitCheck x = true ∧ prismAutCheck x = true := by
  have hl : [x 0, x 1, x 2, x 3, x 4, x 5] = List.ofFn x := rfl
  have h := prismOrbitCheck_all (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    (hl ▸ List.nodup_ofFn.2 hx)
  have e : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h

theorem prismOrbitCheck_spec {x : Fin 6 → Fin 6} (h : prismOrbitCheck x = true) :
    (∀ i, prismClassIndex (prismConj i x) = prismClassIndex x) ∧
      ∃ i, prismConj i (prismRep (prismClassIndex x)) = x := by
  simpa [prismOrbitCheck] using h

theorem prismAutCheck_spec {g : Fin 6 → Fin 6} (h : prismAutCheck g = true)
    (hg : ∀ u v, triangularPrism.Adj (g u) (g v) ↔ triangularPrism.Adj u v) :
    ∃ i, g = prismAut i := by
  simpa [prismAutCheck, hg] using h

theorem prismAut_inv : ∀ i : Fin 12, ∀ u : Fin 6,
    prismAutInv i (prismAut i u) = u ∧ prismAut i (prismAutInv i u) = u := by
  decide +kernel

theorem prismAut_adj : ∀ i : Fin 12, ∀ u v : Fin 6,
    triangularPrism.Adj (prismAut i u) (prismAut i v) ↔ triangularPrism.Adj u v := by
  decide +kernel

theorem prismAut_injective : ∀ i j : Fin 12, prismAut i = prismAut j → i = j := by
  decide +kernel

def prismAutPerm (i : Fin 12) : Equiv.Perm (Fin 6) where
  toFun := prismAut i
  invFun := prismAutInv i
  left_inv u := (prismAut_inv i u).1
  right_inv u := (prismAut_inv i u).2

theorem exists_prismAut_eq {g : Equiv.Perm (Fin 6)}
    (hg : ∀ u v, triangularPrism.Adj (g u) (g v) ↔ triangularPrism.Adj u v) :
    ∃ i, (g : Fin 6 → Fin 6) = prismAut i :=
  prismAutCheck_spec (prismOrbitCheck_of_injective g.injective).2 hg

theorem prismClass_eq_iff (x y : Fin 6 ↪ Fin 6) :
    prismClass x = prismClass y ↔ ∃ g : Equiv.Perm (Fin 6),
      (∀ u v, triangularPrism.Adj (g u) (g v) ↔ triangularPrism.Adj u v) ∧
        (y : Fin 6 → Fin 6) = g ∘ x ∘ g.symm := by
  obtain ⟨hxi, i, hx⟩ := prismOrbitCheck_spec (prismOrbitCheck_of_injective x.injective).1
  constructor
  · intro hxy
    obtain ⟨-, j, hy⟩ := prismOrbitCheck_spec (prismOrbitCheck_of_injective y.injective).1
    have hm : prismClassIndex y = prismClassIndex x := by
      rw [← prismClass_val, ← prismClass_val, hxy]
    rw [hm] at hy
    set m := prismClassIndex x
    have hA1 : ∀ u, prismAutInv i (prismAut i u) = u := fun u => (prismAut_inv i u).1
    have hxk : ∀ w, x (prismAut i w) = prismAut i (prismRep m w) := fun w => by
      rw [← congrFun hx (prismAut i w)]
      simp only [prismConj, hA1]
    have hyk : ∀ k, y k = prismAut j (prismRep m (prismAutInv j k)) := fun k => by
      rw [← congrFun hy k]
      rfl
    let g : Equiv.Perm (Fin 6) :=
      { toFun := fun u => prismAut j (prismAutInv i u)
        invFun := fun u => prismAut i (prismAutInv j u)
        left_inv := fun u => by
          simp only
          rw [(prismAut_inv j _).1, (prismAut_inv i u).2]
        right_inv := fun u => by
          simp only
          rw [(prismAut_inv i _).1, (prismAut_inv j u).2] }
    refine ⟨g, fun u v => ?_, ?_⟩
    · show triangularPrism.Adj (prismAut j (prismAutInv i u)) (prismAut j (prismAutInv i v)) ↔
        triangularPrism.Adj u v
      rw [prismAut_adj j, ← prismAut_adj i, (prismAut_inv i u).2, (prismAut_inv i v).2]
    · funext k
      show y k = prismAut j (prismAutInv i (x (prismAut i (prismAutInv j k))))
      rw [hxk, hA1, hyk]
  · rintro ⟨g, hg, hy⟩
    obtain ⟨l, hl⟩ := exists_prismAut_eq hg
    have hs : ∀ k, g.symm k = prismAutInv l k := fun k => by
      rw [Equiv.symm_apply_eq]
      show k = (g : Fin 6 → Fin 6) (prismAutInv l k)
      rw [hl, (prismAut_inv l k).2]
    have hyc : (y : Fin 6 → Fin 6) = prismConj l x := by
      rw [hy]
      funext k
      simp only [Function.comp_apply, hs, prismConj]
      rw [hl]
    refine Fin.ext ?_
    rw [prismClass_val, prismClass_val, hyc, hxi l]

theorem card_prism_automorphisms :
    Fintype.card {g : Equiv.Perm (Fin 6) //
      ∀ u v, triangularPrism.Adj (g u) (g v) ↔ triangularPrism.Adj u v} = 12 := by
  let f : Fin 12 → {g : Equiv.Perm (Fin 6) //
      ∀ u v, triangularPrism.Adj (g u) (g v) ↔ triangularPrism.Adj u v} :=
    fun i => ⟨prismAutPerm i, prismAut_adj i⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij => prismAut_injective i j ?_, fun g => ?_⟩
    · have h := congrArg (fun g => ((g.1 : Equiv.Perm (Fin 6)) : Fin 6 → Fin 6)) hij
      exact h
    · obtain ⟨i, hi⟩ := exists_prismAut_eq g.2
      refine ⟨i, Subtype.ext (Equiv.ext fun u => ?_)⟩
      show prismAut i u = g.1 u
      rw [hi]
  rw [← Fintype.card_of_bijective hf, Fintype.card_fin]

theorem prism_class_sizes :
    (univ.filter fun i : Fin 84 => classCount i = 1).card = 2 ∧
    (univ.filter fun i : Fin 84 => classCount i = 2).card = 4 ∧
    (univ.filter fun i : Fin 84 => classCount i = 3).card = 6 ∧
    (univ.filter fun i : Fin 84 => classCount i = 4).card = 2 ∧
    (univ.filter fun i : Fin 84 => classCount i = 6).card = 26 ∧
    (univ.filter fun i : Fin 84 => classCount i = 12).card = 44 := by
  simp only [classCount_eq_classSize]
  decide +kernel

theorem cor_prism_orbits :
    (∀ x y : Fin 6 ↪ Fin 6, prismClass x = prismClass y ↔ ∃ g : Equiv.Perm (Fin 6),
      (∀ u v, triangularPrism.Adj (g u) (g v) ↔ triangularPrism.Adj u v) ∧
        (y : Fin 6 → Fin 6) = g ∘ x ∘ g.symm) ∧
    Fintype.card {g : Equiv.Perm (Fin 6) //
      ∀ u v, triangularPrism.Adj (g u) (g v) ↔ triangularPrism.Adj u v} = 12 ∧
    (univ.filter fun i : Fin 84 => classCount i = 1).card = 2 ∧
    (univ.filter fun i : Fin 84 => classCount i = 2).card = 4 ∧
    (univ.filter fun i : Fin 84 => classCount i = 3).card = 6 ∧
    (univ.filter fun i : Fin 84 => classCount i = 4).card = 2 ∧
    (univ.filter fun i : Fin 84 => classCount i = 6).card = 26 ∧
    (univ.filter fun i : Fin 84 => classCount i = 12).card = 44 :=
  ⟨prismClass_eq_iff, card_prism_automorphisms, prism_class_sizes⟩

end

end P0049
