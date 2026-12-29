module

public import P0055.Theorems

public section

namespace P0055

open Finset B0055 B0055.Statements

theorem cor_topForm {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {D : ℕ} (hD : 1 ≤ D) {P : V → UnitAddCircle} (hP : IsNonclassicalPoly D P) :
    (∀ (h : Fin D → V) (x : V), cubeDiff P h x = toCircle p (topForm p P D h)) ∧
      IsMultilinearOn univ (topForm p P D) ∧
      ∀ (σ : Equiv.Perm (Fin D)) (h : Fin D → V), topForm p P D (h ∘ σ) = topForm p P D h :=
  ⟨fun h x => (toCircle_topForm hP hD h x).symm, isMultilinearOn_topForm hP hD,
    fun σ h => isSymmetricOn_of_toCircle (fun h x => (toCircle_topForm hP hD h x).symm) σ
      (fun i hi => absurd (mem_univ i) hi) h⟩

theorem cor_space : ∃ C : ℕ, ∀ d : ℕ, d ≤ 4 → ∀ (p : ℕ) [Fact p.Prime] (V : Type)
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] (R : ℕ)
    (P : V → UnitAddCircle) (T : (Fin (d + 1) → V) → ZMod p), IsNonclassicalPoly (d + 1) P →
    (∃ s ≤ R, PartitionRankLE T s) → (∀ h x, cubeDiff P h x = toCircle p (T h)) →
    ∃ (m : ℕ) (Q : Fin m → V → UnitAddCircle) (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      m ≤ C * R + 1 ∧ (∀ i, IsNonclassicalPoly d (Q i)) ∧ ∀ x, P x = F fun i => Q i x := by
  obtain ⟨C, hC⟩ := thm_rank
  refine ⟨C, fun d hd p _ V _ _ _ R P T hP hT hPT => ?_⟩
  let e := (Module.finBasis (ZMod p) V).equivFun
  let P' : (Fin (Module.finrank (ZMod p) V) → ZMod p) → UnitAddCircle := fun y => P (e.symm y)
  let T' : (Fin (d + 1) → Fin (Module.finrank (ZMod p) V) → ZMod p) → ZMod p :=
    fun h => T fun i => e.symm (h i)
  have hc : ∀ {k : ℕ} (h : Fin k → Fin (Module.finrank (ZMod p) V) → ZMod p) x,
      cubeDiff P' h x = cubeDiff P (fun i => e.symm (h i)) (e.symm x) := fun h x =>
    B0055.cubeDiff_comp_hom e.symm.toLinearMap.toAddMonoidHom P h x
  have hP' : IsNonclassicalPoly (d + 1) P' := fun h x => (hc h x).trans (hP _ _)
  have hPT' : ∀ h x, cubeDiff P' h x = toCircle p (T' h) := fun h x => (hc h x).trans (hPT _ _)
  have hT' : ∃ s ≤ R, PartitionRankLE T' s := by
    obtain ⟨s, hs, A, a, b, hA, hTe⟩ := hT
    exact ⟨s, hs, A, fun j => (a j).compLinearMap fun _ => e.symm.toLinearMap,
      fun j => (b j).compLinearMap fun _ => e.symm.toLinearMap, hA, fun h => hTe _⟩
  obtain ⟨m, Q, F, hm, hQ, hPF⟩ := hC d hd p _ R P' T' Fact.out hP' hT' hPT'
  refine ⟨m, fun i y => Q i (e y), F, hm, fun i h x => ?_, fun x => ?_⟩
  · have hq : cubeDiff (fun y => Q i (e y)) h x = cubeDiff (Q i) (fun j => e (h j)) (e x) :=
      B0055.cubeDiff_comp_hom e.toLinearMap.toAddMonoidHom (Q i) h x
    exact hq.trans (hQ i _ _)
  · have := hPF (e x)
    simpa [P'] using this

theorem cor_intrinsic : ∃ C : ℕ, ∀ d : ℕ, d ≤ 4 → ∀ (p : ℕ) [Fact p.Prime] (V : Type)
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] (R : ℕ)
    (P : V → UnitAddCircle), IsNonclassicalPoly (d + 1) P →
    (∃ s ≤ R, PartitionRankLE (topForm p P (d + 1)) s) →
    ∃ (m : ℕ) (Q : Fin m → V → UnitAddCircle) (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      m ≤ C * R + 1 ∧ (∀ i, IsNonclassicalPoly d (Q i)) ∧ ∀ x, P x = F fun i => Q i x := by
  obtain ⟨C, hC⟩ := cor_space
  exact ⟨C, fun d hd p _ V _ _ _ R P hP hT =>
    hC d hd p V R P _ hP hT (cor_topForm (by omega) hP).1⟩

theorem cor_binary : ∃ C : ℕ, ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (R : ℕ) (P : V → UnitAddCircle), IsNonclassicalPoly 5 P →
    (∃ s ≤ R, PartitionRankLE (topForm 2 P 5) s) →
    ∃ (m : ℕ) (Q : Fin m → V → UnitAddCircle) (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      m ≤ C * R + 1 ∧ (∀ i, IsNonclassicalPoly 4 (Q i)) ∧ ∀ x, P x = F fun i => Q i x := by
  obtain ⟨C, hC⟩ := cor_intrinsic
  exact ⟨C, fun V _ _ _ R P hP hT => hC 4 le_rfl 2 V R P hP hT⟩

end P0055
