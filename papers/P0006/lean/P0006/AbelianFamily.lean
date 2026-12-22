import P0006.Theorems
import P0006.Scores
import B0045.Verify

namespace P0006

open B0017 B0017.Statements Finset
open B0045.Statements (rankDefect finsetRankDefect kernelFamily)

abbrev Labels (I : Type) := I ⊕ I ⊕ Fin 2

theorem profile_eq_profile : @B0045.Statements.profile = @B0017.Statements.profile := rfl

theorem nsmulRange_nsmulKernel_eq (M : Type*) [AddCommGroup M] (k : ℕ) :
    B0045.Statements.nsmulRange (M := M) k = nsmulRange k ∧
      B0045.Statements.nsmulKernel (M := M) k = nsmulKernel k :=
  ⟨rfl, rfl⟩

theorem thm_abelian_family :
    (∀ (M I : Type) [AddCommGroup M] [Finite M] [Fintype I] [DecidableEq I] (k : ℕ),
      Fintype.card I = k + 1 → ∀ a l : I, a ≠ l →
        finsetRankDefect (profile 2 (kernelFamily (M := M) k a l)) a l =
          Real.logb 2 (Nat.card ↥(nsmulRange (M := M) k ⊓ nsmulKernel k))) ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (k : ℕ), 2 ≤ k → Fintype.card I = k + 1 →
        ∀ a l : I, a ≠ l →
          finsetRankDefect (profile 2 (kernelFamily (M := ZMod (k ^ 2)) k a l)) a l =
            Real.logb 2 k ∧ 0 < Real.logb 2 k :=
  B0045.R0101

noncomputable def familyDefect (I : Type) [Fintype I] [DecidableEq I] (a l : I) :
    (Finset (Labels I) → ℝ) →ₗ[ℝ] ℝ where
  toFun g := finsetRankDefect g a l
  map_add' f g := by
    simp only [finsetRankDefect, rankDefect, Pi.add_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  map_smul' c g := by
    simp only [finsetRankDefect, rankDefect, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring

theorem familyDefect_apply (I : Type) [Fintype I] [DecidableEq I] (a l : I)
    (g : Finset (Labels I) → ℝ) : familyDefect I a l g = finsetRankDefect g a l :=
  rfl

theorem rankDefect_map {L L' I : Type*} [SemilatticeSup L] [OrderBot L] [SemilatticeSup L']
    [OrderBot L'] [Fintype I] [DecidableEq I] (φ : SupBotHom L L') (h : L' → ℝ) (A D : I → L)
    (G X : L) (a l : I) :
    rankDefect (h ∘ φ) A D G X a l = rankDefect h (φ ∘ A) (φ ∘ D) (φ G) (φ X) a l := by
  simp only [rankDefect, Function.comp_apply, map_sup, map_finset_sup]

theorem rankDefect_dim (K V I : Type) [DivisionRing K] [AddCommGroup V] [Module K V]
    [Fintype I] [DecidableEq I] (A D : I → Submodule K V) (G X : Submodule K V) (a l : I) :
    rankDefect dim A D G X a l =
      condDim G (X ⊔ A l) - (condDim G (X ⊔ A l ⊔ A a) + splitSlack X (others A l) (A l) +
        condDim X (⨆ i, D i) + triangleSlack G X (⨆ i, D i) +
        ∑ i, (mutualDim (A i) (others A i) + mutualDim G (others A i) +
          condDim (D i) (others A i) + condDim (D i) (G ⊔ A i) + condDim G (D i ⊔ A i))) := by
  have others_eq (i : I) : others A i = (univ.erase i).sup A := by
    apply le_antisymm
    · exact iSup₂_le fun j hj => Finset.le_sup (f := A) (mem_erase.mpr ⟨hj, mem_univ j⟩)
    · exact Finset.sup_le fun j hj => le_iSup₂_of_le j (mem_erase.mp hj).1 le_rfl
  simp only [others_eq]
  rw [← Finset.sup_univ_eq_iSup]
  rfl

theorem familyDefect_rank_nonpos {I : Type} [Fintype I] [DecidableEq I] {a l : I} (hal : a ≠ l)
    (r : Finset (Labels I) → ℝ) (hr : IsRankFunctionOn (Labels I) r) :
    familyDefect I a l r ≤ 0 := by
  obtain ⟨K, V, _, _, _, _, v, rfl⟩ := hr
  let φ : SupBotHom (Finset (Labels I)) (Submodule K V) :=
    { toFun := fun s => s.sup v
      map_sup' := fun _ _ => Finset.sup_union
      map_bot' := Finset.sup_empty }
  rw [familyDefect_apply]
  change rankDefect (dim ∘ φ) _ _ _ _ a l ≤ 0
  rw [rankDefect_map, rankDefect_dim, sub_nonpos]
  exact thm_family K V I (φ ∘ fun i => {Sum.inl i}) (φ ∘ fun i => {Sum.inr (Sum.inl i)})
    (φ {Sum.inr (Sum.inr 0)}) (φ {Sum.inr (Sum.inr 1)}) a l hal

theorem familyDefect_cone_nonpos {I : Type} [Fintype I] [DecidableEq I] {a l : I}
    (hal : a ≠ l) :
    closedConeOn (Labels I) (IsRankFunctionOn (Labels I)) ⊆ {r | familyDefect I a l r ≤ 0} :=
  cone_nonpos _ _ fun r hr => familyDefect_rank_nonpos hal r hr

theorem outside_of_defect_pos {I : Type} [Fintype I] [DecidableEq I] {a l : I} (hal : a ≠ l)
    {Γ : Type} [AddCommGroup Γ] [Finite Γ] (H : Labels I → AddSubgroup Γ)
    (pos : 0 < finsetRankDefect (profile 2 H) a l) :
    profile 2 H ∉ closedConeOn (Labels I) (IsRankFunctionOn (Labels I)) ∧
      profile 2 H ∉ closedConeOn (Labels I) (IsFiniteFieldProfileOn (Labels I)) ∧
      closedConeOn (Labels I) (IsFiniteFieldProfileOn (Labels I)) ⊂
        closedConeOn (Labels I) (IsAbelianProfileOn (Labels I)) := by
  have out : profile 2 H ∉ closedConeOn (Labels I) (IsRankFunctionOn (Labels I)) := fun h =>
    (not_le.mpr pos) (familyDefect_cone_nonpos hal h)
  have out' : profile 2 H ∉ closedConeOn (Labels I) (IsFiniteFieldProfileOn (Labels I)) :=
    fun h => out (finiteField_cone_subset_rank_cone _ h)
  have mem : profile 2 H ∈ closedConeOn (Labels I) (IsAbelianProfileOn (Labels I)) :=
    subset_closure ⟨1, fun _ => 1, fun _ => profile 2 H,
      fun _ => ⟨zero_le_one, Γ, inferInstance, inferInstance, H, rfl⟩, by simp⟩
  refine ⟨out, out', Set.ssubset_iff_subset_ne.mpr
    ⟨finiteField_cone_subset_abelian_cone _, fun e => out' ?_⟩⟩
  rw [e]
  exact mem

theorem cor_abelian_family (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) (hk : 2 ≤ k)
    (hc : Fintype.card I = k + 1) (a l : I) (hal : a ≠ l) :
    profile 2 (kernelFamily (M := ZMod (k ^ 2)) k a l) ∉
        closedConeOn (Labels I) (IsRankFunctionOn (Labels I)) ∧
      closedConeOn (Labels I) (IsFiniteFieldProfileOn (Labels I)) ⊂
        closedConeOn (Labels I) (IsAbelianProfileOn (Labels I)) := by
  have : NeZero (k ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  have v := thm_abelian_family.2 I k hk hc a l hal
  have o := outside_of_defect_pos hal (kernelFamily (M := ZMod (k ^ 2)) k a l)
    (by rw [v.1]; exact v.2)
  exact ⟨o.1, o.2.2⟩

theorem familyTwo_eq (h : Subsets → ℝ) :
    familyTwo h = rankDefect h ![{0}, {1}, {2}] ![{5}, {4}, {3}] {6} {7} (0 : Fin 3) 2 :=
  rfl

end P0006
