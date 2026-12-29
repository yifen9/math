import B0017.Verify

namespace P0006

open B0017.Statements B0017.Threshold Finset

theorem up_add : ∀ u v : V, up (u + v) = up u + up v := by decide +kernel

theorem lem_digits {E : Type} [AddCommGroup E] :
    (∀ y y' : W, low (y + y') = low y + low y') ∧
    (∀ y y' : W, high (y + y') = high y + high y' + carry (low y) (low y')) ∧
    (∀ (y : W) (v : V), high (y + up v) = high y + v) ∧ (∀ v, low (up v) = 0) ∧
    (∀ y, up (low y) = y + y) ∧ (∀ u v, up (u + v) = up u + up v) ∧
    Function.Bijective (fun y : W => (low y, high y)) ∧
    (∀ x x' : W × E, proj (x + x') = proj x + proj x') ∧ Function.Surjective (proj (E := E)) :=
  ⟨low_add, high_add, high_up, low_up, double, up_add, by
    rw [show (fun y : W => (low y, high y)) = chart 6 from
      funext (show ∀ y : W, (low y, high y) = chart 6 y by decide +kernel)]
    exact chart_bijective 6, fun x x' => map_add proj x x', proj_onto⟩

theorem lem_chart {E : Type} [AddCommGroup E] (i : Label) :
    Function.Bijective (chart i) ∧ chart i 0 = 0 ∧
    (∀ y y' : W, chart i (y + y' + up (defect i (low y) (low y'))) = chart i y + chart i y') ∧
    ∀ x x' : W × E, code E i (x + x' + lift E (defect i (proj x) (proj x'))) =
      code E i x + code E i x' :=
  ⟨chart_bijective i, (show ∀ j, chart j 0 = 0 by decide +kernel) i, chart_add i, coded_sum i⟩

theorem lem_defect : ∀ (i : Label) (u v : V),
    (¬ InPair u v (defect i u v) ↔ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ ∀ x, InPair u v x ↔ ortho i x) ∧
    (¬ InPair u v (defect i u v) → ¬ ortho i (defect i u v)) := by
  decide +kernel

def adjustSum (i j : Label) : V := ∑ x ∈ univ.filter (ortho j), adjust i x

def defectTable : Finset (Label × Label × V × Bool) :=
  {(0, 0, vec 1, false), (0, 5, vec 1, true), (0, 6, vec 1, false),
    (1, 1, vec 2, false), (1, 4, vec 2, true), (1, 6, vec 2, false),
    (2, 0, vec 2, true), (2, 2, vec 2, false), (2, 4, vec 2, true), (2, 5, vec 0, true),
    (2, 6, vec 2, false),
    (3, 2, vec 4, true), (3, 3, vec 4, false), (3, 6, vec 4, false),
    (4, 0, vec 2, true), (4, 2, vec 3, true), (4, 4, vec 3, false), (4, 5, vec 1, true),
    (4, 6, vec 2, false),
    (5, 0, vec 2, true), (5, 5, vec 2, false), (5, 6, vec 2, false)}

set_option synthInstance.maxSize 512 in
theorem defect_table :
    (∀ i j : Label, (∃ x, ortho j x ∧ adjust i x ≠ 0) ↔ ∃ a b, (i, j, a, b) ∈ defectTable) ∧
    (∀ i j a b, (i, j, a, b) ∈ defectTable → adjustSum i j = a ∧ (ortho j a ↔ b = true)) ∧
    (∀ (j : Label) (u v : V), ortho j u → ortho j v → u ≠ 0 → v ≠ 0 → u ≠ v →
      (¬ ortho j (carry u v) ↔ j = 6)) ∧
    (∀ (i j : Label) (u v : V), ortho j u → ortho j v → u ≠ 0 → v ≠ 0 → u ≠ v →
      (¬ ortho j (defect i u v) ↔ (j = 6 ↔ ortho j (adjustSum i j)))) ∧
    ∀ i j : Label, (j = 6 ↔ ortho j (adjustSum i j)) ↔ j = i :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem chart_pair (i : Label) (y y' : W) (h : ¬ ∀ x, InPair (low y) (low y') x ↔ ortho i x) :
    ∃ a b : ℕ, chart i (y + y' + 2 • (a • y + b • y')) = chart i y + chart i y' := by
  have inside : InPair (low y) (low y') (defect i (low y) (low y')) := by
    by_contra out
    exact h ((lem_defect i _ _).1.mp out).2.2.2
  rcases inside with e | e | e | e
  · refine ⟨0, 0, ?_⟩
    rw [← chart_add, e, zero_nsmul, zero_nsmul, add_zero, nsmul_zero,
      show up 0 = 0 by decide]
  · refine ⟨1, 0, ?_⟩
    rw [← chart_add, e, double, one_nsmul, zero_nsmul, add_zero, two_nsmul]
  · refine ⟨0, 1, ?_⟩
    rw [← chart_add, e, double, one_nsmul, zero_nsmul, zero_add, two_nsmul]
  · refine ⟨1, 1, ?_⟩
    rw [← chart_add, e, up_add, double, double, one_nsmul, one_nsmul, two_nsmul]
    congr 1
    abel

theorem binary_space {E : Type} [AddCommGroup E] (hE : ∀ t : E, t + t = 0) :
    Nonempty (Module (ZMod 2) ((V × V) × E)) ∧ Subsingleton (Module (ZMod 2) ((V × V) × E)) ∧
    ∀ [Module (ZMod 2) ((V × V) × E)] (H : AddSubgroup ((V × V) × E)),
      ∃ U : Submodule (ZMod 2) ((V × V) × E), U.toAddSubgroup = H :=
  ⟨⟨AddCommGroup.zmodModule fun x => by
      rw [two_smul]; exact Prod.ext (Prod.ext (twice _) (twice _)) (hE _)⟩, inferInstance,
    fun H => ⟨AddSubgroup.toZModSubmodule 2 H, AddSubgroup.ext fun _ => Iff.rfl⟩⟩

theorem cor_recode {I E : Type} [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0)
    {H : I → AddSubgroup (W × E)} (U : I → AddSubgroup ((V × V) × E))
    (card : ∀ s : Finset I, Nat.card ↥(s.inf H) = Nat.card ↥(s.inf U)) :
    profile 2 H = profile 2 U ∧ IsProfile 2 (profile 2 H) := by
  have top := card ∅
  rw [inf_empty, inf_empty, AddSubgroup.card_top, AddSubgroup.card_top] at top
  refine ⟨funext fun s => ?_, binary_of_counts hE U card⟩
  rw [profile, profile, card, top]

def cubeSplit (E : Type) [AddCommGroup E] : W × E ≃+ ((Fin 4 × Fin 4) × E) × Fin 4 where
  toFun x := (((x.1.1, x.1.2.1), x.2), x.1.2.2)
  invFun y := ((y.1.1.1, y.1.1.2, y.2), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem profile_comap_equiv {I G G' : Type} [AddCommGroup G] [AddCommGroup G'] (p : ℕ)
    (e : G ≃+ G') (K : I → AddSubgroup G') :
    profile p (fun i => (K i).comap e.toAddMonoidHom) = profile p K := by
  funext s
  have meet : s.inf (fun i => (K i).comap e.toAddMonoidHom) =
      (s.inf K).comap e.toAddMonoidHom := by
    ext x
    simp only [mem_meet, AddSubgroup.mem_comap]
  have sub : Nat.card ↥((s.inf K).comap e.toAddMonoidHom) = Nat.card ↥(s.inf K) :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun _ => Iff.rfl)
  rw [profile, profile, meet, sub, Nat.card_congr e.toEquiv]

theorem two_factor_profile {I E : Type} [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0)
    (H : I → AddSubgroup ((Fin 4 × Fin 4) × E)) : IsProfile 2 (profile 2 H) := by
  have absent : ¬ Hits fun i => ((H i).prod (⊤ : AddSubgroup (Fin 4))).comap
      (cubeSplit E).toAddMonoidHom := by
    intro hit
    obtain ⟨j, hj⟩ := hit 3
    have mem : ((0, 0, 1) : V) ∈ plane 3 := by
      rw [← hj, SetLike.mem_coe]
      exact AddSubgroup.mem_map.mpr ⟨(((0 : Fin 4), (0 : Fin 4), (1 : Fin 4)), (0 : E)),
        AddSubgroup.mem_comap.mpr
          (AddSubgroup.mem_prod.mpr ⟨(H j).zero_mem, AddSubgroup.mem_top _⟩), rfl⟩
    exact (show ¬ ortho 3 ((0, 0, 1) : V) by decide) mem
  have eq : profile 2 (fun i => ((H i).prod (⊤ : AddSubgroup (Fin 4))).comap
      (cubeSplit E).toAddMonoidHom) = profile 2 H :=
    (profile_comap_equiv 2 (cubeSplit E) fun i => (H i).prod ⊤).trans (padded_profile (Fin 4) H)
  rw [← eq]
  exact recoding_profile (missing hE absent)

theorem recoding_not_hom (E : Type) [AddCommGroup E] (hE : ∀ t : E, t + t = 0)
    (f : Cube × E ≃ (Bits3 × Bits3) × E) : ¬ ∀ x y, f (x + y) = f x + f y := by
  intro hom
  have two (z : (Bits3 × Bits3) × E) : z + z = 0 :=
    Prod.ext (Prod.ext (twice _) (twice _)) (hE _)
  have zero : f 0 = 0 := by simpa using (hom 0 0).trans (two (f 0))
  let x : Cube × E := ((1, 0, 0), 0)
  have eq : f (x + x) = f 0 := by rw [hom, two, zero]
  have h := congrArg (fun z : Cube × E => z.1.1) (f.injective eq)
  simp only [x, Prod.fst_add, Prod.fst_zero] at h
  exact absurd h (by decide)

theorem elementary_two (E : Type) [AddCommGroup E] [Finite E] (hE : ∀ t : E, t + t = 0) :
    ∃ r : ℕ, Nonempty (E ≃+ (Fin r → ZMod 2)) := by
  let _ : Module (ZMod 2) E := AddCommGroup.zmodModule fun x => by rw [two_smul]; exact hE x
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  exact ⟨_, ⟨(Module.finBasis (ZMod 2) E).equivFun.toAddEquiv⟩⟩

theorem planes_list :
    (fun i : Label => (univ.filter (ortho i)).image idx) =
      ![{0, 2, 4, 6}, {0, 1, 4, 5}, {0, 3, 4, 7}, {0, 1, 2, 3}, {0, 2, 5, 7}, {0, 1, 6, 7},
        {0, 3, 5, 6}] := by
  decide +kernel

end P0006
