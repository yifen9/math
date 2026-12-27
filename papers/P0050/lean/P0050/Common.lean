module

public import B0154

@[expose] public section

namespace P0050

open Finset Real Classical B0154

noncomputable section

variable {Ω T α β : Type} [Fintype Ω] {d : ℕ}

theorem restrictParity_eq_iff (K : Finset (Fin d)) (u u' : Fin d → ZMod 2) :
    restrictParity K u = restrictParity K u' ↔
      (∀ i, i ∉ K → u i = u' i) ∧ ∑ i ∈ K, u i = ∑ i ∈ K, u' i := by
  unfold restrictParity
  constructor
  · intro h
    refine ⟨fun i hi => ?_, congrArg Prod.snd h⟩
    have := congrFun (congrArg Prod.fst h) i
    simpa [hi] using this
  · rintro ⟨h1, h2⟩
    refine Prod.ext ?_ h2
    funext i
    by_cases hi : i ∈ K
    · simp [hi]
    · simp [hi, h1 i hi]

def extendOn (S : Finset (Fin d)) (g : {i // i ∈ S} → ZMod 2) (i : Fin d) : ZMod 2 :=
  if h : i ∈ S then g ⟨i, h⟩ else 0

def fibreElement (K : Finset (Fin d)) (z : Fin d) (u₀ : Fin d → ZMod 2)
    (g : {i // i ∈ K.erase z} → ZMod 2) (i : Fin d) : ZMod 2 :=
  if i ∈ K.erase z then extendOn (K.erase z) g i
  else if i = z then ∑ j ∈ K, u₀ j - ∑ j ∈ K.erase z, extendOn (K.erase z) g j else u₀ i

theorem extendOn_mem {S : Finset (Fin d)} (g : {i // i ∈ S} → ZMod 2) {i : Fin d} (hi : i ∈ S) :
    extendOn S g i = g ⟨i, hi⟩ := by
  rw [extendOn, dite_eq_left hi]

theorem card_fibre_restrictParity {K : Finset (Fin d)} {z : Fin d} (hz : z ∈ K)
    (u₀ : Fin d → ZMod 2) :
    (univ.filter fun u => restrictParity K u = restrictParity K u₀).card = 2 ^ (K.card - 1) := by
  have hzK : z ∉ K.erase z := fun h => (mem_erase.1 h).1 rfl
  have hsub : ∀ i, i ∈ K.erase z → i ∈ K := fun i hi => (mem_erase.1 hi).2
  have hsumK : ∀ v : Fin d → ZMod 2, ∑ i ∈ K, v i = v z + ∑ i ∈ K.erase z, v i :=
    fun v => (add_sum_erase K v hz).symm
  have hb1 : ∀ g i, i ∈ K.erase z → fibreElement K z u₀ g i = extendOn (K.erase z) g i :=
    fun g i hi => by rw [fibreElement, ite_eq_left hi]
  have hb2 : ∀ g, fibreElement K z u₀ g z =
      ∑ j ∈ K, u₀ j - ∑ j ∈ K.erase z, extendOn (K.erase z) g j := fun g => by
    rw [fibreElement, ite_eq_right hzK, ite_eq_left (rfl : z = z)]
  have hb3 : ∀ g i, i ∉ K → fibreElement K z u₀ g i = u₀ i := fun g i hi => by
    rw [fibreElement, ite_eq_right (fun h => hi (hsub i h)),
      ite_eq_right (fun (h : i = z) => hi (h ▸ hz))]
  have hmem : ∀ g, restrictParity K (fibreElement K z u₀ g) = restrictParity K u₀ := by
    intro g
    refine (restrictParity_eq_iff K _ _).2 ⟨fun i hi => hb3 g i hi, ?_⟩
    have hs : ∑ i ∈ K.erase z, fibreElement K z u₀ g i =
        ∑ i ∈ K.erase z, extendOn (K.erase z) g i := sum_congr rfl fun i hi => hb1 g i hi
    linear_combination hsumK (fibreElement K z u₀ g) + hb2 g + hs
  have hleft : ∀ u : {u : Fin d → ZMod 2 // restrictParity K u = restrictParity K u₀},
      fibreElement K z u₀ (fun j => u.1 j.1) = u.1 := by
    intro u
    obtain ⟨hout, hsum⟩ := (restrictParity_eq_iff K _ _).1 u.2
    have hext : ∀ j, j ∈ K.erase z → extendOn (K.erase z) (fun j => u.1 j.1) j = u.1 j :=
      fun j hj => extendOn_mem _ hj
    funext i
    by_cases hi : i ∈ K.erase z
    · rw [hb1 _ i hi, hext i hi]
    · by_cases hiz : i = z
      · have hse : ∑ j ∈ K.erase z, extendOn (K.erase z) (fun j => u.1 j.1) j =
            ∑ j ∈ K.erase z, u.1 j := sum_congr rfl fun j hj => hext j hj
        rw [hiz, hb2]
        linear_combination -hse - hsum + hsumK u.1
      · have hiK : i ∉ K := fun h => hi (mem_erase.2 ⟨hiz, h⟩)
        rw [hb3 _ i hiK, hout i hiK]
  have hright : ∀ g : {i // i ∈ K.erase z} → ZMod 2,
      (fun j : {i // i ∈ K.erase z} => fibreElement K z u₀ g j.1) = g := by
    intro g
    funext j
    show fibreElement K z u₀ g j.1 = g j
    rw [hb1 g j.1 j.2, extendOn_mem g j.2]
  have e : {u : Fin d → ZMod 2 // restrictParity K u = restrictParity K u₀} ≃
      ({i // i ∈ K.erase z} → ZMod 2) :=
    { toFun := fun u j => u.1 j.1
      invFun := fun g => ⟨fibreElement K z u₀ g, hmem g⟩
      left_inv := fun u => Subtype.ext (hleft u)
      right_inv := fun g => hright g }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, ZMod.card,
    Fintype.card_coe, card_erase_of_mem hz]

theorem law_pair_restrictParity {μ : Ω → ℝ} {W : Ω → T} {U : Ω → (Fin d → ZMod 2)}
    (h : ∀ F : (Fin d → ZMod 2) → T → ℝ,
      ∑ ω, μ ω * F (U ω) (W ω) = ∑ ω, μ ω * ((∑ u, F u (W ω)) / 2 ^ d))
    (K : T → Finset (Fin d)) (w : T) (s : (Fin d → ZMod 2) × ZMod 2) :
    law μ (fun ω => (W ω, restrictParity (K (W ω)) (U ω))) (w, s) =
      law μ W w * ((univ.filter fun u => restrictParity (K w) u = s).card : ℝ) / 2 ^ d := by
  have e := h (fun u w' => if (w', restrictParity (K w') u) = (w, s) then (1 : ℝ) else 0)
  have hc : ∑ u, (if (w, restrictParity (K w) u) = (w, s) then (1 : ℝ) else 0) =
      ((univ.filter fun u => restrictParity (K w) u = s).card : ℝ) := by
    rw [← sum_boole]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : restrictParity (K w) u = s
    · rw [ite_eq_left (show (w, restrictParity (K w) u) = (w, s) by rw [hu]), ite_eq_left hu]
    · rw [ite_eq_right (fun h' => hu (Prod.mk.inj h').2), ite_eq_right hu]
  rw [law_eq_sum_ite, law_eq_sum_ite, sum_mul, sum_div]
  calc _ = ∑ ω, μ ω * ((∑ u, if (W ω, restrictParity (K (W ω)) u) = (w, s) then (1 : ℝ) else 0)
        / 2 ^ d) := by convert e
    _ = _ := by
      refine sum_congr rfl fun ω _ => ?_
      by_cases hw : W ω = w
      · rw [ite_eq_left hw, hw, hc]
        ring
      · have h0 : ∑ u, (if (W ω, restrictParity (K (W ω)) u) = (w, s) then (1 : ℝ) else 0) = 0 :=
          sum_eq_zero fun u _ => ite_eq_right fun h' => hw (Prod.mk.inj h').1
        rw [ite_eq_right hw, h0]
        ring

theorem entropy_pair_restrictParity {μ : Ω → ℝ} (hμ : IsLaw μ) {W : Ω → T}
    {U : Ω → (Fin d → ZMod 2)}
    (h : ∀ F : (Fin d → ZMod 2) → T → ℝ,
      ∑ ω, μ ω * F (U ω) (W ω) = ∑ ω, μ ω * ((∑ u, F u (W ω)) / 2 ^ d))
    (K : T → Finset (Fin d)) (hK : ∀ ω, 0 < μ ω → (K (W ω)).Nonempty) :
    entropy μ (fun ω => (W ω, restrictParity (K (W ω)) (U ω))) =
      entropy μ W + ∑ ω, μ ω * (((d : ℝ) + 1 - (K (W ω)).card) * log 2) := by
  rw [entropy_eq hμ.1, entropy_eq hμ.1, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hμ.1 ω).eq_or_lt with h0 | h0
  · rw [← h0]
    ring
  · obtain ⟨z, hz⟩ := hK ω h0
    have hc : 1 ≤ (K (W ω)).card := card_pos.2 ⟨z, hz⟩
    have hL := law_pos hμ.1 W h0
    rw [law_pair_restrictParity h K (W ω), card_fibre_restrictParity hz (U ω), Nat.cast_pow,
      Nat.cast_ofNat]
    have h2 : (0 : ℝ) < 2 ^ ((K (W ω)).card - 1) := by positivity
    rw [log_div (mul_pos hL h2).ne' (by positivity), log_mul hL.ne' h2.ne', log_pow, log_pow,
      Nat.cast_sub hc, Nat.cast_one]
    ring

theorem restrictParity_inter_iff (P Q : Finset (Fin d)) (u u' : Fin d → ZMod 2) :
    (restrictParity P u = restrictParity P u' ∧ restrictParity Q u = restrictParity Q u') ↔
      restrictParity (P ∩ Q) u = restrictParity (P ∩ Q) u' := by
  rw [restrictParity_eq_iff, restrictParity_eq_iff, restrictParity_eq_iff]
  have hP : ∑ i ∈ P \ (P ∩ Q), u i + ∑ i ∈ P ∩ Q, u i = ∑ i ∈ P, u i :=
    sum_sdiff inter_subset_left
  have hP' : ∑ i ∈ P \ (P ∩ Q), u' i + ∑ i ∈ P ∩ Q, u' i = ∑ i ∈ P, u' i :=
    sum_sdiff inter_subset_left
  have hQ : ∑ i ∈ Q \ (P ∩ Q), u i + ∑ i ∈ P ∩ Q, u i = ∑ i ∈ Q, u i :=
    sum_sdiff inter_subset_right
  have hQ' : ∑ i ∈ Q \ (P ∩ Q), u' i + ∑ i ∈ P ∩ Q, u' i = ∑ i ∈ Q, u' i :=
    sum_sdiff inter_subset_right
  have hdP : ∀ i, i ∈ P \ (P ∩ Q) → i ∉ P ∩ Q := fun i hi => (mem_sdiff.1 hi).2
  have hdQ : ∀ i, i ∈ Q \ (P ∩ Q) → i ∉ P ∩ Q := fun i hi => (mem_sdiff.1 hi).2
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, -⟩
    have hout : ∀ i, i ∉ P ∩ Q → u i = u' i := fun i hi => by
      by_cases hiP : i ∈ P
      · exact h3 i fun hiQ => hi (mem_inter.2 ⟨hiP, hiQ⟩)
      · exact h1 i hiP
    have hd : ∑ i ∈ P \ (P ∩ Q), u i = ∑ i ∈ P \ (P ∩ Q), u' i :=
      sum_congr rfl fun i hi => hout i (hdP i hi)
    refine ⟨hout, ?_⟩
    linear_combination hP - hP' + h2 - hd
  · rintro ⟨h1, h2⟩
    have hdp : ∑ i ∈ P \ (P ∩ Q), u i = ∑ i ∈ P \ (P ∩ Q), u' i :=
      sum_congr rfl fun i hi => h1 i (hdP i hi)
    have hdq : ∑ i ∈ Q \ (P ∩ Q), u i = ∑ i ∈ Q \ (P ∩ Q), u' i :=
      sum_congr rfl fun i hi => h1 i (hdQ i hi)
    refine ⟨⟨fun i hi => h1 i fun h => hi (mem_inter.1 h).1, ?_⟩,
      fun i hi => h1 i fun h => hi (mem_inter.1 h).2, ?_⟩
    · linear_combination hP' - hP + hdp + h2
    · linear_combination hQ' - hQ + hdq + h2

omit [Fintype Ω] in
theorem withParity_pair_iff (X : Ω → α) (Y : Ω → β) (U : Ω → (Fin d → ZMod 2))
    (P : α → Finset (Fin d)) (Q : β → Finset (Fin d)) (ω ω' : Ω) :
    (withParity X P U ω, withParity Y Q U ω) = (withParity X P U ω', withParity Y Q U ω') ↔
      ((X ω, Y ω), restrictParity (P (X ω) ∩ Q (Y ω)) (U ω)) =
        ((X ω', Y ω'), restrictParity (P (X ω') ∩ Q (Y ω')) (U ω')) := by
  simp only [withParity, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, ha⟩, hy, hb⟩
    rw [hx] at ha
    rw [hy] at hb
    refine ⟨⟨hx, hy⟩, ?_⟩
    rw [hx, hy]
    exact (restrictParity_inter_iff _ _ _ _).1 ⟨ha, hb⟩
  · rintro ⟨⟨hx, hy⟩, h⟩
    rw [hx, hy] at h
    obtain ⟨ha, hb⟩ := (restrictParity_inter_iff _ _ _ _).2 h
    refine ⟨⟨hx, ?_⟩, hy, ?_⟩
    · rw [hx]
      exact ha
    · rw [hy]
      exact hb

set_option maxHeartbeats 1000000 in
theorem cor_common_colours {μ : Ω → ℝ} {X : Ω → α} {Y : Ω → β} {Z : Ω → Fin d}
    {U : Ω → (Fin d → ZMod 2)} {P : α → Finset (Fin d)} {Q : β → Finset (Fin d)}
    (hμ : IsLaw μ) (hU : IsUniformIndep μ U (fun ω => (X ω, Y ω, Z ω)))
    (hPQ : ∀ ω, 0 < μ ω → Z ω ∈ P (X ω) ∩ Q (Y ω)) :
    mutualInfo μ U (addUnitVector U Z) = d * log 2 - entropy μ Z ∧
    condMutualInfo μ U (withParity X P U) (addUnitVector U Z) = mutualInfo μ X Z ∧
    condMutualInfo μ (addUnitVector U Z) (withParity X P U) U = mutualInfo μ X Z ∧
    condMutualInfo μ U (withParity Y Q U) (addUnitVector U Z) = mutualInfo μ Y Z ∧
    condMutualInfo μ (addUnitVector U Z) (withParity Y Q U) U = mutualInfo μ Y Z ∧
    ingletonDeficit μ U (addUnitVector U Z) (withParity X P U) (withParity Y Q U) =
      entropy μ Z - mutualInfo μ X Z - mutualInfo μ Y Z - mutualInfo μ X Y -
        ((∑ ω, μ ω * ((P (X ω) ∩ Q (Y ω)).card : ℝ)) - 1) * log 2 := by
  set V := addUnitVector U Z with hV
  set A := withParity X P U
  set B := withParity Y Q U
  have hs := hU.sum_eq hμ.1
  have hsV : ∀ F : (Fin d → ZMod 2) → α × β × Fin d → ℝ,
      ∑ ω, μ ω * F (V ω) (X ω, Y ω, Z ω) =
        ∑ ω, μ ω * ((∑ u, F u (X ω, Y ω, Z ω)) / 2 ^ d) :=
    fun F => sum_eq_of_add hs (fun w => Pi.single w.2.2 1) F
  have uU : ∀ {T : Type} (g : Ω → T) (φ : α × β × Fin d → T),
      (∀ ω, g ω = φ (X ω, Y ω, Z ω)) → IsUniformIndep μ U g := fun g φ hg => by
    rw [show g = fun ω => φ (X ω, Y ω, Z ω) from funext hg]
    exact isUniformIndep_of_sum_eq hs φ
  have uV : ∀ {T : Type} (g : Ω → T) (φ : α × β × Fin d → T),
      (∀ ω, g ω = φ (X ω, Y ω, Z ω)) → IsUniformIndep μ V g := fun g φ hg => by
    rw [show g = fun ω => φ (X ω, Y ω, Z ω) from funext hg]
    exact isUniformIndep_of_sum_eq hsV φ
  have hHU : entropy μ U = d * log 2 := entropy_of_isUniformIndep hμ hs
  have hHV : entropy μ V = d * log 2 := entropy_of_isUniformIndep hμ hsV
  have hUV : ∀ ω, U ω = V ω + Pi.single (Z ω) 1 := fun ω => by
    simp only [hV, addUnitVector, add_assoc, single_add_single, add_zero]
  have hVinj : ∀ ω ω', U ω = U ω' → V ω = V ω' → Z ω = Z ω' := fun ω ω' h1 h2 => by
    simp only [hV, addUnitVector, h1, add_right_inj] at h2
    exact single_inj h2
  have hrpX : ∀ ω, 0 < μ ω → restrictParity (P (X ω)) (U ω) =
      ((restrictParity (P (X ω)) (V ω)).1, (restrictParity (P (X ω)) (V ω)).2 + 1) :=
    fun ω hω => by rw [hUV ω, restrictParity_add_single (mem_inter.1 (hPQ ω hω)).1]
  have hrpY : ∀ ω, 0 < μ ω → restrictParity (Q (Y ω)) (U ω) =
      ((restrictParity (Q (Y ω)) (V ω)).1, (restrictParity (Q (Y ω)) (V ω)).2 + 1) :=
    fun ω hω => by rw [hUV ω, restrictParity_add_single (mem_inter.1 (hPQ ω hω)).2]
  have uZ := uU Z (fun w => w.2.2) fun _ => rfl
  have uX := uU X (fun w => w.1) fun _ => rfl
  have uY := uU Y (fun w => w.2.1) fun _ => rfl
  have uXZ := uU (fun ω => (X ω, Z ω)) (fun w => (w.1, w.2.2)) fun _ => rfl
  have uYZ := uU (fun ω => (Y ω, Z ω)) (fun w => (w.2.1, w.2.2)) fun _ => rfl
  have uXY := uU (fun ω => (X ω, Y ω)) (fun w => (w.1, w.2.1)) fun _ => rfl
  have vX := uV X (fun w => w.1) fun _ => rfl
  have vY := uV Y (fun w => w.2.1) fun _ => rfl
  have e1 : entropy μ (fun ω => (U ω, V ω)) = d * log 2 + entropy μ Z :=
    entropy_eq_of_isUniformIndep hμ uZ fun ω ω' _ _ => by
      rw [Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1, hVinj ω ω' h.1 h.2⟩, fun h => ⟨h.1, by
        simp only [hV, addUnitVector, h.1, h.2]⟩⟩
  have e2 : entropy μ (fun ω => (V ω, U ω)) = d * log 2 + entropy μ Z :=
    entropy_eq_of_isUniformIndep hμ uZ fun ω ω' _ _ => by
      rw [Prod.mk.injEq]
      exact ⟨fun h => ⟨h.2, hVinj ω ω' h.2 h.1⟩, fun h => ⟨by
        simp only [hV, addUnitVector, h.1, h.2], h.1⟩⟩
  have e3 : ∀ {γ : Type} (W : Ω → γ) (R : γ → Finset (Fin d)),
      IsUniformIndep μ U W →
      entropy μ (fun ω => (U ω, withParity W R U ω)) = d * log 2 + entropy μ W ∧
      entropy μ (fun ω => (withParity W R U ω, U ω)) = d * log 2 + entropy μ W :=
    fun W R hW => ⟨entropy_eq_of_isUniformIndep hμ hW fun ω ω' _ _ => by
      simp only [withParity, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by rw [h.1, h.2]⟩⟩,
      entropy_eq_of_isUniformIndep hμ hW fun ω ω' _ _ => by
      simp only [withParity, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, by rw [h.1, h.2]⟩, h.1⟩⟩⟩
  have e4 : ∀ {γ : Type} (W : Ω → γ) (R : γ → Finset (Fin d)),
      IsUniformIndep μ V W →
      (∀ ω, 0 < μ ω → restrictParity (R (W ω)) (U ω) =
        ((restrictParity (R (W ω)) (V ω)).1, (restrictParity (R (W ω)) (V ω)).2 + 1)) →
      entropy μ (fun ω => (V ω, withParity W R U ω)) = d * log 2 + entropy μ W ∧
      entropy μ (fun ω => (withParity W R U ω, V ω)) = d * log 2 + entropy μ W :=
    fun W R hW hr => ⟨entropy_eq_of_isUniformIndep hμ hW fun ω ω' h1 h2 => by
      simp only [withParity, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by rw [hr ω h1, hr ω' h2, h.1, h.2]⟩⟩,
      entropy_eq_of_isUniformIndep hμ hW fun ω ω' h1 h2 => by
      simp only [withParity, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, by rw [hr ω h1, hr ω' h2, h.1, h.2]⟩,
        h.1⟩⟩⟩
  have e5 : ∀ {γ : Type} (W : Ω → γ) (R : γ → Finset (Fin d)),
      IsUniformIndep μ U (fun ω => (W ω, Z ω)) →
      entropy μ (fun ω => (U ω, V ω, withParity W R U ω)) =
        d * log 2 + entropy μ (fun ω => (W ω, Z ω)) ∧
      entropy μ (fun ω => (U ω, withParity W R U ω, V ω)) =
        d * log 2 + entropy μ (fun ω => (W ω, Z ω)) ∧
      entropy μ (fun ω => (V ω, withParity W R U ω, U ω)) =
        d * log 2 + entropy μ (fun ω => (W ω, Z ω)) :=
    fun W R hW => ⟨entropy_eq_of_isUniformIndep hμ hW fun ω ω' _ _ => by
      simp only [withParity, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1, h.2.2.1, hVinj ω ω' h.1 h.2.1⟩,
        fun h => ⟨h.1, by simp only [hV, addUnitVector, h.1, h.2.2], h.2.1, by rw [h.1, h.2.1]⟩⟩,
      entropy_eq_of_isUniformIndep hμ hW fun ω ω' _ _ => by
      simp only [withParity, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1, h.2.1.1, hVinj ω ω' h.1 h.2.2⟩,
        fun h => ⟨h.1, ⟨h.2.1, by rw [h.1, h.2.1]⟩, by simp only [hV, addUnitVector, h.1, h.2.2]⟩⟩,
      entropy_eq_of_isUniformIndep hμ hW fun ω ω' _ _ => by
      simp only [withParity, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.2.2, h.2.1.1, hVinj ω ω' h.2.2 h.1⟩,
        fun h => ⟨by simp only [hV, addUnitVector, h.1, h.2.2], ⟨h.2.1, by rw [h.1, h.2.1]⟩,
          h.1⟩⟩⟩
  have hK : ∀ ω, 0 < μ ω → ((fun w : α × β => P w.1 ∩ Q w.2) (X ω, Y ω)).Nonempty :=
    fun ω hω => ⟨Z ω, hPQ ω hω⟩
  have e6 : entropy μ (fun ω => (A ω, B ω)) = entropy μ (fun ω => (X ω, Y ω)) +
      ∑ ω, μ ω * (((d : ℝ) + 1 - (P (X ω) ∩ Q (Y ω)).card) * log 2) := by
    calc entropy μ (fun ω => (A ω, B ω)) = entropy μ (fun ω => ((X ω, Y ω),
          restrictParity (P (X ω) ∩ Q (Y ω)) (U ω))) :=
          entropy_congr hμ.1 fun ω ω' _ _ => withParity_pair_iff X Y U P Q ω ω'
      _ = _ := entropy_pair_restrictParity hμ (uXY.sum_eq hμ.1)
          (fun w : α × β => P w.1 ∩ Q w.2) hK
  have hsum : ∑ ω, μ ω * (((d : ℝ) + 1 - (P (X ω) ∩ Q (Y ω)).card) * log 2) =
      ((d : ℝ) + 1) * log 2 - (∑ ω, μ ω * ((P (X ω) ∩ Q (Y ω)).card : ℝ)) * log 2 := by
    have h1 : ∀ ω, μ ω * (((d : ℝ) + 1 - (P (X ω) ∩ Q (Y ω)).card) * log 2) =
        ((d : ℝ) + 1) * log 2 * μ ω - μ ω * ((P (X ω) ∩ Q (Y ω)).card : ℝ) * log 2 :=
      fun ω => by ring
    rw [sum_congr rfl fun ω _ => h1 ω, sum_sub_distrib, ← mul_sum, hμ.2, ← sum_mul]
    ring
  obtain ⟨eUAX, eAUX⟩ := e3 X P uX
  obtain ⟨eUBY, eBUY⟩ := e3 Y Q uY
  obtain ⟨eVAX, eAVX⟩ := e4 X P vX hrpX
  obtain ⟨eVBY, eBVY⟩ := e4 Y Q vY hrpY
  obtain ⟨eUVA, eUAV, eVAU⟩ := e5 X P uXZ
  obtain ⟨eUVB, eUBV, eVBU⟩ := e5 Y Q uYZ
  simp only [mutualInfo, condMutualInfo, ingletonDeficit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end

end P0050
