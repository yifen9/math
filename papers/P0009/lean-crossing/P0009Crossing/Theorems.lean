module

public import B0036

public section

namespace P0009Crossing

open B0031.Statements B0036 B0036.Statements Matrix
open scoped ComplexOrder

theorem thm_crossing : B0036.Statements.CrossingMarginals := B0036.R0081

theorem thm_specialises (H : CrossingMarginals) : NoSimultaneousSmoothing := specialises H

theorem lem_trace_submatrix {τ ι : Type*} [Fintype τ] [Fintype ι] {A : Matrix τ τ ℂ}
    (hA : A.PosSemidef) {e : ι → τ} (he : Function.Injective e) :
    (A.submatrix e e).trace.re ≤ A.trace.re := trace_submatrix_le hA he

theorem lem_purity_pass {τ ι : Type*} [Fintype τ] [Fintype ι] [DecidableEq ι]
    {A : Matrix τ τ ℂ} (hA : A.PosSemidef) {e : ι → τ} (he : Function.Injective e)
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (hD : (A.submatrix e e - M).PosSemidef) {l : ℝ}
    (h : (A * A).trace.re ≤ l) : (M * M).trace.re ≤ l := purity_pass hA he hM hD h

theorem lem_operator_pass {τ ι : Type*} [DecidableEq τ] [DecidableEq ι] {A : Matrix τ τ ℂ}
    {e : ι → τ} (he : Function.Injective e) {M : Matrix ι ι ℂ}
    (hD : (A.submatrix e e - M).PosSemidef) {l : ℝ}
    (h : (l • (1 : Matrix τ τ ℂ) - A).PosSemidef) :
    (l • (1 : Matrix ι ι ℂ) - M).PosSemidef := operator_pass he hD h

theorem lem_partial_psd {ι V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (G : V → Matrix ι ι ℂ) (hG : ∀ v, (G v).PosSemidef) {f : Q → V}
    (hf : Function.Injective f) :
    (∑ v, G v - ∑ q, G (f q)).PosSemidef := sub_partial_posSemidef G hG hf

theorem lem_place_injective {κ : Type} [DecidableEq κ] {a b c d : κ} (h : Distinct a b c d)
    {n : ℕ} : Function.Injective (placeN a b c d (n := n)) := placeN_injective h

theorem lem_overlap_eq {κ : Type} [Fintype κ] [DecidableEq κ] {a b c d : κ}
    (h : Distinct a b c d) {n : ℕ} (σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ) :
    star (embeddedPow a b c d n) ⬝ᵥ (σ *ᵥ embeddedPow a b c d n) =
      star (statePow n) ⬝ᵥ (σ.submatrix (placeN a b c d) (placeN a b c d) *ᵥ statePow n) :=
  overlap_eq h σ

theorem lem_marginal_psd {κ : Type} [Fintype κ] [DecidableEq κ] (R : Finset κ) {n : ℕ}
    {σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ} (hσ : σ.PosSemidef) :
    (marginalOn R σ).PosSemidef := marginalOn_posSemidef R hσ

theorem lem_cut_facts {κ : Type} [Fintype κ] [DecidableEq κ] (R : Finset κ) {n : ℕ}
    (σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ) {x y z w : κ} (hz : z ∉ R)
    (hw : w ∉ R) (hzw : z ≠ w) {a b c d : κ} {ecut : Pair → Pair → Word}
    (hσ : σ.PosSemidef)
    (hcut : ∀ p q, place a b c d (ecut p q) = glue R (twoBits x y p) (twoBits z w q)) :
    (marginal ecut (σ.submatrix (placeN a b c d) (placeN a b c d))).PosSemidef ∧
      ((marginalOn R σ).submatrix (inN R x y) (inN R x y) -
        marginal ecut (σ.submatrix (placeN a b c d) (placeN a b c d))).PosSemidef :=
  cut_facts R σ hz hw hzw hσ hcut

theorem lem_place_cutAB {κ : Type} [DecidableEq κ] {a b c d : κ} {S : Finset κ}
    (h : Distinct a b c d) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∉ S) (hdS : d ∉ S)
    (p q : Pair) : place a b c d (cutAB p q) = glue S (twoBits a b p) (twoBits c d q) :=
  place_cutAB h haS hbS hcS hdS p q

theorem lem_place_cutAC {κ : Type} [DecidableEq κ] {a b c d : κ} {T : Finset κ}
    (h : Distinct a b c d) (haT : a ∈ T) (hcT : c ∈ T) (hbT : b ∉ T) (hdT : d ∉ T)
    (p q : Pair) : place a b c d (cutAC p q) = glue T (twoBits a c p) (twoBits b d q) :=
  place_cutAC h haT hcT hbT hdT p q

end P0009Crossing
