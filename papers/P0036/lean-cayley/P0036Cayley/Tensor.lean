module

public import P0036Cayley.Growth
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

theorem cor_alphabet {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
    {φ : Tensor F ι → ℝ} (hφ : IsSpectralPoint φ) {a : ℕ} (ha : 2 ≤ a) (c : ℝ) :
    (fun x y => if x = y then 0 else c * Real.logb 2 (φ (Tensor.pairUnit F a x y))) =
      strassenDist φ (c * Real.logb 2 a) := by
  funext x y
  simp only [strassenDist]
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, B0128.IsSpectralPoint.logb_pairUnit hφ (by omega) x y]
    ring

theorem cor_alphabet_metric {F : Type u} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
    {φ : Tensor F ι → ℝ} (hφ : IsSpectralPoint φ) {a : ℕ} (ha : 2 ≤ a) {c : ℝ} (hc : 0 < c) :
    IsStrassenMetric.{u} ι
      (fun x y => if x = y then 0 else c * Real.logb 2 (φ (Tensor.pairUnit F a x y))) := by
  refine ⟨F, inferInstance, φ, hφ, c * Real.logb 2 a, mul_pos hc ?_, cor_alphabet hφ ha c⟩
  exact Real.logb_pos one_lt_two (by exact_mod_cast (show 1 < a by omega))

def blowup (N : Network) (k n : ℕ) : Network where
  V := N.V
  E := N.Slot n
  S := N.S × Fin k
  ends s := N.ends s.1
  cap _ := 1
  src j := N.src j.1
  snk j := N.snk j.1

def blowupIndex (N : Network) (k n : ℕ) (v : N.V) : N.View k n v → (blowup N k n).View 1 1 v
  | .inl s => .inl ⟨⟨s.1, ⟨0, show 0 < 1 * 1 by norm_num⟩⟩, s.2⟩
  | .inr (.inl j) => .inr (.inl ⟨(j.1, 0), j.2⟩)
  | .inr (.inr j) => .inr (.inr ⟨(j.1, 0), j.2⟩)

theorem certifiesRate_blowup {N : Network} {K : Type*} [Field K] {k n : ℕ}
    (hC : N.CertifiesRate K k n) : (blowup N k n).CertifiesRate K 1 1 := by
  classical
  obtain ⟨C⟩ := hC
  refine ⟨⟨fun v => (C.check v).comap (LinearMap.funLeft K K (blowupIndex N k n v)),
    fun a' => ?_, fun x' a' c' hacc => ?_⟩⟩
  · obtain ⟨x, hx⟩ := C.complete fun j => a' (j, 0)
    refine ⟨fun s => x s.1, fun v => Submodule.mem_comap.2 ?_⟩
    have key : LinearMap.funLeft K K (blowupIndex N k n v)
        ((blowup N k n).view v (fun s => x s.1) a' a') =
        N.view v x (fun j => a' (j, 0)) (fun j => a' (j, 0)) := by
      funext z
      rcases z with s | j | j <;> rfl
    rw [key]
    exact hx v
  · have hs := C.sound (fun s => x' ⟨s, ⟨0, show 0 < 1 * 1 by norm_num⟩⟩) (fun j => a' (j, 0))
      (fun j => c' (j, 0)) fun v => by
        have key : LinearMap.funLeft K K (blowupIndex N k n v) ((blowup N k n).view v x' a' c') =
            N.view v (fun s => x' ⟨s, ⟨0, show 0 < 1 * 1 by norm_num⟩⟩) (fun j => a' (j, 0))
              (fun j => c' (j, 0)) := by
          funext z
          rcases z with s | j | j <;> rfl
        have hv := Submodule.mem_comap.1 (hacc v)
        rwa [key] at hv
    funext j
    obtain ⟨j, t⟩ := j
    rw [Subsingleton.elim t 0]
    exact congrFun hs j

theorem cor_block {N : Network} {P : Type} [Fintype P] [DecidableEq P] {ι : N.V → P}
    {K : Type} [Field K] [Fintype K] {k n : ℕ} (hcert : N.CertifiesRate K k n)
    (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2) (hterm : ∀ i, N.src i ≠ N.snk i)
    (hι : Function.Injective ι) {d : P → P → ℝ} (hd : d ∈ strassenMetricCone.{u} P) :
    (k : ℝ) * ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤
      n * ∑ e, (N.cap e : ℝ) * d (ι (N.ends e).1) (ι (N.ends e).2) := by
  have h := B0128.Network.sum_le_sum_of_mem_strassenMetricCone_of_finite (N := blowup N k n)
    (ι := ι) (certifiesRate_blowup hcert) (fun _ => rfl) (fun e => hloop e.1)
    (fun j => hterm j.1) hι hd
  have h1 : ∑ j : (blowup N k n).S, d (ι ((blowup N k n).src j)) (ι ((blowup N k n).snk j)) =
      (k : ℝ) * ∑ i, d (ι (N.src i)) (ι (N.snk i)) := by
    change ∑ j : N.S × Fin k, d (ι (N.src j.1)) (ι (N.snk j.1)) = _
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have h2 : ∑ e : (blowup N k n).E,
      d (ι ((blowup N k n).ends e).1) (ι ((blowup N k n).ends e).2) =
      n * ∑ e, (N.cap e : ℝ) * d (ι (N.ends e).1) (ι (N.ends e).2) := by
    change ∑ s : (Σ e : N.E, Fin (N.cap e * n)), d (ι (N.ends s.1).1) (ι (N.ends s.1).2) = _
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  calc (k : ℝ) * ∑ i, d (ι (N.src i)) (ι (N.snk i)) = _ := h1.symm
    _ ≤ _ := h
    _ = _ := h2

end P0036Cayley
