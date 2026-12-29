module

public import P0045.Theorems

@[expose] public section

namespace P0045

open B0113 Finset

theorem cor_two_batch (h r N : ℕ) : Feasible 2 h r N ↔ h + 2 ^ h * (2 * r + 1) ≤ N := by
  have key := two_batch_threshold (Ω := Fin N) h r
  rw [Fintype.card_fin] at key
  exact key

theorem cor_two_batch_least (h r : ℕ) :
    IsLeast {N | Feasible 2 h r N} (h + 2 ^ h * (2 * r + 1)) :=
  ⟨(cor_two_batch h r _).2 le_rfl, fun _ hN => (cor_two_batch h r _).1 hN⟩

theorem cor_first_batch {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k h r : ℕ} (hh : 0 < h)
    {f : Word Ω → Bool} (hrob : Robust f h r) (G : Finset Ω) (hG : G.card ≤ h + 2 * r + 1)
    (hres : ∀ w : G → Bool, Batched k (h + 2 * r + 1 - G.card) fun x => f (override G w x)) :
    G.card ≤ h :=
  first_batch_le hh hrob G hG hres

theorem batched_iff_batchedMap {Ω : Type} [DecidableEq Ω] (k q : ℕ) (f : Word Ω → Bool) :
    Batched k q f ↔ BatchedMap k q f := by
  induction k generalizing q f with
  | zero => exact Iff.rfl
  | succ k ih =>
    exact exists_congr fun G => and_congr_right fun _ => forall_congr' fun w => ih _ _

theorem robust_precomp {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
    {ι : I → Ω} (hι : Function.Injective ι) {f : Word I → Bool} {h r : ℕ} (hf : Robust f h r) :
    Robust (fun x : Word Ω => f fun i => x (ι i)) h r := by
  classical
  intro S hS b
  have hS' : (univ.filter fun i => ι i ∈ S).card ≤ h := by
    refine le_trans (card_le_card_of_injOn ι ?_ ?_) hS
    · intro i hi
      rw [mem_coe] at hi ⊢
      simp only [mem_filter, mem_univ, true_and] at hi
      exact hi
    · intro i _ j _ hij
      exact hι hij
  obtain ⟨z, hz⟩ := hf _ hS' b
  let z' : Word Ω := fun j => if hj : ∃ i, ι i = j then z hj.choose else false
  have hz' : ∀ i, z' (ι i) = z i := by
    intro i
    have hex : ∃ i', ι i' = ι i := ⟨i, rfl⟩
    show (if hj : ∃ i', ι i' = ι i then z hj.choose else false) = z i
    simp only [hex, ↓reduceDIte]
    exact congrArg z (hι hex.choose_spec)
  refine ⟨z', fun x hx => hz _ (le_trans ?_ hx)⟩
  unfold distOff
  apply card_le_card_of_injOn ι
  · intro i hi
    rw [mem_coe] at hi ⊢
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, by rw [hz']; exact hi.2⟩
  · intro i _ j _ hij
    exact hι hij

theorem cor_feasible_mono {R R' h r N N' : ℕ} (hR : R ≤ R') (hN : N ≤ N')
    (hf : Feasible R h r N) : Feasible R' h r N' := by
  obtain ⟨f, hb, hrob⟩ := hf
  refine ⟨fun x => f fun i => x (Fin.castLE hN i), ?_,
    robust_precomp (Fin.castLE_injective hN) hrob⟩
  have hmap := BatchedMap.precomp (Fin.castLE_injective hN) ((batched_iff_batchedMap _ _ _).1 hb)
  exact batched_mono (by omega) ((batched_iff_batchedMap _ _ _).2 hmap)

theorem cor_packing {Ω : Type} [Fintype Ω] [DecidableEq Ω] {R h r : ℕ} {f : Word Ω → Bool}
    (hrob : Robust f h r) (hf : Batched (R - 1) (h + 2 * r + 1) f) :
    h + 1 ≤ (Nat.clog 2 (Fintype.card Ω) + 1) ^ (R - 1) :=
  batch_coordinate_lower_bound (Nat.le_pow_clog (by norm_num) _) (R - 1) h r f hrob hf

theorem cor_packing_feasible {R h r N : ℕ} (hf : Feasible R h r N) :
    h + 1 ≤ (Nat.clog 2 N + 1) ^ (R - 1) := by
  obtain ⟨f, hb, hrob⟩ := hf
  have := cor_packing hrob hb
  rwa [Fintype.card_fin] at this

end P0045
