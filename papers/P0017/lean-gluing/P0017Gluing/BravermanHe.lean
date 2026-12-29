module

public import P0017Gluing.Theorems

public section

universe u

namespace P0017Gluing

open B0073
open scoped ENNReal

theorem cor_braverman_he_capacity_ge (F : Type u) [Field F] :
    147 / 157 ≤ BravermanHe.network.linearCodingCapacity F := by
  have hD0 : (B0152.BravermanHe.denominator : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast B0152.BravermanHe.denominator_pos.ne'
  unfold Network.linearCodingCapacity
  refine le_iSup_of_le (147 * B0152.BravermanHe.denominator)
    (le_iSup_of_le (157 * B0152.BravermanHe.denominator)
      (le_iSup_of_le (Nat.mul_pos (by norm_num) B0152.BravermanHe.denominator_pos)
        (le_iSup_of_le (B0152.BravermanHe.achievesRate F) (le_of_eq ?_))))
  push_cast
  rw [ENNReal.mul_div_mul_right _ _ hD0 (ENNReal.natCast_ne_top _)]

theorem cor_braverman_he_saturation (K : Type u) [Field K] [CharZero K] {m n : ℕ}
    (hmn : 157 * m = 147 * n)
    (C : List (BravermanHe.network.Transmission K (BravermanHe.network.S × Fin m)))
    (hC : BravermanHe.network.IsLinearCode Prod.fst C)
    (hload : ∀ e, BravermanHe.network.load C e ≤ BravermanHe.network.cap e * n) :
    (∀ e, BravermanHe.network.load C e = n) ∧ ∑ e, BravermanHe.network.load C e = 735 * n := by
  have h := girth_bound.{u} BravermanHe.network K (BravermanHe.network.S × Fin m) Prod.fst C hC 6
    BravermanHe.cycle_length_ge_six
  rw [Fintype.card_prod, BravermanHe.card_sessions, Fintype.card_fin] at h
  have hle : ∀ e, BravermanHe.network.load C e ≤ n := fun e => by
    have := hload e
    rwa [show BravermanHe.network.cap e = 1 from rfl, one_mul] at this
  have hsum : ∑ e, BravermanHe.network.load C e ≤ 735 * n := by
    calc ∑ e, BravermanHe.network.load C e ≤ ∑ _e : BravermanHe.network.E, n :=
          Finset.sum_le_sum fun e _ => hle e
      _ = 735 * n := by
          rw [Finset.sum_const, Finset.card_univ, BravermanHe.card_edges, smul_eq_mul]
  have heq : ∑ e, BravermanHe.network.load C e = 735 * n := by omega
  refine ⟨fun e => ?_, heq⟩
  have h2 : ∑ e, BravermanHe.network.load C e = ∑ _e : BravermanHe.network.E, n := by
    rw [heq, Finset.sum_const, Finset.card_univ, BravermanHe.card_edges, smul_eq_mul]
  exact (Finset.sum_eq_sum_iff_of_le fun e _ => hle e).mp h2 e (Finset.mem_univ e)

theorem cor_braverman_he_flow_saturation
    {f : BravermanHe.network.S → BravermanHe.network.E → Bool → ℝ}
    (hf : BravermanHe.network.IsMulticommodityFlow (147 / 157) f) (e : BravermanHe.network.E) :
    ∑ s, (f s e true + f s e false) = 1 := by
  have hcyc : ∀ (n : ℕ) (c : Fin (n + 1) → BravermanHe.network.E ⊕ BravermanHe.network.S)
      (v : Fin (n + 1) → BravermanHe.network.V), IsCycle BravermanHe.network.augmentedEnds c v →
        ∀ i, (fun _ => (6 : ℝ)) (c i) ≤ ∑ k, (fun _ => (1 : ℝ)) (c k) := by
    intro n c v hc _
    have := BravermanHe.cycle_length_ge_six n c v hc
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast this
  have hpot : ∀ s : BravermanHe.network.S, ∃ π : BravermanHe.network.V → ℝ,
      π (BravermanHe.network.src s) - π (BravermanHe.network.snk s) = 5 ∧
        ∀ e : BravermanHe.network.E,
          |π (BravermanHe.network.ends e).2 - π (BravermanHe.network.ends e).1| ≤ 1 := by
    intro s
    obtain ⟨π, h1, h2⟩ := exists_potential (ends := BravermanHe.network.augmentedEnds)
      (l := fun _ => (1 : ℝ)) (γ := fun _ => (6 : ℝ)) (fun _ => one_pos) hcyc (.inr s)
      (by norm_num)
    refine ⟨π, ?_, fun e => h2 (.inl e) (by simp)⟩
    simp only [Network.augmentedEnds] at h1
    linarith
  choose π hπ1 hπ2 using hpot
  have hs : ∀ s, (147 / 157 : ℝ) * 5 ≤ ∑ e, (f s e true + f s e false) := by
    intro s
    have h := BravermanHe.network.flow_le_of_potential hf (fun _ => 1) (fun s v => -π s v)
      (fun s e => by simpa only [neg_sub_neg] using hπ2 s e) s
    simp only [mul_one] at h
    linarith [hπ1 s]
  have hle : ∀ e, ∑ s, (f s e true + f s e false) ≤ 1 := fun e => by
    have := hf.2.1 e
    rwa [show BravermanHe.network.cap e = 1 from rfl, Nat.cast_one] at this
  have htot : ∑ e, ∑ s, (f s e true + f s e false) = ∑ _e : BravermanHe.network.E, (1 : ℝ) := by
    refine le_antisymm (Finset.sum_le_sum fun e _ => hle e) ?_
    have h1 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hs s
    rw [Finset.sum_comm] at h1
    have e1 : ∑ _s : BravermanHe.network.S, (147 / 157 : ℝ) * 5 =
        ∑ _e : BravermanHe.network.E, (1 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, BravermanHe.card_sessions,
        BravermanHe.card_edges, nsmul_eq_mul]
      norm_num
    linarith
  exact (Finset.sum_eq_sum_iff_of_le fun e _ => hle e).mp htot e (Finset.mem_univ e)

theorem image_src_eq : Finset.univ.image BravermanHe.network.src =
    ({0, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 21, 22, 23, 26, 28, 30, 31, 32, 38, 39, 40, 41, 42,
      43, 54, 56, 57, 61, 74, 75, 79, 83, 88, 90, 93, 96, 99, 101, 102, 107, 113, 114, 116, 117,
      118, 119, 120, 123, 124, 126, 127, 128, 132, 138, 143, 146, 157, 160, 167, 168, 171, 172,
      174, 179, 181} : Finset (Fin 182)) := by
  have hs : BravermanHe.network.src =
      fun s => (BravermanHe.endpointsOf BravermanHe.incidenceTable s.val.val).1 :=
    funext fun s => congrArg Prod.fst (BravermanHe.endpoints_eq s.val.val)
  have h : Finset.univ.image (fun s : BravermanHe.network.S =>
      ((BravermanHe.endpointsOf BravermanHe.incidenceTable s.val.val).1 : Fin 182)) =
    ({0, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 21, 22, 23, 26, 28, 30, 31, 32, 38, 39, 40, 41, 42,
      43, 54, 56, 57, 61, 74, 75, 79, 83, 88, 90, 93, 96, 99, 101, 102, 107, 113, 114, 116, 117,
      118, 119, 120, 123, 124, 126, 127, 128, 132, 138, 143, 146, 157, 160, 167, 168, 171, 172,
      174, 179, 181} : Finset (Fin 182)) := by
    decide +kernel
  rw [hs]
  exact h

theorem card_source_free_edges :
    (Finset.univ.filter fun e : BravermanHe.network.E =>
      (BravermanHe.network.ends e).1 ∉ Finset.univ.image BravermanHe.network.src ∧
        (BravermanHe.network.ends e).2 ∉ Finset.univ.image BravermanHe.network.src).card =
      399 := by
  have he : BravermanHe.network.ends =
      fun e => BravermanHe.endpointsOf BravermanHe.incidenceTable e.val.val :=
    funext fun e => BravermanHe.endpoints_eq e.val.val
  rw [image_src_eq, he]
  decide +kernel

def pairsDistinct : List (ℕ × List ℕ) → Bool
  | [] => true
  | x :: l => l.all (fun y => decide (y ≠ x)) && pairsDistinct l

theorem nodup_of_pairsDistinct : ∀ l : List (ℕ × List ℕ), pairsDistinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    rw [pairsDistinct, Bool.and_eq_true, List.all_eq_true] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, nodup_of_pairsDistinct l h.2⟩
    have hx' := h.1 x hx
    rw [decide_eq_true_iff] at hx'
    exact hx' rfl

theorem pathTable_length : B0152.BravermanHe.pathTable.length = 891 := by
  decide +kernel

theorem pathTable_pairsDistinct :
    pairsDistinct (B0152.BravermanHe.pathTable.map fun x => (x.session, x.edges)) = true := by
  decide +kernel

theorem pathTable_entries : B0152.BravermanHe.pathTable.all
    (fun x => decide (0 < x.weight) && x.edges.length == 5) = true := by
  decide +kernel

theorem cor_pathTable_shape :
    B0152.BravermanHe.pathTable.length = 891 ∧
      (B0152.BravermanHe.pathTable.map fun x => (x.session, x.edges)).Nodup ∧
      ∀ x ∈ B0152.BravermanHe.pathTable, 0 < x.weight ∧ x.edges.length = 5 := by
  refine ⟨pathTable_length, nodup_of_pairsDistinct _ pathTable_pairsDistinct, fun x hx => ?_⟩
  have h := List.all_eq_true.1 pathTable_entries x hx
  rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  exact h

end P0017Gluing
