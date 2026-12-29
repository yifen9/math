module

public import P0055.Theorems

public section

namespace P0055

open Finset Function B0055 B0055.Statements B0169

open scoped Classical

theorem exists_dual_of_partitionRankLE_le_three {p : ℕ} [Fact p.Prime] {n D r : ℕ}
    (hD : D ≤ 3) {T : (Fin D → Fin n → ZMod p) → ZMod p} (hT : PartitionRankLE T r) :
    ∃ L : Finset (Module.Dual (ZMod p) (Fin n → ZMod p)), L.card ≤ r ∧
      ∀ h : Fin D → Fin n → ZMod p, (∀ i, h i ∈ kernel L) → T h = 0 := by
  obtain ⟨A, a, b, hA, hTe⟩ := hT
  have key : ∀ j, ∃ (i : Fin D) (ψ : Module.Dual (ZMod p) (Fin n → ZMod p)),
      ∀ h : Fin D → Fin n → ZMod p, ψ (h i) = 0 →
        a j (fun x => h x) * b j (fun x => h x) = 0 := by
    intro j
    have h1 := (hA j).1.card_pos
    have h2 := (hA j).2.card_pos
    have h3 : (A j)ᶜ.card = D - (A j).card := by rw [card_compl, Fintype.card_fin]
    by_cases h5 : (A j).card = 1
    · obtain ⟨i, ψ, hψ⟩ := exists_dual_of_card_eq_one h5 (a j)
      exact ⟨i, ψ, fun h hh => by rw [hψ, hh, zero_mul]⟩
    · have h6 : (A j)ᶜ.card = 1 := by omega
      obtain ⟨i, ψ, hψ⟩ := exists_dual_of_card_eq_one h6 (b j)
      exact ⟨i, ψ, fun h hh => by rw [hψ, hh, mul_zero]⟩
  choose i ψ hψ using key
  refine ⟨univ.image ψ, card_image_le.trans (by simp), fun h hh => ?_⟩
  rw [hTe h]
  exact sum_eq_zero fun j _ => hψ j h (hh (i j) (ψ j) (mem_image_of_mem ψ (mem_univ j)))

theorem structureBound_le_three {D : ℕ} (hD1 : 1 ≤ D) (hD : D ≤ 3) :
    StructureBound D (fun N => N) (fun _ => 0) := by
  obtain ⟨e, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by omega⟩
  intro p _ n P T N hP hT hTd
  obtain ⟨r, hr, hTr⟩ := partitionRankLE_of_decompOn hTd
  obtain ⟨L, hL, hL0⟩ := exists_dual_of_partitionRankLE_le_three hD hTr
  obtain ⟨π, -, hπ0, hπid, -⟩ := exists_projection (K := ZMod p) L
  have hπW : ∀ x, π x ∈ kernel L := fun x ℓ hℓ => hπ0 ℓ hℓ x
  refine ⟨L, BinomialSum.empty _, fun x => P (π x), hL.trans hr, le_rfl,
    BinomialSum.isValid_empty (e + 1), ?_, fun x hx => ?_⟩
  · rw [Nat.add_sub_cancel]
    intro h x
    have hc : cubeDiff (fun y => P (π y)) h x = cubeDiff P (fun i => π (h i)) (π x) :=
      B0055.cubeDiff_comp_hom π.toAddMonoidHom P h x
    rw [hc, hT, hL0 _ fun i => hπW (h i), toCircle_zero]
  · rw [BinomialSum.toFun_empty, add_zero]
    exact congrArg P (hπid x hx).symm

theorem structureBound_four : StructureBound 4 (fun N => 72 * N) (fun N => 4 * N) :=
  structureBound_step (D := 4) (by norm_num) symmetrisedProductsBound_four
    (fun _ _ h => Nat.mul_le_mul_left 4 h) (a := fun _ N => N) (b := fun _ _ => 0)
    (fun _ he1 he => structureBound_le_three he1 (by omega)) _ _
    (fun N => show 4 * N ≤ 72 * N by omega) (fun N => show 4 * N ≤ 4 * N from le_rfl)
    (fun N _ _ _ => le_of_eq
      (show 4 * N + 2 ^ 4 * (4 * N) + 4 * (N + 2 ^ 4 * 0) = 72 * N by ring))
    (fun N _ _ _ => le_of_eq (show 0 + 4 * (N + 2 ^ 4 * 0) = 4 * N by ring))

theorem structureBound_five :
    StructureBound 5 (fun N => 1719880160022 * N) (fun N => 1719835551115 * N) := by
  have hlow : ∀ e, 1 ≤ e → e < 5 → StructureBound e (fun N => 72 * N) (fun N => 4 * N) := by
    intro e he1 he
    rcases Nat.lt_or_ge e 4 with h | h
    · exact (structureBound_le_three he1 (by omega)).mono
        (fun N => show N ≤ 72 * N by omega) (fun N => show 0 ≤ 4 * N by omega)
    · obtain rfl : e = 4 := by omega
      exact structureBound_four
  exact structureBound_step (D := 5) (by norm_num)
    (linearSymmetrisedProducts 5 (by norm_num) le_rfl)
    (fun _ _ h => Nat.mul_le_mul_left 20491 h) (a := fun _ N => 72 * N)
    (b := fun _ N => 4 * N) hlow _ _
    (fun N => show 20491 * N ≤ 1719880160022 * N by omega)
    (fun N => show 20491 * N ≤ 1719835551115 * N by omega)
    (fun N _ _ _ => le_of_eq (show 20491 * N + 72 * (2 ^ 5 * (20491 * N)) +
      20491 * (N + 2 ^ 5 * (4 * (2 ^ 5 * (20491 * N)))) = 1719880160022 * N by ring))
    (fun N _ _ _ => le_of_eq (show 4 * (2 ^ 5 * (20491 * N)) +
      20491 * (N + 2 ^ 5 * (4 * (2 ^ 5 * (20491 * N)))) = 1719835551115 * N by ring))

theorem rankBound_zero (C : ℕ) : FixedLength.RankBound 0 (fun R => C * R + 1) := by
  intro p n R P T hp _ hT hTP
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ι, _, t, -, ht, hTe⟩ :=
    decompOn_of_partitionRankLE hT (Set.univ : Set (Fin n → ZMod p))
  have hι : IsEmpty ι := ⟨fun a => by
    have h1 := (ht a).1.part.card_le
    have h2 := (ht a).2
    rw [card_univ, Fintype.card_fin] at h1
    omega⟩
  have hT0 : ∀ h, T h = 0 := fun h => by
    rw [hTe h fun _ => Set.mem_univ _]
    simp
  refine ⟨0, fun i => i.elim0, fun _ => P 0, by simp, fun i => i.elim0, fun x => ?_⟩
  have h1 : cubeDiff P (Fin.cons x Fin.elim0 : Fin (0 + 1) → Fin n → ZMod p) 0 =
      P (0 + x) - P 0 := by
    rw [cubeDiff_cons, cubeDiff_eq_mixedDiff, univ_eq_empty, mixedDiff_empty]
    rfl
  rw [hTP, hT0, toCircle_zero, zero_add] at h1
  exact sub_eq_zero.1 h1.symm

theorem rankBound_of_structureBound {d α β C : ℕ} (hd : 1 ≤ d)
    (hS : StructureBound (d + 1) (fun N => α * N) (fun N => β * N))
    (hC : (d + 2) * α + β ≤ C) : FixedLength.RankBound d (fun R => C * R + 1) := by
  intro p n R P T hp hP hT hTP
  have : Fact p.Prime := ⟨hp⟩
  have hTd := decompOn_of_partitionRankLE hT (Set.univ : Set (Fin n → ZMod p))
  obtain ⟨L, Φ, Lo, hL, hk, hΦ, hLo, hPx⟩ := hS p n P T R hP hTP hTd
  obtain ⟨m, F₀, F, hm, hF₀, hF⟩ :=
    exists_function_of_kernel_decomposition (by omega) P hP L Φ Lo hΦ hLo hPx
  refine ⟨m, F₀, F, ?_, fun i => by simpa using hF₀ i, hF⟩
  have hL' : L.card ≤ α * R := hL
  have hk' : Φ.k ≤ β * R := hk
  calc m ≤ L.card * (d + 1 + 1) + 1 + Φ.k := hm
    _ ≤ α * R * (d + 1 + 1) + 1 + β * R :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ hL') 1) hk'
    _ = ((d + 2) * α + β) * R + 1 := by ring
    _ ≤ C * R + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hC) 1

theorem structureBound_two : StructureBound 2 (fun N => 1 * N) (fun N => 0 * N) :=
  (structureBound_le_three (by norm_num) (by norm_num)).mono
    (fun N => show N ≤ 1 * N by omega) (fun N => show 0 ≤ 0 * N by omega)

theorem structureBound_three : StructureBound 3 (fun N => 1 * N) (fun N => 0 * N) :=
  (structureBound_le_three (by norm_num) (by norm_num)).mono
    (fun N => show N ≤ 1 * N by omega) (fun N => show 0 ≤ 0 * N by omega)

theorem fixedLength_slope : ∀ d : ℕ, d ≤ 4 →
    FixedLength.RankBound d (fun R => 12039116511247 * R + 1) := by
  intro d hd
  interval_cases d
  · exact rankBound_zero _
  · exact rankBound_of_structureBound le_rfl structureBound_two (by norm_num)
  · exact rankBound_of_structureBound (by norm_num) structureBound_three (by norm_num)
  · exact rankBound_of_structureBound (by norm_num) structureBound_four (by norm_num)
  · exact rankBound_of_structureBound (by norm_num) structureBound_five (by norm_num)

theorem cor_slope : ∀ d : ℕ, d ≤ 4 →
    B0169.Statements.RankBound d (fun R => 12039116511247 * R + 1) := fun d hd =>
  rankBound_of_fixedLength (fixedLength_slope d hd)
    fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 1

theorem cor_slope_orders : B0169.Statements.RankBound 1 (fun R => 3 * R + 1) ∧
    B0169.Statements.RankBound 2 (fun R => 4 * R + 1) ∧
    B0169.Statements.RankBound 3 (fun R => 364 * R + 1) := by
  have mono : ∀ C : ℕ, Monotone fun R => C * R + 1 := fun C _ _ h =>
    Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 1
  refine ⟨rankBound_of_fixedLength ?_ (mono 3), rankBound_of_fixedLength ?_ (mono 4),
    rankBound_of_fixedLength ?_ (mono 364)⟩
  · exact rankBound_of_structureBound le_rfl structureBound_two (by norm_num)
  · exact rankBound_of_structureBound (by norm_num) structureBound_three (by norm_num)
  · exact rankBound_of_structureBound (by norm_num) structureBound_four (by norm_num)

end P0055
