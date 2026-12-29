module

public import P0052.Theorems

@[expose] public section

namespace P0052

open B0163 Matrix Module

variable {k : Type*} [Field k]

theorem eq_of_mul_rightBlock_eq {Γ : Type*} {d p n : ℕ} {P : Γ → Matrix (Fin p) (Fin d) k}
    {Q : Finset Γ} (hP : (rightBlock P Q).rank = p) {X Y : Matrix (Fin n) (Fin p) k}
    (h : ∀ b ∈ Q, X * P b = Y * P b) : X = Y := by
  obtain ⟨R, hR⟩ := exists_mul_eq_one_of_rank_eq _ hP
  have hXY : X * rightBlock P Q = Y * rightBlock P Q := by
    ext x z
    have := congrFun (congrFun (h z.1.1 z.1.2) x) z.2
    simp only [Matrix.mul_apply] at this
    simp only [Matrix.mul_apply, rightBlock, Matrix.of_apply]
    exact this
  calc X = X * rightBlock P Q * R := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]
    _ = Y * rightBlock P Q * R := by rw [hXY]
    _ = Y := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]

theorem eq_of_leftBlock_mul_eq {Γ : Type*} {d p n : ℕ} {O : Γ → Matrix (Fin d) (Fin p) k}
    {Q : Finset Γ} (hO : (leftBlock O Q).rank = p) {X Y : Matrix (Fin p) (Fin n) k}
    (h : ∀ a ∈ Q, O a * X = O a * Y) : X = Y := by
  obtain ⟨L, hL⟩ := exists_mul_eq_one_of_rank_eq' _ hO
  have hXY : leftBlock O Q * X = leftBlock O Q * Y := by
    ext z c
    have := congrFun (congrFun (h z.1.1 z.1.2) z.2) c
    simp only [Matrix.mul_apply] at this
    simp only [Matrix.mul_apply, leftBlock, Matrix.of_apply]
    exact this
  calc X = L * leftBlock O Q * X := by rw [hL, Matrix.one_mul]
    _ = L * leftBlock O Q * Y := by rw [Matrix.mul_assoc, hXY, ← Matrix.mul_assoc]
    _ = Y := by rw [hL, Matrix.one_mul]

variable {r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] {d : ℕ}

theorem exists_hom_of_rank_blockHankel_succ (Z : (Fin r → ℤ) × F → Matrix (Fin d) (Fin d) k)
    (j : ℕ) (h : (blockHankel Z (box r F (j + 1))).rank ≤ (blockHankel Z (box r F j)).rank) :
    ∃ (τ : Multiplicative ((Fin r → ℤ) × F) →*
        GL (Fin (blockHankel Z (box r F (j + 1))).rank) k)
      (O : Matrix (Fin d) (Fin (blockHankel Z (box r F (j + 1))).rank) k)
      (P : Matrix (Fin (blockHankel Z (box r F (j + 1))).rank) (Fin d) k),
      ∀ u ∈ box r F j, Z u = O * (τ (Multiplicative.ofAdd u) : Matrix _ _ k) * P := by
  classical
  set p := (blockHankel Z (box r F (j + 1))).rank with hp
  obtain ⟨A, B, hAB⟩ := exists_rank_factor (blockHankel Z (box r F (j + 1)))
  set O : (Fin r → ℤ) × F → Matrix (Fin d) (Fin p) k := fun u x c =>
    if hu : u ∈ box r F (j + 1) then A (⟨u, hu⟩, x) c else 0 with hO
  set Pf : (Fin r → ℤ) × F → Matrix (Fin p) (Fin d) k := fun u c y =>
    if hu : u ∈ box r F (j + 1) then B c (⟨u, hu⟩, y) else 0 with hPf
  have hZ : ∀ a ∈ box r F (j + 1), ∀ b ∈ box r F (j + 1), Z (a + b) = O a * Pf b := by
    intro a ha b hb
    ext x y
    have := congrFun (congrFun hAB (⟨a, ha⟩, x)) (⟨b, hb⟩, y)
    simp only [blockHankel, Matrix.of_apply] at this
    simp only [hO, hPf, dite_eq_left ha, dite_eq_left hb]
    exact this
  have hsub : ∀ b ∈ box r F j, b ∈ box r F (j + 1) := fun b hb => box_mono (by omega) hb
  have h01 := rank_blockHankel_mono Z (box_mono (r := r) (F := F) (by omega : j ≤ j + 1))
  have hr0 : (blockHankel Z (box r F j)).rank = p := by omega
  have hZ0 : ∀ a ∈ box r F j, ∀ b ∈ box r F j, Z (a + b) = O a * Pf b := fun a ha b hb =>
    hZ a (hsub a ha) b (hsub b hb)
  have hOP0 : (leftBlock O (box r F j)).rank = p ∧ (rightBlock Pf (box r F j)).rank = p := by
    rw [blockHankel_eq_mul hZ0] at hr0
    exact rank_eq_of_rank_mul_eq _ _ hr0
  have hS : ∀ b ∈ box r F j, ∀ s ∈ box r F 1, b + s ∈ box r F (j + 1) := fun b hb s hs =>
    add_mem_box hb hs
  obtain ⟨T, hTP⟩ := exists_shift hZ (box_mono (by omega)) hS hr0
  have hext : ∀ X Y : Matrix (Fin p) (Fin p) k, (∀ b ∈ box r F j, X * Pf b = Y * Pf b) →
      X = Y := fun X Y hXY => eq_of_mul_rightBlock_eq hOP0.2 hXY
  have hextd : ∀ X Y : Matrix (Fin d) (Fin p) k, (∀ b ∈ box r F j, X * Pf b = Y * Pf b) →
      X = Y := fun X Y hXY => eq_of_mul_rightBlock_eq hOP0.2 hXY
  have hext2 : ∀ X Y : Matrix (Fin p) (Fin p) k,
      (∀ a ∈ box r F j, ∀ b ∈ box r F j, O a * X * Pf b = O a * Y * Pf b) → X = Y :=
    fun X Y hXY => eq_of_leftBlock_mul_eq hOP0.1 fun a ha => hextd _ _ (hXY a ha)
  have hOT : ∀ a ∈ box r F j, ∀ s ∈ box r F 1, O a * T s = O (a + s) := by
    intro a ha s hs
    refine hextd _ _ fun b hb => ?_
    rw [Matrix.mul_assoc, hTP s hs b hb, ← hZ a (hsub a ha) _ (hS b hb s hs),
      ← hZ _ (hS a ha s hs) b (hsub b hb)]
    congr 1
    abel
  have hT0 : T 0 = 1 := hext _ _ fun b hb => by
    rw [hTP 0 (zero_mem_box 1) b hb, add_zero, Matrix.one_mul]
  have hmul : ∀ s ∈ box r F 1, ∀ t ∈ box r F 1, s + t ∈ box r F 1 → T s * T t = T (s + t) :=
    fun s hs t ht hst => hext2 _ _ fun a ha b hb => by
      rw [← Matrix.mul_assoc (O a) (T s) (T t), hOT a ha s hs,
        Matrix.mul_assoc (O (a + s)) (T t) (Pf b), hTP t ht b hb,
        ← hZ _ (hS a ha s hs) _ (hS b hb t ht), hOT a ha _ hst,
        ← hZ _ (hS a ha _ hst) b (hsub b hb)]
      congr 1
      abel
  have hcomm : ∀ s ∈ box r F 1, ∀ t ∈ box r F 1, T s * T t = T t * T s :=
    fun s hs t ht => hext2 _ _ fun a ha b hb => by
      rw [← Matrix.mul_assoc (O a) (T s) (T t), hOT a ha s hs,
        Matrix.mul_assoc (O (a + s)) (T t) (Pf b), hTP t ht b hb,
        ← hZ _ (hS a ha s hs) _ (hS b hb t ht), ← Matrix.mul_assoc (O a) (T t) (T s),
        hOT a ha t ht, Matrix.mul_assoc (O (a + t)) (T s) (Pf b), hTP s hs b hb,
        ← hZ _ (hS a ha t ht) _ (hS b hb s hs)]
      congr 1
      abel
  have he : ∀ i : Fin r, ((Pi.single i 1 : Fin r → ℤ), (0 : F)) ∈ box r F 1 := fun i =>
    single_mem_box_one i 1 (by simp) 0
  have hne : ∀ i : Fin r, -((Pi.single i 1 : Fin r → ℤ), (0 : F)) ∈ box r F 1 := fun i =>
    neg_mem_box (he i)
  have hc : ∀ φ : F, ((0 : Fin r → ℤ), φ) ∈ box r F 1 := fun φ => mem_box.2 fun i => by simp
  let a : Fin r → GL (Fin p) k := fun i =>
    ⟨T (Pi.single i 1, 0), T (-(Pi.single i 1, 0)),
      by rw [hmul _ (he i) _ (hne i) (by rw [add_neg_cancel]; exact zero_mem_box 1),
        add_neg_cancel, hT0],
      by rw [hmul _ (hne i) _ (he i) (by rw [neg_add_cancel]; exact zero_mem_box 1),
        neg_add_cancel, hT0]⟩
  have ha : ∀ i l, Commute (a i) (a l) := fun i l =>
    show a i * a l = a l * a i from Units.ext (hcomm _ (he i) _ (he l))
  have hadd : ∀ φ ψ : F, ((0 : Fin r → ℤ), φ) + ((0 : Fin r → ℤ), ψ) = ((0 : Fin r → ℤ), φ + ψ) :=
    fun φ ψ => by rw [Prod.mk_add_mk, add_zero]
  let χ : Multiplicative F →* GL (Fin p) k :=
    { toFun := fun φ => ⟨T (0, Multiplicative.toAdd φ), T (0, -Multiplicative.toAdd φ),
        by rw [hmul _ (hc _) _ (hc _) (by rw [hadd]; exact hc _), hadd, add_neg_cancel,
          Prod.mk_zero_zero, hT0],
        by rw [hmul _ (hc _) _ (hc _) (by rw [hadd]; exact hc _), hadd, neg_add_cancel,
          Prod.mk_zero_zero, hT0]⟩
      map_one' := Units.ext (show T (0, Multiplicative.toAdd (1 : Multiplicative F)) = 1 by
        rw [toAdd_one, Prod.mk_zero_zero, hT0])
      map_mul' := fun φ ψ => Units.ext (show T (0, Multiplicative.toAdd (φ * ψ)) =
          T (0, Multiplicative.toAdd φ) * T (0, Multiplicative.toAdd ψ) by
        rw [hmul _ (hc _) _ (hc _) (by rw [hadd]; exact hc _), hadd, toAdd_mul]) }
  have haχ : ∀ i (φ : Multiplicative F), Commute (a i) (χ φ) := fun i φ =>
    show a i * χ φ = χ φ * a i from Units.ext (hcomm _ (he i) _ (hc _))
  have hcp : ∀ (n : Fin r → ℤ) (φ : Multiplicative F), Commute (commutingPower a ha n) (χ φ) := by
    intro n φ
    rw [commutingPower_eq_prod]
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact (haχ i φ).zpow_left (n i)
  have hcp0 : commutingPower a ha 0 = 1 := by
    have := commutingPower_add a ha 0 0
    rw [add_zero] at this
    simpa using this
  let τ : Multiplicative ((Fin r → ℤ) × F) →* GL (Fin p) k :=
    { toFun := fun u => commutingPower a ha (Multiplicative.toAdd u).1 *
        χ (Multiplicative.ofAdd (Multiplicative.toAdd u).2)
      map_one' := by
        simp only [toAdd_one, Prod.fst_zero, Prod.snd_zero, ofAdd_zero, map_one, hcp0, mul_one]
      map_mul' := fun u v => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, commutingPower_add, ofAdd_add,
          map_mul]
        simp only [mul_assoc]
        congr 1
        rw [← mul_assoc, ← mul_assoc, (hcp _ _).eq] }
  have hτ : ∀ (n : Fin r → ℤ) (φ : F),
      τ (Multiplicative.ofAdd (n, φ)) = commutingPower a ha n * χ (Multiplicative.ofAdd φ) :=
    fun n φ => rfl
  have hwalk1 : ∀ (i : Fin r) (b : (Fin r → ℤ) × F) (t : ℤ), b ∈ box r F j →
      b + (Pi.single i t, 0) ∈ box r F j →
      ((a i ^ t : GL (Fin p) k) : Matrix (Fin p) (Fin p) k) * Pf b =
        Pf (b + (Pi.single i t, 0)) := by
    intro i b t hb hbt
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg t
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]
      have key := pow_mul_eq_of_step (P := Pf) i (T (Pi.single i 1, 0)) 1
        (fun b hb => hTP _ (he i) b hb) m b fun m' hm' =>
          add_single_mem_box i hb hbt (Or.inl ⟨by positivity, by
            rw [one_mul]
            exact_mod_cast hm'⟩)
      rw [one_mul] at key
      exact key
    · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      have hstep : ∀ b ∈ box r F j, T (-(Pi.single i 1, 0)) * Pf b =
          Pf (b + (Pi.single i (-1), 0)) := fun b hb => by
        rw [hTP _ (hne i) b hb]
        congr 1
        rw [Prod.neg_mk, neg_zero, Pi.single_neg]
      have key := pow_mul_eq_of_step (P := Pf) i (T (-(Pi.single i 1, 0))) (-1) hstep m b
        fun m' hm' => add_single_mem_box i hb hbt (Or.inr ⟨by
          have : (m' : ℤ) ≤ m := by exact_mod_cast hm'
          linarith, by
          have : (0 : ℤ) ≤ m' := by positivity
          linarith⟩)
      rw [show (-1 : ℤ) * m = -m by ring] at key
      exact key
  have hwalk : ∀ (s : Finset (Fin r)) (n : Fin r → ℤ) (φ : F), (∀ i ∉ s, n i = 0) →
      (n, φ) ∈ box r F j →
      ((τ (Multiplicative.ofAdd (n, φ)) : GL (Fin p) k) : Matrix (Fin p) (Fin p) k) * Pf 0 =
        Pf (n, φ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro n φ hn _
      have hn0 : n = 0 := funext fun i => hn i (by simp)
      subst hn0
      rw [hτ, hcp0, one_mul]
      show T (0, φ) * Pf 0 = Pf (0, φ)
      rw [hTP _ (hc φ) 0 (zero_mem_box _), zero_add]
    | @insert i s hi ih =>
      intro n φ hn hu
      set n' := Function.update n i 0 with hn'def
      have hn' : ∀ l ∉ s, n' l = 0 := by
        intro l hl
        by_cases hli : l = i
        · subst hli
          simp [hn'def]
        · simp only [hn'def, Function.update_apply, ite_eq_right hli]
          exact hn l (by simp [hli, hl])
      have hu' : (n', φ) ∈ box r F j := mem_box.2 fun l => by
        by_cases hli : l = i
        · subst hli
          simp [hn'def]
        · simp only [hn'def, Function.update_apply, ite_eq_right hli]
          exact mem_box.1 hu l
      have hsplit : ((n, φ) : (Fin r → ℤ) × F) = (n', φ) + (Pi.single i (n i), 0) := by
        refine Prod.ext (funext fun l => ?_) (by simp)
        by_cases hli : l = i
        · subst hli
          simp [hn'def]
        · simp [hn'def, hli]
      rw [hsplit, add_comm, ofAdd_add, map_mul, Units.val_mul, Matrix.mul_assoc,
        ih n' φ hn' hu', hτ, ofAdd_zero, map_one, mul_one, commutingPower_single, add_comm]
      exact hwalk1 i _ _ hu' (hsplit ▸ hu)
  refine ⟨τ, O 0, Pf 0, fun u hu => ?_⟩
  obtain ⟨n, φ⟩ := u
  rw [Matrix.mul_assoc, hwalk Finset.univ n φ (fun i hi => absurd (Finset.mem_univ i) hi) hu,
    ← hZ 0 (zero_mem_box _) _ (box_mono (by omega) hu), zero_add]

end P0052
