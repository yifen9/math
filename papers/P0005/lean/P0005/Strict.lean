module

public import P0005.Explicit
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace P0005

open B0021 B0021.Statements Finset

universe u

section General

variable {K : Type*} [CommSemiring K]

theorem restricts_of_comp' {α β : Type*} [Fintype α] (S : Tensor α K) {T : Tensor β K}
    (f : Fin 4 → β → α) (hT : ∀ y, T y = S fun i => f i (y i)) : Restricts S T := by
  classical
  refine ⟨fun i y x => if x = f i y then 1 else 0, fun y => ?_⟩
  rw [hT y, Fintype.sum_eq_single (fun i => f i (y i))]
  · simp
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul]

theorem sum_flag_split' {F κ : Type*} [Fintype F] [Fintype κ] (φ : (Fin 4 → F × κ) → K) :
    ∑ x, φ x = ∑ u : Fin 4 → F, ∑ v : Fin 4 → κ, φ fun i => (u i, v i) := by
  rw [← (flagPowerEquiv F κ 4).sum_comp, Fintype.sum_prod_type]
  rfl

def kron {α β : Type*} (X : Tensor α K) (Y : Tensor β K) : Tensor (α × β) K :=
  fun w => X (fun i => (w i).1) * Y (fun i => (w i).2)

theorem restricts_kron {α β : Type*} [Fintype α] [Fintype β] [DecidableEq (Fin 4 → β)]
    (X : Tensor α K) (Y : Tensor β K) :
    Restricts (flagSum fun _ : (Fin 4 → β) => X) (kron X Y) := by
  classical
  refine ⟨fun i w v => (if v.2 = w.1 then 1 else 0) * (if v.1 i = w.2 then 1 else 0) *
    (if i = 0 then Y v.1 else 1), fun w => ?_⟩
  rw [sum_flag_split', Fintype.sum_eq_single (fun _ i => (w i).2)]
  · rw [Fintype.sum_eq_single (fun i => (w i).1)]
    · simp [flagSum, kron, mul_comm]
    · intro v hv
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (mem_univ i) (by simp [hi])) _
  · intro u hu
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hc : ∀ i, u i = u 0
    · have h0 : u 0 ≠ fun i => (w i).2 := fun h => hu (funext fun i => (hc i).trans h)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (mem_univ i) (by simp [hc i, hi])) _
    · exact mul_eq_zero_of_right _ (by simp [flagSum, hc])

theorem restricts_regroup {Z G κ : Type*} [Fintype Z] [Fintype G] [Fintype κ] [DecidableEq Z]
    [DecidableEq G] (B : G → Tensor κ K) :
    Restricts (flagSum fun x : Z × G => B x.2) (flagSum fun _ : Z => flagSum B) := by
  refine restricts_of_comp' _ (fun _ y => ((y.1, y.2.1), y.2.2)) fun y => ?_
  unfold flagSum
  split_ifs <;> simp_all [Prod.ext_iff]

theorem restricts_kron_tensorPower {ι : Type*} [Fintype ι] (S : Tensor ι K) (a b : ℕ) :
    Restricts (kron (tensorPower S a) (tensorPower S b)) (tensorPower S (a + b)) :=
  restricts_of_comp' _ (fun _ y => (fun k => y (Fin.castAdd b k), fun k => y (Fin.natAdd a k)))
    fun y => by simp only [kron, tensorPower, Fin.prod_univ_add]

end General

section Rows

theorem column_zero (s : ℕ) (t : Option (Fin 6)) : column s t (fun _ => 0) = 1 := by
  cases t <;> simp [column, blank]

theorem restricts_rowTensor_drop' (s : ℕ) [NeZero s] {R R' : Type*} [Fintype R] [Fintype R']
    [DecidableEq R] [DecidableEq R'] {lay : R → Option (Fin 6)} {lay' : R' → Option (Fin 6)}
    (ρ : R' ↪ R)
    (h₁ : ∀ r, lay (ρ r) = lay' r) : Restricts (rowTensor s lay) (rowTensor s lay') := by
  refine restricts_of_comp' _ (fun _ z => Function.extend ρ z fun _ => 0) fun y => ?_
  simp only [rowTensor]
  rw [← Finset.prod_mul_prod_compl (univ.map ρ), Finset.prod_map]
  have hc : ∏ r ∈ (univ.map ρ)ᶜ,
      column s (lay r) (fun i => Function.extend ρ (y i) (fun _ => 0) r) = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    have hn : ¬∃ r', ρ r' = r := by
      rintro ⟨r', rfl⟩
      exact (Finset.mem_compl.mp hr) (Finset.mem_map_of_mem ρ (mem_univ r'))
    simp only [Function.extend_apply' _ _ _ hn]
    exact column_zero s _
  rw [hc, mul_one]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [h₁ r]
  simp only [ρ.injective.extend_apply]

theorem exists_embed {R R' : Type*} [Fintype R] [Fintype R'] {lay : R → Option (Fin 6)}
    {lay' : R' → Option (Fin 6)} (h : ∀ t, #{r | lay' r = t} ≤ #{r | lay r = t}) :
    ∃ ρ : R' ↪ R, ∀ r, lay (ρ r) = lay' r := by
  have hcard : ∀ t, Fintype.card {r' // lay' r' = t} ≤ Fintype.card {r // lay r = t} := by
    intro t
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h t
  let emb : ∀ t, {r' // lay' r' = t} ↪ {r // lay r = t} := fun t =>
    (Function.Embedding.nonempty_of_card_le (hcard t)).some
  let f : R' → R := fun r' => (emb (lay' r') ⟨r', rfl⟩).val
  have hf : ∀ t (x : {r' // lay' r' = t}), f x.val = (emb t x).val := by
    rintro t ⟨x, rfl⟩
    rfl
  have hlay : ∀ r', lay (f r') = lay' r' := fun r' => (emb (lay' r') ⟨r', rfl⟩).property
  refine ⟨⟨f, fun a b hab => ?_⟩, hlay⟩
  have hl : lay' b = lay' a := by rw [← hlay a, ← hlay b, hab]
  have ha := hf (lay' a) ⟨a, rfl⟩
  have hb := hf (lay' a) ⟨b, hl⟩
  exact congrArg Subtype.val
    ((emb (lay' a)).injective (Subtype.ext (ha.symm.trans (hab.trans hb))))

theorem mapGraph_one (g : Graph) : mapGraph 1 g = g := by
  funext e
  fin_cases e <;> simp [mapGraph, edgeMap, edgeOf, ends, ← Equiv.Perm.inv_def]

end Rows

section Flags

variable {N k : ℕ}

def ins (φ : (Fin 2 → Fin N) → (Fin 3 → Fin N)) (w : Fin 3 → Fin N) (i : Fin (k + 1))
    (g : Fin (k * 2) → Fin N) : Fin (k + 1) → Fin 3 → Fin N :=
  Fin.insertNth (α := fun _ => Fin 3 → Fin N) i w fun l => φ fun t => g (finProdFinEquiv (l, t))

def flat (F : Fin (k + 1) → Fin 3 → Fin N) : Fin ((k + 1) * 3) → Fin N :=
  fun j => F (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

theorem flat_apply (F : Fin (k + 1) → Fin 3 → Fin N) (l : Fin (k + 1)) (t : Fin 3) :
    flat F (finProdFinEquiv (l, t)) = F l t := by
  simp [flat]

theorem sum_flat {M : Type*} [AddCommMonoid M] (G : Fin N → M) (F : Fin (k + 1) → Fin 3 → Fin N) :
    ∑ j, G (flat F j) = ∑ l, ∑ t, G (F l t) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [flat_apply]

theorem sum_pairs {M : Type*} [AddCommMonoid M] (G : Fin N → M) (g : Fin (k * 2) → Fin N) :
    ∑ j, G (g j) = ∑ l, ∑ t, G (g (finProdFinEquiv (l, t))) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

theorem flat_injective : Function.Injective (flat (k := k) (N := N)) := by
  intro F F' h
  funext l t
  rw [← flat_apply F l t, ← flat_apply F' l t, h]

theorem ins_injective {φ : (Fin 2 → Fin N) → (Fin 3 → Fin N)} (hφ : Function.Injective φ)
    {w : Fin 3 → Fin N} (hw : ∀ f, φ f ≠ w) {i i' : Fin (k + 1)} {g g' : Fin (k * 2) → Fin N}
    (h : ins φ w i g = ins φ w i' g') : i = i' ∧ g = g' := by
  have hi : i = i' := by
    by_contra hne
    obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hne
    have := congrFun h i
    rw [ins, ins, Fin.insertNth_apply_same, ← hz, Fin.insertNth_apply_succAbove] at this
    exact hw _ this.symm
  subst hi
  refine ⟨rfl, funext fun j => ?_⟩
  have hl : ∀ l, (fun t => g (finProdFinEquiv (l, t))) = fun t => g' (finProdFinEquiv (l, t)) :=
    fun l => hφ (by
      have := congrFun h (i.succAbove l)
      rwa [ins, ins, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at this)
  rw [← finProdFinEquiv.apply_symm_apply j]
  exact congrFun (hl _) _

theorem block {s D : ℕ} [NeZero s] {p q : Fin N → Graph} (hp : ∀ k e, p k e ≤ D)
    (hq : ∀ k e, q k e ≤ D)
    (φ : (Fin 2 → Fin N) → (Fin 3 → Fin N)) (hφ : ∀ f, ∑ j, q (φ f j) = ∑ j, p (f j))
    (w : Fin 3 → Fin N) (i : Fin (k + 1)) (g : Fin (k * 2) → Fin N) :
    Restricts (rowTensor s (powerLayout D 1 q (flat (ins φ w i g))))
      (rowTensor s (powerLayout D 1 p g)) := by
  classical
  have hE : ∀ e, ∑ j, q (flat (ins φ w i g) j) e = ∑ t, q (w t) e + ∑ j, p (g j) e := by
    intro e
    rw [sum_flat (fun x => q x e), Fin.sum_univ_succAbove _ i, sum_pairs (fun x => p x e)]
    simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simpa only [Finset.sum_apply] using congrFun (hφ fun t => g (finProdFinEquiv (l, t))) e
  have hA : ∑ e, ∑ t, q (w t) e ≤ 6 * (3 * D) := by
    calc ∑ e, ∑ t, q (w t) e ≤ ∑ _e : Fin 6, ∑ _t : Fin 3, D :=
          Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun t _ => hq _ _
      _ = 6 * (3 * D) := by simp
  have hcount : ∀ t, #{r | powerLayout D 1 p g r = t} ≤
      #{r | powerLayout D 1 q (flat (ins φ w i g)) r = t} := by
    intro t
    cases t with
    | some e =>
      rw [count_powerLayout D 1 p hp, count_powerLayout D 1 q hq]
      simp only [mapGraph_one]
      rw [hE e]
      exact Nat.le_add_left _ _
    | none =>
      have a := count_none_powerLayout D 1 p hp g
      have b := count_none_powerLayout D 1 q hq (flat (ins φ w i g))
      rw [Finset.sum_comm, Finset.sum_congr rfl fun e _ => hE e, Finset.sum_add_distrib,
        Finset.sum_comm (f := fun x y => p (g y) x)] at b
      have c : (k + 1) * 3 * (6 * D) = k * 2 * (6 * D) + 6 * (3 * D) + k * (6 * D) := by ring
      rw [c] at b
      omega
  obtain ⟨ρ, hρ⟩ := exists_embed hcount
  exact restricts_rowTensor_drop' s ρ hρ

end Flags

theorem map_sum_two' {N : ℕ} (p : Fin N → Graph) :
    univ.val.map (fun f : Fin 2 → Fin N => ∑ j, p (f j)) =
      combine (univ.val.map p) (univ.val.map p) :=
  (map_sum_succ (k := 1) p).trans (by rw [map_sum_one])

theorem map_sum_three' {N : ℕ} (p : Fin N → Graph) :
    univ.val.map (fun f : Fin 3 → Fin N => ∑ j, p (f j)) =
      combine (univ.val.map p) (combine (univ.val.map p) (univ.val.map p)) :=
  (map_sum_succ (k := 2) p).trans (by rw [map_sum_two'])

instance cellDecEq (N D s : ℕ) : DecidableEq (Fin 3 → Fin N × (Fin 6 × Fin D → Slot s)) :=
  inferInstance

instance flagDecEq (N D s : ℕ) :
    DecidableEq (Fin 4 → Fin 3 → Fin N × (Fin 6 × Fin D → Slot s)) :=
  fun a b => decidable_of_iff (∀ i, a i = b i) funext_iff.symm

theorem chain (K : Type*) [CommSemiring K] (s D : ℕ) [NeZero s] {N k : ℕ}
    {p q : Fin N → Graph} (hp : ∀ k e, p k e ≤ D) (hq : ∀ k e, q k e ≤ D)
    (φ : (Fin 2 → Fin N) ↪ (Fin 3 → Fin N)) (hφ : ∀ f, ∑ j, q (φ f j) = ∑ j, p (f j))
    (w : Fin 3 → Fin N) (hw : ∀ f, φ f ≠ w)
    (e : (Fin 4 → Fin 3 → Fin N × (Fin 6 × Fin D → Slot s)) ≃ Fin (k + 1)) :
    Restricts (tensorPower (castTensor K (listTensor s D q)) ((k + 1) * 3))
      (tensorPower (castTensor K (listTensor s D p)) (k * 2 + 3)) := by
  let E : (Fin 4 → Fin 3 → Fin N × (Fin 6 × Fin D → Slot s)) × (Fin (k * 2) → Fin N) ↪
      (Fin ((k + 1) * 3) → Fin N) :=
    ⟨fun x => flat (ins φ w (e x.1) x.2), fun x y hxy => by
      obtain ⟨h₁, h₂⟩ := ins_injective φ.injective hw (flat_injective hxy)
      exact Prod.ext (e.injective h₁) h₂⟩
  have h₁ := restricts_powerForm K s D ((k + 1) * 3) 1 q
  rw [relabel_one, powerForm, castTensor_flagSum] at h₁
  have h₂ := restricts_flagSum_embed (κ' := Fin (k * 2) × (Fin 6 × Fin D) → Slot s)
    (B := fun F : Fin ((k + 1) * 3) → Fin N => castTensor K (rowTensor s (powerLayout D 1 q F)))
    (B' := fun x : (Fin 4 → Fin 3 → Fin N × (Fin 6 × Fin D → Slot s)) × (Fin (k * 2) → Fin N) =>
      castTensor K (rowTensor s (powerLayout D 1 p x.2))) E
    fun x => restricts_cast K (block hp hq φ hφ w (e x.1) x.2)
  have hP := restricts_of_powerForm K s D (k * 2) 1 p
  rw [relabel_one, powerForm, castTensor_flagSum] at hP
  have h₄ := restricts_flagSum_embed
    (B := fun _ : Fin 4 → Fin 3 → Fin N × (Fin 6 × Fin D → Slot s) =>
      flagSum fun g : Fin (k * 2) → Fin N => castTensor K (rowTensor s (powerLayout D 1 p g)))
    (B' := fun _ : Fin 4 → Fin 3 → Fin N × (Fin 6 × Fin D → Slot s) =>
      tensorPower (castTensor K (listTensor s D p)) (k * 2))
    (Equiv.refl (Fin 4 → Fin 3 → Fin N × (Fin 6 × Fin D → Slot s))).toEmbedding fun _ => hP
  refine restricts_trans h₁ ?_
  refine restricts_trans h₂ ?_
  refine restricts_trans (restricts_regroup (Z := Fin 4 → Fin 3 → Fin N × (Fin 6 × Fin D → Slot s))
    fun g : Fin (k * 2) → Fin N => castTensor K (rowTensor s (powerLayout D 1 p g))) ?_
  refine restricts_trans h₄ ?_
  refine restricts_trans (restricts_kron (tensorPower (castTensor K (listTensor s D p)) (k * 2))
    (tensorPower (castTensor K (listTensor s D p)) 3)) ?_
  exact restricts_kron_tensorPower _ (k * 2) 3

theorem exists_restricts (K : Type*) [CommSemiring K] (s D : ℕ) [NeZero s] {N : ℕ} (hN : 2 ≤ N)
    {p q : Fin N → Graph} (hp : ∀ k e, p k e ≤ D) (hq : ∀ k e, q k e ≤ D)
    (h : combine (univ.val.map p) (univ.val.map p) ≤
      combine (univ.val.map q) (combine (univ.val.map q) (univ.val.map q))) :
    ∃ m h', 0 < m ∧ 2 * m < 3 * h' ∧
      Restricts (tensorPower (castTensor K (listTensor s D q)) m)
        (tensorPower (castTensor K (listTensor s D p)) h') := by
  obtain ⟨φ, hφ⟩ := exists_embedding_of_map_le
    (f := fun f : Fin 2 → Fin N => ∑ j, p (f j)) (g := fun f : Fin 3 → Fin N => ∑ j, q (f j))
    (by rw [map_sum_two', map_sum_three']; exact h)
  obtain ⟨w, hw⟩ : ∃ w, ∀ f, φ f ≠ w := by
    by_contra hc
    push Not at hc
    have h₁ := Fintype.card_le_of_surjective φ hc
    simp only [Fintype.card_fun, Fintype.card_fin] at h₁
    have h₂ : N ^ 2 < N ^ 3 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    omega
  have : Nonempty (Fin 3 → Fin N × (Fin 6 × Fin D → Slot s)) :=
    ⟨fun _ => (⟨0, by omega⟩, fun _ => 0)⟩
  obtain ⟨k, hk⟩ : ∃ k,
      Fintype.card (Fin 4 → Fin 3 → Fin N × (Fin 6 × Fin D → Slot s)) = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  exact ⟨(k + 1) * 3, k * 2 + 3, by omega, by omega,
    chain K s D hp hq φ hφ w hw (Fintype.equivFinOfCardEq hk)⟩

theorem two_thirds_lt {K : Type*} [CommSemiring K] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S : Tensor ι K} {T : Tensor κ K} {m h : ℕ} (hm : 0 < m) (hmh : 2 * m < 3 * h)
    (hr : Restricts (tensorPower S m) (tensorPower T h)) : 2 / 3 < conversionRate S T := by
  refine lt_of_lt_of_le ?_ (le_conversionRate hm hr)
  rw [ENNReal.lt_div_iff_mul_lt (by simp [hm.ne']) (by simp), mul_comm, ← mul_div_assoc,
    ENNReal.div_lt_iff (by simp) (by simp)]
  exact_mod_cast (show m * 2 < h * 3 by omega)

theorem two_le_card {n N : ℕ} (hn : 0 < n) {p q : Fin N → Graph}
    (h : TwoThirdsPair n (univ.val.map p) (univ.val.map q)) : 2 ≤ N := by
  have hne : triangle n 2 ≠ triangle n 0 := fun H => by
    have := congrFun H 3
    simp [triangle] at this
    omega
  have hm : triangle n 2 ∈ (univ.val.map p).erase (triangle n 0) :=
    (Multiset.mem_erase_of_ne hne).mpr (h.common (triangle n 2) (by simp)).1
  have hc := Multiset.card_erase_add_one h.top
  have hN : Multiset.card (univ.val.map p) = N := by simp
  have hpos := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hm⟩
  omega

theorem strict_of_twoThirds (K : Type*) [CommSemiring K] (s D : ℕ) [NeZero s] {n N : ℕ}
    (hn : 0 < n) {p q : Fin N → Graph} (h : TwoThirdsPair n (univ.val.map p) (univ.val.map q))
    (hp : ∀ k e, p k e ≤ D) (hq : ∀ k e, q k e ≤ D) :
    2 / 3 < conversionRate (castTensor K (listTensor s D p)) (castTensor K (listTensor s D q)) ∧
      2 / 3 < conversionRate (castTensor K (listTensor s D q))
        (castTensor K (listTensor s D p)) := by
  have hN := two_le_card hn h
  obtain ⟨m, h', hm, hmh, hr⟩ := exists_restricts K s D hN hq hp h.blocks'
  obtain ⟨m₂, h₂, hm₂, hmh₂, hr₂⟩ := exists_restricts K s D hN hp hq h.blocks
  exact ⟨two_thirds_lt hm hmh hr, two_thirds_lt hm₂ hmh₂ hr₂⟩

theorem prop_strict (n : ℕ) (hn : 0 < n) (p q : Fin (Nj (jOf n)) → Graph)
    (hp : univ.val.map p = Pj (jOf n)) (hq : univ.val.map q = Qj (jOf n)) (K : Type u)
    [Field K] :
    2 / 3 < conversionRate (castTensor K (listT (jOf n) p)) (castTensor K (listT (jOf n) q)) ∧
      2 / 3 < conversionRate (castTensor K (listT (jOf n) q))
        (castTensor K (listT (jOf n) p)) := by
  have hj : 0 < jOf n := by
    unfold jOf
    omega
  have hpq := twoThirds (jOf n) hj
  rw [← hp, ← hq] at hpq
  have hbp : ∀ k e, p k e ≤ Dj (jOf n) := fun k e =>
    hpq.le_bound _ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem p (mem_univ k)))) e
  have hbq : ∀ k e, q k e ≤ Dj (jOf n) := fun k e =>
    hpq.le_bound _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem q (mem_univ k)))) e
  exact strict_of_twoThirds K _ _ (by omega) hpq hbp hbq

end P0005
