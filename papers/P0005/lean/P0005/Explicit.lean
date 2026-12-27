module

public import B0021.Verify
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace P0005

open B0021 B0021.Statements Finset

open MvPolynomial (X C monomial eval₂Hom support_X support_add
  support_neg support_mul X_pow_eq_monomial C_mul_monomial monomial_mul_monomial)

open scoped Pointwise

universe u

section Polynomial

variable {R : Type*} [CommRing R]

def geo (z : R) (n : ℕ) : R := ∑ k ∈ range n, z ^ k

def wSum (a : R) (n : ℕ) : R := ∑ k ∈ Icc 1 n, (k : R) * a ^ (k - 1)

def vSum (a f : R) (n : ℕ) : R := ∑ k ∈ range (n - 1), ∑ k' ∈ range (n - 1 - k), a ^ k * f ^ k'

def alpha (b c d e : R) : R := b + c - d - e

def hTerm (a b c d e : R) : R := a * alpha b c d e - (b * c - d * e)

def cTerm (a b c d e : R) (n : ℕ) : R :=
  (a - d) * c ^ n * geo e n + (a - e) * b ^ n * geo d n +
  (b - a) * e ^ n * geo c n + (c - a) * d ^ n * geo b n

def mTerm (a b c d e f : R) (n : ℕ) : R :=
  cTerm a b c d e n - geo a n * alpha b c d e - (wSum a n - vSum a f n) * hTerm a b c d e

def phi (a b c d e f : R) (n : ℕ) : R :=
  (b * c) ^ n - (d * e) ^ n + (f ^ n - 1) * alpha (b ^ n) (c ^ n) (d ^ n) (e ^ n) +
    (f - 1) * geo a n * mTerm a b c d e f n

def gap (a b c d e f : R) (n : ℕ) : R := (d * e * f) ^ n - (b * c * f) ^ n + phi a b c d e f n

end Polynomial

def Phi (n : ℕ) : MvPolynomial (Fin 6) ℤ := phi (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) n

def Lplus (n : ℕ) : Multiset Graph :=
  ∑ m ∈ (Phi n).support, Multiset.replicate ((Phi n).coeff m).toNat (⇑m : Graph)

def Lminus (n : ℕ) : Multiset Graph :=
  ∑ m ∈ (Phi n).support, Multiset.replicate (-(Phi n).coeff m).toNat (⇑m : Graph)

def spare (g : Graph) : Multiset Graph := {2 • g} + 4 • {g} + 4 • {0}

def Zj (j : ℕ) : Multiset Graph := spare (triangle j 0) + spare (triangle j 1)

def Yj (j : ℕ) : Multiset Graph :=
  Lplus (3 * j) + Lminus (3 * j) + Zj j +
    {triangle (3 * j) 2, triangle (3 * j) 3, anchor (3 * j)}

def Pj (j : ℕ) : Multiset Graph := {triangle (3 * j) 0} + Lplus (3 * j) + Zj j + Yj j

def Qj (j : ℕ) : Multiset Graph := {triangle (3 * j) 1} + Lminus (3 * j) + Zj j + Yj j

abbrev jOf (n : ℕ) : ℕ := (n + 2) / 3

abbrev Nj (j : ℕ) : ℕ := Multiset.card (Pj j)

abbrev Dj (j : ℕ) : ℕ := 4 * (3 * j) + 1

abbrev sj (j : ℕ) : ℕ := (Nj j + 1) ^ 2

instance (j : ℕ) : NeZero (sj j) := ⟨pow_ne_zero 2 (Nat.succ_ne_zero _)⟩

abbrev listT (j : ℕ) (p : Fin (Nj j) → Graph) :
    Tensor (Fin (Nj j) × (Fin 6 × Fin (Dj j) → Slot (sj j))) ℕ :=
  listTensor (sj j) (Dj j) p

def enum (L : Multiset Graph) (N : ℕ) (h : L.toList.length = N) : Fin N → Graph :=
  fun k => L.toList.get (k.cast h.symm)

section Identities

variable {R : Type*} [CommRing R]

theorem geo_succ (a : R) (n : ℕ) : geo a (n + 1) = 1 + a * geo a n := by
  simp only [geo]
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp [pow_succ, mul_comm]

theorem wSum_succ (a : R) (n : ℕ) : wSum a (n + 1) = wSum a n + ((n + 1 : ℕ) : R) * a ^ n := by
  simp only [wSum]
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Nat.add_sub_cancel]

theorem vSum_succ (a f : R) (n : ℕ) : vSum a f (n + 1) = geo f n + a * vSum a f n := by
  cases n with
  | zero => simp [vSum, geo]
  | succ m =>
    simp only [vSum, geo, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ', add_comm, Finset.mul_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, show m + 1 - (k + 1) = m - k by omega]
      refine Finset.sum_congr rfl fun k' _ => ?_
      ring

theorem geo_one (n : ℕ) : geo (1 : R) n = n := by
  simp [geo]

theorem geo_mul (a : R) (n : ℕ) : (a - 1) * geo a n = a ^ n - 1 :=
  mul_geom_sum a n

theorem vSum_mul (a f : R) (n : ℕ) : (f - a) * vSum a f n = geo f n - geo a n := by
  induction n with
  | zero => simp [vSum, geo]
  | succ n ih =>
    rw [vSum_succ, geo_succ, geo_succ]
    linear_combination a * ih

theorem wSum_mul (a : R) (n : ℕ) : (a - 1) * wSum a n = n * a ^ n - geo a n := by
  induction n with
  | zero => simp [wSum, geo]
  | succ n ih =>
    rw [wSum_succ, geo_succ, pow_succ, Nat.cast_succ]
    linear_combination ih + geo_mul a n

theorem gap_eq (a b c d e f : R) (n : ℕ) :
    gap a b c d e f n = (f - 1) *
      (geo f n * (d ^ n * e ^ n - b ^ n * c ^ n + alpha (b ^ n) (c ^ n) (d ^ n) (e ^ n)) +
        geo a n * mTerm a b c d e f n) := by
  unfold gap phi
  simp only [mul_pow]
  linear_combination
    -(d ^ n * e ^ n - b ^ n * c ^ n + alpha (b ^ n) (c ^ n) (d ^ n) (e ^ n)) * geo_mul f n

theorem gap_left (a b c d e f : R) (n : ℕ) : gap a d e b c f n = -gap a b c d e f n := by
  unfold gap phi mTerm cTerm hTerm alpha
  ring

theorem gap_right (a b c d e f : R) (n : ℕ) : gap a c b e d f n = gap a b c d e f n := by
  unfold gap phi mTerm cTerm hTerm alpha
  ring

theorem gap_middle (a e f : R) (n : ℕ) : gap a 1 f a e f n = 0 := by
  rw [gap_eq]
  apply mul_eq_zero_of_right
  unfold mTerm cTerm hTerm alpha
  rw [geo_one, one_pow]
  linear_combination
    (1 - e ^ n) * geo f n * geo_mul a n -
    geo a n * (f - a) * wSum_mul a n +
    geo a n * (a - 1) * vSum_mul a f n

theorem gap_six (x y z : R) (n : ℕ) :
    gap 1 x y x y z n = 0 ∧ gap x 1 z x y z n = 0 ∧ gap x z 1 y x z n = 0 ∧
      gap x x y 1 z z n = 0 ∧ gap x y x z 1 z n = 0 ∧ gap x y y z z 1 n = 0 := by
  refine ⟨?_, gap_middle _ _ _ _, ?_, ?_, ?_, ?_⟩
  · unfold gap phi mTerm cTerm hTerm alpha
    ring
  · rw [gap_right x 1 z x y z, gap_middle]
  · rw [gap_left x 1 z x y z, gap_middle, neg_zero]
  · rw [gap_right x x y 1 z z, gap_left x 1 z x y z, gap_middle, neg_zero]
  · rw [gap_eq, sub_self, zero_mul]

theorem map_phi {S : Type*} [CommRing S] (h : R →+* S) (a b c d e f : R) (n : ℕ) :
    h (phi a b c d e f n) = phi (h a) (h b) (h c) (h d) (h e) (h f) n := by
  simp only [phi, mTerm, cTerm, hTerm, alpha, geo, wSum, vSum, map_add, map_sub, map_one,
    map_mul, map_pow, map_sum, map_natCast]

theorem map_gap {S : Type*} [CommRing S] (h : R →+* S) (a b c d e f : R) (n : ℕ) :
    h (gap a b c d e f n) = gap (h a) (h b) (h c) (h d) (h e) (h f) n := by
  simp only [gap, map_add, map_sub, map_mul, map_pow, map_phi]

end Identities

section Graphs

theorem degrees_add (g h : Graph) : degrees (g + h) = degrees g + degrees h := by
  funext v
  fin_cases v <;> simp [degrees] <;> omega

theorem degrees_zero : degrees 0 = 0 := by
  funext v
  fin_cases v <;> rfl

theorem leafSum_add (c : Fin 4) (g h : Graph) :
    leafSum c (g + h) = leafSum c g + leafSum c h := by
  simp only [leafSum, degrees_add, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v = c <;> simp [hv]

theorem leafSum_zero_graph (c : Fin 4) : leafSum c 0 = 0 := by
  simp [leafSum, degrees_zero]

theorem leafSum_zero_apply (g : Graph) :
    leafSum 0 g = g 0 + g 1 + g 2 + 2 * g 3 + 2 * g 4 + 2 * g 5 := by
  simp [leafSum, degrees, Fin.sum_univ_four]
  omega

theorem leafSum_one_apply (g : Graph) :
    leafSum 1 g = g 0 + 2 * g 1 + 2 * g 2 + g 3 + g 4 + 2 * g 5 := by
  simp [leafSum, degrees, Fin.sum_univ_four]
  omega

end Graphs

def Bd (x : MvPolynomial (Fin 6) ℤ) (i j : ℕ) (r : Fin 4 → ℕ) : Prop :=
  ∀ m ∈ x.support, leafSum 0 ⇑m ≤ i ∧ leafSum 1 ⇑m ≤ j ∧ degrees ⇑m ≤ r

macro "vec_le" : tactic =>
  `(tactic| (intro k; simp only [Pi.sup_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    fin_cases k <;> simp <;> omega))

namespace Bd

variable {x y : MvPolynomial (Fin 6) ℤ} {i j k l : ℕ} {r z : Fin 4 → ℕ}

theorem weaken (h : Bd x i j r) (hi : i ≤ k) (hj : j ≤ l) (hr : r ≤ z) : Bd x k l z :=
  fun m hm => ⟨(h m hm).1.trans hi, (h m hm).2.1.trans hj, (h m hm).2.2.trans hr⟩

theorem zero : Bd 0 0 0 0 := by simp [Bd]

theorem one : Bd 1 0 0 0 := by
  intro m hm
  have hm0 : m = 0 := by simpa using hm
  subst hm0
  simp [leafSum_zero_graph, degrees_zero]

theorem var (e : Fin 6) : Bd (X e) (leafSum 0 (Pi.single e 1)) (leafSum 1 (Pi.single e 1))
    (degrees (Pi.single e 1)) := by
  intro m hm
  rw [support_X, Finset.mem_singleton] at hm
  subst hm
  rw [Finsupp.single_eq_pi_single]
  exact ⟨le_rfl, le_rfl, le_rfl⟩

theorem add (h : Bd x i j r) (g : Bd y k l z) : Bd (x + y) (max i k) (max j l) (r ⊔ z) := by
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with hx | hx
  · obtain ⟨p, q, t⟩ := h m hx
    exact ⟨le_max_of_le_left p, le_max_of_le_left q, t.trans le_sup_left⟩
  · obtain ⟨p, q, t⟩ := g m hx
    exact ⟨le_max_of_le_right p, le_max_of_le_right q, t.trans le_sup_right⟩

theorem neg (h : Bd x i j r) : Bd (-x) i j r := by
  intro m hm
  rw [support_neg] at hm
  exact h m hm

theorem sub (h : Bd x i j r) (g : Bd y k l z) : Bd (x - y) (max i k) (max j l) (r ⊔ z) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem mul (h : Bd x i j r) (g : Bd y k l z) : Bd (x * y) (i + k) (j + l) (r + z) := by
  intro m hm
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y hm)
  obtain ⟨x0, x1, xr⟩ := h m₁ h₁
  obtain ⟨y0, y1, yr⟩ := g m₂ h₂
  rw [Finsupp.coe_add, leafSum_add, leafSum_add, degrees_add]
  exact ⟨by omega, by omega, fun v => Nat.add_le_add (xr v) (yr v)⟩

theorem pow (h : Bd x i j r) (n : ℕ) : Bd (x ^ n) (i * n) (j * n) (n • r) := by
  induction n with
  | zero => simpa using Bd.one
  | succ n ih =>
    rw [pow_succ, Nat.mul_add_one, Nat.mul_add_one, succ_nsmul]
    exact ih.mul h

theorem natCast_mul (h : Bd x i j r) (n : ℕ) : Bd ((n : MvPolynomial (Fin 6) ℤ) * x) i j r := by
  induction n with
  | zero =>
    simpa using Bd.zero.weaken (Nat.zero_le i) (Nat.zero_le j) (fun _ => Nat.zero_le _)
  | succ n ih => simpa [add_mul] using ih.add h

theorem of_geo (h : Bd x i j r) (n : ℕ) :
    Bd (geo x n) (i * (n - 1)) (j * (n - 1)) ((n - 1) • r) := by
  induction n with
  | zero => simpa [geo] using Bd.zero
  | succ n ih =>
    cases n with
    | zero => simpa [geo] using Bd.one
    | succ n =>
      rw [geo_succ]
      apply (Bd.one.add (h.mul ih)).weaken
      · simp [Nat.mul_succ]
        omega
      · simp [Nat.mul_succ]
        omega
      intro k
      simp [Pi.sup_apply, add_mul, add_comm]

theorem X_zero : Bd (X 0) 1 1 ![1, 1, 0, 0] := (var 0).weaken (by decide) (by decide) (by decide)
theorem X_one : Bd (X 1) 1 2 ![1, 0, 1, 0] := (var 1).weaken (by decide) (by decide) (by decide)
theorem X_two : Bd (X 2) 1 2 ![1, 0, 0, 1] := (var 2).weaken (by decide) (by decide) (by decide)
theorem X_three : Bd (X 3) 2 1 ![0, 1, 1, 0] := (var 3).weaken (by decide) (by decide) (by decide)
theorem X_four : Bd (X 4) 2 1 ![0, 1, 0, 1] := (var 4).weaken (by decide) (by decide) (by decide)
theorem X_five : Bd (X 5) 2 2 ![0, 0, 1, 1] := (var 5).weaken (by decide) (by decide) (by decide)

theorem of_wSum (n : ℕ) : Bd (wSum (X 0) n) (n - 1) (n - 1) ![n - 1, n - 1, 0, 0] := by
  induction n with
  | zero =>
    simp only [wSum, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
    apply Bd.zero.weaken <;> decide
  | succ n ih =>
    rw [wSum_succ]
    apply (ih.add ((X_zero.pow n).natCast_mul (n + 1))).weaken
    · omega
    · omega
    intro k
    simp only [Pi.sup_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases k <;> simp

theorem of_vSum (n : ℕ) :
    Bd (vSum (X 0) (X 5) n) (2 * (n - 1)) (2 * (n - 1)) (fun _ => n - 1) := by
  induction n with
  | zero =>
    simp only [vSum, Nat.zero_sub, Finset.range_zero, Finset.sum_empty]
    apply Bd.zero.weaken <;> decide
  | succ n ih =>
    rw [vSum_succ]
    cases n with
    | zero =>
      simp only [vSum, geo, Nat.zero_sub, Finset.range_zero, Finset.sum_empty, mul_zero,
        add_zero]
      apply Bd.zero.weaken <;> decide
    | succ n =>
      apply ((X_five.of_geo _).add (X_zero.mul ih)).weaken <;> first | omega | vec_le

theorem cross (n : ℕ) (hn : 2 ≤ n) :
    Bd (cTerm (X 0) (X 1) (X 2) (X 3) (X 4) n) (3 * n) (3 * n)
      ![n + 1, n + 1, 2 * n - 1, 2 * n - 1] := by
  apply ((((X_zero.sub X_three).mul (X_two.pow n) |>.mul (X_four.of_geo n)).add
    (((X_zero.sub X_four).mul (X_one.pow n)).mul (X_three.of_geo n))).add
      (((X_one.sub X_zero).mul (X_four.pow n)).mul (X_two.of_geo n)) |>.add
      (((X_two.sub X_zero).mul (X_three.pow n)).mul (X_one.of_geo n))).weaken <;>
    first | omega | vec_le

theorem mid (n : ℕ) (hn : 2 ≤ n) :
    Bd (mTerm (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) n) (3 * n) (3 * n)
      ![n + 1, n + 1, 2 * n - 1, 2 * n - 1] := by
  have x : Bd (alpha (X 1) (X 2) (X 3) (X 4)) 2 2 ![1, 1, 1, 1] := by
    apply (((X_one.add X_two).sub X_three).sub X_four).weaken <;> decide
  have y : Bd (hTerm (X 0) (X 1) (X 2) (X 3) (X 4)) 4 4 ![2, 2, 1, 1] := by
    apply ((X_zero.mul x).sub ((X_one.mul X_two).sub (X_three.mul X_four))).weaken <;> decide
  have p := cross n hn
  have q := (X_zero.of_geo n).mul x
  have r := ((of_wSum n).sub (of_vSum n)).mul y
  apply ((p.sub q).sub r).weaken <;>
    first | omega | vec_le

theorem rest (n : ℕ) (hn : 2 ≤ n) :
    Bd (Phi n) (4 * n + 1) (4 * n + 1) (fun _ => 2 * n) := by
  have x : Bd (alpha (X 1 ^ n) (X 2 ^ n) (X 3 ^ n) (X 4 ^ n)) (2 * n) (2 * n)
      ![n, n, n, n] := by
    apply ((((X_one.pow n).add (X_two.pow n)).sub (X_three.pow n)).sub (X_four.pow n)).weaken <;>
      first | omega | vec_le
  have p := ((X_one.mul X_two).pow n).sub ((X_three.mul X_four).pow n)
  have q := ((X_five.pow n).sub Bd.one).mul x
  have r := ((X_five.sub Bd.one).mul (X_zero.of_geo n)).mul (mid n hn)
  apply ((p.add q).add r).weaken <;> first | omega | vec_le

end Bd

abbrev Table := Fin 6 → AddMonoidAlgebra ℤ (Fin 3 → ℕ)

def basisTerm (g : Graph) : Table := fun i => AddMonoidAlgebra.single (profile i g) 1

def inventory (p : Multiset Graph) : Table := (p.map basisTerm).sum

theorem basisTerm_zero : basisTerm 0 = 1 := by
  funext i
  have eq : profile i 0 = 0 := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  simp [basisTerm, eq, AddMonoidAlgebra.one_def]

theorem basisTerm_add (g h : Graph) : basisTerm (g + h) = basisTerm g * basisTerm h := by
  funext i
  have eq : profile i (g + h) = profile i g + profile i h := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [profile] <;> omega
  simp [basisTerm, eq, AddMonoidAlgebra.single_mul_single]

theorem basisTerm_nsmul (g : Graph) (n : ℕ) : basisTerm (n • g) = basisTerm g ^ n := by
  induction n with
  | zero => simp [basisTerm_zero]
  | succ n ih => rw [succ_nsmul, basisTerm_add, ih, pow_succ]

theorem inventory_cons (g : Graph) (p : Multiset Graph) :
    inventory (g ::ₘ p) = basisTerm g + inventory p := by
  simp [inventory]

theorem inventory_add (p q : Multiset Graph) :
    inventory (p + q) = inventory p + inventory q := by
  simp [inventory]

theorem inventory_replicate (k : ℕ) (g : Graph) :
    inventory (Multiset.replicate k g) = k • basisTerm g := by
  simp [inventory, Multiset.map_replicate, Multiset.sum_replicate]

theorem inventory_sum (s : Finset (Fin 6 →₀ ℕ)) (F : (Fin 6 →₀ ℕ) → Multiset Graph) :
    inventory (∑ m ∈ s, F m) = ∑ m ∈ s, inventory (F m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inventory]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, inventory_add, ih]

theorem coeff_inventory (p : Multiset Graph) (i : Fin 6) (x : Fin 3 → ℕ) :
    (inventory p i).coeff x = ((p.map (profile i)).count x : ℤ) := by
  classical
  induction p using Multiset.induction_on with
  | empty => simp [inventory]
  | cons g p ih =>
    rw [inventory_cons, Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      Multiset.map_cons, Multiset.count_cons]
    simp [basisTerm, Finsupp.single_apply, eq_comm, add_comm]

theorem mergeEquivalent_of_inventory {p q : Multiset Graph}
    (h : inventory p = inventory q) : MergeEquivalent p q := by
  classical
  intro i
  apply Multiset.ext.mpr
  intro x
  have eq := coeff_inventory p i x
  rw [h, coeff_inventory] at eq
  exact_mod_cast eq.symm

def ev : MvPolynomial (Fin 6) ℤ →+* Table :=
  eval₂Hom (Int.castRingHom Table) fun e => basisTerm (Pi.single e 1)

theorem ev_X (e : Fin 6) : ev (X e) = basisTerm (Pi.single e 1) := by
  simp [ev]

theorem ev_monomial (m : Fin 6 →₀ ℕ) : ev (monomial m 1) = basisTerm ⇑m := by
  induction m using Finsupp.induction_linear with
  | zero => simp [ev, basisTerm_zero]
  | add m₁ m₂ h₁ h₂ =>
    rw [← one_mul (1 : ℤ), ← monomial_mul_monomial, map_mul, h₁, h₂, Finsupp.coe_add, basisTerm_add]
  | single e k =>
    rw [← X_pow_eq_monomial, map_pow, ev_X, ← basisTerm_nsmul]
    congr 1
    funext i
    by_cases hi : i = e
    · subst hi
      simp
    · simp [hi]

theorem inventory_lists (n : ℕ) :
    inventory (Lplus n) - inventory (Lminus n) = ev (Phi n) := by
  rw [Lplus, Lminus, inventory_sum, inventory_sum, ← Finset.sum_sub_distrib]
  conv_rhs => rw [(Phi n).as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inventory_replicate, inventory_replicate, ← natCast_zsmul, ← natCast_zsmul, ← sub_smul,
    Int.toNat_sub_toNat_neg,
    show monomial m ((Phi n).coeff m) = C ((Phi n).coeff m) * monomial m 1 by
      rw [C_mul_monomial, mul_one],
    map_mul, ev_monomial, zsmul_eq_mul]
  simp [ev]

theorem gap_edge (n : ℕ) :
    gap (basisTerm ![1, 0, 0, 0, 0, 0]) (basisTerm ![0, 1, 0, 0, 0, 0])
      (basisTerm ![0, 0, 1, 0, 0, 0]) (basisTerm ![0, 0, 0, 1, 0, 0])
      (basisTerm ![0, 0, 0, 0, 1, 0]) (basisTerm ![0, 0, 0, 0, 0, 1]) n = 0 := by
  funext i
  let h := Pi.evalRingHom (fun _ : Fin 6 => AddMonoidAlgebra ℤ (Fin 3 → ℕ)) i
  change h (gap _ _ _ _ _ _ _) = 0
  rw [map_gap]
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := gap_six
    (AddMonoidAlgebra.single ![1, 0, 0] 1 : AddMonoidAlgebra ℤ (Fin 3 → ℕ))
    (AddMonoidAlgebra.single ![0, 1, 0] 1)
    (AddMonoidAlgebra.single ![0, 0, 1] 1) n
  dsimp only [h, Pi.evalRingHom_apply]
  have z0 : (![0, 0, 0] : Fin 3 → ℕ) = 0 := by
    funext j
    fin_cases j <;> rfl
  have z : (AddMonoidAlgebra.single ![0, 0, 0] 1 : AddMonoidAlgebra ℤ (Fin 3 → ℕ)) = 1 := by
    rw [z0, AddMonoidAlgebra.one_def]
  fin_cases i <;> simp [basisTerm, profile] <;> rw [z]
  exacts [h₀, h₁, h₂, h₃, h₄, h₅]

theorem basisTerm_triangle (n : ℕ) :
    basisTerm (triangle n 0) = (basisTerm ![0, 0, 0, 1, 0, 0] * basisTerm ![0, 0, 0, 0, 1, 0] *
      basisTerm ![0, 0, 0, 0, 0, 1]) ^ n ∧
    basisTerm (triangle n 1) = (basisTerm ![0, 1, 0, 0, 0, 0] * basisTerm ![0, 0, 1, 0, 0, 0] *
      basisTerm ![0, 0, 0, 0, 0, 1]) ^ n := by
  have h0 : triangle n 0 = n • (![0, 0, 0, 1, 1, 1] : Graph) := by
    funext j
    fin_cases j <;> simp [triangle]
  have h1 : triangle n 1 = n • (![0, 1, 1, 0, 0, 1] : Graph) := by
    funext j
    fin_cases j <;> simp [triangle]
  rw [h0, h1, basisTerm_nsmul, basisTerm_nsmul]
  simp only [← basisTerm_add]
  constructor <;> congr 2 <;> funext j <;> fin_cases j <;> rfl

theorem merge_balanced (n : ℕ) :
    MergeEquivalent (triangle n 0 ::ₘ Lplus n) (triangle n 1 ::ₘ Lminus n) := by
  apply mergeEquivalent_of_inventory
  rw [inventory_cons, inventory_cons]
  have hL := inventory_lists n
  have s : ∀ e : Fin 6, (Pi.single e 1 : Graph) =
      ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
        ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]] e := by decide
  have hE : ev (Phi n) = phi (basisTerm ![1, 0, 0, 0, 0, 0]) (basisTerm ![0, 1, 0, 0, 0, 0])
      (basisTerm ![0, 0, 1, 0, 0, 0]) (basisTerm ![0, 0, 0, 1, 0, 0])
      (basisTerm ![0, 0, 0, 0, 1, 0]) (basisTerm ![0, 0, 0, 0, 0, 1]) n := by
    rw [Phi, map_phi, ev_X, ev_X, ev_X, ev_X, ev_X, ev_X, s 0, s 1, s 2, s 3, s 4, s 5]
    rfl
  have z := gap_edge n
  unfold gap at z
  rw [← (basisTerm_triangle n).1, ← (basisTerm_triangle n).2, ← hE] at z
  linear_combination z + hL

theorem bounds_balanced (n : ℕ) (hn : 2 ≤ n) : ∀ g ∈ Lplus n + Lminus n,
    leafSum 0 g ≤ 4 * n + 1 ∧ leafSum 1 g ≤ 4 * n + 1 ∧ ∀ v : Fin 4, degrees g v ≤ 2 * n := by
  intro g hg
  have hm : ∃ m ∈ (Phi n).support, g = ⇑m := by
    rcases Multiset.mem_add.mp hg with h | h <;>
    · obtain ⟨m, hm, h'⟩ := Multiset.mem_sum.mp h
      exact ⟨m, hm, (Multiset.mem_replicate.mp h').2⟩
  obtain ⟨m, hm, rfl⟩ := hm
  exact Bd.rest n hn m hm

theorem card_lists (n : ℕ) : Multiset.card (Lplus n) = Multiset.card (Lminus n) := by
  simpa using congrArg Multiset.card (merge_balanced n 0)

theorem card_Q (j : ℕ) : Multiset.card (Qj j) = Nj j := by
  simp only [Nj, Pj, Qj, Multiset.card_add, Multiset.card_singleton, card_lists]

section Pair

theorem combine_add_left (p q r : Multiset Graph) :
    combine (p + q) r = combine p r + combine q r := by
  simp [combine, Multiset.add_product]

theorem combine_add_right (p q r : Multiset Graph) :
    combine p (q + r) = combine p q + combine p r := by
  simp [combine, Multiset.product_add]

theorem combine_le_combine {p q r s : Multiset Graph} (h : p ≤ r) (g : q ≤ s) :
    combine p q ≤ combine r s := by
  obtain ⟨x, rfl⟩ := exists_add_of_le h
  obtain ⟨y, rfl⟩ := exists_add_of_le g
  rw [combine_add_left, combine_add_right]
  exact (Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)

theorem combine_singleton (x y : Graph) : combine {x} {y} = {x + y} := by
  simp [combine, Multiset.product_singleton]

theorem combine_zero_left (p : Multiset Graph) : combine {0} p = p := by
  rw [show ({0} : Multiset Graph) = 0 ::ₘ 0 from rfl]
  unfold combine
  rw [Multiset.cons_product]
  simp

def quad (p : Multiset Graph) : Multiset Graph := p + p + p + p

theorem quad_left (p q : Multiset Graph) : combine (quad p) q = quad (combine p q) := by
  simp only [quad, combine_add_left]

theorem quad_right (p q : Multiset Graph) : combine p (quad q) = quad (combine p q) := by
  simp only [quad, combine_add_right]

def spareQ (x : Graph) : Multiset Graph := ({x + x} + quad {x}) + quad {0}

theorem spare_eq (x : Graph) : spare x = spareQ x := by
  have h4 : ∀ s : Multiset Graph, 4 • s = quad s := fun s => by
    simp only [quad, show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, add_nsmul, one_nsmul]
  rw [spare, spareQ, h4, h4, two_nsmul]

theorem square_le {x : Graph} {q t : Multiset Graph} (hq : spareQ x + t ≤ q) :
    ({(x + x) + (x + x)} + quad {x + x + x}) + quad t ≤ combine q q := by
  have hs := (Multiset.le_add_right (spareQ x) t).trans hq
  have h₁ := combine_le_combine hs hq
  rw [combine_add_right] at h₁
  have hx : ({x + x} : Multiset Graph) ≤ spareQ x :=
    (Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)
  have h₂ := combine_le_combine hx (Multiset.le_add_right ({x + x} + quad {x}) (quad {0}))
  rw [combine_add_right, quad_right, combine_singleton, combine_singleton] at h₂
  have h₃ := combine_le_combine (show quad {0} ≤ spareQ x from Multiset.le_add_left _ _)
    (le_refl t)
  rw [quad_left, combine_zero_left] at h₃
  exact (add_le_add h₂ h₃).trans h₁

theorem combine_le_cube {x : Graph} {p q t : Multiset Graph}
    (hp : p ≤ {x + x + x} + (t + t)) (hq : spareQ x + t ≤ q) :
    combine p p ≤ combine (combine q q) q := by
  let X : Multiset Graph := {x + x + x}
  have h₄ : combine p p ≤ combine X X + combine (quad X + quad t) t := by
    refine (combine_le_combine hp hp).trans (le_of_eq ?_)
    change combine (X + (t + t)) (X + (t + t)) = _
    simp only [quad, combine_add_left, combine_add_right, combine_comm t X]
    ac_rfl
  have hq₂ := square_le hq
  rw [add_assoc] at hq₂
  have h₅ := combine_le_combine hq₂ hq
  rw [combine_add_left] at h₅
  have h₆ : combine X X ≤ combine {(x + x) + (x + x)} (spareQ x + t) := by
    have hx : ({x + x} : Multiset Graph) ≤ spareQ x + t :=
      ((Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)).trans
        (Multiset.le_add_right _ _)
    refine le_trans ?_ (combine_le_combine (le_refl _) hx)
    unfold X
    rw [combine_singleton, combine_singleton]
    exact le_of_eq (by congr 1; ac_rfl)
  exact h₄.trans
    ((add_le_add h₆ (combine_le_combine (le_refl _) (Multiset.le_add_left _ _))).trans h₅)

theorem combine_le_of_spare {p q t s : Multiset Graph} {x : Graph} (ht : p + s ≤ t)
    (hs : spareQ x ≤ s) (g : Graph) :
    combine (((x + x + x) ::ₘ p) + (s + t)) (((x + x + x) ::ₘ p) + (s + t)) ≤
      combine ((g ::ₘ q) + (s + t)) (combine ((g ::ₘ q) + (s + t)) ((g ::ₘ q) + (s + t))) := by
  refine (combine_le_cube (t := t) (x := x) ?_ ?_).trans (le_of_eq (combine_comm _ _))
  · rw [← Multiset.singleton_add, add_assoc, ← add_assoc p]
    exact add_le_add le_rfl (add_le_add ht le_rfl)
  · exact (add_le_add hs (le_refl _)).trans (Multiset.le_add_left _ _)

theorem narrow_iff (n : ℕ) (g : Graph) :
    (∀ v : Fin 4, v ≠ 0 → degrees g v ≤ 2 * n) ↔
      g 0 + g 3 + g 4 ≤ 2 * n ∧ g 1 + g 3 + g 5 ≤ 2 * n ∧ g 2 + g 4 + g 5 ≤ 2 * n := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [degrees] using h 1 (by decide)
    · simpa [degrees] using h 2 (by decide)
    · simpa [degrees] using h 3 (by decide)
  · rintro ⟨a, b, c⟩ v hv
    fin_cases v <;> simp [degrees] at hv ⊢ <;> omega

def Good (n : ℕ) (g : Graph) : Prop :=
  leafSum 0 g ≤ 4 * n + 1 ∧ leafSum 1 g ≤ 4 * n + 1 ∧ ∀ v : Fin 4, v ≠ 0 → degrees g v ≤ 2 * n

theorem good_iff (n : ℕ) (g : Graph) : Good n g ↔
    g 0 + g 1 + g 2 + 2 * g 3 + 2 * g 4 + 2 * g 5 ≤ 4 * n + 1 ∧
      g 0 + 2 * g 1 + 2 * g 2 + g 3 + g 4 + 2 * g 5 ≤ 4 * n + 1 ∧
        g 0 + g 3 + g 4 ≤ 2 * n ∧ g 1 + g 3 + g 5 ≤ 2 * n ∧ g 2 + g 4 + g 5 ≤ 2 * n := by
  rw [Good, leafSum_zero_apply, leafSum_one_apply, narrow_iff]

theorem good_add {n : ℕ} {p q : Multiset Graph} (hp : ∀ g ∈ p, Good n g)
    (hq : ∀ g ∈ q, Good n g) : ∀ g ∈ p + q, Good n g := fun g hg =>
  (Multiset.mem_add.mp hg).elim (hp g) (hq g)

theorem good_spare {n : ℕ} {x : Graph} (h₂ : Good n (x + x)) (h₁ : Good n x)
    (h₀ : Good n 0) : ∀ g ∈ spareQ x, Good n g := by
  intro g hg
  have cases : g = x + x ∨ g = x ∨ g = 0 := by
    simp only [spareQ, quad, Multiset.mem_add, Multiset.mem_singleton] at hg
    tauto
  rcases cases with rfl | rfl | rfl <;> assumption

theorem good_fixed (n : ℕ) :
    ∀ g ∈ ({triangle n 2, triangle n 3, anchor n} : Multiset Graph), Good n g := by
  intro g hg
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl <;> simp [good_iff, triangle, anchor] <;> omega

theorem twoThirds (j : ℕ) (hj : 0 < j) : TwoThirdsPair (3 * j) (Pj j) (Qj j) := by
  rw [Pj, Qj, Multiset.singleton_add, Multiset.singleton_add, add_assoc, add_assoc, Yj, Zj,
    spare_eq, spare_eq]
  have h := merge_balanced (3 * j)
  have c := bounds_balanced (3 * j) (by omega)
  generalize Lplus (3 * j) = p at h c ⊢
  generalize Lminus (3 * j) = q at h c ⊢
  set s := spareQ (triangle j 0) + spareQ (triangle j 1) with hs
  set t := p + q + s +
    ({triangle (3 * j) 2, triangle (3 * j) 3, anchor (3 * j)} : Multiset Graph) with ht
  have a : triangle (3 * j) 0 = triangle j 0 + triangle j 0 + triangle j 0 := by
    funext e
    fin_cases e <;> simp [triangle] <;> omega
  have b : triangle (3 * j) 1 = triangle j 1 + triangle j 1 + triangle j 1 := by
    funext e
    fin_cases e <;> simp [triangle] <;> omega
  have zero : Good (3 * j) 0 := by simp [good_iff]
  have gs : ∀ g ∈ s, Good (3 * j) g := by
    refine good_add (good_spare ?_ ?_ zero) (good_spare ?_ ?_ zero) <;>
      simp [good_iff, triangle] <;> omega
  have gpq : ∀ g ∈ p + q, Good (3 * j) g := fun g hg =>
    ⟨(c g hg).1, (c g hg).2.1, fun v _ => (c g hg).2.2 v⟩
  have hall : ∀ g ∈ s + t, Good (3 * j) g :=
    good_add gs (good_add (good_add gpq gs) (good_fixed _))
  have hfix : ({triangle (3 * j) 2, triangle (3 * j) 3, anchor (3 * j)} : Multiset Graph) ≤
      s + t :=
    (Multiset.le_add_left _ _).trans (Multiset.le_add_left _ _)
  refine ⟨fun i => by simp only [Multiset.map_add, h i], by simp, by simp,
      fun u hu => ⟨Multiset.mem_add.mpr (.inr (Multiset.mem_of_le hfix hu)),
        Multiset.mem_add.mpr (.inr (Multiset.mem_of_le hfix hu))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    rcases Multiset.mem_add.mp hg with hg | hg
    · rcases Multiset.mem_cons.mp hg with rfl | hg
      · rw [leafSum_one_apply]
        simp [triangle]
        omega
      · exact (c g (Multiset.mem_add.mpr (.inl hg))).2.1
    · exact (hall g hg).2.1
  · intro g hg
    rcases Multiset.mem_add.mp hg with hg | hg
    · rcases Multiset.mem_cons.mp hg with rfl | hg
      · rw [leafSum_zero_apply]
        simp [triangle]
        omega
      · exact (c g (Multiset.mem_add.mpr (.inr hg))).1
    · exact (hall g hg).1
  · intro g hg v hv
    rcases Multiset.mem_add.mp hg with hg | hg <;> rcases Multiset.mem_add.mp hg with hg | hg <;>
      first
      | exact (hall g hg).2.2 v hv
      | (rcases Multiset.mem_cons.mp hg with rfl | hg
         exacts [(narrow_iff _ _).mpr (by simp [triangle]; omega) v hv, (c g (by simp [hg])).2.2 v])
  · rw [a]
    exact combine_le_of_spare (t := t) ((add_le_add (Multiset.le_add_right _ _) le_rfl).trans
      (Multiset.le_add_right _ _)) (Multiset.le_add_right _ _) _
  · rw [b]
    exact combine_le_of_spare (t := t) ((add_le_add (Multiset.le_add_left _ _) le_rfl).trans
      (Multiset.le_add_right _ _)) (Multiset.le_add_left _ _) _

end Pair

theorem enum_map (L : Multiset Graph) (N : ℕ) (h : L.toList.length = N) :
    univ.val.map (enum L N h) = L := by
  subst h
  simp only [enum, Fin.univ_val_map, Fin.cast_eq_self]
  conv_rhs => rw [← Multiset.coe_toList L]
  exact congrArg _ (List.ofFn_get _)

def enumP (j : ℕ) : Fin (Nj j) → Graph := enum (Pj j) (Nj j) (Multiset.length_toList _)

def enumQ (j : ℕ) : Fin (Nj j) → Graph :=
  enum (Qj j) (Nj j) ((Multiset.length_toList _).trans (card_Q j))

def Sj (j : ℕ) := listT j (enumP j)

def Tj (j : ℕ) := listT j (enumQ j)

theorem le_bound_of_twoThirdsPair {n N : ℕ} {p q : Fin N → Graph}
    (hpq : TwoThirdsPair n (univ.val.map p) (univ.val.map q)) :
    (∀ k e, p k e ≤ 4 * n + 1) ∧ ∀ k e, q k e ≤ 4 * n + 1 :=
  ⟨fun k e => hpq.le_bound _ (Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem p (mem_univ k))))
    e, fun k e =>
    hpq.le_bound _ (Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem q (mem_univ k)))) e⟩

theorem twoThirds_jOf {n : ℕ} (hn : 0 < n) {p q : Fin (Nj (jOf n)) → Graph}
    (hp : univ.val.map p = Pj (jOf n)) (hq : univ.val.map q = Qj (jOf n)) :
    TwoThirdsPair (3 * jOf n) (univ.val.map p) (univ.val.map q) := by
  rw [hp, hq]
  exact twoThirds _ (by unfold jOf; omega)

def Obstructed (n : ℕ) (p q : Multiset Graph) (π : Equiv.Perm (Fin 4)) : Prop :=
  ObstructionCase n p q π.symm

theorem lem_obstruction {n : ℕ} {p q : Multiset Graph} (h : TwoThirdsPair n p q)
    (π : Equiv.Perm (Fin 4)) : Obstructed n p q π ∧ Obstructed n q p π :=
  h.obstruction π.symm

theorem prop_upper (s D : ℕ) [NeZero s] {N n : ℕ} (hN : 0 < N) (hs : (N + 1) ^ 2 ≤ s)
    {p q : Fin N → Graph} (hp : ∀ k e, p k e ≤ D) (hq : ∀ k e, q k e ≤ D)
    (π : Equiv.Perm (Fin 4)) (ht : Obstructed n (univ.val.map p) (univ.val.map q) π)
    {K : Type*} [Field K] (m h : ℕ)
    (hr : Restricts (tensorPower (castTensor K (listTensor s D p)) m)
      (tensorPower (relabel π (castTensor K (listTensor s D q))) h)) :
    6 * n * h ≤ (4 * n + 2) * m :=
  listTensor_upper s D hN hs hp hq π ht m h hr

theorem prop_tensors {n N : ℕ} {p q : Fin N → Graph}
    (hpq : TwoThirdsPair n (univ.val.map p) (univ.val.map q)) :
    (∀ x, listTensor ((N + 1) ^ 2) (4 * n + 1) p x ≤ 1) ∧
      (∀ x, listTensor ((N + 1) ^ 2) (4 * n + 1) q x ≤ 1) ∧
      (∀ c : Fin 4 → Fin 4, ¬ Function.Injective c →
        GroupedEquivalent c (listTensor ((N + 1) ^ 2) (4 * n + 1) p)
          (listTensor ((N + 1) ^ 2) (4 * n + 1) q)) ∧
      ∀ (K : Type u) [Field K],
        Restricts (tensorPower (castTensor K (listTensor ((N + 1) ^ 2) (4 * n + 1) p)) 3)
          (tensorPower (castTensor K (listTensor ((N + 1) ^ 2) (4 * n + 1) q)) 2) ∧
        Restricts (tensorPower (castTensor K (listTensor ((N + 1) ^ 2) (4 * n + 1) q)) 3)
          (tensorPower (castTensor K (listTensor ((N + 1) ^ 2) (4 * n + 1) p)) 2) ∧
        ∀ (π : Equiv.Perm (Fin 4)) (m h : ℕ),
          (Restricts (tensorPower (castTensor K (listTensor ((N + 1) ^ 2) (4 * n + 1) p)) m)
              (tensorPower (relabel π (castTensor K (listTensor ((N + 1) ^ 2) (4 * n + 1) q)))
                h) →
            6 * n * h ≤ (4 * n + 2) * m) ∧
          (Restricts (tensorPower (castTensor K (listTensor ((N + 1) ^ 2) (4 * n + 1) q)) m)
              (tensorPower (relabel π (castTensor K (listTensor ((N + 1) ^ 2) (4 * n + 1) p)))
                h) →
            6 * n * h ≤ (4 * n + 2) * m) := by
  have : NeZero ((N + 1) ^ 2) := ⟨pow_ne_zero 2 (Nat.succ_ne_zero N)⟩
  have hN0 : 0 < N := by simpa using hpq.card_pos
  obtain ⟨hbp, hbq⟩ := le_bound_of_twoThirdsPair hpq
  exact ⟨listTensor_le_one _ _ p, listTensor_le_one _ _ q,
    fun c hc => listTensor_grouped _ _ hbp hbq hpq.merge hc,
    fun K _ => ⟨restricts_listTensor_three_two K _ _ hbq hbp hpq.blocks',
      restricts_listTensor_three_two K _ _ hbp hbq hpq.blocks,
      fun π m h => ⟨fun hr =>
          listTensor_upper _ _ hN0 le_rfl hbp hbq π (hpq.obstruction π.symm).1 m h hr,
        fun hr => listTensor_upper _ _ hN0 le_rfl hbq hbp π (hpq.obstruction π.symm).2 m h hr⟩⟩⟩

theorem thm_explicit (n : ℕ) (hn : 0 < n) (p q : Fin (Nj (jOf n)) → Graph)
    (hp : univ.val.map p = Pj (jOf n)) (hq : univ.val.map q = Qj (jOf n)) :
    (∀ x, listT (jOf n) p x ≤ 1) ∧ (∀ x, listT (jOf n) q x ≤ 1) ∧
      (∀ c : Fin 4 → Fin 4, ¬ Function.Injective c →
        GroupedEquivalent c (listT (jOf n) p) (listT (jOf n) q)) ∧
      ∀ (K : Type u) [Field K],
        Restricts (tensorPower (castTensor K (listT (jOf n) p)) 3)
          (tensorPower (castTensor K (listT (jOf n) q)) 2) ∧
        Restricts (tensorPower (castTensor K (listT (jOf n) q)) 3)
          (tensorPower (castTensor K (listT (jOf n) p)) 2) ∧
        ∀ (π : Equiv.Perm (Fin 4)) (m h : ℕ),
          (Restricts (tensorPower (castTensor K (listT (jOf n) p)) m)
              (tensorPower (relabel π (castTensor K (listT (jOf n) q))) h) →
            6 * n * h ≤ (4 * n + 2) * m) ∧
          (Restricts (tensorPower (castTensor K (listT (jOf n) q)) m)
              (tensorPower (relabel π (castTensor K (listT (jOf n) p))) h) →
            6 * n * h ≤ (4 * n + 2) * m) := by
  have hjn : n ≤ 3 * jOf n := by unfold jOf; omega
  obtain ⟨h₁, h₂, h₃, h₄⟩ := prop_tensors.{u} (twoThirds_jOf hn hp hq)
  exact ⟨h₁, h₂, h₃, fun K _ => ⟨(h₄ K).1, (h₄ K).2.1, fun π m h =>
    ⟨fun hr => budget_mono hjn (by omega) (((h₄ K).2.2 π m h).1 hr),
      fun hr => budget_mono hjn (by omega) (((h₄ K).2.2 π m h).2 hr)⟩⟩⟩

theorem thm_bounds_of_explicit : RateBounds.{u} := fun n hn =>
  ⟨_, inferInstance, Sj (jOf n), Tj (jOf n),
    thm_explicit.{u} n hn _ _ (enum_map _ _ _) (enum_map _ _ _)⟩

end P0005
