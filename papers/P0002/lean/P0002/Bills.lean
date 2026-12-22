module

public import P0002.Corollaries

@[expose] public section

namespace P0002

section Bills

open B0009.Statements B0009.Resolution

inductive Run (Q : BlockCNF) (k s : ℕ) (rule : Family → Formula → Prop) :
    Family → ℕ → ℕ → Type
  | start : Run Q k s rule ∅ 0 0
  | next {D E : Family} {d l a b : ℕ} (prev : Run Q k s rule D d l)
      (act : Move (Q.image asDNF) rule D E a b) (ok : Within k s E) :
      Run Q k s rule E (d + a) (l + b)

namespace Run

variable {Q : BlockCNF} {k s : ℕ} {rule : Family → Formula → Prop}

def bill (fee : Family → ℕ) : {D : Family} → {d l : ℕ} → Run Q k s rule D d l → ℕ
  | _, _, _, start => 0
  | _, _, _, @next _ _ _ _ D _ _ _ a _ prev _ _ => bill fee prev + a * fee D

def volume : {D : Family} → {d l : ℕ} → Run Q k s rule D d l → ℕ
  | _, _, _, start => 0
  | _, _, _, @next _ _ _ _ _ E _ _ _ _ prev _ _ => volume prev + E.card

theorem last {D : Family} {d l : ℕ} (r : Run Q k s rule D d l) : Within k s D := by
  cases r with
  | start => simp [Within]
  | next _ _ ok => exact ok

theorem toVolume {D : Family} {d l : ℕ} (r : Run Q k s rule D d l) :
    Volume Q k s rule D d l r.volume := by
  induction r with
  | start => exact .start
  | next _ act ok ih => exact .next ih act ok

theorem toMeter {D : Family} {d l : ℕ} (r : Run Q k s rule D d l) (fee : Family → ℕ) :
    Meter Q k s rule fee D d l (r.bill fee) := by
  induction r with
  | start => exact .start
  | next _ act ok ih => exact .next ih act ok

end Run

variable {Q : BlockCNF} {k s : ℕ} {rule : Family → Formula → Prop}

theorem volume_iff {D : Family} {d l z : ℕ} :
    Volume Q k s rule D d l z ↔ ∃ r : Run Q k s rule D d l, r.volume = z := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨.start, rfl⟩
    | next _ act ok ih =>
      obtain ⟨r, rfl⟩ := ih
      exact ⟨.next r act ok, rfl⟩
  · rintro ⟨r, rfl⟩
    exact r.toVolume

theorem meter_iff {D : Family} {d l z : ℕ} {fee : Family → ℕ} :
    Meter Q k s rule fee D d l z ↔ ∃ r : Run Q k s rule D d l, r.bill fee = z := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨.start, rfl⟩
    | next _ act ok ih =>
      obtain ⟨r, rfl⟩ := ih
      exact ⟨.next r act ok, rfl⟩
  · rintro ⟨r, rfl⟩
    exact r.toMeter fee

theorem lem_bills {D : Family} {d l : ℕ} (r : Run Q k s rule D d l) (f f' : Family → ℕ) :
    ((∀ F, f F ≤ F.card) → r.bill f ≤ r.volume) ∧
    (∀ c, (∀ F, Within k s F → f F ≤ c) → r.bill f ≤ d * c) ∧
    (∀ x y c, (∀ F, Within k s F → x * f' F ≤ y * f F + c) →
      x * r.bill f' ≤ y * r.bill f + c * d) ∧
    r.volume ≤ 2 * (s * l) := by
  refine ⟨fun le => ?_, fun c hle => (r.toMeter f).bound hle, fun x y c point => ?_,
    (Nat.le_add_right _ _).trans r.toVolume.bound⟩
  · induction r with
    | start => simp [Run.bill, Run.volume]
    | @next D E d l a b prev act ok ih =>
      simp only [Run.bill, Run.volume]
      have mv : a * f D ≤ E.card := by
        cases act with
        | load _ => simpa using (le D).trans (Finset.card_le_card (Finset.subset_insert _ _))
        | infer _ => simp
        | drop _ => simp
      omega
  · induction r with
    | start => simp [Run.bill]
    | @next D E d l a b prev act ok ih =>
      simp only [Run.bill]
      have := point D prev.last
      cases act <;> simp only [zero_mul, one_mul, Nat.add_zero, Nat.mul_add, Nat.mul_one] <;>
        omega

end Bills

section Boundary

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.Replay
  B0009.Pebbling.Repeated

theorem lem_boundary_ends {k : ℕ} {D : Family} (hk : 0 < k) (p : Shape) :
    ((∀ a, Models D a) → (∀ y, Cost.live p k D y) ∧ Cost.boundary p k D = ∅) ∧
    ((∅ : Formula) ∈ D → (∀ y, ¬ Cost.live p k D y) ∧ Cost.boundary p k D = ∅) := by
  refine ⟨fun yes => ⟨fun y => ?_, (Cost.at_start hk p yes).2⟩,
    fun done => ⟨fun y => ?_, (Cost.at_end p k done).2⟩⟩
  · have free := xor_free (k := k) (B := bits k) (J := Cost.names p)
      (fun _ _ => by simp [bits, Limits.bits, Limits.row_card])
    have proj : projection ∅ (xorRead (bits k)) (Cost.names p) = ∅ :=
      empty_projection hk (Nat.succ_pos k) (Limits.apart k _)
        (fun _ _ => (Limits.row_card ..).le) free
    obtain ⟨x, _, ok⟩ := (projection_spec (D := ∅) (read := xorRead (bits k))
      (J := Cost.names p) y).mpr (by simp [proj])
    exact ⟨x, yes x, ok⟩
  · rintro ⟨x, hx, _⟩
    obtain ⟨_, mem, _⟩ := hx _ done
    exact Finset.notMem_empty _ mem

end Boundary

end P0002
