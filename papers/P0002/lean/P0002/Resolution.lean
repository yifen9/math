module

public import P0002.Constants

@[expose] public section

namespace P0002

section ClauseSpace

open Finset B0009.Statements B0009.Resolution

variable {Q : BlockCNF} {k s d l z : ℕ} {rule : Family → Formula → Prop}

theorem asDNF_injective : Function.Injective asDNF := by
  intro C C' h
  ext x
  have := congrArg (fun φ : Formula => ({x} : Term) ∈ φ) h
  simpa [asDNF] using this

def ClauseRefutation (Q : BlockCNF) (s d l : ℕ) : Prop :=
  ∃ G, Trace Q Resolve (fun G => G.card ≤ s) ∅ G d l ∧ ∅ ∈ G

inductive ClauseVolume (Q : BlockCNF) (s : ℕ) : BlockCNF → ℕ → ℕ → ℕ → Prop
  | start : ClauseVolume Q s ∅ 0 0 0
  | next {G H : BlockCNF} {d l z a b : ℕ} (prev : ClauseVolume Q s G d l z)
      (act : Move Q Resolve G H a b) (ok : H.card ≤ s) :
      ClauseVolume Q s H (d + a) (l + b) (z + H.card)

def ClauseCumulative (Q : BlockCNF) (s d l z : ℕ) : Prop :=
  ∃ G, ClauseVolume Q s G d l z ∧ ∅ ∈ G

theorem clause_within {G : BlockCNF} (ok : G.card ≤ s) : Within 1 s (G.image asDNF) := by
  refine ⟨card_image_le.trans ok, fun φ hφ t ht => ?_⟩
  obtain ⟨C, _, rfl⟩ := mem_image.mp hφ
  obtain ⟨x, _, rfl⟩ := mem_image.mp ht
  simp

theorem clause_move {G H : BlockCNF} {a b : ℕ} (h : Move Q Resolve G H a b) :
    Move (Q.image asDNF) Semantic (G.image asDNF) (H.image asDNF) a b := by
  cases h with
  | load src =>
    rw [image_insert]
    exact .load (mem_image_of_mem _ src)
  | @infer C reason =>
    rw [image_insert]
    refine .infer fun a ha => (clause_iff C a).mpr (Resolve.sound reason a fun U hU => ?_)
    exact (clause_iff U a).mp (ha _ (mem_image_of_mem _ hU))
  | @drop A present =>
    rw [image_erase asDNF_injective]
    exact .drop (mem_image_of_mem _ present)

theorem clause_trace {G H : BlockCNF}
    (h : Trace Q Resolve (fun G => G.card ≤ s) G H d l) :
    Trace (Q.image asDNF) Semantic (Within 1 s) (G.image asDNF) (H.image asDNF) d l := by
  induction h with
  | idle ok => exact .idle (clause_within ok)
  | next _ mv ok ih => exact ih.next (clause_move mv) (clause_within ok)

theorem clause_refutes (h : ClauseRefutation Q s d l) : Refutes Q 1 s Semantic d l := by
  obtain ⟨G, path, done⟩ := h
  exact ⟨G.image asDNF, clause_trace path, mem_image_of_mem asDNF done⟩

theorem clause_volume {G : BlockCNF} (h : ClauseVolume Q s G d l z) :
    Volume Q 1 s Semantic (G.image asDNF) d l z := by
  induction h with
  | start => exact .start
  | @next G H d l z a b _ act ok ih =>
    have e : H.card = (H.image asDNF).card := (card_image_of_injective H asDNF_injective).symm
    rw [e]
    exact ih.next (clause_move act) (clause_within ok)

theorem clause_cumulative (h : ClauseCumulative Q s d l z) : Cumulative Q 1 s Semantic d l z := by
  obtain ⟨G, path, done⟩ := h
  exact ⟨G.image asDNF, clause_volume path, mem_image_of_mem asDNF done⟩

theorem curve_resolution_lower : ∀ r n : ℕ, 0 < r → r ≤ n → ∃ Q : BlockCNF,
    (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1) * 64) ∧
    (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
    (∀ s d l, ClauseRefutation Q s d l → 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
    (∀ s, 549 ≤ s → 12*s ≤ r →
      ∀ d l, ClauseRefutation Q s d l → r*n*n ≤ 192*s*d ∧ d ≤ l) := by
  intro r n hr tall
  obtain ⟨Q, dims, width, base, mid, -⟩ := thm_curve_explicit r n hr tall
  exact ⟨Q, dims, width, fun s d l h => base s d l (clause_refutes h),
    fun s room wide d l h => (mid s room wide).1 d l (clause_refutes h)⟩

theorem cumulative_resolution_lower : ∀ r n : ℕ, 0 < r → r ≤ n → 3 ≤ r*n → ∃ Q : BlockCNF,
    (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1)*64) ∧
    (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
    (∀ s d l z, ClauseCumulative Q s d l z → r*r*n ≤ 32*z ∧ 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
    (∀ s, 549 ≤ s → 4*s ≤ r → ∀ d l z, ClauseCumulative Q s d l z →
      r*n*n ≤ 8*z ∧ r*n*n ≤ 8*(s*d) ∧ d ≤ l) := by
  intro r n hr tall large
  obtain ⟨Q, dims, width, base, mid, -⟩ := thm_cumulative_explicit r n hr tall large
  exact ⟨Q, dims, width, fun s d l z h => base s d l z (clause_cumulative h),
    fun s room small d l z h => (mid s room small).1 d l z (clause_cumulative h)⟩

end ClauseSpace

section Subsystems

open Finset B0009.Statements

variable {Q : BlockCNF} {k s d l z : ℕ} {rule : Family → Formula → Prop}

theorem move_subsystem {D E : Family} {a b : ℕ} (hr : ∀ D φ, rule D φ → Semantic D φ)
    (h : Move (Q.image asDNF) rule D E a b) : Move (Q.image asDNF) Semantic D E a b := by
  cases h with
  | load src => exact .load src
  | infer reason => exact .infer (hr _ _ reason)
  | drop present => exact .drop present

theorem refutes_subsystem' (hr : ∀ D φ, rule D φ → Semantic D φ)
    (h : Refutes Q k s rule d l) : Refutes Q k s Semantic d l := by
  obtain ⟨F, path, done⟩ := h
  refine ⟨F, ?_, done⟩
  clear done
  induction path with
  | idle ok => exact .idle ok
  | next _ mv ok ih => exact ih.next (move_subsystem hr mv) ok

theorem cumulative_subsystem (hr : ∀ D φ, rule D φ → Semantic D φ)
    (h : Cumulative Q k s rule d l z) : Cumulative Q k s Semantic d l z := by
  obtain ⟨F, path, done⟩ := h
  refine ⟨F, ?_, done⟩
  clear done
  induction path with
  | start => exact .start
  | next _ act ok ih => exact ih.next (move_subsystem hr act) ok

end Subsystems

end P0002
