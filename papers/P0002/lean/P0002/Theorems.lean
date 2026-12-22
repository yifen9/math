module

public import B0005.Verify
public import B0006.Verify
public import B0009.Verify

@[expose] public section

namespace P0002

theorem thm_mu : B0005.Statements.NordstromRazborov ∧ B0005.Statements.ExplicitBound :=
  ⟨B0005.R0017, B0005.ExplicitBound_holds⟩

theorem thm_variable_bound {ι : Type} [Fintype ι] {F : ι → Finset B0005.Statements.Term}
    {r : ℕ} (h : B0005.Minimal F) (hr : 0 < r) (width : ∀ i, ∀ t ∈ F i, t.card ≤ r) :
    (B0005.vars F).card ≤ r * Fintype.card ι * ((Fintype.card ι - 1) * r + 1) ^ (r - 1) :=
  h.variable_bound hr width

theorem thm_projection {β ι : Type} [DecidableEq β] [Fintype ι] {k r : ℕ}
    {d : B0006.Partition β} {L : β → Type} {D : ι → Finset B0006.Statements.Term}
    (hk : 0 < k) (small : ∀ b, (d.cells b).card ≤ r)
    (width : ∀ i, ∀ t ∈ D i, t.card ≤ k) (lab : B0006.Labels d k L) :
    ∃ P, P.card ≤ B0006.projectionBound k r (Fintype.card ι) ∧ B0006.Projects lab.read D P :=
  B0006.projection_arity hk small width lab

theorem thm_xor : B0006.Statements.XorBound := B0006.R0018

theorem thm_transfer : B0006.Statements.ResolutionTransfer := B0006.R0019

theorem thm_pebbling : B0006.Statements.PebblingTransfer := B0006.R0020

theorem thm_gap : B0006.Statements.TimeSpaceGap := B0006.R0021

theorem thm_curve : B0009.Statements.ResolutionCurve := B0009.R0031

theorem thm_cumulative : B0009.Statements.CumulativeCurve := B0009.R0032

theorem cor_gain : B0009.Statements.SimultaneousGain := B0009.R0033

end P0002
