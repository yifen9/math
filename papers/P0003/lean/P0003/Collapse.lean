import P0003.Hierarchy
import P0003.Operator

namespace P0003

open B0010 B0010.Statements B0010.Encoding

variable {t N : ℕ}

theorem moment_pullSystem {n n' w : ℕ} (e : Fin n ↪ Fin n') {r : System n'}
    (hr : Compatible w r) (hw : 1 ≤ w) (x : Fin n) :
    moment (pullSystem e r) x = moment r (e x) := by
  have hx : e x ∈ ({x} : Finset (Fin n)).map e :=
    Finset.mem_map_of_mem e (Finset.mem_singleton_self x)
  rw [moment_eq_sum hr (by rw [Finset.card_map, Finset.card_singleton]; exact hw) hx]
  unfold moment pullSystem push
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (pull e {x} s)
      (fun b _ hb => by rw [ite_eq_right (Ne.symm hb), zero_mul]) (by simp), ite_eq_left rfl,
    valueAt_mem _ (Finset.mem_singleton_self x), valueAt_mem _ hx]
  rfl

theorem not_normalized_of_moment {k : ℕ} (hk : 4 ≤ k) {G : TwoCycle N} (i : Fin t) (j : Fin N)
    {S : Family (numVars t G)} {r : System (numVars t G)} (hS : Consistent 3 S)
    (hsub : Subfamily S (rounds (formula t G) k 0))
    (hprev : ∀ v x, representative t G i.castSucc v = some x → Forces S x true)
    {x : Fin (numVars t G)} (hx : representative t G i.succ j = some x) (hM : moment r x = 0)
    (hsupp : Supported S r) (hcomp : Compatible 3 r) : ¬ Normalized r := by
  intro hnorm
  obtain ⟨y, hy, hpick⟩ := Upper.exists_pick (t := t) (G := G)
  have hg : ∀ v, Upper.Forced S y (.flag i.castSucc v) true := by
    intro v U f hf hU
    obtain ⟨x', hx'⟩ := Upper.flag_rep (G := G) i v
    have e : y (.flag i.castSucc v) = x' := hpick _ _ hx'
    rw [e] at hU ⊢
    exact hprev v x' hx' U _ hf hU
  exact Upper.balance_false ⟨Upper.setting_rounds hk hy 0, hsub, hS⟩ ⟨hsupp, hcomp, hnorm⟩ i hg j
    (by rw [hpick (.flag i.succ j) x hx]; exact hM)

theorem not_integerExtendable_pinScope {k q : ℕ} (hq : 0 < q) (hqk : q + 3 ≤ k)
    {G : TwoCycle N} (i : Fin t) (j : Fin N) {x : Fin (numVars t G)}
    (hx : representative t G i.succ j = some x) (α : Partial (pinScope q G i x))
    (hα : ∀ y (hy : y ∈ tops q G i), α ⟨y, Finset.mem_insert_of_mem hy⟩ = true)
    (hα0 : α ⟨baseVar t G x, Finset.mem_insert_self _ _⟩ = false) :
    ¬ IntegerExtendable k (rounds (extend (formula t G) (andFormula q t G)) k 0)
      (pinScope q G i x) α := by
  intro he
  obtain ⟨r, hsupp, hpin, hcomp⟩ := exists_compatible_of_integerExtendable he
  have hR := rounds_consistent (extend (formula t G) (andFormula q t G)) k 0
  have hPc := card_pinScope_le q G i x
  have hPk : (pinScope q G i x).card ≤ k := by omega
  have hTq : (tops q G i).card ≤ q := Finset.card_image_le.trans (card_filter_top_le q)
  have hT3 : (tops q G i).card + 3 ≤ k := by omega
  have hTP : tops q G i ⊆ pinScope q G i x := Finset.subset_insert _ _
  have hS := relative_consistent hR (restrict hTP α) hT3
  have hSR := relative_sub hR.1 (tops q G i) (restrict hTP α)
  have hSF : ∀ U s, relative (rounds (extend (formula t G) (andFormula q t G)) k 0)
      (tops q G i) (restrict hTP α) U s →
      PartialSatisfies (extend (formula t G) (andFormula q t G)) U s :=
    fun U s hs => (rounds_sub_localHom _ k 0 U s (hSR U s hs)).2
  have htop : ∀ v : Fin N, N ≤ v.val + q →
      Forces (relative (rounds (extend (formula t G) (andFormula q t G)) k 0)
        (tops q G i) (restrict hTP α)) (andVar t G i v) true := by
    intro v hv
    have hy := mem_tops (G := G) i hv
    have e := relative_forces (S := rounds (extend (formula t G) (andFormula q t G)) k 0)
      (restrict hTP α) hy
    rwa [show restrict hTP α ⟨_, hy⟩ = true from hα _ hy] at e
  have hall : ∀ d, ∀ v : Fin N, N - v.val ≤ d →
      Forces (relative (rounds (extend (formula t G) (andFormula q t G)) k 0)
        (tops q G i) (restrict hTP α)) (andVar t G i v) true := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have := v.isLt
      omega
    | succ d ih =>
      intro v hv
      by_cases hvq : N ≤ v.val + q
      · exact htop v hvq
      · have hw : v.val + q < N := by omega
        have h1 := ih ⟨v.val + q, hw⟩ (by show N - (v.val + q) ≤ d; omega)
        have hc : andVar t G i v ∈ children q G i ⟨v.val + q, hw⟩ :=
          mem_children.2 (Or.inr ⟨v, prev_spec.2 ⟨by show q ≤ v.val + q; omega, rfl⟩, rfl⟩)
        exact forces_child hS le_rfl hSF hc h1
  have hrep : ∀ v g, representative t G i.castSucc v = some g →
      Forces (relative (rounds (extend (formula t G) (andFormula q t G)) k 0)
        (tops q G i) (restrict hTP α)) (baseVar t G g) true :=
    fun v g hg => forces_child hS le_rfl hSF (mem_children.2 (Or.inl ⟨g, hg, rfl⟩))
      (hall (N - v.val) v le_rfl)
  have hone : r (tops q G i) (restrict hTP α) = 1 := by
    rw [← hcomp _ _ hTP hPk, show r (pinScope q G i x) = _ from funext hpin, marginal_delta]
    exact ite_eq_left rfl
  have hM : moment (condition r (tops q G i) (restrict hTP α)) (baseVar t G x) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h0 : condition r (tops q G i) (restrict hTP α) {baseVar t G x} s = 0
    · rw [h0, zero_mul]
    obtain ⟨ρ, -, rfl, hρ⟩ :=
      condition_supported (S := fun U u => r U u ≠ 0) (fun _ _ h => h) _ s h0
    have hρ' : r (tops q G i ∪ {baseVar t G x}) ρ ≠ 0 := hρ
    have hTx : tops q G i ∪ {baseVar t G x} ⊆ pinScope q G i x :=
      Finset.union_subset hTP (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    rw [← hcomp _ _ hTx hPk, show r (pinScope q G i x) = _ from funext hpin,
      marginal_delta] at hρ'
    obtain rfl : restrict hTx α = ρ := Classical.byContradiction fun hne => hρ' (ite_eq_right hne)
    rw [valueAt_mem _ (Finset.mem_singleton_self _)]
    show _ * bitValue ℤ (α ⟨baseVar t G x, _⟩) = 0
    rw [hα0]
    simp [bitValue]
  refine not_normalized_of_moment (by omega) i j (pullback_consistent (baseEmb t G) hS)
    (fun U s hs => pullback_rounds (baseEmb t G) (fun c hc => mem_extend_base q G hc) U s
      (pullback_mono (baseEmb t G) hSR U s hs))
    (fun v g hg => forces_pullback (baseEmb t G) (hrep v g hg)) hx ?_
    (pullSystem_supported (baseEmb t G) (condition_supported_relative hsupp _ (restrict hTP α)))
    (pullSystem_compatible (baseEmb t G) (condition_compatible hcomp (restrict hTP α) hT3))
    (pullSystem_normalized (baseEmb t G) (condition_normalized hcomp (by omega) hone))
  rw [moment_pullSystem (baseEmb t G)
    (condition_compatible hcomp (restrict hTP α) hT3) (by norm_num)]
  exact hM

theorem forces_layer_succ {k q : ℕ} (hq : 0 < q) (hqk : q + 3 ≤ k) {G : TwoCycle N}
    (i : Fin t)
    (h : ∀ v x, representative t G i.castSucc v = some x →
      Forces (rounds (extend (formula t G) (andFormula q t G)) k 1) (baseVar t G x) true) :
    ∀ j x, representative t G i.succ j = some x →
      Forces (rounds (extend (formula t G) (andFormula q t G)) k 1) (baseVar t G x) true := by
  have hT := rounds_consistent (extend (formula t G) (andFormula q t G)) k 1
  have hTF : ∀ U s, rounds (extend (formula t G) (andFormula q t G)) k 1 U s →
      PartialSatisfies (extend (formula t G) (andFormula q t G)) U s :=
    fun U s hs => (rounds_sub_localHom _ k 1 U s hs).2
  have hstep : ∀ v : Fin N, (∀ u : Fin N, u.val < v.val →
      Forces (rounds (extend (formula t G) (andFormula q t G)) k 1) (andVar t G i u) true) →
      Forces (rounds (extend (formula t G) (andFormula q t G)) k 1) (andVar t G i v) true := by
    intro v ih
    refine forces_parent hT (by omega) hTF fun c hc => ?_
    rcases mem_children.1 hc with ⟨g, hg, rfl⟩ | ⟨u, hu, rfl⟩
    · exact h v g hg
    · have := (prev_spec.1 hu).2
      exact ih u (by omega)
  have hand : ∀ d, ∀ v : Fin N, v.val ≤ d →
      Forces (rounds (extend (formula t G) (andFormula q t G)) k 1) (andVar t G i v) true := by
    intro d
    induction d with
    | zero =>
      intro v hv
      exact hstep v fun u hu => absurd hu (by omega)
    | succ d ih =>
      intro v hv
      exact hstep v fun u hu => ih u (by omega)
  intro j x hx U s hs hxU
  have h1 : ({baseVar t G x} : Finset (Fin (numVars t G + t * N))) ⊆ U :=
    Finset.singleton_subset_iff.2 hxU
  have hs1 := hT.1 _ _ h1 s hs
  have h2 : ({baseVar t G x} : Finset (Fin (numVars t G + t * N))) ⊆ pinScope q G i x :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
  have hPc := card_pinScope_le q G i x
  obtain ⟨α, hαT, hαr⟩ := exists_extension hT.2 h2 (by omega) hs1
  have hval : s ⟨baseVar t G x, hxU⟩ = α ⟨baseVar t G x, Finset.mem_insert_self _ _⟩ :=
    (congrFun hαr ⟨baseVar t G x, Finset.mem_singleton_self _⟩).symm
  rw [hval]
  by_contra hne
  have hα0 : α ⟨baseVar t G x, Finset.mem_insert_self _ _⟩ = false := by simpa using hne
  have hαtops : ∀ y (hy : y ∈ tops q G i), α ⟨y, Finset.mem_insert_of_mem hy⟩ = true := by
    intro y hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
    exact hand v.val v le_rfl _ α hαT _
  have hfilt : integerFilter k (rounds (extend (formula t G) (andFormula q t G)) k 0)
      (pinScope q G i x) α := closure_sub k _ _ α hαT
  exact not_integerExtendable_pinScope hq hqk i j hx α hαtops hα0 hfilt.2

theorem rejectsWithin_one_andFormula {k : ℕ} (hk : 4 ≤ k) (G : TwoCycle N) :
    RejectsWithin (extend (formula t G) (andFormula (k - 3) t G)) k 1 := by
  intro U0 s0 hs0
  have hu : UnitsForced t G k := Upper.unitsForced hk
  have hT := rounds_consistent (extend (formula t G) (andFormula (k - 3) t G)) k 1
  have hTR := rounds_antitone (extend (formula t G) (andFormula (k - 3) t G)) k 0
  have hR0 := pullback_rounds (baseEmb t G) (F := formula t G) (k := k)
    (fun c hc => mem_extend_base (k - 3) G hc)
  have htrans : ∀ x b, Forces (rounds (formula t G) k 0) x b →
      Forces (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1) (baseVar t G x) b :=
    fun x b hf => Forces.mono hTR (forces_of_pullback (baseEmb t G)
      (rounds_consistent _ k 0).1 (Forces.mono hR0 hf))
  have hlayer : ∀ ℓ : ℕ, ∀ a : Fin (t + 1), a.val = ℓ → ∀ v x,
      representative t G a v = some x →
      Forces (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1)
        (baseVar t G x) true := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro a ha v x hx
      obtain rfl : a = 0 := Fin.ext (by simpa using ha)
      exact htrans x true (hu.1 v x hx)
    | succ ℓ ih =>
      intro a ha v x hx
      have hℓ : ℓ < t := by have := a.isLt; omega
      have ha' : a = (⟨ℓ, hℓ⟩ : Fin t).succ := Fin.ext (by simp [ha])
      subst ha'
      exact forces_layer_succ (by omega) (by omega) ⟨ℓ, hℓ⟩
        (fun v' x' hx' => ih _ (by simp) v' x' hx') v x hx
  obtain ⟨x, hx, hxf⟩ := hu.2
  have htrue := hlayer t (Fin.last t) (Fin.val_last t) (root G) x hx
  have hfalse := htrans x false hxf
  have hnil := hT.1 ∅ U0 (Finset.empty_subset U0) s0 hs0
  have hc : ({baseVar t G x} : Finset (Fin (numVars t G + t * N))).card ≤ k := by
    rw [Finset.card_singleton]
    omega
  obtain ⟨s1, hs1, -⟩ := exists_extension hT.2 (Finset.empty_subset _) hc hnil
  have e1 := htrue _ s1 hs1 (Finset.mem_singleton_self _)
  have e2 := hfalse _ s1 hs1 (Finset.mem_singleton_self _)
  rw [e1] at e2
  cases e2

theorem thm_main_const_of_four_le : ∀ k t N : ℕ, 4 ≤ k → 2 ≤ t → 1200 * k ≤ N →
    ∃ (n : ℕ) (F : CNF n),
      Unsatisfiable F ∧ WidthAtMost F 3 ∧ OccurrencesAtMost F 5 ∧
      t * N ^ 2 ≤ 2 ^ 22 * n ∧ n ≤ 2 ^ 22 * (t * N ^ 2) ∧
      t * N ^ 2 ≤ 2 ^ 22 * F.length ∧ F.length ≤ 2 ^ 22 * (t * N ^ 2) ∧
      RejectsInExactly F k t ∧
      (∀ (m : ℕ) (G : CNF (n + m)), BoundedDefinitions n m (N / (1200 * k)) G →
        ¬ RejectsWithin (extend F G) k (t - 1)) ∧
      ∃ (m : ℕ) (G : CNF (n + m)),
        BoundedDefinitions n m ((N + (k - 3) - 1) / (k - 3)) G ∧
          RejectsWithin (extend F G) k 1 := fun k t N hk ht hN =>
  exists_rejectsInExactly hk (by omega) hN _ fun G hG =>
    ⟨fun _ G' hdef => lowerBound G (by omega) hN hG (by omega) G' hdef,
      t * N, andFormula (k - 3) t G, andFormula_definitions (by omega) t G,
      rejectsWithin_one_andFormula hk G⟩

end P0003
