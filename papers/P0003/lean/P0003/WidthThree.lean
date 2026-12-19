import B0010.Verify

namespace P0003

open B0010 B0010.Statements B0010.Encoding

variable {t N : ℕ}

def ConstraintGood {α : Type} : Constraint α → Prop
  | .clause c => (c.map Prod.fst).Nodup
  | .sum p a b => p.1 ≠ a.1 ∧ p.1 ≠ b.1 ∧ a.1 ≠ b.1
  | .equal p a => p.1 ≠ a.1

theorem clauses_nodup {α : Type} {C : Constraint α} (hC : ConstraintGood C) :
    ∀ cl ∈ C.clauses, (cl.map Prod.fst).Nodup := by
  cases C with
  | clause c => simpa [Constraint.clauses, ConstraintGood] using hC
  | sum p a b =>
    simp only [ConstraintGood] at hC
    obtain ⟨h1, h2, h3⟩ := hC
    simp [Constraint.clauses, neg, h1, h2, h3, Ne.symm h1, Ne.symm h2]
  | equal p a =>
    simp only [ConstraintGood] at hC
    simp [Constraint.clauses, neg, hC, Ne.symm hC]

theorem chain_good (τ : Table t N) (tree : Option (NativeVar t N × ℕ)) :
    ∀ (l : List (NativeVar t N → ℕ)) (p : Core t N × Bool), l.Nodup →
      (∀ ρ, p.1 ≠ .select τ ρ) →
      (∀ τ' tree' l', p.1 = .node τ' tree' l' → l.length ≤ l'.length) →
      ∀ C ∈ chain τ tree p l, ConstraintGood C
  | [], p, _, _, _ => by simp [chain, ConstraintGood]
  | [ρ], p, _, hs, _ => by simp [chain, ConstraintGood, hs]
  | [ρ, σ], p, hl, hs, _ => by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true] at hl
    simp [chain, ConstraintGood, hs, hl]
  | ρ :: σ :: σ' :: l, p, hl, hs, hn => by
    intro C hC
    simp only [chain, List.mem_cons] at hC
    rcases hC with rfl | hC
    · simp only [ConstraintGood]
      refine ⟨hs ρ, fun h => ?_, by simp⟩
      have := hn _ _ _ h
      simp at this
    · exact chain_good τ tree (σ :: σ' :: l) _ hl.of_cons (by simp)
        (fun τ' tree' l' h => by cases h; exact le_rfl) C hC

theorem valueLit_ne (x : NativeVar t N) (c : ℕ) :
    (∀ τ ρ, (valueLit x c).1 ≠ .select τ ρ) ∧
      (∀ τ tree l, (valueLit x c).1 ≠ .node τ tree l) := by
  cases x <;> simp [valueLit]

theorem table_good (G : TwoCycle N) (τ : Table t N) :
    ∀ C ∈ tableConstraints G τ, ConstraintGood C := by
  intro C hC
  simp only [tableConstraints, List.mem_cons, List.mem_append, List.mem_flatMap] at hC
  rcases hC with rfl | hC | ⟨x, -, c, -, hC⟩
  · simp [ConstraintGood]
  · exact chain_good τ none _ _ (Finset.nodup_toList _) (by simp)
      (fun τ' tree' l' h => by cases h; exact le_rfl) C hC
  · exact chain_good τ (some (x, c)) _ _ ((Finset.nodup_toList _).filter _)
      (fun ρ => (valueLit_ne x c).1 τ ρ)
      (fun τ' tree' l' h => absurd h ((valueLit_ne x c).2 τ' tree' l')) C hC

theorem edge_good (i : Fin t) (j : Fin N) (e : Fin (2 * N)) :
    ∀ C ∈ edgeConstraints i j e, ConstraintGood C := by
  intro C hC
  simp only [edgeConstraints, List.mem_cons, List.mem_flatMap, List.mem_map,
    List.mem_range] at hC
  rcases hC with rfl | ⟨c, -, c', hc', rfl⟩
  · simp only [ConstraintGood, List.map_map]
    exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
  · simp [ConstraintGood, hc'.ne]

theorem unit_good (t : ℕ) (G : TwoCycle N) :
    ∀ C ∈ unitConstraints t G, ConstraintGood C := by
  intro C hC
  simp only [unitConstraints, List.mem_append, List.mem_map, List.mem_singleton] at hC
  rcases hC with ⟨v, -, rfl⟩ | rfl <;> simp [ConstraintGood]

theorem core_good (t : ℕ) (G : TwoCycle N) :
    ∀ C ∈ coreConstraints t G, ConstraintGood C := by
  intro C hC
  simp only [coreConstraints, List.mem_append, List.mem_flatMap] at hC
  rcases hC with (hC | ⟨i, -, j, -, e, -, hC⟩) | ⟨i, -, j, -, v, -, hC⟩
  · exact unit_good t G C hC
  · exact edge_good i j e C hC
  · exact table_good G (i, j, v) C hC

theorem padClause_inj (k : ℕ) (cl : List (Core t N × Bool)) (hcl : (cl.map Prod.fst).Nodup)
    (T : Fin 3 → Padded t N × Bool) (hT : T ∈ padClause k cl) :
    ∀ q q', (T q).1 = (T q').1 → q = q' := by
  match cl, hcl, hT with
  | [], _, hT => simp [padClause] at hT
  | [l], _, hT =>
    simp only [padClause, List.mem_flatMap, List.mem_map] at hT
    obtain ⟨s, -, s', -, rfl⟩ := hT
    intro q q' h
    fin_cases q <;> fin_cases q' <;> simp_all [embed]
  | [l, l'], hcl, hT =>
    simp only [padClause, List.mem_map] at hT
    obtain ⟨s, -, rfl⟩ := hT
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hcl
    have hcl' := Ne.symm hcl
    intro q q' h
    fin_cases q <;> fin_cases q' <;> simp_all [embed]
  | [l, l', l''], hcl, hT =>
    simp only [padClause, List.mem_singleton] at hT
    subst hT
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, not_or, or_false] at hcl
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcl
    have h1' := Ne.symm h1
    have h2' := Ne.symm h2
    have h3' := Ne.symm h3
    intro q q' h
    fin_cases q <;> fin_cases q' <;> simp_all [embed]
  | _ :: _ :: _ :: _ :: _, _, hT => simp [padClause] at hT

theorem padded_inj (t : ℕ) (G : TwoCycle N) (T : Fin 3 → Padded t N × Bool)
    (hT : T ∈ paddedClauses t G) : ∀ q q', (T q).1 = (T q').1 → q = q' := by
  obtain ⟨p, hp, hT⟩ := List.mem_flatMap.1 hT
  obtain ⟨C, hC, hcl⟩ := List.mem_flatMap.1 (List.fst_mem_of_mem_zipIdx hp)
  exact padClause_inj p.2 p.1 (clauses_nodup (core_good t G C hC) _ hcl) T hT

variable {G : TwoCycle N}

theorem role_inj (c : Fin (clauseCount t G)) {q q' : Fin 3}
    (h : role t G (slot t G c q) = role t G (slot t G c q')) : q = q' := by
  rw [role_slot, role_slot] at h
  exact padded_inj t G _ (List.get_mem _ _) q q' h

theorem slot_inj {c c' : Fin (clauseCount t G)} {q q' : Fin 3}
    (h : slot t G c q = slot t G c' q') : c = c' ∧ q = q' := by
  have := (occurrence t G).symm.injective h
  simpa using this

theorem slot_occurrence (x : Fin (numVars t G)) :
    slot t G (occurrence t G x).1 (occurrence t G x).2 = x := by
  simp [slot]

noncomputable def tri (t : ℕ) (G : TwoCycle N) (c : Fin (clauseCount t G)) :
    Finset (Fin (numVars t G)) :=
  Finset.univ.image (slot t G c)

theorem mem_tri {c : Fin (clauseCount t G)} {y : Fin (numVars t G)} :
    y ∈ tri t G c ↔ ∃ q, slot t G c q = y := by
  simp [tri]

theorem card_tri (c : Fin (clauseCount t G)) : (tri t G c).card = 3 := by
  rw [tri, Finset.card_image_of_injective _ fun q q' h => (slot_inj h).2]
  simp

theorem tri_eq {U : Finset (Fin (numVars t G))} {c : Fin (clauseCount t G)} (hU : U.card ≤ 3)
    (h : ∀ q, slot t G c q ∈ U) : U = tri t G c := by
  refine (Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_tri]; exact hU)).symm
  obtain ⟨q, rfl⟩ := mem_tri.1 hy
  exact h q

theorem formula_cases {cl : Clause (numVars t G)} (h : cl ∈ formula t G) :
    (∃ c, cl = (List.finRange 3).map fun q => (slot t G c q, (literalAt t G c q).2)) ∨
      ∃ x y, nextSlot t G x = some y ∧
        (cl = [(x, false), (y, true)] ∨ cl = [(y, false), (x, true)]) := by
  simp only [formula, List.mem_append] at h
  rcases h with h | h
  · simp only [mainClauses, List.mem_map] at h
    obtain ⟨c, -, rfl⟩ := h
    exact Or.inl ⟨c, rfl⟩
  · simp only [linkClauses, List.mem_flatMap] at h
    obtain ⟨x, -, hx⟩ := h
    split at hx
    · next y hy =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact Or.inr ⟨x, y, hy, hx⟩
    · simp at hx

def Agree (t : ℕ) (G : TwoCycle N) (U : Finset (Fin (numVars t G))) (s : Partial U) : Prop :=
  ∀ x y : {x // x ∈ U}, role t G x.1 = role t G y.1 → s x = s y

theorem sat_of {U : Finset (Fin (numVars t G))} {s : Partial U} (ha : Agree t G U s)
    (hm : ∀ c, (∀ q, slot t G c q ∈ U) →
      ∃ q, ∃ h : slot t G c q ∈ U, s ⟨_, h⟩ = (literalAt t G c q).2) :
    PartialSatisfies (formula t G) U s := by
  intro cl hcl hc
  rcases formula_cases hcl with ⟨c, rfl⟩ | ⟨x, y, hxy, rfl | rfl⟩
  · obtain ⟨q, hq, e⟩ := hm c fun q => hc _ (List.mem_map.2 ⟨q, List.mem_finRange q, rfl⟩)
    exact ⟨_, List.mem_map.2 ⟨q, List.mem_finRange q, rfl⟩, e⟩
  · have hr := ((nextSlot_spec t G x y).1 hxy).2.1
    have hx := hc (x, false) (by simp)
    have hy := hc (y, true) (by simp)
    have e := ha ⟨x, hx⟩ ⟨y, hy⟩ hr.symm
    cases hs : s ⟨x, hx⟩
    · exact ⟨(x, false), by simp, hs⟩
    · exact ⟨(y, true), by simp, by rw [← e, hs]⟩
  · have hr := ((nextSlot_spec t G x y).1 hxy).2.1
    have hx := hc (x, true) (by simp)
    have hy := hc (y, false) (by simp)
    have e := ha ⟨x, hx⟩ ⟨y, hy⟩ hr.symm
    cases hs : s ⟨y, hy⟩
    · exact ⟨(y, false), by simp, hs⟩
    · exact ⟨(x, true), by simp, by rw [e, hs]⟩

def W3 (t : ℕ) (G : TwoCycle N) : Family (numVars t G) :=
  fun U s => U.card ≤ 3 ∧ Agree t G U s ∧ PartialSatisfies (formula t G) U s

theorem w3_iff {U : Finset (Fin (numVars t G))} {s : Partial U} :
    W3 t G U s ↔ U.card ≤ 3 ∧ Agree t G U s ∧ PartialSatisfies (formula t G) U s :=
  Iff.rfl

theorem agree_tri (c : Fin (clauseCount t G)) (s : Partial (tri t G c)) :
    Agree t G (tri t G c) s := by
  intro x y h
  obtain ⟨q, hq⟩ := mem_tri.1 x.2
  obtain ⟨q', hq'⟩ := mem_tri.1 y.2
  have hqq : q = q' := role_inj c (by rw [hq, hq']; exact h)
  have hxy : x = y := Subtype.ext (by rw [← hq, ← hq', hqq])
  rw [hxy]

theorem w3_down : DownwardClosed (W3 t G) := by
  intro U W h s hs
  obtain ⟨hc, ha, hp⟩ := w3_iff.1 hs
  refine w3_iff.2 ⟨(Finset.card_le_card h).trans hc,
    fun x y e => ha ⟨x.1, h x.2⟩ ⟨y.1, h y.2⟩ e, fun cl hcl hcov => ?_⟩
  obtain ⟨l, hl, e⟩ := hp cl hcl fun l hl => h (hcov l hl)
  exact ⟨l, hl, e⟩

theorem w3_forth : Forth 3 (W3 t G) := by
  classical
  intro U s hs hlt x
  obtain ⟨-, ha, hp⟩ := w3_iff.1 hs
  let v : Bool := if h : ∃ z : {z // z ∈ U}, role t G z.1 = role t G x then s h.choose
    else (literalAt t G (occurrence t G x).1 (occurrence t G x).2).2
  let s' : Partial (insert x U) := fun y => if hy : y.1 ∈ U then s ⟨y.1, hy⟩ else v
  have hcard : (insert x U).card ≤ 3 := (Finset.card_insert_le x U).trans (by omega)
  have hval : ∀ (y : {y // y ∈ insert x U}) (z : {z // z ∈ U}),
      role t G y.1 = role t G z.1 → s' y = s z := by
    intro y z e
    by_cases hy : y.1 ∈ U
    · simp only [s', dite_eq_left hy]
      exact ha _ _ e
    · have hyx : y.1 = x := by
        rcases Finset.mem_insert.1 y.2 with h | h
        · exact h
        · exact absurd h hy
      have hex : ∃ z : {z // z ∈ U}, role t G z.1 = role t G x := ⟨z, by rw [← hyx, e]⟩
      simp only [s', dite_eq_right hy, v, dite_eq_left hex]
      exact ha _ _ (hex.choose_spec.trans (by rw [← hyx, e]))
  have hagree : Agree t G (insert x U) s' := by
    intro y y' e
    by_cases hy' : y'.1 ∈ U
    · rw [hval y ⟨y'.1, hy'⟩ e]
      simp only [s', dite_eq_left hy']
    · by_cases hy : y.1 ∈ U
      · rw [hval y' ⟨y.1, hy⟩ e.symm]
        simp only [s', dite_eq_left hy]
      · simp only [s', dite_eq_right hy, dite_eq_right hy']
  refine ⟨s', w3_iff.2 ⟨hcard, hagree, sat_of hagree fun c hcov => ?_⟩, ?_⟩
  · by_cases hall : ∀ q, slot t G c q ∈ U
    · obtain ⟨l, hl, e⟩ := hp _ (main_mem t G c) fun l hl => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
        exact hall q
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
      refine ⟨q, hcov q, ?_⟩
      simp only [s', dite_eq_left (hall q)]
      exact e
    · push Not at hall
      obtain ⟨q, hq⟩ := hall
      have hxq : slot t G c q = x := by
        rcases Finset.mem_insert.1 (hcov q) with h | h
        · exact h
        · exact absurd h hq
      have hxU : x ∉ U := hxq ▸ hq
      have hocc : occurrence t G x = (c, q) := by
        rw [← hxq]
        simp [slot]
      have hnex : ¬ ∃ z : {z // z ∈ U}, role t G z.1 = role t G x := by
        rintro ⟨z, hz⟩
        have hUe : insert x U = tri t G c := tri_eq hcard hcov
        have hzt : z.1 ∈ tri t G c := by
          rw [← hUe]
          exact Finset.mem_insert_of_mem z.2
        obtain ⟨q', hq'⟩ := mem_tri.1 hzt
        have hqq : q' = q := role_inj c (by rw [hq', hxq]; exact hz)
        exact hxU (by rw [← hxq, ← hqq, hq']; exact z.2)
      refine ⟨q, hcov q, ?_⟩
      simp only [s', dite_eq_right hq, v, dite_eq_right hnex, hocc]
  · funext y
    simp only [restrict, s', dite_eq_left y.2]

def tot (a : Fin (numVars t G) → Bool) (U : Finset (Fin (numVars t G))) : Partial U :=
  fun y => a y.1

def Fal (a : Fin (numVars t G) → Bool) (U : Finset (Fin (numVars t G))) : Prop :=
  ∃ c, U = tri t G c ∧ ∀ q, a (slot t G c q) ≠ (literalAt t G c q).2

def sgn {n : ℕ} {U : Finset (Fin n)} (b u : Partial U) : ℤ :=
  ∏ y, if u y = b y then 1 else -1

open Classical in
noncomputable def wit (a : Fin (numVars t G) → Bool) : System (numVars t G) :=
  fun U u => if U.card ≤ 3 then
    (if u = tot a U then 1 else 0) - (if Fal a U then sgn (tot a U) u else 0) else 0

def flipAt {n : ℕ} {W : Finset (Fin n)} (z : {x // x ∈ W}) (w : Partial W) : Partial W :=
  Function.update w z (!w z)

theorem marginal_self {n : ℕ} {W : Finset (Fin n)} (h : W ⊆ W) (f : Partial W → ℤ) :
    marginal h f = f := by
  funext u
  have e : ∀ w : Partial W, restrict h w = w := fun w => rfl
  simp [marginal, e]

theorem marginal_delta {n : ℕ} {U W : Finset (Fin n)} (h : U ⊆ W) (b : Partial W) :
    marginal h (fun w => if w = b then 1 else 0) = fun u => if restrict h b = u then 1 else 0 := by
  funext u
  unfold marginal
  rw [Finset.sum_eq_single b (fun w _ hw => by simp [hw]) (by simp)]
  simp

theorem marginal_sgn {n : ℕ} {U W : Finset (Fin n)} (h : U ⊆ W) {z : Fin n} (hzW : z ∈ W)
    (hzU : z ∉ U) (b : Partial W) : marginal h (sgn b) = 0 := by
  classical
  have hres : ∀ w, restrict h (flipAt ⟨z, hzW⟩ w) = restrict h w := by
    intro w
    funext y
    simp only [restrict, flipAt]
    rw [Function.update_of_ne]
    intro e
    have hyz : y.1 = z := congrArg Subtype.val e
    exact hzU (hyz ▸ y.2)
  have hsg : ∀ w, sgn b (flipAt ⟨z, hzW⟩ w) = -sgn b w := by
    intro w
    unfold sgn
    rw [Fintype.prod_eq_mul_prod_compl ⟨z, hzW⟩,
      Fintype.prod_eq_mul_prod_compl ⟨z, hzW⟩ (fun y => if w y = b y then (1 : ℤ) else -1)]
    have e : ∏ i ∈ {(⟨z, hzW⟩ : {x // x ∈ W})}ᶜ,
        (if flipAt ⟨z, hzW⟩ w i = b i then (1 : ℤ) else -1) =
        ∏ i ∈ {(⟨z, hzW⟩ : {x // x ∈ W})}ᶜ, (if w i = b i then (1 : ℤ) else -1) :=
      Finset.prod_congr rfl fun i hi => by
        rw [flipAt, Function.update_of_ne (by simpa using hi)]
    rw [e]
    simp only [flipAt, Function.update_self]
    cases w ⟨z, hzW⟩ <;> cases b ⟨z, hzW⟩ <;> simp
  funext u
  simp only [marginal, Pi.zero_apply]
  refine Finset.sum_ninvolution (flipAt ⟨z, hzW⟩) (fun w => ?_) (fun w _ => ?_)
    (fun w => Finset.mem_univ _) (fun w => ?_)
  · rw [hres, hsg]
    split_ifs <;> simp
  · intro e
    have := congrFun e ⟨z, hzW⟩
    simp [flipAt] at this
  · funext y
    by_cases hy : y = ⟨z, hzW⟩
    · subst hy
      simp [flipAt]
    · simp [flipAt, Function.update_of_ne hy]

theorem fal_card {a : Fin (numVars t G) → Bool} {U : Finset (Fin (numVars t G))}
    (h : Fal a U) : U.card = 3 := by
  obtain ⟨c, rfl, -⟩ := h
  exact card_tri c

theorem wit_compat (a : Fin (numVars t G) → Bool) : Compatible 3 (wit a) := by
  classical
  intro U W h hW
  by_cases e : U = W
  · subst e
    exact marginal_self h _
  · have hss : U ⊂ W := Finset.ssubset_iff_subset_ne.2 ⟨h, e⟩
    have hU : U.card < 3 := lt_of_lt_of_le (Finset.card_lt_card hss) hW
    have hnf : ¬ Fal a U := fun hf => by rw [fal_card hf] at hU; omega
    obtain ⟨z, hzW, hzU⟩ := Finset.exists_of_ssubset hss
    have hrW : wit a W = (fun w => if w = tot a W then (1 : ℤ) else 0) +
        fun w => (-(if Fal a W then 1 else 0)) * sgn (tot a W) w := by
      funext w
      by_cases hf : Fal a W <;> simp [wit, hW, hf, sub_eq_add_neg]
    have hrU : wit a U = fun u => if u = tot a U then 1 else 0 := by
      funext u
      simp [wit, hU.le, hnf]
    rw [hrW, hrU, marginal_add, marginal_const_mul, marginal_delta, marginal_sgn h hzW hzU]
    funext u
    have hr : restrict h (tot a W) = tot a U := rfl
    by_cases hu : u = tot a U
    · subst hu
      simp [hr]
    · simp [hr, hu, Ne.symm hu]

theorem w3_tot {a : Fin (numVars t G) → Bool} (hrole : ∀ x y, role t G x = role t G y → a x = a y)
    {U : Finset (Fin (numVars t G))} (hU : U.card ≤ 3) (hf : ¬ Fal a U) : W3 t G U (tot a U) := by
  have ha : Agree t G U (tot a U) := fun x y e => hrole x.1 y.1 e
  refine w3_iff.2 ⟨hU, ha, sat_of ha fun c hcov => ?_⟩
  have hUe := tri_eq hU hcov
  by_contra hne
  push Not at hne
  exact hf ⟨c, hUe, fun q => hne q (hcov q)⟩

theorem w3_fal {a : Fin (numVars t G) → Bool} {U : Finset (Fin (numVars t G))} (hf : Fal a U)
    {u : Partial U} (hu : u ≠ tot a U) : W3 t G U u := by
  obtain ⟨c, rfl, hfal⟩ := hf
  have ha := agree_tri c u
  refine w3_iff.2 ⟨(card_tri c).le, ha, sat_of ha fun c' hcov => ?_⟩
  obtain ⟨q0, hq0⟩ := mem_tri.1 (hcov 0)
  obtain ⟨rfl, -⟩ := slot_inj hq0
  have hy : ∃ y, u y ≠ a y.1 := by
    by_contra hne
    push Not at hne
    exact hu (funext hne)
  obtain ⟨y, hy⟩ := hy
  obtain ⟨q, hq⟩ := mem_tri.1 y.2
  have hyq : y = ⟨slot t G c q, hcov q⟩ := Subtype.ext hq.symm
  refine ⟨q, hcov q, ?_⟩
  rw [← hyq]
  have h2 := hfal q
  rw [hq] at h2
  revert hy h2
  cases u y <;> cases a y.1 <;> cases (literalAt t G c q).2 <;> simp

noncomputable def ext (U : Finset (Fin (numVars t G))) (s : Partial U) :
    Fin (numVars t G) → Bool := by
  classical
  exact fun x => if h : ∃ y : {y // y ∈ U}, role t G y.1 = role t G x then s h.choose else false

theorem ext_role (U : Finset (Fin (numVars t G))) (s : Partial U) (x y : Fin (numVars t G))
    (e : role t G x = role t G y) : ext U s x = ext U s y := by
  unfold ext
  rw [e]

theorem ext_eq {U : Finset (Fin (numVars t G))} {s : Partial U} (ha : Agree t G U s)
    (y : {y // y ∈ U}) : ext U s y.1 = s y := by
  have hex : ∃ y' : {y' // y' ∈ U}, role t G y'.1 = role t G y.1 := ⟨y, rfl⟩
  simp only [ext, dite_eq_left hex]
  exact ha _ _ hex.choose_spec

theorem w3_ext (U : Finset (Fin (numVars t G))) (s : Partial U) (hs : W3 t G U s) :
    IntegerExtendable 3 (W3 t G) U s := by
  classical
  obtain ⟨hc, ha, hp⟩ := w3_iff.1 hs
  have htot : tot (ext U s) U = s := funext fun y => ext_eq ha y
  have hnf : ¬ Fal (ext U s) U := by
    rintro ⟨c, rfl, hfal⟩
    obtain ⟨l, hl, e⟩ := hp _ (main_mem t G c) fun l hl => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
      exact mem_tri.2 ⟨q, rfl⟩
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
    exact hfal q ((ext_eq ha _).trans e)
  refine integerExtendable_of_inclusions (wit (ext U s)) (fun V u hu => ?_) (fun v => ?_)
    (wit_compat _)
  · by_cases hV : V.card ≤ 3
    · by_cases hf : Fal (ext U s) V
      · refine w3_fal hf fun hut => hu ?_
        subst hut
        simp [wit, hV, hf, sgn]
      · have hut : u = tot (ext U s) V := by
          by_contra hne
          exact hu (by simp [wit, hV, hf, hne])
        subst hut
        exact w3_tot (ext_role U s) hV hf
    · exact absurd (by simp [wit, hV]) hu
  · simp [wit, hc, hnf, htot]

theorem prop_width_three (t N : ℕ) (G : TwoCycle N) (r : ℕ) :
    ∃ (U : Finset (Fin (numVars t G))) (s : Partial U), rounds (formula t G) 3 r U s := by
  have ha : Agree t G ∅ (fun x => absurd x.2 (Finset.notMem_empty _)) :=
    fun x => absurd x.2 (Finset.notMem_empty _)
  refine ⟨∅, _, sub_rounds (fun U s hs => ⟨(w3_iff.1 hs).1, (w3_iff.1 hs).2.2⟩)
    ⟨w3_down, w3_forth⟩ w3_ext r _ _ (w3_iff.2 ⟨by simp, ha, sat_of ha fun c h => ?_⟩)⟩
  exact absurd (h 0) (Finset.notMem_empty _)

end P0003
