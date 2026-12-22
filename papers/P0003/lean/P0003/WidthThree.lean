import B0010.Verify

namespace P0003

open B0010 B0010.Statements B0010.Encoding

section

variable {t N : ℕ}

def DistinctVars {α : Type} : Constraint α → Prop
  | .clause c => (c.map Prod.fst).Nodup
  | .sum p a b => p.1 ≠ a.1 ∧ p.1 ≠ b.1 ∧ a.1 ≠ b.1
  | .equal p a => p.1 ≠ a.1

theorem nodup_of_distinctVars {α : Type} {C : Constraint α} (hC : DistinctVars C) :
    ∀ cl ∈ C.clauses, (cl.map Prod.fst).Nodup := by
  cases C with
  | clause c => simpa [Constraint.clauses, DistinctVars] using hC
  | sum p a b =>
    simp only [DistinctVars] at hC
    obtain ⟨h1, h2, h3⟩ := hC
    simp [Constraint.clauses, neg, h1, h2, h3, Ne.symm h1, Ne.symm h2]
  | equal p a =>
    simp only [DistinctVars] at hC
    simp [Constraint.clauses, neg, hC, Ne.symm hC]

theorem chain_distinctVars (τ : Table t N) (tree : Option (NativeVar t N × ℕ)) :
    ∀ (l : List (NativeVar t N → ℕ)) (p : Core t N × Bool), l.Nodup →
      (∀ ρ, p.1 ≠ .select τ ρ) →
      (∀ τ' tree' l', p.1 = .node τ' tree' l' → l.length ≤ l'.length) →
      ∀ C ∈ chain τ tree p l, DistinctVars C
  | [], p, _, _, _ => by simp [chain, DistinctVars]
  | [ρ], p, _, hs, _ => by simp [chain, DistinctVars, hs]
  | [ρ, σ], p, hl, hs, _ => by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true] at hl
    simp [chain, DistinctVars, hs, hl]
  | ρ :: σ :: σ' :: l, p, hl, hs, hn => by
    intro C hC
    simp only [chain, List.mem_cons] at hC
    rcases hC with rfl | hC
    · simp only [DistinctVars]
      refine ⟨hs ρ, fun h => ?_, by simp⟩
      have := hn _ _ _ h
      simp at this
    · exact chain_distinctVars τ tree (σ :: σ' :: l) _ hl.of_cons (by simp)
        (fun τ' tree' l' h => by cases h; exact le_rfl) C hC

theorem valueLit_ne (x : NativeVar t N) (c : ℕ) :
    (∀ τ ρ, (valueLit x c).1 ≠ .select τ ρ) ∧
      (∀ τ tree l, (valueLit x c).1 ≠ .node τ tree l) := by
  cases x <;> simp [valueLit]

theorem tableConstraints_distinctVars (G : TwoCycle N) (τ : Table t N) :
    ∀ C ∈ tableConstraints G τ, DistinctVars C := by
  intro C hC
  simp only [tableConstraints, List.mem_cons, List.mem_append, List.mem_flatMap] at hC
  rcases hC with rfl | hC | ⟨x, -, c, -, hC⟩
  · simp [DistinctVars]
  · exact chain_distinctVars τ none _ _ (Finset.nodup_toList _) (by simp)
      (fun τ' tree' l' h => by cases h; exact le_rfl) C hC
  · exact chain_distinctVars τ (some (x, c)) _ _ ((Finset.nodup_toList _).filter _)
      (fun ρ => (valueLit_ne x c).1 τ ρ)
      (fun τ' tree' l' h => absurd h ((valueLit_ne x c).2 τ' tree' l')) C hC

theorem coreConstraints_distinctVars (t : ℕ) (G : TwoCycle N) :
    ∀ C ∈ coreConstraints t G, DistinctVars C := by
  intro C hC
  simp only [coreConstraints, List.mem_append, List.mem_flatMap] at hC
  rcases hC with (hC | ⟨i, -, j, -, e, -, hC⟩) | ⟨i, -, j, -, v, -, hC⟩
  · simp only [unitConstraints, List.mem_append, List.mem_map, List.mem_singleton] at hC
    rcases hC with ⟨v, -, rfl⟩ | rfl <;> simp [DistinctVars]
  · simp only [edgeConstraints, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.mem_range] at hC
    rcases hC with rfl | ⟨c, -, c', hc', rfl⟩
    · simp only [DistinctVars, List.map_map]
      exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
    · simp [DistinctVars, hc'.ne]
  · exact tableConstraints_distinctVars G (i, j, v) C hC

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
    simp at hcl
    intro q q' h
    fin_cases q <;> fin_cases q' <;> simp_all [embed, eq_comm]
  | [l, l', l''], hcl, hT =>
    simp only [padClause, List.mem_singleton] at hT
    subst hT
    simp at hcl
    intro q q' h
    fin_cases q <;> fin_cases q' <;> simp_all [embed, eq_comm]
  | _ :: _ :: _ :: _ :: _, _, hT => simp [padClause] at hT

theorem padded_inj (t : ℕ) (G : TwoCycle N) (T : Fin 3 → Padded t N × Bool)
    (hT : T ∈ paddedClauses t G) : ∀ q q', (T q).1 = (T q').1 → q = q' := by
  obtain ⟨p, hp, hT⟩ := List.mem_flatMap.1 hT
  obtain ⟨C, hC, hcl⟩ := List.mem_flatMap.1 (List.fst_mem_of_mem_zipIdx hp)
  exact padClause_inj p.2 p.1
    (nodup_of_distinctVars (coreConstraints_distinctVars t G C hC) _ hcl) T hT

variable {G : TwoCycle N}

theorem role_inj (c : Fin (clauseCount t G)) {q q' : Fin 3}
    (h : role t G (slot t G c q) = role t G (slot t G c q')) : q = q' := by
  rw [role_slot, role_slot] at h
  exact padded_inj t G _ (List.get_mem _ _) q q' h

theorem slot_inj {c c' : Fin (clauseCount t G)} {q q' : Fin 3}
    (h : slot t G c q = slot t G c' q') : c = c' ∧ q = q' := by
  have := (occurrence t G).symm.injective h
  simpa using this

noncomputable def mainTriple (t : ℕ) (G : TwoCycle N) (c : Fin (clauseCount t G)) :
    Finset (Fin (numVars t G)) :=
  Finset.univ.image (slot t G c)

theorem mem_mainTriple {c : Fin (clauseCount t G)} {y : Fin (numVars t G)} :
    y ∈ mainTriple t G c ↔ ∃ q, slot t G c q = y := by
  simp [mainTriple]

theorem card_mainTriple (c : Fin (clauseCount t G)) : (mainTriple t G c).card = 3 := by
  rw [mainTriple, Finset.card_image_of_injective _ fun q q' h => (slot_inj h).2]
  simp

theorem eq_mainTriple {U : Finset (Fin (numVars t G))} {c : Fin (clauseCount t G)}
    (hU : U.card ≤ 3) (h : ∀ q, slot t G c q ∈ U) : U = mainTriple t G c := by
  refine (Finset.eq_of_subset_of_card_le (fun y hy => ?_)
    (by rw [card_mainTriple]; exact hU)).symm
  obtain ⟨q, rfl⟩ := mem_mainTriple.1 hy
  exact h q

theorem formula_cases {cl : Clause (numVars t G)} (h : cl ∈ formula t G) :
    (∃ c, cl = (List.finRange 3).map fun q => (slot t G c q, (literalAt t G c q).2)) ∨
      ∃ x y, role t G x = role t G y ∧ cl = [(x, false), (y, true)] := by
  simp only [formula, List.mem_append] at h
  rcases h with h | h
  · simp only [mainClauses, List.mem_map] at h
    obtain ⟨c, -, rfl⟩ := h
    exact Or.inl ⟨c, rfl⟩
  · simp only [linkClauses, List.mem_flatMap] at h
    obtain ⟨x, -, hx⟩ := h
    split at hx
    · next y hy =>
      have hr := ((nextSlot_spec t G x y).1 hy).2.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inr ⟨x, y, hr.symm, rfl⟩
      · exact Or.inr ⟨y, x, hr, rfl⟩
    · simp at hx

def AgreesOnRoles (t : ℕ) (G : TwoCycle N) (U : Finset (Fin (numVars t G))) (s : Partial U) :
    Prop :=
  ∀ x y : {x // x ∈ U}, role t G x.1 = role t G y.1 → s x = s y

theorem partialSatisfies_of_agreesOnRoles {U : Finset (Fin (numVars t G))} {s : Partial U}
    (ha : AgreesOnRoles t G U s)
    (hm : ∀ c, (∀ q, slot t G c q ∈ U) →
      ∃ q, ∃ h : slot t G c q ∈ U, s ⟨_, h⟩ = (literalAt t G c q).2) :
    PartialSatisfies (formula t G) U s := by
  intro cl hcl hc
  rcases formula_cases hcl with ⟨c, rfl⟩ | ⟨x, y, hr, rfl⟩
  · obtain ⟨q, hq, e⟩ := hm c fun q => hc _ (List.mem_map.2 ⟨q, List.mem_finRange q, rfl⟩)
    exact ⟨_, List.mem_map.2 ⟨q, List.mem_finRange q, rfl⟩, e⟩
  · have hx := hc (x, false) (by simp)
    have hy := hc (y, true) (by simp)
    cases hs : s ⟨x, hx⟩
    · exact ⟨(x, false), by simp, hs⟩
    · exact ⟨(y, true), by simp, by rw [← ha ⟨x, hx⟩ ⟨y, hy⟩ hr, hs]⟩

def agreeingFamily (t : ℕ) (G : TwoCycle N) : Family (numVars t G) :=
  fun U s => U.card ≤ 3 ∧ AgreesOnRoles t G U s ∧ PartialSatisfies (formula t G) U s

theorem agreeingFamily_downwardClosed : DownwardClosed (agreeingFamily t G) := by
  intro U W h s hs
  obtain ⟨hc, ha, hp⟩ := hs
  exact ⟨(Finset.card_le_card h).trans hc, fun x y e => ha ⟨x.1, h x.2⟩ ⟨y.1, h y.2⟩ e,
    fun cl hcl hcov => hp cl hcl fun l hl => h (hcov l hl)⟩

def toPartial (a : Fin (numVars t G) → Bool) (U : Finset (Fin (numVars t G))) : Partial U :=
  fun y => a y.1

def FalsifiedTriple (a : Fin (numVars t G) → Bool) (U : Finset (Fin (numVars t G))) : Prop :=
  ∃ c, U = mainTriple t G c ∧ ∀ q, a (slot t G c q) ≠ (literalAt t G c q).2

def hammingSign {n : ℕ} {U : Finset (Fin n)} (b u : Partial U) : ℤ :=
  ∏ y, if u y = b y then 1 else -1

open Classical in
noncomputable def signedSystem (a : Fin (numVars t G) → Bool) : System (numVars t G) :=
  fun U u => if U.card ≤ 3 then
    (if u = toPartial a U then 1 else 0) -
      (if FalsifiedTriple a U then hammingSign (toPartial a U) u else 0) else 0

def flipAt {n : ℕ} {W : Finset (Fin n)} (z : {x // x ∈ W}) (w : Partial W) : Partial W :=
  Function.update w z (!w z)

theorem marginal_delta {n : ℕ} {U W : Finset (Fin n)} (h : U ⊆ W) (b : Partial W) :
    marginal h (fun w => if w = b then 1 else 0) = fun u => if restrict h b = u then 1 else 0 := by
  funext u
  unfold marginal
  rw [Finset.sum_eq_single b (fun w _ hw => by simp [hw]) (by simp)]
  simp

theorem marginal_hammingSign {n : ℕ} {U W : Finset (Fin n)} (h : U ⊆ W) {z : Fin n}
    (hzW : z ∈ W) (hzU : z ∉ U) (b : Partial W) : marginal h (hammingSign b) = 0 := by
  classical
  have hres : ∀ w, restrict h (flipAt ⟨z, hzW⟩ w) = restrict h w := by
    intro w
    funext y
    simp only [restrict, flipAt]
    rw [Function.update_of_ne]
    intro e
    have hyz : y.1 = z := congrArg Subtype.val e
    exact hzU (hyz ▸ y.2)
  have hsg : ∀ w, hammingSign b (flipAt ⟨z, hzW⟩ w) = -hammingSign b w := by
    intro w
    unfold hammingSign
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

theorem signedSystem_compatible (a : Fin (numVars t G) → Bool) :
    Compatible 3 (signedSystem a) := by
  classical
  intro U W h hW
  by_cases e : U = W
  · subst e
    funext u
    simp [marginal, show ∀ w : Partial U, restrict h w = w from fun _ => rfl]
  · have hss : U ⊂ W := Finset.ssubset_iff_subset_ne.2 ⟨h, e⟩
    have hU : U.card < 3 := lt_of_lt_of_le (Finset.card_lt_card hss) hW
    have hnf : ¬ FalsifiedTriple a U := by
      rintro ⟨c, rfl, -⟩
      rw [card_mainTriple] at hU
      omega
    obtain ⟨z, hzW, hzU⟩ := Finset.exists_of_ssubset hss
    have hrW : signedSystem a W = (fun w => if w = toPartial a W then (1 : ℤ) else 0) +
        fun w => (-(if FalsifiedTriple a W then 1 else 0)) * hammingSign (toPartial a W) w := by
      funext w
      by_cases hf : FalsifiedTriple a W <;> simp [signedSystem, hW, hf, sub_eq_add_neg]
    have hrU : signedSystem a U = fun u => if u = toPartial a U then 1 else 0 := by
      funext u
      simp [signedSystem, hU.le, hnf]
    rw [hrW, hrU, marginal_add, marginal_const_mul, marginal_delta,
      marginal_hammingSign h hzW hzU]
    funext u
    have hr : restrict h (toPartial a W) = toPartial a U := rfl
    by_cases hu : u = toPartial a U
    · subst hu
      simp [hr]
    · simp [hr, hu, Ne.symm hu]

theorem agreeingFamily_toPartial {a : Fin (numVars t G) → Bool}
    (hrole : ∀ x y, role t G x = role t G y → a x = a y) {U : Finset (Fin (numVars t G))}
    (hU : U.card ≤ 3) (hf : ¬ FalsifiedTriple a U) : agreeingFamily t G U (toPartial a U) := by
  have ha : AgreesOnRoles t G U (toPartial a U) := fun x y e => hrole x.1 y.1 e
  refine ⟨hU, ha, partialSatisfies_of_agreesOnRoles ha fun c hcov => ?_⟩
  have hUe := eq_mainTriple hU hcov
  by_contra hne
  push Not at hne
  exact hf ⟨c, hUe, fun q => hne q (hcov q)⟩

theorem agreeingFamily_of_falsified {a : Fin (numVars t G) → Bool}
    {U : Finset (Fin (numVars t G))} (hf : FalsifiedTriple a U) {u : Partial U}
    (hu : u ≠ toPartial a U) : agreeingFamily t G U u := by
  obtain ⟨c, rfl, hfal⟩ := hf
  have ha : AgreesOnRoles t G (mainTriple t G c) u := by
    intro x y h
    obtain ⟨q, hq⟩ := mem_mainTriple.1 x.2
    obtain ⟨q', hq'⟩ := mem_mainTriple.1 y.2
    have hqq : q = q' := role_inj c (by rw [hq, hq']; exact h)
    rw [Subtype.ext (by rw [← hq, ← hq', hqq] : x.1 = y.1)]
  refine ⟨(card_mainTriple c).le, ha, partialSatisfies_of_agreesOnRoles ha fun c' hcov => ?_⟩
  obtain ⟨q0, hq0⟩ := mem_mainTriple.1 (hcov 0)
  obtain ⟨rfl, -⟩ := slot_inj hq0
  have hy : ∃ y, u y ≠ a y.1 := by
    by_contra hne
    push Not at hne
    exact hu (funext hne)
  obtain ⟨y, hy⟩ := hy
  obtain ⟨q, hq⟩ := mem_mainTriple.1 y.2
  have hyq : y = ⟨slot t G c q, hcov q⟩ := Subtype.ext hq.symm
  refine ⟨q, hcov q, ?_⟩
  rw [← hyq]
  have h2 := hfal q
  rw [hq] at h2
  revert hy h2
  cases u y <;> cases a y.1 <;> cases (literalAt t G c q).2 <;> simp

open Classical in
noncomputable def roleExtension (U : Finset (Fin (numVars t G))) (s : Partial U) (b : Bool)
    (x : Fin (numVars t G)) : Bool :=
  if h : ∃ y : {y // y ∈ U}, role t G y.1 = role t G x then s h.choose else b

theorem roleExtension_eq {U : Finset (Fin (numVars t G))} {s : Partial U} {b : Bool}
    (ha : AgreesOnRoles t G U s) (y : {y // y ∈ U}) : roleExtension U s b y.1 = s y := by
  have hex : ∃ y' : {y' // y' ∈ U}, role t G y'.1 = role t G y.1 := ⟨y, rfl⟩
  simp only [roleExtension, dite_eq_left hex]
  exact ha _ _ hex.choose_spec

theorem roleExtension_congr {U : Finset (Fin (numVars t G))} {s : Partial U} {b : Bool}
    {x y : Fin (numVars t G)} (e : role t G x = role t G y) :
    roleExtension U s b x = roleExtension U s b y := by
  unfold roleExtension
  rw [e]

theorem agreeingFamily_forth : Forth 3 (agreeingFamily t G) := by
  intro U s hs hlt x
  obtain ⟨-, ha, hp⟩ := hs
  refine ⟨toPartial (roleExtension U s (literalAt t G (occurrence t G x).1
      (occurrence t G x).2).2) (insert x U), agreeingFamily_toPartial
    (fun _ _ => roleExtension_congr) ((Finset.card_insert_le x U).trans (by omega)) ?_,
    funext fun y => roleExtension_eq ha y⟩
  rintro ⟨c, hc, hfal⟩
  by_cases hall : ∀ q, slot t G c q ∈ U
  · obtain ⟨l, hl, e⟩ := hp _ (main_mem t G c) fun l hl => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
      exact hall q
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
    exact hfal q ((roleExtension_eq ha _).trans e)
  push Not at hall
  obtain ⟨q, hq⟩ := hall
  have hxq : slot t G c q = x := by
    have h : slot t G c q ∈ insert x U := by
      rw [hc]
      exact mem_mainTriple.2 ⟨q, rfl⟩
    exact (Finset.mem_insert.1 h).resolve_right hq
  have hnex : ¬ ∃ z : {z // z ∈ U}, role t G z.1 = role t G x := by
    rintro ⟨z, hz⟩
    have h : z.1 ∈ mainTriple t G c := by
      rw [← hc]
      exact Finset.mem_insert_of_mem z.2
    obtain ⟨q', hq'⟩ := mem_mainTriple.1 h
    have hqq : q' = q := role_inj c (by rw [hq', hxq]; exact hz)
    exact hq (by rw [← hqq, hq']; exact z.2)
  have hocc : occurrence t G x = (c, q) := by
    rw [← hxq]
    simp [slot]
  apply hfal q
  rw [hxq]
  simp only [roleExtension, dite_eq_right hnex, hocc]

theorem agreeingFamily_integerExtendable (U : Finset (Fin (numVars t G))) (s : Partial U)
    (hs : agreeingFamily t G U s) : IntegerExtendable 3 (agreeingFamily t G) U s := by
  classical
  obtain ⟨hc, ha, hp⟩ := hs
  have htot : toPartial (roleExtension U s false) U = s := funext fun y => roleExtension_eq ha y
  have hnf : ¬ FalsifiedTriple (roleExtension U s false) U := by
    rintro ⟨c, rfl, hfal⟩
    obtain ⟨l, hl, e⟩ := hp _ (main_mem t G c) fun l hl => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
      exact mem_mainTriple.2 ⟨q, rfl⟩
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
    exact hfal q ((roleExtension_eq ha _).trans e)
  refine integerExtendable_of_inclusions (signedSystem (roleExtension U s false))
    (fun V u hu => ?_) (fun v => ?_) (signedSystem_compatible _)
  · by_cases hV : V.card ≤ 3
    · by_cases hf : FalsifiedTriple (roleExtension U s false) V
      · refine agreeingFamily_of_falsified hf fun hut => hu ?_
        subst hut
        simp [signedSystem, hV, hf, hammingSign]
      · have hut : u = toPartial (roleExtension U s false) V := by
          by_contra hne
          exact hu (by simp [signedSystem, hV, hf, hne])
        subst hut
        exact agreeingFamily_toPartial (fun _ _ => roleExtension_congr) hV hf
    · exact absurd (by simp [signedSystem, hV]) hu
  · simp [signedSystem, hc, hnf, htot]

end

theorem prop_width_three (t N : ℕ) (G : TwoCycle N) (r : ℕ) :
    ∃ (U : Finset (Fin (numVars t G))) (s : Partial U), rounds (formula t G) 3 r U s := by
  have ha : AgreesOnRoles t G ∅ (fun x => absurd x.2 (Finset.notMem_empty _)) :=
    fun x => absurd x.2 (Finset.notMem_empty _)
  exact ⟨∅, _, sub_rounds (fun U s hs => ⟨hs.1, hs.2.2⟩)
    ⟨agreeingFamily_downwardClosed, agreeingFamily_forth⟩ agreeingFamily_integerExtendable r _ _
    ⟨by simp, ha, partialSatisfies_of_agreesOnRoles ha fun _ h =>
      absurd (h 0) (Finset.notMem_empty _)⟩⟩

end P0003
