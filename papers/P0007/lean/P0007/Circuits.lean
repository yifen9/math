import P0007.Theorems

namespace P0007

open B0016 B0016.Statements

def Plain : Instr → Prop
  | .const _ => True
  | .nand _ _ => True
  | _ => False

def AskFree (S : Sampler) : Prop := ∀ g ∈ S.instrs, ∀ N body r, g ≠ Instr.ask N body r

/-- deterministic run of const/nand instructions on a word (other instructions do nothing) -/
def step (w : Word) : Instr → Word
  | .const b => w ++ [b]
  | .nand i j => w ++ [!(bitAt w i && bitAt w j)]
  | _ => w

def run (c : List Instr) (x : Word) : Word := c.foldl step x

/-- the sub-list of C whose selector bit is set -/
def select (C : List Clause) (s : Word) : CNF := ((C.zip s).filter (fun e => e.2)).map Prod.fst

def Reads (k : ℕ) : Instr → Prop
  | .nand i j => i < k ∧ j < k
  | _ => True

/-- gate j of a circuit on k inputs reads only wires below k + j -/
def WellFormed : ℕ → List Instr → Prop
  | _, [] => True
  | k, g :: gs => Reads k g ∧ WellFormed (k + 1) gs

structure CircuitFamily (A : Approximator) where
  gates : ℕ → List Clause → List Instr
  outs : (N : ℕ) → List Clause → Fin N → ℕ
  coins : ℕ → List Clause → ℕ
  plain : ∀ N C, ∀ g ∈ gates N C, Plain g
  wf : ∀ N C, WellFormed (C.length + coins N C) (gates N C)
  outs_lt : ∀ N C (i : Fin N), outs N C i < C.length + coins N C + (gates N C).length
  coins_le : ∀ N C (s : Word), s.length = C.length → coinLen A N (select C s) ≤ coins N C
  spec : ∀ N C (s ω : Word), s.length = C.length → ω.length = coins N C → ∀ i : Fin N,
    bitAt (run (gates N C) (s ++ ω)) (outs N C i) =
      A.out N (select C s) (ω.take (coinLen A N (select C s))) i

def relocG (m : ℕ → ℕ) : Instr → Instr
  | .nand i j => .nand (m i) (m j)
  | g => g

def wire (inp : List ℕ) (L t : ℕ) : ℕ :=
  if t < inp.length then inp.getD t 0 else L + (t - inp.length)

def askInputs (pos : List ℕ) (body : List (Clause × ℕ)) (r K : ℕ) : List ℕ :=
  body.map (fun e => pos.getD e.2 0) ++ (List.range K).map fun u => pos.getD (r + u) 0

def askBlock {A : Approximator} (F : CircuitFamily A) (pos : List ℕ) (L N : ℕ)
    (body : List (Clause × ℕ)) (r : ℕ) : List Instr × List ℕ :=
  let C := body.map Prod.fst
  let m := wire (askInputs pos body r (F.coins N C)) L
  ((F.gates N C).map (relocG m), List.ofFn fun i => m (F.outs N C i))

def compOne {A : Approximator} (F : CircuitFamily A) (pos : List ℕ) (L : ℕ) :
    Instr → List Instr × List ℕ
  | .coin => ([.coin], [L])
  | .const b => ([.const b], [L])
  | .nand i j => ([.nand (pos.getD i 0) (pos.getD j 0)], [L])
  | .ask N body r => askBlock F pos L N body r

def compAux {A : Approximator} (F : CircuitFamily A) :
    List Instr → List ℕ → ℕ → List Instr × List ℕ
  | [], pos, _ => ([], pos)
  | g :: gs, pos, L =>
    let b := compOne F pos L g
    let t := compAux F gs (pos ++ b.2) (L + b.1.length)
    (b.1 ++ t.1, t.2)

def compile {A : Approximator} (F : CircuitFamily A) (S : Sampler) : Sampler :=
  let t := compAux F S.instrs [] 1
  ⟨.const false :: t.1, S.out.map fun i => t.2.getD i 0⟩

def cost {A : Approximator} (F : CircuitFamily A) : Instr → ℕ
  | .ask N body _ => (F.gates N (body.map Prod.fst)).length
  | _ => 1

structure Track (pos : List ℕ) (w w' : Word) : Prop where
  len : pos.length = w.length
  lt : ∀ i, pos.getD i 0 < w'.length
  bit : ∀ i, bitAt w' (pos.getD i 0) = bitAt w i

theorem track_init : Track [] [] [false] :=
  ⟨rfl, fun _ => by simp, fun _ => by simp [bitAt]⟩

theorem Track.ext {pos new : List ℕ} {w v w' v' : Word} (h : Track pos w w')
    (hl : new.length = v.length)
    (hn : ∀ i (hi : i < new.length), new[i] < w'.length + v'.length ∧
      bitAt (w' ++ v') new[i] = bitAt v i) :
    Track (pos ++ new) (w ++ v) (w' ++ v') := by
  have h0 : ∀ i, pos.length ≤ i → 0 < w'.length := fun i hi => by
    have := h.lt i
    rwa [List.getD_eq_default _ _ hi] at this
  refine ⟨by simp [h.len, hl], fun i => ?_, fun i => ?_⟩
  · rw [List.length_append]
    rcases lt_or_ge i pos.length with hi | hi
    · rw [List.getD_append _ _ _ _ hi]
      have := h.lt i
      omega
    · rw [List.getD_append_right _ _ _ _ hi]
      rcases lt_or_ge (i - pos.length) new.length with hj | hj
      · rw [List.getD_eq_getElem _ _ hj]
        exact (hn _ hj).1
      · rw [List.getD_eq_default _ _ hj]
        have := h0 i hi
        omega
  · rcases lt_or_ge i pos.length with hi | hi
    · rw [List.getD_append _ _ _ _ hi, bitAt_append_left _ _ _ (h.lt i), h.bit,
        bitAt_append_left _ _ _ (h.len ▸ hi)]
    · rw [List.getD_append_right _ _ _ _ hi]
      obtain ⟨u, rfl⟩ : ∃ u, i = w.length + u := ⟨i - w.length, by rw [← h.len]; omega⟩
      rw [bitAt_append_right, h.len, Nat.add_sub_cancel_left]
      rcases lt_or_ge u new.length with hj | hj
      · rw [List.getD_eq_getElem _ _ hj]
        exact (hn _ hj).2
      · have hz := h.bit (w.length + u)
        rw [List.getD_eq_default _ _ (by omega), bitAt_of_le w _ (by omega)] at hz
        rw [List.getD_eq_default _ _ hj, bitAt_append_left w' v' 0 (h0 _ (by omega)), hz,
          bitAt_of_le v u (by omega)]

theorem track_snoc {pos : List ℕ} {w w' : Word} (h : Track pos w w') (b : Bool) :
    Track (pos ++ [w'.length]) (w ++ [b]) (w' ++ [b]) :=
  h.ext rfl fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨by simp, by simp [bitAt_append_length]⟩

theorem run_cons (g : Instr) (gs : List Instr) (x : Word) : run (g :: gs) x = run gs (step x g) :=
  rfl

theorem expect_plain (B : Approximator) (c : List Instr) (w : Word) (f : Word → ℝ)
    (h : ∀ g ∈ c, Plain g) : expect B c w f = f (run c w) := by
  induction c generalizing w with
  | nil => rfl
  | cons g c ih =>
    have hc : ∀ g' ∈ c, Plain g' := fun g' hg' => h g' (List.mem_cons_of_mem g hg')
    have hg := h g List.mem_cons_self
    cases g with
    | const b => exact ih _ hc
    | nand i j => exact ih _ hc
    | coin => exact False.elim hg
    | ask N body r => exact False.elim hg

theorem run_length (gs : List Instr) (x : Word) (h : ∀ g ∈ gs, Plain g) :
    (run gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    have hc : ∀ g' ∈ gs, Plain g' := fun g' hg' => h g' (List.mem_cons_of_mem g hg')
    have hg := h g List.mem_cons_self
    rw [run_cons, ih _ hc]
    cases g with
    | const b => simp [step]; omega
    | nand i j => simp [step]; omega
    | coin => exact False.elim hg
    | ask N body r => exact False.elim hg

theorem run_reloc (m : ℕ → ℕ) (x w' : Word)
    (hm : ∀ d t, bitAt (w' ++ d) (m t) = bitAt (x ++ d) t) (gs : List Instr) :
    ∀ d : Word, ∃ e, run gs (x ++ d) = x ++ d ++ e ∧
      run (gs.map (relocG m)) (w' ++ d) = w' ++ d ++ e := by
  induction gs with
  | nil => exact fun d => ⟨[], by simp [run]⟩
  | cons g gs ih =>
    intro d
    cases g with
    | coin => exact ih d
    | ask N body r => exact ih d
    | const b =>
      obtain ⟨e, h1, h2⟩ := ih (d ++ [b])
      refine ⟨b :: e, ?_, ?_⟩
      · show run gs (x ++ d ++ [b]) = _
        rw [List.append_assoc, h1]
        simp
      · show run (gs.map (relocG m)) (w' ++ d ++ [b]) = _
        rw [List.append_assoc, h2]
        simp
    | nand i j =>
      obtain ⟨e, h1, h2⟩ := ih (d ++ [!(bitAt (x ++ d) i && bitAt (x ++ d) j)])
      refine ⟨(!(bitAt (x ++ d) i && bitAt (x ++ d) j)) :: e, ?_, ?_⟩
      · show run gs (x ++ d ++ [_]) = _
        rw [List.append_assoc, h1]
        simp
      · show run (gs.map (relocG m))
          (w' ++ d ++ [!(bitAt (w' ++ d) (m i) && bitAt (w' ++ d) (m j))]) = _
        rw [hm, hm, List.append_assoc, h2]
        simp

theorem wire_bit (inp : List ℕ) (w' : Word) (hi : ∀ a ∈ inp, a < w'.length) (d : Word)
    (t : ℕ) : bitAt (w' ++ d) (wire inp w'.length t) = bitAt (inp.map (bitAt w') ++ d) t := by
  unfold wire
  split_ifs with ht
  · have ht' : t < (inp.map (bitAt w')).length := by simpa using ht
    rw [List.getD_eq_getElem _ _ ht, bitAt_append_left w' d _ (hi _ (List.getElem_mem ht)),
      bitAt_append_left _ d t ht', bitAt_eq_getElem _ t ht', List.getElem_map]
  · obtain ⟨u, rfl⟩ : ∃ u, t = inp.length + u := ⟨t - inp.length, by omega⟩
    rw [Nat.add_sub_cancel_left, bitAt_append_right,
      show inp.length + u = (inp.map (bitAt w')).length + u by simp, bitAt_append_right]

theorem plain_reloc (m : ℕ → ℕ) {g : Instr} (h : Plain g) : Plain (relocG m g) := by
  cases g with
  | nand i j => trivial
  | coin => exact h
  | const b => exact h
  | ask N body r => exact h

theorem reloc_block {N : ℕ} (gates : List Instr) (outs : Fin N → ℕ) (inp : List ℕ) (w' : Word)
    (hi : ∀ a ∈ inp, a < w'.length) (hp : ∀ g ∈ gates, Plain g)
    (ho : ∀ i, outs i < inp.length + gates.length) :
    ∃ e, run (gates.map (relocG (wire inp w'.length))) w' = w' ++ e ∧ e.length = gates.length ∧
      ∀ i, wire inp w'.length (outs i) < w'.length + e.length ∧
        bitAt (w' ++ e) (wire inp w'.length (outs i)) =
          bitAt (run gates (inp.map (bitAt w'))) (outs i) := by
  obtain ⟨e, h1, h2⟩ := run_reloc _ _ w' (wire_bit inp w' hi) gates []
  simp only [List.append_nil] at h1 h2
  have he : e.length = gates.length := by
    have := run_length gates (inp.map (bitAt w')) hp
    rw [h1, List.length_append, List.length_map] at this
    omega
  refine ⟨e, h2, he, fun i => ⟨?_, ?_⟩⟩
  · have := ho i
    unfold wire
    split_ifs with ht
    · have := hi _ (List.getElem_mem ht)
      rw [List.getD_eq_getElem _ _ ht]
      omega
    · omega
  · rw [wire_bit inp w' hi, h1]

theorem select_eq (w : Word) (body : List (Clause × ℕ)) :
    select (body.map Prod.fst) (body.map fun e => bitAt w e.2) = query w body := by
  simp [select, query, List.zip_map', List.filter_map, Function.comp_def]

theorem take_coins (w : Word) (r K c : ℕ) (h : c ≤ K) :
    ((List.range K).map fun u => bitAt w (r + u)).take c =
      List.ofFn fun i : Fin c => bitAt w (r + i) := by
  apply List.ext_getElem
  · simp
    omega
  · intro i h1 h2
    simp

theorem askInputs_lt {pos : List ℕ} {L : ℕ} (hp : ∀ i, pos.getD i 0 < L)
    (body : List (Clause × ℕ)) (r K : ℕ) : ∀ a ∈ askInputs pos body r K, a < L := by
  intro a ha
  simp only [askInputs, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨e, _, rfl⟩ | ⟨u, _, rfl⟩ <;> exact hp _

theorem askBlock_plain {A : Approximator} (F : CircuitFamily A) (pos : List ℕ) (L N : ℕ)
    (body : List (Clause × ℕ)) (r : ℕ) : ∀ g ∈ (askBlock F pos L N body r).1, Plain g := by
  intro g hg
  simp only [askBlock, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  exact plain_reloc _ (F.plain _ _ g₀ hg₀)

theorem ask_block {A : Approximator} (F : CircuitFamily A) (N : ℕ) (body : List (Clause × ℕ))
    (r : ℕ) {pos : List ℕ} {w w' : Word} (hR : Track pos w w') :
    ∃ e, run (askBlock F pos w'.length N body r).1 w' = w' ++ e ∧
      e.length = (askBlock F pos w'.length N body r).1.length ∧
      Track (pos ++ (askBlock F pos w'.length N body r).2)
        (w ++ List.ofFn (A.out N (query w body) (coinWord A N (query w body) w r))) (w' ++ e) := by
  have hi := askInputs_lt hR.lt body r (F.coins N (body.map Prod.fst))
  have hx : (askInputs pos body r (F.coins N (body.map Prod.fst))).map (bitAt w') =
      body.map (fun e => bitAt w e.2) ++
        (List.range (F.coins N (body.map Prod.fst))).map fun u => bitAt w (r + u) := by
    simp only [askInputs, List.map_append, List.map_map, Function.comp_def, hR.bit]
  have ho : ∀ i, F.outs N (body.map Prod.fst) i <
      (askInputs pos body r (F.coins N (body.map Prod.fst))).length +
        (F.gates N (body.map Prod.fst)).length := by
    intro i
    have := F.outs_lt N (body.map Prod.fst) i
    simp only [askInputs, List.length_append, List.length_map, List.length_range] at this ⊢
    omega
  obtain ⟨e, h1, h2, h3⟩ := reloc_block _ _ _ w' hi (F.plain N _) ho
  have hs : (body.map fun e => bitAt w e.2).length = (body.map Prod.fst).length := by simp
  have hω : ((List.range (F.coins N (body.map Prod.fst))).map fun u => bitAt w (r + u)).length =
      F.coins N (body.map Prod.fst) := by simp
  have hc := F.coins_le N (body.map Prod.fst) _ hs
  rw [select_eq] at hc
  simp only [askBlock]
  refine ⟨e, h1, by simp [h2], hR.ext (by simp) fun i hi' => ?_⟩
  simp only [List.length_ofFn] at hi'
  have key := F.spec N (body.map Prod.fst) _ _ hs hω ⟨i, hi'⟩
  rw [select_eq, take_coins w r _ _ hc] at key
  rw [List.getElem_ofFn, bitAt_eq_getElem _ i (by simpa using hi'), List.getElem_ofFn]
  refine ⟨(h3 ⟨i, hi'⟩).1, (h3 ⟨i, hi'⟩).2.trans ?_⟩
  rw [hx]
  exact key

theorem block_step (A B : Approximator) (F : CircuitFamily A) (g : Instr) {pos : List ℕ}
    {w w' : Word} (hR : Track pos w w') (h h' : Word → ℝ)
    (hh : ∀ v v', Track (pos ++ (compOne F pos w'.length g).2) v v' →
      v'.length = w'.length + (compOne F pos w'.length g).1.length → h v = h' v') :
    expect A [g] w h = expect B (compOne F pos w'.length g).1 w' h' := by
  cases g with
  | coin =>
    simp only [compOne, expect]
    rw [hh _ _ (track_snoc hR false) (by simp [compOne]),
      hh _ _ (track_snoc hR true) (by simp [compOne])]
  | const b =>
    simp only [compOne, expect]
    exact hh _ _ (track_snoc hR b) (by simp [compOne])
  | nand i j =>
    simp only [compOne, expect]
    rw [hR.bit, hR.bit]
    exact hh _ _ (track_snoc hR _) (by simp [compOne])
  | ask N body r =>
    obtain ⟨e, h1, h2, h3⟩ := ask_block F N body r hR
    simp only [compOne, expect]
    rw [expect_plain B _ w' h' (askBlock_plain F pos _ N body r), h1]
    exact hh _ _ h3 (by simp [compOne, h2])

theorem expect_compAux (A B : Approximator) (F : CircuitFamily A) (gs : List Instr) :
    ∀ (pos : List ℕ) (L : ℕ) (w w' : Word) (f f' : Word → ℝ), Track pos w w' → w'.length = L →
      (∀ v v', Track (compAux F gs pos L).2 v v' → f v = f' v') →
      expect A gs w f = expect B (compAux F gs pos L).1 w' f' := by
  induction gs with
  | nil => exact fun pos L w w' f f' hR _ hf => hf w w' hR
  | cons g gs ih =>
    intro pos L w w' f f' hR hL hf
    subst hL
    have e1 : expect A (g :: gs) w f = expect A [g] w (fun v => expect A gs v f) :=
      expect_append A [g] gs w f
    rw [e1]
    simp only [compAux]
    rw [expect_append]
    exact block_step A B F g hR _ _ fun v v' hv hv' => ih _ _ v v' f f' hv hv' hf

theorem prop_compile (A : Approximator) (F : CircuitFamily A) (S : Sampler) (B : Approximator)
    (y : Word) : prob B (compile F S) y = prob A S y := by
  unfold prob compile
  simp only [expect, List.nil_append]
  refine (expect_compAux A B F S.instrs [] 1 [] [false] _ _ track_init rfl
    fun v v' hv => ?_).symm
  simp only [List.map_map, Function.comp_def, hv.bit]

theorem compile_out_length (A : Approximator) (F : CircuitFamily A) (S : Sampler) :
    (compile F S).out.length = S.out.length := by
  simp [compile]

theorem compile_tv (A : Approximator) (F : CircuitFamily A) (S T : Sampler) (B : Approximator) :
    tv B (compile F S) (compile F T) = tv A S T := by
  simp only [tv, compile_out_length, prop_compile]

theorem compOne_noAsk {A : Approximator} (F : CircuitFamily A) (pos : List ℕ) (L : ℕ)
    (g : Instr) : ∀ x ∈ (compOne F pos L g).1, ∀ N body r, x ≠ Instr.ask N body r := by
  intro x hx N body r hxe
  subst hxe
  cases g with
  | ask N' body' r' => exact askBlock_plain F pos L N' body' r' _ hx
  | coin => simp [compOne] at hx
  | const b => simp [compOne] at hx
  | nand i j => simp [compOne] at hx

theorem compAux_noAsk {A : Approximator} (F : CircuitFamily A) (gs : List Instr) :
    ∀ (pos : List ℕ) (L : ℕ), ∀ x ∈ (compAux F gs pos L).1, ∀ N body r,
      x ≠ Instr.ask N body r := by
  induction gs with
  | nil => intro pos L x hx; simp [compAux] at hx
  | cons g gs ih =>
    intro pos L x hx
    simp only [compAux, List.mem_append] at hx
    rcases hx with hx | hx
    · exact compOne_noAsk F pos L g x hx
    · exact ih _ _ x hx

theorem compile_askFree (A : Approximator) (F : CircuitFamily A) (S : Sampler) :
    AskFree (compile F S) := by
  intro g hg N body r
  simp only [compile, List.mem_cons] at hg
  rcases hg with rfl | hg
  · simp
  · exact compAux_noAsk F S.instrs [] 1 g hg N body r

theorem compOne_length {A : Approximator} (F : CircuitFamily A) (pos : List ℕ) (L : ℕ)
    (g : Instr) : (compOne F pos L g).1.length = cost F g := by
  cases g <;> simp [compOne, cost, askBlock]

theorem compAux_length {A : Approximator} (F : CircuitFamily A) (gs : List Instr) :
    ∀ pos L, (compAux F gs pos L).1.length = (gs.map (cost F)).sum := by
  induction gs with
  | nil => exact fun _ _ => rfl
  | cons g gs ih =>
    intro pos L
    simp [compAux, compOne_length, ih]

theorem compile_length (A : Approximator) (F : CircuitFamily A) (S : Sampler) :
    (compile F S).instrs.length = 1 + (S.instrs.map (cost F)).sum := by
  simp [compile, compAux_length, add_comm]

theorem enc_ask_le (N : ℕ) (body : List (Clause × ℕ)) (r : ℕ) :
    N + (encCNF (body.map Prod.fst)).length ≤ (encNats (serInstr (.ask N body r))).length := by
  have key : (encNats ((body.map Prod.fst).flatMap serClause)).length ≤
      (encNats (body.flatMap fun e => serClause e.1 ++ [e.2])).length := by
    induction body with
    | nil => exact le_rfl
    | cons e body ih =>
      simp only [List.map_cons, List.flatMap_cons, encNats_append_length]
      omega
  simp only [encCNF, serCNF, serInstr, List.cons_append, List.nil_append, encNats_cons_length,
    encNats_append_length, encNats_nil_length, List.length_map]
  omega

theorem enc_le_instrsSize {g : Instr} {gs : List Instr} (h : g ∈ gs) :
    (encNats (serInstr g)).length ≤ instrsSize gs := by
  induction gs with
  | nil => simp at h
  | cons a gs ih =>
    rw [instrsSize_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

theorem ask_le_size {S : Sampler} {N : ℕ} {body : List (Clause × ℕ)} {r : ℕ}
    (h : Instr.ask N body r ∈ S.instrs) :
    N + (encCNF (body.map Prod.fst)).length ≤ Sampler.size S := by
  have h1 := enc_ask_le N body r
  have h2 := enc_le_instrsSize h
  have h3 := size_eq S
  omega

theorem length_le_size (S : Sampler) : S.instrs.length ≤ Sampler.size S := by
  have := size_eq S
  omega

theorem compile_length_le (A : Approximator) (F : CircuitFamily A) (σ : Polynomial ℕ)
    (hσ : ∀ N C, (F.gates N C).length ≤ σ.eval (N + (encCNF C).length)) (S : Sampler) :
    (compile F S).instrs.length ≤ 1 + Sampler.size S * (1 + σ.eval (Sampler.size S)) := by
  rw [compile_length]
  have hc : ∀ x ∈ S.instrs.map (cost F), x ≤ 1 + σ.eval (Sampler.size S) := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    cases g with
    | ask N body r =>
      have := (hσ N _).trans (Poly.Comp.eval_mono_nat σ (ask_le_size hg))
      simp only [cost]
      omega
    | coin => simp [cost]
    | const b => simp [cost]
    | nand i j => simp [cost]
  have h1 := List.sum_le_length_nsmul _ _ hc
  rw [List.length_map, smul_eq_mul] at h1
  exact Nat.add_le_add_left (h1.trans (Nat.mul_le_mul_right _ (length_le_size S))) 1

theorem size_add_size (S T : Sampler) : Sampler.size S + Sampler.size T = (encPair S T).length := by
  unfold encPair Sampler.size
  rw [encNats_append_length]

theorem compile_pair_size (R : CNF → Sampler × Sampler) (q : Polynomial ℕ)
    (hq : ∀ G, (encPair (R G).1 (R G).2).length ≤ q.eval (encCNF G).length)
    (σ : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ (A : Approximator) (F : CircuitFamily A),
      (∀ N C, (F.gates N C).length ≤ σ.eval (N + (encCNF C).length)) → ∀ G,
        (compile F (R G).1).instrs.length + (compile F (R G).2).instrs.length ≤
          Q.eval (encCNF G).length := by
  refine ⟨2 * (1 + q * (1 + σ.comp q)), fun A F hσ G => ?_⟩
  have hs := size_add_size (R G).1 (R G).2
  have hG := hq G
  have b : ∀ S : Sampler, Sampler.size S ≤ q.eval (encCNF G).length →
      (compile F S).instrs.length ≤
        1 + q.eval (encCNF G).length * (1 + σ.eval (q.eval (encCNF G).length)) := fun S hS =>
    (compile_length_le A F σ hσ S).trans (Nat.add_le_add_left
      (Nat.mul_le_mul hS (Nat.add_le_add_left (Poly.Comp.eval_mono_nat σ hS) 1)) 1)
  have b1 := b (R G).1 (by omega)
  have b2 := b (R G).2 (by omega)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_comp, Polynomial.eval_ofNat]
  omega

theorem reads_mono {M M' : ℕ} {g : Instr} (h : Reads M g) (hM : M ≤ M') : Reads M' g := by
  cases g with
  | nand i j =>
    simp only [Reads] at h ⊢
    omega
  | coin => trivial
  | const b => trivial
  | ask N body r => trivial

theorem reloc_reads (m : ℕ → ℕ) (k L : ℕ) (hm : ∀ t, m t < L + (t + 1 - k)) (gs : List Instr) :
    ∀ j, WellFormed (k + j) gs → ∀ g ∈ gs.map (relocG m), Reads (L + j + gs.length) g := by
  induction gs with
  | nil => intro j _ g hg; simp at hg
  | cons g gs ih =>
    intro j hw x hx
    obtain ⟨hw1, hw2⟩ := hw
    simp only [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · cases g with
      | nand a b =>
        have ha := hm a
        have hb := hm b
        simp only [Reads] at hw1
        simp only [relocG, Reads, List.length_cons]
        omega
      | coin => trivial
      | const b => trivial
      | ask N body r => trivial
    · refine reads_mono (ih (j + 1) (by rwa [← Nat.add_assoc]) x hx) ?_
      simp only [List.length_cons]
      omega

theorem getD_append_lt {pos new : List ℕ} {L L' : ℕ} (hp : ∀ i, pos.getD i 0 < L)
    (hn : ∀ p ∈ new, p < L') (hL : L ≤ L') (i : ℕ) : (pos ++ new).getD i 0 < L' := by
  rcases lt_or_ge i pos.length with hi | hi
  · rw [List.getD_append _ _ _ _ hi]
    have := hp i
    omega
  · rw [List.getD_append_right _ _ _ _ hi]
    rcases lt_or_ge (i - pos.length) new.length with hj | hj
    · rw [List.getD_eq_getElem _ _ hj]
      exact hn _ (List.getElem_mem hj)
    · have := hp i
      rw [List.getD_eq_default _ _ hi] at this
      rw [List.getD_eq_default _ _ hj]
      omega

theorem compOne_bound {A : Approximator} (F : CircuitFamily A) {pos : List ℕ} {L : ℕ}
    (hp : ∀ i, pos.getD i 0 < L) (g : Instr) :
    (∀ x ∈ (compOne F pos L g).1, Reads (L + (compOne F pos L g).1.length) x) ∧
      ∀ p ∈ (compOne F pos L g).2, p < L + (compOne F pos L g).1.length := by
  cases g with
  | coin => simp [compOne, Reads]
  | const b => simp [compOne, Reads]
  | nand i j =>
    have hi := hp i
    have hj := hp j
    simp only [compOne, List.mem_singleton, forall_eq, Reads, List.length_singleton]
    omega
  | ask N body r =>
    have hin := askInputs_lt hp body r (F.coins N (body.map Prod.fst))
    have hk : (askInputs pos body r (F.coins N (body.map Prod.fst))).length =
        (body.map Prod.fst).length + F.coins N (body.map Prod.fst) := by
      simp [askInputs]
    have hm : ∀ t, wire (askInputs pos body r (F.coins N (body.map Prod.fst))) L t <
        L + (t + 1 - (askInputs pos body r (F.coins N (body.map Prod.fst))).length) := by
      intro t
      unfold wire
      split_ifs with ht
      · have := hin _ (List.getD_eq_getElem _ 0 ht ▸ List.getElem_mem ht)
        omega
      · omega
    simp only [compOne, askBlock, List.length_map, List.mem_ofFn]
    refine ⟨fun x hx => ?_, ?_⟩
    · have := reloc_reads _ _ L hm _ 0 (by rw [hk]; exact F.wf N _) x hx
      simpa using this
    · rintro p ⟨i, rfl⟩
      have h1 := hm (F.outs N (body.map Prod.fst) i)
      have h2 := F.outs_lt N (body.map Prod.fst) i
      omega

theorem compAux_bound {A : Approximator} (F : CircuitFamily A) (gs : List Instr) :
    ∀ (pos : List ℕ) (L : ℕ), (∀ i, pos.getD i 0 < L) →
      (∀ x ∈ (compAux F gs pos L).1, Reads (L + (compAux F gs pos L).1.length) x) ∧
        ∀ i, (compAux F gs pos L).2.getD i 0 < L + (compAux F gs pos L).1.length := by
  induction gs with
  | nil =>
    intro pos L hp
    simp only [compAux]
    exact ⟨by simp, fun i => by simpa using hp i⟩
  | cons g gs ih =>
    intro pos L hp
    obtain ⟨h1, h2⟩ := compOne_bound F hp g
    obtain ⟨h3, h4⟩ := ih (pos ++ (compOne F pos L g).2) (L + (compOne F pos L g).1.length)
      (getD_append_lt hp h2 (by omega))
    simp only [compAux, List.length_append, List.mem_append]
    refine ⟨fun x hx => ?_, fun i => ?_⟩
    · rcases hx with hx | hx
      · exact reads_mono (h1 x hx) (by omega)
      · exact reads_mono (h3 x hx) (by omega)
    · have := h4 i
      omega

theorem compile_bound {A : Approximator} (F : CircuitFamily A) (S : Sampler) :
    (∀ x ∈ (compile F S).instrs, Reads (compile F S).instrs.length x) ∧
      ∀ p ∈ (compile F S).out, p < (compile F S).instrs.length := by
  obtain ⟨h1, h2⟩ := compAux_bound F S.instrs [] 1 fun i => by simp
  simp only [compile, List.length_cons, List.mem_cons, List.mem_map]
  refine ⟨fun x hx => ?_, fun p hp => ?_⟩
  · rcases hx with rfl | hx
    · trivial
    · exact reads_mono (h1 x hx) (by omega)
  · obtain ⟨i, -, rfl⟩ := hp
    have := h2 i
    omega

theorem serSampler_le {A : Approximator} (F : CircuitFamily A) (S : Sampler) :
    ∀ a ∈ serSampler (compile F S), a ≤ (compile F S).instrs.length + S.out.length + 2 := by
  obtain ⟨h1, h2⟩ := compile_bound F S
  have hf := compile_askFree A F S
  intro a ha
  simp only [serSampler, List.mem_append, List.mem_cons, List.mem_flatMap] at ha
  rcases ha with (rfl | ⟨g, hg, ha⟩) | (rfl | ha)
  · omega
  · have hr := h1 g hg
    cases g with
    | coin =>
      simp only [serInstr, List.mem_singleton] at ha
      omega
    | const b =>
      simp only [serInstr, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · omega
      · unfold bitNat
        split <;> omega
    | nand i j =>
      simp only [serInstr, List.mem_cons, List.mem_nil_iff, or_false] at ha
      simp only [Reads] at hr
      rcases ha with rfl | rfl | rfl <;> omega
    | ask N body r => exact absurd rfl (hf _ hg N body r)
  · rw [compile_out_length]
    omega
  · have := h2 a ha
    omega

theorem serSampler_length {A : Approximator} (F : CircuitFamily A) (S : Sampler) :
    (serSampler (compile F S)).length ≤ 3 * (compile F S).instrs.length + S.out.length + 2 := by
  have key : ∀ gs : List Instr, (∀ g ∈ gs, ∀ N body r, g ≠ Instr.ask N body r) →
      (gs.flatMap serInstr).length ≤ 3 * gs.length := by
    intro gs h
    induction gs with
    | nil => simp
    | cons g gs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := ih fun g' hg' => h g' (List.mem_cons_of_mem g hg')
      have hg := h g List.mem_cons_self
      cases g with
      | coin =>
        simp only [serInstr, List.length_singleton]
        omega
      | const b =>
        simp only [serInstr, List.length_cons, List.length_nil]
        omega
      | nand i j =>
        simp only [serInstr, List.length_cons, List.length_nil]
        omega
      | ask N body r => exact absurd rfl (hg N body r)
  have := key _ (compile_askFree A F S)
  simp only [serSampler, List.length_append, List.length_cons, compile_out_length]
  omega

theorem compile_size_le (σ : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ (A : Approximator) (F : CircuitFamily A),
      (∀ N C, (F.gates N C).length ≤ σ.eval (N + (encCNF C).length)) → ∀ S : Sampler,
        Sampler.size (compile F S) ≤ Q.eval (Sampler.size S) := by
  refine ⟨(3 * (1 + Polynomial.X * (1 + σ)) + Polynomial.X + 2) *
    (1 + Polynomial.X * (1 + σ) + Polynomial.X + 3), fun A F hσ S => ?_⟩
  have h1 := encNats_le_of_forall_le _ _ (serSampler_le F S)
  have h2 := serSampler_length F S
  have h3 := compile_length_le A F σ hσ S
  have h4 := size_eq S
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  exact h1.trans (Nat.mul_le_mul (by omega) (by omega))

theorem compile_pair_enc (R : CNF → Sampler × Sampler) (q : Polynomial ℕ)
    (hq : ∀ G, (encPair (R G).1 (R G).2).length ≤ q.eval (encCNF G).length)
    (σ : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ (A : Approximator) (F : CircuitFamily A),
      (∀ N C, (F.gates N C).length ≤ σ.eval (N + (encCNF C).length)) → ∀ G,
        (encPair (compile F (R G).1) (compile F (R G).2)).length ≤ Q.eval (encCNF G).length := by
  obtain ⟨Q, hQ⟩ := compile_size_le σ
  refine ⟨2 * Q.comp q, fun A F hσ G => ?_⟩
  have hs := size_add_size (R G).1 (R G).2
  have hc := size_add_size (compile F (R G).1) (compile F (R G).2)
  have hG := hq G
  have b1 := (hQ A F hσ (R G).1).trans
    (Poly.Comp.eval_mono_nat Q
      (show Sampler.size (R G).1 ≤ q.eval (encCNF G).length by omega))
  have b2 := (hQ A F hσ (R G).2).trans
    (Poly.Comp.eval_mono_nat Q
      (show Sampler.size (R G).2 ≤ q.eval (encCNF G).length by omega))
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_ofNat]
  omega

theorem cor_circuit_size :
    ∀ (c : ℝ) (N₀ : ℕ), Real.sqrt (Real.log 2) < c → ∀ p : Polynomial ℕ,
      ∃ R : CNF → Sampler × Sampler,
        (∃ F : Word → Word, PolyTimeFun F ∧ ∀ G, F (encCNF G) = encPair (R G).1 (R G).2) ∧
        (∃ q : Polynomial ℕ, ∀ G, (encPair (R G).1 (R G).2).length ≤ q.eval (encCNF G).length) ∧
        (∀ A : Approximator, A.coins = p →
          Approximates A (fun N => if N < N₀ then 0 else 1 / 2 + c / Real.sqrt N) →
          ∀ (F : CircuitFamily A) (G : CNF),
            AskFree (compile F (R G).1) ∧ AskFree (compile F (R G).2) ∧
            ∀ B : Approximator,
              (Sat G → 97 / 100 ≤ tv B (compile F (R G).1) (compile F (R G).2)) ∧
              (¬ Sat G → tv B (compile F (R G).1) (compile F (R G).2) ≤ 3 / 100)) ∧
        ∀ σ : Polynomial ℕ, ∃ Q : Polynomial ℕ, ∀ (A : Approximator) (F : CircuitFamily A),
          (∀ N C, (F.gates N C).length ≤ σ.eval (N + (encCNF C).length)) → ∀ G,
            (compile F (R G).1).instrs.length + (compile F (R G).2).instrs.length ≤
              Q.eval (encCNF G).length ∧
            (encPair (compile F (R G).1) (compile F (R G).2)).length ≤
              Q.eval (encCNF G).length := by
  intro c N₀ hc p
  obtain ⟨R, hF, ⟨q, hq⟩, hA⟩ := thm_main c N₀ hc p
  refine ⟨R, hF, ⟨q, hq⟩, fun A hp hApp F G => ⟨compile_askFree A F _, compile_askFree A F _,
    fun B => ?_⟩, fun σ => ?_⟩
  · rw [compile_tv]
    exact hA A hp hApp G
  · obtain ⟨Q₁, h₁⟩ := compile_pair_size R q hq σ
    obtain ⟨Q₂, h₂⟩ := compile_pair_enc R q hq σ
    refine ⟨Q₁ + Q₂, fun A F hσ G => ?_⟩
    have b₁ := h₁ A F hσ G
    have b₂ := h₂ A F hσ G
    rw [Polynomial.eval_add]
    omega

theorem cor_circuit :
    ∀ (c : ℝ) (N₀ : ℕ), Real.sqrt (Real.log 2) < c → ∀ p : Polynomial ℕ,
      ∃ R : CNF → Sampler × Sampler,
        (∃ F : Word → Word, PolyTimeFun F ∧ ∀ G, F (encCNF G) = encPair (R G).1 (R G).2) ∧
        (∃ q : Polynomial ℕ, ∀ G, (encPair (R G).1 (R G).2).length ≤ q.eval (encCNF G).length) ∧
        ∀ A : Approximator, A.coins = p →
          Approximates A (fun N => if N < N₀ then 0 else 1 / 2 + c / Real.sqrt N) →
          ∀ (F : CircuitFamily A) (G : CNF),
            AskFree (compile F (R G).1) ∧ AskFree (compile F (R G).2) ∧
            ∀ B : Approximator,
              (Sat G → 97 / 100 ≤ tv B (compile F (R G).1) (compile F (R G).2)) ∧
              (¬ Sat G → tv B (compile F (R G).1) (compile F (R G).2) ≤ 3 / 100) := by
  intro c N₀ hc p
  obtain ⟨R, h1, h2, h3, -⟩ := cor_circuit_size c N₀ hc p
  exact ⟨R, h1, h2, h3⟩

end P0007
