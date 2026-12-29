module

public import P0036.Local

@[expose] public section

namespace P0036

open B0073

theorem sigma_injective {ι κ : Type*} {β : κ → Type*} (P : ι → κ)
    (f : ∀ e, {i // P i = e} → β e) (hf : ∀ e, Function.Injective (f e)) :
    Function.Injective fun i => (⟨P i, f (P i) ⟨i, rfl⟩⟩ : Sigma β) := by
  intro i i' h
  dsimp only at h
  have he : P i = P i' := congrArg Sigma.fst h
  have key : ∀ (e : κ) (h1 : P i = e),
      (⟨P i, f (P i) ⟨i, rfl⟩⟩ : Sigma β) = ⟨e, f e ⟨i, h1⟩⟩ := by
    rintro e rfl
    rfl
  rw [key (P i') he] at h
  exact congrArg Subtype.val (hf _ (eq_of_heq (Sigma.mk.inj h).2))

theorem card_filter_edge_eq_load (N : B0082.Network) {F J : Type*}
    (C : List (N.Transmission F J)) (e : N.E) :
    (Finset.univ.filter fun i : Fin C.length => C[i].edge = e).card = N.load C e := by
  unfold Network.load
  conv_rhs => rw [show C = List.ofFn (fun i : Fin C.length => C[i]) from
    (List.ofFn_getElem).symm]
  rw [List.countP_ofFn]
  simp

theorem exists_slot_assignment (N : B0082.Network) {F J : Type*} {n : ℕ}
    (C : List (N.Transmission F J)) (hload : ∀ e, N.load C e ≤ N.cap e * n) :
    ∃ σ : Fin C.length → N.Slot n, Function.Injective σ ∧ ∀ i, slotEdge (σ i) = C[i].edge := by
  have hcard : ∀ e, Fintype.card {i : Fin C.length // C[i].edge = e} ≤
      Fintype.card (Fin (N.cap e * n)) := by
    intro e
    rw [Fintype.card_fin, Fintype.card_subtype, card_filter_edge_eq_load]
    exact hload e
  obtain ⟨emb⟩ : Nonempty (∀ e, {i : Fin C.length // C[i].edge = e} ↪ Fin (N.cap e * n)) :=
    ⟨fun e => Classical.choice (Function.Embedding.nonempty_of_card_le (hcard e))⟩
  exact ⟨fun i => ⟨C[i].edge, emb C[i].edge ⟨i, rfl⟩⟩,
    sigma_injective (β := fun e => Fin (N.cap e * n)) (fun i : Fin C.length => C[i].edge)
      (fun e => emb e)
      (fun e => (emb e).injective), fun _ => rfl⟩

theorem sender_incident (N : B0082.Network) {F J : Type*} (t : N.Transmission F J) :
    (N.ends t.edge).1 = N.sender t ∨ (N.ends t.edge).2 = N.sender t := by
  rcases t with ⟨e, b, f⟩
  cases b <;> simp [Network.sender]

theorem receiver_incident (N : B0082.Network) {F J : Type*} (t : N.Transmission F J) :
    (N.ends t.edge).1 = N.receiver t ∨ (N.ends t.edge).2 = N.receiver t := by
  rcases t with ⟨e, b, f⟩
  cases b <;> simp [Network.receiver]

variable {N : B0082.Network} {F : Type*} [Field F] {k n L : ℕ}

noncomputable def codeCheck (σ : Fin L → N.Slot n) (snd : Fin L → N.V)
    (β : Fin L → N.S × Fin k → F) (α : Fin L → Fin L → F)
    (β' : N.S × Fin k → N.S × Fin k → F) (δ : N.S × Fin k → Fin L → F) (v : N.V) :
    (N.Coordinate k n → F) →ₗ[F] (Fin L ⊕ (N.S × Fin k) → F) :=
  LinearMap.pi (Sum.elim
    (fun i => (if snd i = v then (1 : F) else 0) •
      (coord N F (.inl (σ i)) -
        ∑ j, β i j • coord N F (.inr (.inl j)) -
        ∑ i', α i i' • coord N F (.inl (σ i'))))
    (fun j => (if N.snk j.1 = v then (1 : F) else 0) •
      (coord N F (.inr (.inr j)) -
        ∑ j', β' j j' •
          coord N F (.inr (.inl j')) -
        ∑ i, δ j i • coord N F (.inl (σ i)))))

variable {σ : Fin L → N.Slot n} {snd : Fin L → N.V} {β : Fin L → N.S × Fin k → F}
  {α : Fin L → Fin L → F} {β' : N.S × Fin k → N.S × Fin k → F} {δ : N.S × Fin k → Fin L → F}

theorem codeCheck_inl (v : N.V) (w : N.Coordinate k n → F) (i : Fin L) :
    codeCheck σ snd β α β' δ v w (.inl i) = (if snd i = v then (1 : F) else 0) *
      (w (.inl (σ i)) - ∑ j, β i j * w (.inr (.inl j)) - ∑ i', α i i' * w (.inl (σ i'))) := by
  simp only [codeCheck, LinearMap.pi_apply, Sum.elim_inl, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.sum_apply, coord_apply,
    smul_eq_mul]

theorem codeCheck_inr (v : N.V) (w : N.Coordinate k n → F) (j : N.S × Fin k) :
    codeCheck σ snd β α β' δ v w (.inr j) = (if N.snk j.1 = v then (1 : F) else 0) *
      (w (.inr (.inr j)) - ∑ j', β' j j' * w (.inr (.inl j')) -
        ∑ i, δ j i * w (.inl (σ i))) := by
  simp only [codeCheck, LinearMap.pi_apply, Sum.elim_inr, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.sum_apply, coord_apply,
    smul_eq_mul]

theorem local_codeCheck
    (hσ : ∀ i, (N.ends (slotEdge (σ i))).1 = snd i ∨ (N.ends (slotEdge (σ i))).2 = snd i)
    (hβ : ∀ i j, β i j ≠ 0 → N.src j.1 = snd i)
    (hα : ∀ i i', α i i' ≠ 0 →
      (N.ends (slotEdge (σ i'))).1 = snd i ∨ (N.ends (slotEdge (σ i'))).2 = snd i)
    (hβ' : ∀ j j', β' j j' ≠ 0 → N.src j'.1 = N.snk j.1)
    (hδ : ∀ j i, δ j i ≠ 0 →
      (N.ends (slotEdge (σ i))).1 = N.snk j.1 ∨ (N.ends (slotEdge (σ i))).2 = N.snk j.1)
    (v : N.V) (g w : N.Coordinate k n → F)
    (h : ∀ t : N.View k n v, g (N.viewIndex v t) = w (N.viewIndex v t)) :
    codeCheck σ snd β α β' δ v g = codeCheck σ snd β α β' δ v w := by
  funext r
  rcases r with i | j
  · rw [codeCheck_inl, codeCheck_inl]
    by_cases hv : snd i = v
    · subst hv
      have h1 : ∑ j, β i j * g (.inr (.inl j)) = ∑ j, β i j * w (.inr (.inl j)) :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hb : β i j = 0
          · rw [hb, zero_mul, zero_mul]
          · rw [input_visible g w h j (hβ i j hb)]
      have h2 : ∑ i', α i i' * g (.inl (σ i')) = ∑ i', α i i' * w (.inl (σ i')) :=
        Finset.sum_congr rfl fun i' _ => by
          by_cases ha : α i i' = 0
          · rw [ha, zero_mul, zero_mul]
          · rw [slot_visible g w h (σ i') (hα i i' ha)]
      rw [slot_visible g w h (σ i) (hσ i), h1, h2]
    · simp [hv]
  · rw [codeCheck_inr, codeCheck_inr]
    by_cases hv : N.snk j.1 = v
    · subst hv
      have h1 : ∑ j', β' j j' * g (.inr (.inl j')) = ∑ j', β' j j' * w (.inr (.inl j')) :=
        Finset.sum_congr rfl fun j' _ => by
          by_cases hb : β' j j' = 0
          · rw [hb, zero_mul, zero_mul]
          · rw [input_visible g w h j' (hβ' j j' hb)]
      have h2 : ∑ i, δ j i * g (.inl (σ i)) = ∑ i, δ j i * w (.inl (σ i)) :=
        Finset.sum_congr rfl fun i _ => by
          by_cases hb : δ j i = 0
          · rw [hb, zero_mul, zero_mul]
          · rw [slot_visible g w h (σ i) (hδ j i hb)]
      rw [claim_visible g w h j rfl, h1, h2]
    · simp [hv]

theorem dotProduct_eq_of_code {cv : Fin L → N.S × Fin k → F}
    (hcv : ∀ i, cv i = β i + ∑ i', α i i' • cv i') (a : N.S × Fin k → F) (i : Fin L) :
    cv i ⬝ᵥ a = ∑ j, β i j * a j + ∑ i', α i i' * (cv i' ⬝ᵥ a) := by
  conv_lhs => rw [hcv i]
  rw [add_dotProduct, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul]
  rfl

theorem apply_eq_of_decode {cv : Fin L → N.S × Fin k → F}
    (hd : ∀ j, Pi.single j 1 = β' j + ∑ i, δ j i • cv i) (a : N.S × Fin k → F)
    (j : N.S × Fin k) :
    a j = ∑ j', β' j j' * a j' + ∑ i, δ j i * (cv i ⬝ᵥ a) := by
  have h1 : Pi.single j (1 : F) ⬝ᵥ a = (β' j + ∑ i, δ j i • cv i) ⬝ᵥ a := by
    rw [← hd j]
  rw [single_one_dotProduct, add_dotProduct, sum_dotProduct] at h1
  simp only [smul_dotProduct, smul_eq_mul] at h1
  exact h1

theorem complete_codeCheck {cv : Fin L → N.S × Fin k → F} (hσ : Function.Injective σ)
    (hcv : ∀ i, cv i = β i + ∑ i', α i i' • cv i')
    (hd : ∀ j, Pi.single j 1 = β' j + ∑ i, δ j i • cv i) (a : N.S × Fin k → F) (v : N.V) :
    codeCheck σ snd β α β' δ v
      (Sum.elim (Function.extend σ (fun i => cv i ⬝ᵥ a) 0) (Sum.elim a a)) = 0 := by
  have hx : ∀ i, Function.extend σ (fun i => cv i ⬝ᵥ a) 0 (σ i) = cv i ⬝ᵥ a :=
    fun i => hσ.extend_apply _ _ i
  funext r
  rcases r with i | j
  · rw [codeCheck_inl]
    simp only [Sum.elim_inl, Sum.elim_inr, hx, Pi.zero_apply]
    rw [dotProduct_eq_of_code hcv a i]
    ring
  · rw [codeCheck_inr]
    simp only [Sum.elim_inl, Sum.elim_inr, hx, Pi.zero_apply]
    rw [apply_eq_of_decode hd a j]
    ring

theorem sound_codeCheck {cv : Fin L → N.S × Fin k → F}
    (hα : ∀ i i', α i i' ≠ 0 → i'.val < i.val)
    (hcv : ∀ i, cv i = β i + ∑ i', α i i' • cv i')
    (hd : ∀ j, Pi.single j 1 = β' j + ∑ i, δ j i • cv i) (x : N.Slot n → F)
    (a c : N.S × Fin k → F) (h : ∀ v, codeCheck σ snd β α β' δ v (Sum.elim x (Sum.elim a c)) = 0) :
    c = a := by
  have hrow : ∀ i, x (σ i) = ∑ j, β i j * a j + ∑ i', α i i' * x (σ i') := by
    intro i
    have h1 := congrFun (h (snd i)) (.inl i)
    rw [codeCheck_inl, ite_eq_left rfl, one_mul] at h1
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at h1
    linear_combination h1
  have hval : ∀ m, ∀ i : Fin L, i.val < m → x (σ i) = cv i ⬝ᵥ a := by
    intro m
    induction m with
    | zero => exact fun i hi => absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi
      rw [hrow i, dotProduct_eq_of_code hcv a i]
      congr 1
      refine Finset.sum_congr rfl fun i' _ => ?_
      by_cases ha : α i i' = 0
      · rw [ha, zero_mul, zero_mul]
      · rw [ih i' (by have := hα i i' ha; omega)]
  have hx : ∀ i, x (σ i) = cv i ⬝ᵥ a := fun i => hval L i i.isLt
  funext j
  have h1 := congrFun (h (N.snk j.1)) (.inr j)
  rw [codeCheck_inr, ite_eq_left rfl, one_mul] at h1
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hx] at h1
  linear_combination h1 - apply_eq_of_decode hd a j

theorem cor_certifiesRate_of_achievesRate (N : B0082.Network) (F : Type*) [Field F] (k n : ℕ)
    (h : N.AchievesRate F k n) : N.CertifiesRate F k n := by
  obtain ⟨C, hC, hload⟩ := h
  obtain ⟨σ, hσinj, hσe⟩ := exists_slot_assignment N C hload
  choose β α hβ hα hcv using fun i : Fin C.length => Network.exists_coefficients (hC.mem_take i)
  choose β' δ hβ' hδ hd using fun j : N.S × Fin k =>
    Network.exists_coefficients (C := C) (k := C.length) (owner := Prod.fst)
      (x := Pi.single j (1 : F)) (v := N.snk j.1) (by rw [List.take_length]; exact hC.2 j)
  refine certifiesRate_of_local (codeCheck σ (fun i => N.sender C[i]) β α β' δ)
    (local_codeCheck ?_ ?_ ?_ ?_ ?_)
    (fun a => ⟨_, complete_codeCheck (cv := fun i => C[i].codingVector) hσinj hcv hd a⟩)
    (sound_codeCheck (cv := fun i => C[i].codingVector) ?_ hcv hd)
  · intro i
    rw [hσe i]
    exact sender_incident N C[i]
  · exact hβ
  · intro i i' ha
    rw [hσe i', ← (hα i i' ha).2]
    exact receiver_incident N C[i']
  · exact hβ'
  · intro j i hdl
    rw [hσe i, ← (hδ j i hdl).2]
    exact receiver_incident N C[i]
  · exact fun i i' ha => (hα i i' ha).1

theorem cor_capacity_le_certificateRate (N : B0082.Network) (F : Type*) [Field F] :
    N.linearCodingCapacity F ≤ N.linearCertificateRate F :=
  iSup_mono fun k => iSup_mono fun n => iSup_mono fun _ => iSup_le fun h =>
    le_iSup_of_le (cor_certifiesRate_of_achievesRate N F k n h) le_rfl

end P0036
