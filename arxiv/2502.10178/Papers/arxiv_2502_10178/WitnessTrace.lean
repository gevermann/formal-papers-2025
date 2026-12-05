module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Nived Rajaraman, Xiuying
   Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan
   Makkuva, "From Markov to Laplace: How Mamba In-Context Learns Markov Chains",
   arXiv:2502.10178 (v2), https://arxiv.org/abs/2502.10178v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10178.WitnessMachine

/-!
# Deterministic Trace of `witnessH` Across Epochs

Tracks the deterministic evolution of `runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0)` across
contexts, blocks, trials, slots, and epochs, culminating in `runRecurrent_epoch_committed_spec`,
`runRecurrent_witnessH_lastCtx_ge`, and `runRecurrent_witnessH_committed_of_epoch`.
-/

public section

namespace Papers.arxiv_2502_10178

/-! ### Deterministic trace of `witnessH` across epochs -/

private lemma runRecurrent_witnessH_lastCtx {k B : ℕ} (hB : 0 < B) :
    ∀ (t : ℕ) (x : Fin t → Bool),
      (runRecurrent (witnessH k B hB) (witnessS₀ k B hB) t x).lastCtx =
        shiftContextN (witnessS₀ k B hB).lastCtx t x
  | 0, x => by rw [runRecurrent_zero]; rfl
  | t + 1, x => by
    have ih := runRecurrent_witnessH_lastCtx (k := k) hB t (fun i ↦ x i.castSucc)
    have hstep : ∀ (s : RecurrentEstState k B) (b : Bool),
        (witnessH k B hB t s b).lastCtx = shiftContext s.lastCtx b := fun _ _ ↦ by
      rw [witnessH_def]; dsimp only; split_ifs
      · rfl
      · rw [epochStep_def]
    have hsn := (snocSeq_castSucc_last x).symm
    rw [runRecurrent_succ, hstep, ih]
    conv_rhs => rw [hsn, shiftContextN_snoc]

/-- After at least `k` steps, `lastCtx` of `witnessH` equals `lastContext` of the input. -/
lemma runRecurrent_witnessH_lastCtx_ge {k B t : ℕ} (hk : k ≤ t) (hB : 0 < B)
    (x : Fin t → Bool) :
    (runRecurrent (witnessH k B hB) (witnessS₀ k B hB) t x).lastCtx = lastContext k t hk x := by
  rw [runRecurrent_witnessH_lastCtx, shiftContextN_ge hk]

private lemma runRecurrentFrom_witnessH_committed_frozen {k B m : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B)
    (hm : 1 ≤ m) (hB0 : 0 < B) (s : RecurrentEstState k B) :
    ∀ (n t₀ : ℕ) (z : Fin n → Bool),
      epochStart k B m ≤ t₀ → t₀ + n < epochStart k B (m + 1) →
        (runRecurrentFrom (witnessH k B hB0) s t₀ n z).committed = s.committed
  | 0, _, _, _, _ => by rw [runRecurrentFrom_zero]
  | n + 1, t₀, z, hlo, hhi => by
    have ih := runRecurrentFrom_witnessH_committed_frozen hk hB hm hB0 s n t₀
      (fun i ↦ z i.castSucc) hlo (by omega)
    rw [runRecurrentFrom_succ]
    have hep : epochIndex k B (t₀ + n) = m := epochIndex_eq_of_mem hk hB (by omega) (by omega)
    have hlast : t₀ + n - epochStart k B m + 1 ≠ witnessEpochLen k B m := by
      have : epochStart k B (m + 1) = epochStart k B m + witnessEpochLen k B m :=
        epochStart_succ k B m
      omega
    rw [witnessH_def]; simp only [hep, show m ≠ 0 by omega, ↓reduceIte, epochStep_def, hlast]
    exact ih

private lemma runRecurrent_cast_witnessH {k B : ℕ} (hB0 : 0 < B) {a b : ℕ} (hab : a = b)
    (x : Fin a → Bool) :
    runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0) a x =
      runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0) b (fun i ↦ x (Fin.cast hab.symm i)) := by
  subst hab; rfl

/-- Within epoch `m ≥ 1`, `committed` stays frozen at its value at `epochStart k B m`. -/
lemma runRecurrent_witnessH_committed_of_epoch {k B m t : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B)
    (hm : 1 ≤ m) (hB0 : 0 < B) (hlo : epochStart k B m ≤ t) (hhi : t < epochStart k B (m + 1))
    (x : Fin t → Bool) :
    (runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0) t x).committed =
      (runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0) (epochStart k B m)
        (fun i : Fin (epochStart k B m) ↦ x ⟨i.1, by omega⟩)).committed := by
  rw [runRecurrent_cast_witnessH hB0 (Nat.add_sub_of_le hlo).symm x, runRecurrent_add,
    runRecurrentFrom_witnessH_committed_frozen hk hB hm hB0 _ _ _ _ le_rfl (by omega)]
  rfl

private noncomputable def runEpochStep (k B m : ℕ) (hB : 0 < B) (r₀ : ℕ)
    (s : RecurrentEstState k B) : (n : ℕ) → (Fin n → Bool) → RecurrentEstState k B
  | 0, _ => s
  | n + 1, z =>
    epochStep k B m (r₀ + n) hB (runEpochStep k B m hB r₀ s n (fun i ↦ z i.castSucc))
      (z (Fin.last n))

private lemma runEpochStep_zero {k B m : ℕ} (hB : 0 < B) (r₀ : ℕ) (s : RecurrentEstState k B)
    (z : Fin 0 → Bool) : runEpochStep k B m hB r₀ s 0 z = s := rfl

private lemma runEpochStep_succ {k B m : ℕ} (hB : 0 < B) (r₀ : ℕ) (s : RecurrentEstState k B)
    (n : ℕ) (z : Fin (n + 1) → Bool) :
    runEpochStep k B m hB r₀ s (n + 1) z =
      epochStep k B m (r₀ + n) hB (runEpochStep k B m hB r₀ s n (fun i ↦ z i.castSucc))
        (z (Fin.last n)) := rfl

private lemma runEpochStep_cast {k B m : ℕ} (hB : 0 < B) (r₀ : ℕ) (s : RecurrentEstState k B)
    {a b : ℕ} (hab : a = b) (z : Fin a → Bool) :
    runEpochStep k B m hB r₀ s a z =
      runEpochStep k B m hB r₀ s b (fun i ↦ z (Fin.cast hab.symm i)) := by
  subst hab; rfl

private lemma runEpochStep_add {k B m : ℕ} (hB : 0 < B) (r₀ : ℕ) (s : RecurrentEstState k B) :
    ∀ (a b : ℕ) (y : Fin a → Bool) (z : Fin b → Bool),
      runEpochStep k B m hB r₀ s (a + b) (appendSeq y z) =
        runEpochStep k B m hB (r₀ + a) (runEpochStep k B m hB r₀ s a y) b z
  | a, 0, y, z => by
    rw [runEpochStep_cast hB r₀ s (Nat.add_zero a) (appendSeq y z)]
    have hy : (fun i : Fin a ↦ appendSeq y z (Fin.cast (Nat.add_zero a).symm i)) = y := by
      ext i; simp [appendSeq_apply]
    rw [hy, runEpochStep_zero]
  | a, b + 1, y, z => by
    rw [runEpochStep_cast hB r₀ s (Nat.add_assoc a b 1).symm, runEpochStep_succ,
      runEpochStep_succ, Nat.add_assoc r₀ a b]
    have hpre : (fun i : Fin (a + b) ↦ appendSeq y z (Fin.cast (Nat.add_assoc a b 1) i.castSucc)) =
        appendSeq y (fun i : Fin b ↦ z i.castSucc) := by
      ext i; simp only [appendSeq_apply, Fin.val_cast, Fin.val_castSucc]; split_ifs <;> rfl
    have hlast : appendSeq y z (Fin.cast (Nat.add_assoc a b 1) (Fin.last (a + b))) =
        z (Fin.last b) := by
      simp only [appendSeq_apply, Fin.val_cast, Fin.val_last]; split_ifs
      · omega
      · exact congrArg z (Fin.ext (by dsimp; omega))
    rw [hpre, hlast, runEpochStep_add hB r₀ s a b y (fun i ↦ z i.castSucc)]

private lemma runEpochStep_cast_add {k B m : ℕ} (hB : 0 < B) {r₀ a b n : ℕ} (hab : a + b = n)
    (s : RecurrentEstState k B) (z : Fin n → Bool) :
    runEpochStep k B m hB r₀ s n z =
      runEpochStep k B m hB (r₀ + a)
        (runEpochStep k B m hB r₀ s a (fun i ↦ z ⟨i.1, by omega⟩))
        b (fun j ↦ z ⟨a + j.1, by omega⟩) := by
  subst hab
  have h := runEpochStep_add (m := m) hB r₀ s a b (fun i : Fin a ↦ z ⟨i.1, by omega⟩)
    (fun j : Fin b ↦ z ⟨a + j.1, by omega⟩)
  have happ : appendSeq (fun i : Fin a ↦ z ⟨i.1, by omega⟩)
      (fun j : Fin b ↦ z ⟨a + j.1, by omega⟩) = z := by
    ext idx; rw [appendSeq_apply]; split_ifs
    · rfl
    · exact congrArg z (Fin.ext (by dsimp; omega))
  rw [happ] at h
  exact h

private lemma runEpochStep_lastCtx {k B m : ℕ} (hB : 0 < B) (r₀ : ℕ) (s : RecurrentEstState k B) :
    ∀ (n : ℕ) (z : Fin n → Bool),
      (runEpochStep k B m hB r₀ s n z).lastCtx = shiftContextN s.lastCtx n z
  | 0, _ => by rw [runEpochStep_zero]; rfl
  | n + 1, z => by
    have hsn := (snocSeq_castSucc_last z).symm
    rw [runEpochStep_succ, show (epochStep k B m (r₀ + n) hB _ _).lastCtx =
      shiftContext _ (z (Fin.last n)) from by rw [epochStep_def],
      runEpochStep_lastCtx hB r₀ s n _]
    conv_rhs => rw [hsn, shiftContextN_snoc]

private lemma runEpochStep_committed_end {k B m : ℕ} (hB : 0 < B) :
    ∀ (n r₀ : ℕ) (s : RecurrentEstState k B) (z : Fin n → Bool),
      0 < n → r₀ + n = witnessEpochLen k B m →
        (runEpochStep k B m hB r₀ s n z).committed = (runEpochStep k B m hB r₀ s n z).working
  | 0, _, _, _, hpos, _ => absurd hpos (by omega)
  | n + 1, r₀, s, z, _, heq => by
    rw [runEpochStep_succ, epochStep_def]
    simp only [show r₀ + n + 1 = witnessEpochLen k B m by omega, ↓reduceIte]

private lemma runRecurrentFrom_witnessH_eq_runEpochStep {k B m : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B)
    (hm : 1 ≤ m) (hB0 : 0 < B) (s : RecurrentEstState k B) :
    ∀ (n r₀ : ℕ) (z : Fin n → Bool),
      r₀ + n ≤ witnessEpochLen k B m →
        runRecurrentFrom (witnessH k B hB0) s (epochStart k B m + r₀) n z =
          runEpochStep k B m hB0 r₀ s n z
  | 0, _, _, _ => by rw [runRecurrentFrom_zero, runEpochStep_zero]
  | n + 1, r₀, z, hle => by
    have ih := runRecurrentFrom_witnessH_eq_runEpochStep hk hB hm hB0 s n r₀
      (fun i ↦ z i.castSucc) (by omega)
    rw [runRecurrentFrom_succ, runEpochStep_succ, ih]
    have hep : epochIndex k B (epochStart k B m + r₀ + n) = m := by
      refine epochIndex_eq_of_mem hk hB (by omega) ?_
      have : epochStart k B (m + 1) = epochStart k B m + witnessEpochLen k B m :=
        epochStart_succ k B m
      omega
    rw [witnessH_def]; simp only [hep, show m ≠ 0 by omega, ↓reduceIte,
      show epochStart k B m + r₀ + n - epochStart k B m = r₀ + n by omega]

private def sliceFin {len : ℕ} (z : Fin len → Bool) (a n : ℕ) : Fin n → Bool :=
  fun i ↦ if h : a + i.1 < len then z ⟨a + i.1, h⟩ else false

private lemma sliceFin_congr {len₁ len₂ a₁ a₂ n : ℕ} {z₁ : Fin len₁ → Bool} {z₂ : Fin len₂ → Bool}
    (h1 : a₁ + n ≤ len₁) (h2 : a₂ + n ≤ len₂)
    (hz : ∀ i : Fin n, z₁ ⟨a₁ + i.1, by omega⟩ = z₂ ⟨a₂ + i.1, by omega⟩) :
    sliceFin z₁ a₁ n = sliceFin z₂ a₂ n := by
  ext i; simp only [sliceFin, dite_eq_left (by omega : a₁ + i.1 < len₁),
    dite_eq_left (by omega : a₂ + i.1 < len₂)]
  exact hz i

private def slotPasses (k B m : ℕ) {len : ℕ} (u ctx0 : Fin k → Bool) (z : Fin len → Bool)
    (off j : ℕ) : Bool :=
  anyTrialPasses u m (witnessW k B m) (shiftContextN ctx0 off (sliceFin z 0 off))
    (witnessN B m (j + 1)) (sliceFin z off (witnessN B m (j + 1) * witnessTrialLen k B m))

private lemma slotPasses_congr {k B m len₁ len₂ off₁ off₂ j : ℕ}
    {u ctx₁ ctx₂ : Fin k → Bool} {z₁ : Fin len₁ → Bool} {z₂ : Fin len₂ → Bool}
    (h1 : off₁ + witnessN B m (j + 1) * witnessTrialLen k B m ≤ len₁)
    (h2 : off₂ + witnessN B m (j + 1) * witnessTrialLen k B m ≤ len₂)
    (hctx : shiftContextN ctx₁ off₁ (sliceFin z₁ 0 off₁) =
      shiftContextN ctx₂ off₂ (sliceFin z₂ 0 off₂))
    (hz : ∀ i : Fin (witnessN B m (j + 1) * witnessTrialLen k B m),
      z₁ ⟨off₁ + i.1, by omega⟩ = z₂ ⟨off₂ + i.1, by omega⟩) :
    slotPasses k B m u ctx₁ z₁ off₁ j = slotPasses k B m u ctx₂ z₂ off₂ j := by
  dsimp [slotPasses]; rw [hctx, sliceFin_congr h1 h2 hz]

private lemma runEpochStep_block_prefix {k B m c b q blk : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B)
    (hm : 1 ≤ m) (hB0 : 0 < B) (hc : c < 2 ^ k) (hb : b < B - 1) (hq : q < witnessNMax B m)
    (hblk : blk < m) (s : RecurrentEstState k B) :
    ∀ (l : ℕ), l + 1 < witnessW k B m → ∀ (z : Fin (l + 1) → Bool),
      (runEpochStep k B m hB0
        (slotOffset k B m c b + q * witnessTrialLen k B m +
          blk * witnessW k B m) s (l + 1) z).phase =
        (runProbe (ctxByIdx k c hc) (s.lastCtx, .waiting) (l + 1) z).2 ∧
      (runEpochStep k B m hB0
        (slotOffset k B m c b + q * witnessTrialLen k B m +
          blk * witnessW k B m) s (l + 1) z).streakOk =
        (if blk = 0 then true else s.streakOk) ∧
      (runEpochStep k B m hB0
        (slotOffset k B m c b + q * witnessTrialLen k B m +
          blk * witnessW k B m) s (l + 1) z).working =
        (if slotOffset k B m c b + q * witnessTrialLen k B m + blk * witnessW k B m = 0
          then (fun _ ↦ ⟨0, hB0⟩) else s.working)
  | 0, hl, z => by
    have hW := witnessW_ge_two m hk hB
    have htr : blk * witnessW k B m + 1 ≠ witnessTrialLen k B m := by
      have := Nat.mul_le_mul_right (witnessW k B m) hblk; rw [Nat.succ_mul] at this
      change _ ≠ m * witnessW k B m; omega
    have hblk0 : blk * witnessW k B m = 0 ↔ blk = 0 :=
      ⟨fun h ↦ by
        rcases Nat.mul_eq_zero.mp h with h0 | h0
        · exact h0
        · omega,
       fun h ↦ by rw [h, zero_mul]⟩
    rw [runEpochStep_succ, runEpochStep_zero,
      epochStep_at_coords hB hm hB0 hc hb hq hblk (by omega : 0 < witnessW k B m)]
    simp [show 0 + 1 ≠ witnessW k B m by omega, htr, runProbe_one, hblk0]
  | l + 1, hl, z => by
    obtain ⟨ihp, ihs, ihw⟩ := runEpochStep_block_prefix hk hB hm hB0 hc hb hq hblk s l (by omega)
      (fun i ↦ z i.castSucc)
    have htr : blk * witnessW k B m + (l + 1) + 1 ≠ witnessTrialLen k B m := by
      have := Nat.mul_le_mul_right (witnessW k B m) hblk; rw [Nat.succ_mul] at this
      change _ ≠ m * witnessW k B m; omega
    have hsn := (snocSeq_castSucc_last z).symm
    rw [runEpochStep_succ,
      epochStep_at_coords hB hm hB0 hc hb hq hblk (by omega : l + 1 < witnessW k B m)]
    simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega) : l + 1 = 0 → _),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega) : blk * witnessW k B m + (l + 1) = 0 → _),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega) : l + 1 + 1 = witnessW k B m → _),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega) :
        slotOffset k B m c b + q * witnessTrialLen k B m + blk * witnessW k B m + (l + 1) = 0 → _),
      ite_eq_right_iff.mpr (fun h : blk * witnessW k B m + (l + 1) + 1 = _ ∧ _ ↦ absurd h.1 htr),
      ihp, ihs, ihw]
    have hp_fst : ((runProbe (ctxByIdx k c hc) (s.lastCtx, .waiting) (l + 1)
          (fun i ↦ z i.castSucc)).1,
        (runProbe (ctxByIdx k c hc) (s.lastCtx, .waiting) (l + 1)
          (fun i ↦ z i.castSucc)).2) =
        runProbe (ctxByIdx k c hc) (s.lastCtx, .waiting) (l + 1) (fun i ↦ z i.castSucc) :=
      Prod.mk.eta
    have hfst_rw : shiftContextN s.lastCtx (l + 1) (fun i ↦ z i.castSucc) =
        (runProbe (ctxByIdx k c hc) (s.lastCtx, .waiting) (l + 1)
          (fun i ↦ z i.castSucc)).1 :=
      (runProbe_fst (ctxByIdx k c hc) (l + 1) (s.lastCtx, .waiting) _).symm
    refine ⟨?_, trivial, trivial⟩
    rw [runEpochStep_lastCtx, hfst_rw, hp_fst]
    conv_rhs => rw [hsn, runProbe_snoc]

private lemma runEpochStep_block {k B m c b q blk : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B)
    (hm : 1 ≤ m) (hB0 : 0 < B) (hc : c < 2 ^ k) (hb : b < B - 1) (hq : q < witnessNMax B m)
    (hblk : blk < m) (s : RecurrentEstState k B) (z : Fin (witnessW k B m) → Bool) :
    let r₀ := slotOffset k B m c b + q * witnessTrialLen k B m + blk * witnessW k B m
    let u := ctxByIdx k c hc
    let w₀ := if r₀ = 0 then (fun _ ↦ ⟨0, hB0⟩) else s.working
    let outSt := (if blk = 0 then true else s.streakOk) &&
      decide ((runProbe u (s.lastCtx, .waiting) (witnessW k B m) z).2 = .saw1)
    (runEpochStep k B m hB0 r₀ s (witnessW k B m) z).streakOk = outSt ∧
      (runEpochStep k B m hB0 r₀ s (witnessW k B m) z).working =
        if blk + 1 = m ∧ q < witnessN B m (b + 1) ∧ outSt = true then
          (fun v ↦ if v = u then ⟨b + 1, by omega⟩ else w₀ v) else w₀ := by
  dsimp only
  have hW2 : 2 ≤ witnessW k B m := witnessW_ge_two m hk hB
  obtain ⟨hpre_p, hpre_s, hpre_w⟩ := runEpochStep_block_prefix hk hB hm hB0 hc hb hq hblk s
    (witnessW k B m - 2) (by omega) (fun i ↦ z ⟨i.1, by omega⟩)
  have htr_eq : (blk * witnessW k B m + (witnessW k B m - 1) + 1 = witnessTrialLen k B m) ↔
      blk + 1 = m := by
    have hmul : blk * witnessW k B m + (witnessW k B m - 1) + 1 = (blk + 1) * witnessW k B m := by
      rw [Nat.succ_mul]; omega
    rw [hmul]
    exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right (by omega) h, fun h ↦ congrArg (· * witnessW k B m) h⟩
  have hprobe_eq : (probeStep (ctxByIdx k c hc)
        ((runEpochStep k B m hB0 (slotOffset k B m c b + q * witnessTrialLen k B m +
            blk * witnessW k B m) s (witnessW k B m - 2 + 1) (fun i ↦ z ⟨i.1, by omega⟩)).lastCtx,
          (runEpochStep k B m hB0 (slotOffset k B m c b + q * witnessTrialLen k B m +
            blk * witnessW k B m) s (witnessW k B m - 2 + 1) (fun i ↦ z ⟨i.1, by omega⟩)).phase)
        (z ⟨witnessW k B m - 1, by omega⟩)).2 =
      (runProbe (ctxByIdx k c hc) (s.lastCtx, .waiting) (witnessW k B m) z).2 := by
    rw [runEpochStep_lastCtx, hpre_p]
    have hfst : shiftContextN s.lastCtx (witnessW k B m - 2 + 1) (fun i ↦ z ⟨i.1, by omega⟩) =
        (runProbe (ctxByIdx k c hc) (s.lastCtx, .waiting) (witnessW k B m - 2 + 1)
          (fun i ↦ z ⟨i.1, by omega⟩)).1 :=
      (runProbe_fst (ctxByIdx k c hc) (witnessW k B m - 2 + 1) (s.lastCtx, .waiting)
        (fun i ↦ z ⟨i.1, by omega⟩)).symm
    rw [hfst]
    have hp_eta : ((runProbe (ctxByIdx k c hc) (s.lastCtx, .waiting) (witnessW k B m - 2 + 1)
          (fun i ↦ z ⟨i.1, by omega⟩)).1,
        (runProbe (ctxByIdx k c hc) (s.lastCtx, .waiting) (witnessW k B m - 2 + 1)
          (fun i ↦ z ⟨i.1, by omega⟩)).2) =
        runProbe (ctxByIdx k c hc) (s.lastCtx, .waiting) (witnessW k B m - 2 + 1)
          (fun i ↦ z ⟨i.1, by omega⟩) :=
      Prod.mk.eta
    rw [hp_eta]
    conv_rhs => rw [runProbe_cast_add (ctxByIdx k c hc) (s.lastCtx, .waiting)
      (by omega : (witnessW k B m - 2 + 1) + 1 = witnessW k B m) z]
    rw [runProbe_one]
    exact congrArg (fun bit ↦ (probeStep (ctxByIdx k c hc) _ bit).2)
      (congrArg z (Fin.ext (by dsimp; omega)))
  have hz_last : z ⟨witnessW k B m - 2 + 1 + (Fin.last 0).1, by omega⟩ =
      z ⟨witnessW k B m - 1, by omega⟩ := congrArg z (Fin.ext (by dsimp; omega))
  have hblk0 : blk * witnessW k B m + (witnessW k B m - 1) = 0 → False := by omega
  have hr0 : slotOffset k B m c b + q * witnessTrialLen k B m + blk * witnessW k B m +
      (witnessW k B m - 1) = 0 → False := by omega
  rw [runEpochStep_cast_add hB0 (by omega : (witnessW k B m - 2 + 1) + 1 = witnessW k B m) s z,
    runEpochStep_succ, runEpochStep_zero,
    show slotOffset k B m c b + q * witnessTrialLen k B m + blk * witnessW k B m +
        (witnessW k B m - 2 + 1) + 0 =
      slotOffset k B m c b + q * witnessTrialLen k B m + blk * witnessW k B m +
        (witnessW k B m - 1) by omega,
    epochStep_at_coords hB hm hB0 hc hb hq hblk (by omega : witnessW k B m - 1 < witnessW k B m)]
  simp only [
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega) : witnessW k B m - 1 = 0 → _),
    show witnessW k B m - 1 + 1 = witnessW k B m by omega,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hblk0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hr0),
    hpre_s, hpre_w, htr_eq]
  have hprobe_eq' : (probeStep (ctxByIdx k c hc)
        ((runEpochStep k B m hB0 (slotOffset k B m c b + q * witnessTrialLen k B m +
            blk * witnessW k B m) s (witnessW k B m - 2 + 1) (fun i ↦ z ⟨i.1, by omega⟩)).lastCtx,
          (runEpochStep k B m hB0 (slotOffset k B m c b + q * witnessTrialLen k B m +
            blk * witnessW k B m) s (witnessW k B m - 2 + 1) (fun i ↦ z ⟨i.1, by omega⟩)).phase)
        (z ⟨witnessW k B m - 2 + 1 + (Fin.last 0).1, by omega⟩)).2 =
      (runProbe (ctxByIdx k c hc) (s.lastCtx, .waiting) (witnessW k B m) z).2 := by
    rw [hz_last, hprobe_eq]
  rw [hprobe_eq']
  simp

private lemma runEpochStep_trial_prefix {k B m c b q : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B)
    (hm : 1 ≤ m) (hB0 : 0 < B) (hc : c < 2 ^ k) (hb : b < B - 1) (hq : q < witnessNMax B m)
    (s : RecurrentEstState k B) :
    ∀ (blk : ℕ), blk < m → ∀ (z : Fin (blk * witnessW k B m) → Bool),
      (if blk = 0 then true else (runEpochStep k B m hB0
        (slotOffset k B m c b + q * witnessTrialLen k B m) s (blk * witnessW k B m) z).streakOk) =
        trialAllSaw1 (ctxByIdx k c hc) (witnessW k B m) s.lastCtx blk z ∧
      (0 < blk → (runEpochStep k B m hB0 (slotOffset k B m c b + q * witnessTrialLen k B m) s
        (blk * witnessW k B m) z).working =
        if slotOffset k B m c b + q * witnessTrialLen k B m = 0
          then (fun _ ↦ ⟨0, hB0⟩) else s.working)
  | 0, _, _ => ⟨rfl, fun h ↦ absurd h (by omega)⟩
  | blk + 1, hblk, z => by
    obtain ⟨ihs, ihw⟩ :=
      runEpochStep_trial_prefix hk hB hm hB0 hc hb hq s blk (by omega) (mulPrefix z)
    obtain ⟨hbs, hbw⟩ := runEpochStep_block hk hB hm hB0 hc hb hq (by omega : blk < m)
      (runEpochStep k B m hB0 (slotOffset k B m c b + q * witnessTrialLen k B m) s
        (blk * witnessW k B m) (mulPrefix z)) (mulSuffix z)
    rw [runEpochStep_lastCtx] at hbs
    have hW := witnessW_ge_two m hk hB
    rw [runEpochStep_cast_add hB0 (Nat.succ_mul blk (witnessW k B m)).symm s z]
    have hmp : (fun i : Fin (blk * witnessW k B m) ↦
        z ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [Nat.succ_mul]; omega)⟩) = mulPrefix z := rfl
    have hms : (fun j : Fin (witnessW k B m) ↦
        z ⟨blk * witnessW k B m + j.1, by rw [Nat.succ_mul]; omega⟩) = mulSuffix z := rfl
    rw [hmp, hms]
    refine ⟨?_, fun _ ↦ ?_⟩
    · simp only [show blk + 1 ≠ 0 by omega, ↓reduceIte, hbs, ihs]; rfl
    · rw [hbw, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (by omega))]
      by_cases hb0 : blk = 0
      · subst hb0
        have hrw0 : runEpochStep k B m hB0 (slotOffset k B m c b + q * witnessTrialLen k B m) s
            (0 * witnessW k B m) (mulPrefix z) = s := by
          rw [runEpochStep_cast hB0 _ s (zero_mul _) (mulPrefix z), runEpochStep_zero]
        have heq0 : slotOffset k B m c b + q * witnessTrialLen k B m + 0 * witnessW k B m =
            slotOffset k B m c b + q * witnessTrialLen k B m := by ring
        rw [hrw0, heq0]
      · have hpos := Nat.mul_pos (by omega : 0 < blk) (by omega : 0 < witnessW k B m)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), ihw (by omega)]

private lemma runEpochStep_trial {k B m c b q : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B)
    (hm : 1 ≤ m) (hB0 : 0 < B) (hc : c < 2 ^ k) (hb : b < B - 1) (hq : q < witnessNMax B m)
    (s : RecurrentEstState k B) (z : Fin (witnessTrialLen k B m) → Bool) :
    (runEpochStep k B m hB0 (slotOffset k B m c b + q * witnessTrialLen k B m) s
        (witnessTrialLen k B m) z).working =
      if q < witnessN B m (b + 1) ∧
          trialAllSaw1 (ctxByIdx k c hc) (witnessW k B m) s.lastCtx m z = true then
        (fun v ↦ if v = ctxByIdx k c hc then ⟨b + 1, by omega⟩ else
          (if slotOffset k B m c b + q * witnessTrialLen k B m = 0
            then (fun _ ↦ ⟨0, hB0⟩) else s.working) v)
      else (if slotOffset k B m c b + q * witnessTrialLen k B m = 0
        then (fun _ ↦ ⟨0, hB0⟩) else s.working) := by
  have hW := witnessW_ge_two m hk hB
  have hm_eq : (m - 1) * witnessW k B m + witnessW k B m = witnessTrialLen k B m := by
    change _ = m * witnessW k B m; rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
  have hm1_eq : (m - 1 + 1) * witnessW k B m = m * witnessW k B m := by rw [Nat.sub_add_cancel hm]
  let z' : Fin ((m - 1 + 1) * witnessW k B m) → Bool := fun i ↦ z (Fin.cast hm1_eq i)
  obtain ⟨ihs, ihw⟩ := runEpochStep_trial_prefix hk hB hm hB0 hc hb hq s (m - 1) (by omega)
    (mulPrefix z')
  obtain ⟨_, hbw⟩ := runEpochStep_block hk hB hm hB0 hc hb hq (by omega : m - 1 < m)
    (runEpochStep k B m hB0 (slotOffset k B m c b + q * witnessTrialLen k B m) s
      ((m - 1) * witnessW k B m) (mulPrefix z')) (mulSuffix z')
  rw [runEpochStep_lastCtx] at hbw
  have htr : ((if m - 1 = 0 then true else (runEpochStep k B m hB0 (slotOffset k B m c b +
        q * witnessTrialLen k B m) s ((m - 1) * witnessW k B m) (mulPrefix z')).streakOk) &&
      decide ((runProbe (ctxByIdx k c hc) (shiftContextN s.lastCtx ((m - 1) * witnessW k B m)
        (mulPrefix z'), .waiting) (witnessW k B m) (mulSuffix z')).2 = .saw1)) =
      trialAllSaw1 (ctxByIdx k c hc) (witnessW k B m) s.lastCtx m z := by
    rw [ihs]
    have htr_cast := (trialAllSaw1_cast (Nat.sub_add_cancel hm) (ctxByIdx k c hc) s.lastCtx z').symm
    have hz_eq : (fun i : Fin (m * witnessW k B m) ↦
        z' (Fin.cast (congrArg (· * witnessW k B m) (Nat.sub_add_cancel hm)).symm i)) = z := by
      ext i; rfl
    have htr_rhs : trialAllSaw1 (ctxByIdx k c hc) (witnessW k B m) s.lastCtx (m - 1 + 1) z' =
        trialAllSaw1 (ctxByIdx k c hc) (witnessW k B m) s.lastCtx m z := by
      rw [← htr_cast, hz_eq]
    rw [← htr_rhs]; rfl
  have hwk : (if slotOffset k B m c b + q * witnessTrialLen k B m + (m - 1) * witnessW k B m = 0
      then (fun _ ↦ ⟨0, hB0⟩) else (runEpochStep k B m hB0 (slotOffset k B m c b +
        q * witnessTrialLen k B m) s ((m - 1) * witnessW k B m) (mulPrefix z')).working) =
      if slotOffset k B m c b + q * witnessTrialLen k B m = 0
        then (fun _ ↦ ⟨0, hB0⟩) else s.working := by
    by_cases hm1 : m - 1 = 0
    · have hz0 : (m - 1) * witnessW k B m = 0 := by rw [hm1, zero_mul]
      simp only [hm1, zero_mul, add_zero]; split_ifs
      · rfl
      · rw [runEpochStep_cast hB0 _ s hz0 (mulPrefix z'), runEpochStep_zero]
    · have := Nat.mul_pos (by omega : 0 < m - 1) (by omega : 0 < witnessW k B m)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), ihw (by omega)]
  rw [runEpochStep_cast_add hB0 hm_eq s z]
  have hmp : (fun i : Fin ((m - 1) * witnessW k B m) ↦ z ⟨i.1, by omega⟩) = mulPrefix z' := by
    ext i; rfl
  have hms : (fun j : Fin (witnessW k B m) ↦ z ⟨(m - 1) * witnessW k B m + j.1, by omega⟩) =
      mulSuffix z' := by
    ext j; rfl
  change (runEpochStep k B m hB0 _ _ (witnessW k B m) _).working = _
  rw [hmp, hms, hbw, htr, hwk]; simp [Nat.sub_add_cancel hm]

private lemma runEpochStep_slot_active {k B m c b : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B)
    (hm : 1 ≤ m) (hB0 : 0 < B) (hc : c < 2 ^ k) (hb : b < B - 1) (s : RecurrentEstState k B) :
    ∀ (N : ℕ), N ≤ witnessN B m (b + 1) → 0 < slotOffset k B m c b ∨ 0 < N →
      ∀ (z : Fin (N * witnessTrialLen k B m) → Bool),
        (runEpochStep k B m hB0 (slotOffset k B m c b) s (N * witnessTrialLen k B m) z).working =
          fun v ↦ if v = ctxByIdx k c hc ∧
              anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m) s.lastCtx N z = true
            then ⟨b + 1, by omega⟩
            else (if slotOffset k B m c b = 0 then (fun _ ↦ ⟨0, hB0⟩) else s.working) v
  | 0, _, hpos, z => by
    have hso : slotOffset k B m c b ≠ 0 := by rcases hpos with h | h <;> omega
    funext v
    have hz : 0 * witnessTrialLen k B m = 0 := zero_mul _
    rw [runEpochStep_cast hB0 (slotOffset k B m c b) s hz z, runEpochStep_zero]
    simp [hso]
  | N + 1, hN, _, z => by
    have hNmax : N < witnessNMax B m := lt_of_lt_of_le (by omega) (witnessN_le_max B m b)
    have htr := runEpochStep_trial hk hB hm hB0 hc hb hNmax
      (runEpochStep k B m hB0 (slotOffset k B m c b) s (N * witnessTrialLen k B m) (mulPrefix z))
      (mulSuffix z)
    rw [runEpochStep_lastCtx] at htr
    rw [runEpochStep_cast_add hB0 (Nat.succ_mul N (witnessTrialLen k B m)).symm s z]
    have hmp : (fun i : Fin (N * witnessTrialLen k B m) ↦
        z ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [Nat.succ_mul]; omega)⟩) = mulPrefix z := rfl
    have hms : (fun j : Fin (witnessTrialLen k B m) ↦
        z ⟨N * witnessTrialLen k B m + j.1, by rw [Nat.succ_mul]; omega⟩) = mulSuffix z := rfl
    change (runEpochStep k B m hB0 (slotOffset k B m c b + N * witnessTrialLen k B m)
      _ (witnessTrialLen k B m) _).working = _
    rw [hmp, hms, htr]; funext v
    by_cases hN0 : N = 0
    · subst hN0
      have hz0 : 0 * witnessTrialLen k B m = 0 := zero_mul _
      have hrw0 : runEpochStep k B m hB0 (slotOffset k B m c b) s (0 * witnessTrialLen k B m)
          (mulPrefix z) = s := by
        rw [runEpochStep_cast hB0 (slotOffset k B m c b) s hz0 (mulPrefix z), runEpochStep_zero]
      have hsh0 : shiftContextN s.lastCtx (0 * witnessTrialLen k B m) (mulPrefix z) =
          s.lastCtx := by
        have hlen : 0 * witnessTrialLen k B m = 0 := zero_mul _
        have heq : shiftContextN s.lastCtx (0 * witnessTrialLen k B m) (mulPrefix z) =
            shiftContextN s.lastCtx 0 (fun _ ↦ false) := by
          have : ∀ (n : ℕ) (hn : n = 0) (f : Fin n → Bool),
              shiftContextN s.lastCtx n f = shiftContextN s.lastCtx 0 (fun _ ↦ false) := by
            intro n hn f; subst hn; rfl
          exact this _ hlen _
        exact heq.trans (shiftContextN_zero s.lastCtx _)
      have hany : anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m)
            s.lastCtx (0 + 1) z =
          trialAllSaw1 (ctxByIdx k c hc) (witnessW k B m) s.lastCtx m (mulSuffix z) := by
        rw [anyTrialPasses_succ, anyTrialPasses_zero, Bool.false_or, hsh0]
      simp only [zero_mul, add_zero, hrw0, hsh0, show 0 < witnessN B m (b + 1) by omega,
        true_and, hany]
      by_cases hvu : v = ctxByIdx k c hc <;>
        by_cases hp : trialAllSaw1 (ctxByIdx k c hc) (witnessW k B m)
          s.lastCtx m (mulSuffix z) = true <;>
        simp [hvu, hp]
    · have ih := runEpochStep_slot_active hk hB hm hB0 hc hb s N (by omega) (Or.inr (by omega))
        (mulPrefix z)
      have hT : 0 < witnessTrialLen k B m :=
        Nat.mul_pos hm (by have := witnessW_ge_two m hk hB; omega)
      have hrN : slotOffset k B m c b + N * witnessTrialLen k B m ≠ 0 :=
        (Nat.add_pos_right _ (Nat.mul_pos (by omega) hT)).ne'
      have hp_eq : (anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m)
          s.lastCtx (N + 1) z = true) ↔
          (anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m) s.lastCtx N (mulPrefix z) = true ∨
            trialAllSaw1 (ctxByIdx k c hc) (witnessW k B m) (shiftContextN s.lastCtx
              (N * witnessTrialLen k B m) (mulPrefix z)) m (mulSuffix z) = true) := by
        rw [anyTrialPasses_succ, Bool.or_eq_true]
      simp only [hrN, ↓reduceIte, show N < witnessN B m (b + 1) by omega, true_and, ih, hp_eq]
      by_cases hvu : v = ctxByIdx k c hc <;>
        by_cases hp1 : anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m) s.lastCtx N
          (mulPrefix z) = true <;>
        by_cases hp2 : trialAllSaw1 (ctxByIdx k c hc) (witnessW k B m) (shiftContextN s.lastCtx
          (N * witnessTrialLen k B m) (mulPrefix z)) m (mulSuffix z) = true <;>
        simp [hvu, hp1, hp2]

private lemma runEpochStep_slot_idle {k B m c b : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B)
    (hm : 1 ≤ m) (hB0 : 0 < B) (hc : c < 2 ^ k) (hb : b < B - 1) (s : RecurrentEstState k B) :
    ∀ (n q₀ : ℕ), witnessN B m (b + 1) ≤ q₀ → q₀ + n ≤ witnessNMax B m →
      ∀ (z : Fin (n * witnessTrialLen k B m) → Bool),
        (runEpochStep k B m hB0 (slotOffset k B m c b + q₀ * witnessTrialLen k B m) s
          (n * witnessTrialLen k B m) z).working = s.working
  | 0, q₀, _, _, z => by
    have hz : 0 * witnessTrialLen k B m = 0 := zero_mul _
    rw [runEpochStep_cast hB0 _ s hz z, runEpochStep_zero]
  | n + 1, q₀, hq0, hqn, z => by
    have ih := runEpochStep_slot_idle hk hB hm hB0 hc hb s n q₀ hq0 (by omega) (mulPrefix z)
    have htr := runEpochStep_trial hk hB hm hB0 hc hb (by omega : q₀ + n < witnessNMax B m)
      (runEpochStep k B m hB0 (slotOffset k B m c b + q₀ * witnessTrialLen k B m) s
        (n * witnessTrialLen k B m) (mulPrefix z)) (mulSuffix z)
    have hT : 0 < witnessTrialLen k B m :=
      Nat.mul_pos hm (by have := witnessW_ge_two m hk hB; omega)
    have hN := witnessN_pos (B := B) (j := b + 1) hm
    have hr_pos : slotOffset k B m c b + (q₀ + n) * witnessTrialLen k B m ≠ 0 := by nlinarith
    rw [runEpochStep_cast_add hB0 (Nat.succ_mul n (witnessTrialLen k B m)).symm s z]
    have hmp : (fun i : Fin (n * witnessTrialLen k B m) ↦
        z ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [Nat.succ_mul]; omega)⟩) = mulPrefix z := rfl
    have hms : (fun j : Fin (witnessTrialLen k B m) ↦
        z ⟨n * witnessTrialLen k B m + j.1, by rw [Nat.succ_mul]; omega⟩) = mulSuffix z := rfl
    have hadd : slotOffset k B m c b + q₀ * witnessTrialLen k B m + n * witnessTrialLen k B m =
        slotOffset k B m c b + (q₀ + n) * witnessTrialLen k B m := by ring
    change (runEpochStep k B m hB0 _ _ (witnessTrialLen k B m) _).working = _
    rw [hmp, hms, hadd, htr,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ (q₀ + n < witnessN B m (b + 1) ∧ _))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hr_pos), ih]

private lemma runEpochStep_slot {k B m c b : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B)
    (hm : 1 ≤ m) (hB0 : 0 < B) (hc : c < 2 ^ k) (hb : b < B - 1) (s : RecurrentEstState k B)
    (z : Fin (witnessSlotLen k B m) → Bool) :
    (runEpochStep k B m hB0 (slotOffset k B m c b) s (witnessSlotLen k B m) z).working =
      fun v ↦ if v = ctxByIdx k c hc ∧
          anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m) s.lastCtx (witnessN B m (b + 1))
            (sliceFin z 0 (witnessN B m (b + 1) * witnessTrialLen k B m)) = true
        then ⟨b + 1, by omega⟩
        else (if slotOffset k B m c b = 0 then (fun _ ↦ ⟨0, hB0⟩) else s.working) v := by
  have hS_eq : witnessN B m (b + 1) * witnessTrialLen k B m +
      (witnessNMax B m - witnessN B m (b + 1)) * witnessTrialLen k B m = witnessSlotLen k B m := by
    rw [witnessSlotLen_def, ← Nat.add_mul, Nat.add_sub_cancel' (witnessN_le_max B m b)]
  rw [runEpochStep_cast_add hB0 hS_eq s z,
    runEpochStep_slot_idle hk hB hm hB0 hc hb _ (witnessNMax B m - witnessN B m (b + 1))
      (witnessN B m (b + 1)) le_rfl (Nat.add_sub_cancel' (witnessN_le_max B m b)).le,
    runEpochStep_slot_active hk hB hm hB0 hc hb s _ le_rfl (Or.inr (witnessN_pos hm))]
  funext v; congr 1
  have hle_slot : witnessN B m (b + 1) * witnessTrialLen k B m ≤ witnessSlotLen k B m := by
    rw [witnessSlotLen_def]; exact Nat.mul_le_mul_right _ (witnessN_le_max B m b)
  have hsl : (fun i : Fin (witnessN B m (b + 1) * witnessTrialLen k B m) ↦
      z ⟨i.1, Nat.lt_of_lt_of_le i.2 hle_slot⟩) =
      sliceFin z 0 (witnessN B m (b + 1) * witnessTrialLen k B m) :=
    funext fun i ↦ by
      dsimp only [sliceFin]
      have hlt : 0 + i.1 < witnessSlotLen k B m := by
        have := i.2; omega
      rw [dite_eq_left hlt]
      exact congrArg z (Fin.ext (Nat.zero_add i.1).symm)
  rw [hsl]

private lemma runEpochStep_ctx {k B m c : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B) (hm : 1 ≤ m) (hB0 : 0 < B)
    (hc : c < 2 ^ k) (s : RecurrentEstState k B)
    (hinit : c = 0 ∨ s.working (ctxByIdx k c hc) = ⟨0, hB0⟩) :
    ∀ (b : ℕ), b ≤ B - 1 → 0 < c ∨ 0 < b → ∀ (z : Fin (b * witnessSlotLen k B m) → Bool),
      (∀ v ≠ ctxByIdx k c hc, (runEpochStep k B m hB0 (c * witnessCtxSpan k B m) s
        (b * witnessSlotLen k B m) z).working v =
        (if c * witnessCtxSpan k B m = 0 then (fun _ ↦ ⟨0, hB0⟩) else s.working) v) ∧
      ((runEpochStep k B m hB0 (c * witnessCtxSpan k B m) s
        (b * witnessSlotLen k B m) z).working (ctxByIdx k c hc)).1 ≤ b ∧
      (1 ≤ ((runEpochStep k B m hB0 (c * witnessCtxSpan k B m) s
        (b * witnessSlotLen k B m) z).working (ctxByIdx k c hc)).1 →
        ∃ (j : ℕ), j < b ∧ j + 1 = ((runEpochStep k B m hB0 (c * witnessCtxSpan k B m) s
          (b * witnessSlotLen k B m) z).working (ctxByIdx k c hc)).1 ∧
          slotPasses k B m (ctxByIdx k c hc) s.lastCtx z (j * witnessSlotLen k B m) j = true) ∧
      (∀ j < b, slotPasses k B m (ctxByIdx k c hc) s.lastCtx z (j * witnessSlotLen k B m) j = true →
        j + 1 ≤ ((runEpochStep k B m hB0 (c * witnessCtxSpan k B m) s
          (b * witnessSlotLen k B m) z).working (ctxByIdx k c hc)).1)
  | 0, _, hpos, z => by
    have hc0 : c ≠ 0 := by omega
    have hC0 : 0 < witnessCtxSpan k B m := by
      rw [witnessCtxSpan_def]; exact Nat.mul_pos (by omega) (witnessSlotLen_pos hk hB hm)
    have hr0 : c * witnessCtxSpan k B m ≠ 0 := Nat.mul_ne_zero hc0 hC0.ne'
    have hz : 0 * witnessSlotLen k B m = 0 := zero_mul _
    have hrw0 : runEpochStep k B m hB0 (c * witnessCtxSpan k B m) s (0 * witnessSlotLen k B m) z =
        s := by
      rw [runEpochStep_cast hB0 (c * witnessCtxSpan k B m) s hz z, runEpochStep_zero]
    rcases hinit with rfl | hs0
    · exact absurd rfl hc0
    · refine ⟨fun v _ ↦ by simp only [hr0, ↓reduceIte, hrw0],
        by simp only [hrw0, hs0]; exact Nat.zero_le 0,
        fun h ↦ by simp only [hrw0, hs0] at h; omega,
        fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  | b + 1, hb, _, z => by
    have hslot := runEpochStep_slot hk hB hm hB0 hc (by omega : b < B - 1)
      (runEpochStep k B m hB0 (c * witnessCtxSpan k B m) s (b * witnessSlotLen k B m)
        (mulPrefix z)) (mulSuffix z)
    rw [runEpochStep_lastCtx] at hslot
    rw [runEpochStep_cast_add hB0 (Nat.succ_mul b (witnessSlotLen k B m)).symm s z]
    have hmp : (fun i : Fin (b * witnessSlotLen k B m) ↦
        z ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [Nat.succ_mul]; omega)⟩) = mulPrefix z := rfl
    have hms : (fun j : Fin (witnessSlotLen k B m) ↦
        z ⟨b * witnessSlotLen k B m + j.1, by rw [Nat.succ_mul]; omega⟩) = mulSuffix z := rfl
    rw [hmp, hms]
    change
      (let s' := runEpochStep k B m hB0 (c * witnessCtxSpan k B m + b * witnessSlotLen k B m)
        (runEpochStep k B m hB0 (c * witnessCtxSpan k B m) s (b * witnessSlotLen k B m)
          (mulPrefix z))
        (witnessSlotLen k B m) (mulSuffix z)
      (∀ v ≠ ctxByIdx k c hc, s'.working v =
        (if c * witnessCtxSpan k B m = 0 then (fun _ ↦ ⟨0, hB0⟩) else s.working) v) ∧
      (s'.working (ctxByIdx k c hc)).1 ≤ b + 1 ∧
      (1 ≤ (s'.working (ctxByIdx k c hc)).1 →
        ∃ j < b + 1, j + 1 = (s'.working (ctxByIdx k c hc)).1 ∧
          slotPasses k B m (ctxByIdx k c hc) s.lastCtx z (j * witnessSlotLen k B m) j = true) ∧
      (∀ j < b + 1, slotPasses k B m (ctxByIdx k c hc) s.lastCtx z
          (j * witnessSlotLen k B m) j = true → j + 1 ≤ (s'.working (ctxByIdx k c hc)).1))
    dsimp only
    rw [show c * witnessCtxSpan k B m + b * witnessSlotLen k B m =
      slotOffset k B m c b from (slotOffset_def k B m c b).symm, hslot]
    have hS : 0 < witnessSlotLen k B m := witnessSlotLen_pos hk hB hm
    have hC : 0 < witnessCtxSpan k B m := by
      rw [witnessCtxSpan_def]; exact Nat.mul_pos (by omega) hS
    have hpre_pass : ∀ j < b + 1, j = b →
        anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m)
          (shiftContextN s.lastCtx (b * witnessSlotLen k B m) (mulPrefix z)) (witnessN B m (b + 1))
          (sliceFin (mulSuffix z) 0 (witnessN B m (b + 1) * witnessTrialLen k B m)) =
          slotPasses k B m (ctxByIdx k c hc) s.lastCtx z (b * witnessSlotLen k B m) b := by
      intro _ _ _
      dsimp [slotPasses]; congr 1
      · congr 1; ext i
        have hi2 : 0 + i.1 < (b + 1) * witnessSlotLen k B m := by
          have := i.2; rw [Nat.succ_mul]; omega
        simp only [sliceFin, dite_eq_left hi2, mulPrefix_apply]
        exact congrArg z (Fin.ext (Nat.zero_add i.1).symm)
      · refine sliceFin_congr (by
          have h1 := Nat.mul_le_mul_right (witnessTrialLen k B m) (witnessN_le_max B m b)
          rw [← witnessSlotLen_def] at h1; omega) (by
          have h1 := Nat.mul_le_mul_right (witnessTrialLen k B m) (witnessN_le_max B m b)
          rw [← witnessSlotLen_def] at h1
          rw [Nat.succ_mul]; omega)
          (fun i ↦ by rw [mulSuffix_apply]; exact congrArg z (Fin.ext (by dsimp; omega)))
    by_cases hb0 : b = 0
    · subst hb0
      have hz0 : 0 * witnessSlotLen k B m = 0 := zero_mul _
      have hrw0 : runEpochStep k B m hB0 (c * witnessCtxSpan k B m) s (0 * witnessSlotLen k B m)
          (mulPrefix z) = s := by
        rw [runEpochStep_cast hB0 (c * witnessCtxSpan k B m) s hz0 (mulPrefix z), runEpochStep_zero]
      simp only [hrw0]
      have hw0_u : ((if slotOffset k B m c 0 = 0 then (fun _ ↦ ⟨0, hB0⟩) else s.working)
          (ctxByIdx k c hc)).1 = 0 := by
        by_cases hc0 : c = 0
        · subst hc0; simp [slotOffset_def]
        · rcases hinit with h' | h'
          · exact absurd h' hc0
          · simp [slotOffset_def, Nat.mul_ne_zero hc0 hC.ne', h']
      refine ⟨fun v hv ↦ by simp [hv, slotOffset_def], ?_, ?_, ?_⟩
      · by_cases hpass : anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m)
            (shiftContextN s.lastCtx (0 * witnessSlotLen k B m) (mulPrefix z))
            (witnessN B m (0 + 1))
            (sliceFin (mulSuffix z) 0 (witnessN B m (0 + 1) * witnessTrialLen k B m)) = true
        · simp [hpass]
        · simp [hpass, hw0_u]
      · intro hge
        by_cases hpass : anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m)
            (shiftContextN s.lastCtx (0 * witnessSlotLen k B m) (mulPrefix z))
            (witnessN B m (0 + 1))
            (sliceFin (mulSuffix z) 0 (witnessN B m (0 + 1) * witnessTrialLen k B m)) = true
        · exact ⟨0, by omega, by simp [hpass], by rw [← hpre_pass 0 (by omega) rfl]; exact hpass⟩
        · exfalso
          have hfalse : ¬ (True ∧ anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m)
              (shiftContextN s.lastCtx (0 * witnessSlotLen k B m) (mulPrefix z))
              (witnessN B m (0 + 1))
              (sliceFin (mulSuffix z) 0 (witnessN B m (0 + 1) * witnessTrialLen k B m)) = true) :=
            fun h ↦ hpass h.2
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfalse)] at hge
          omega
      · intro j hj hp; have : j = 0 := by omega
        subst this; rw [← hpre_pass 0 (by omega) rfl] at hp; simp [hp]
    · obtain ⟨ih1, ih2, ih3, ih4⟩ := runEpochStep_ctx hk hB hm hB0 hc s hinit b (by omega)
        (Or.inr (by omega)) (mulPrefix z)
      have hr_ne : slotOffset k B m c b ≠ 0 := by
        rw [slotOffset_def]; exact (Nat.add_pos_right _ (Nat.mul_pos (by omega) hS)).ne'
      simp only [hr_ne, ↓reduceIte]
      have hpass_cong : ∀ j < b, slotPasses k B m (ctxByIdx k c hc) s.lastCtx (mulPrefix z)
          (j * witnessSlotLen k B m) j = slotPasses k B m (ctxByIdx k c hc) s.lastCtx z
          (j * witnessSlotLen k B m) j := fun j hj ↦ by
        refine slotPasses_congr
          (by have h1 := Nat.mul_le_mul_right (witnessTrialLen k B m) (witnessN_le_max B m j)
              have h2 : (j + 1) * witnessSlotLen k B m ≤ b * witnessSlotLen k B m :=
                Nat.mul_le_mul_right _ hj
              rw [← witnessSlotLen_def] at h1; rw [Nat.succ_mul] at h2; omega)
          (by have h1 := Nat.mul_le_mul_right (witnessTrialLen k B m) (witnessN_le_max B m j)
              have h2 : (j + 1) * witnessSlotLen k B m ≤ (b + 1) * witnessSlotLen k B m :=
                Nat.mul_le_mul_right _ (by omega)
              rw [← witnessSlotLen_def] at h1; rw [Nat.succ_mul] at h2; omega)
          (by congr 1; ext i
              have hi1 : 0 + i.1 < b * witnessSlotLen k B m := by
                have := i.2; have := Nat.mul_le_mul_right (witnessSlotLen k B m) hj.le; omega
              have hi2 : 0 + i.1 < (b + 1) * witnessSlotLen k B m := by
                have := Nat.mul_le_mul_right (witnessSlotLen k B m) (by omega : b ≤ b + 1); omega
              simp only [sliceFin, dite_eq_left hi1, dite_eq_left hi2, mulPrefix_apply]
              )
          (fun _ ↦ rfl)
      refine ⟨fun v hv ↦ ?_, ?_, ?_, ?_⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hv)]; exact ih1 v hv
      · by_cases hpass : anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m)
            (shiftContextN s.lastCtx (b * witnessSlotLen k B m) (mulPrefix z))
            (witnessN B m (b + 1))
            (sliceFin (mulSuffix z) 0 (witnessN B m (b + 1) * witnessTrialLen k B m)) = true
        · simp [hpass]
        · have hfalse : ¬ (True ∧ anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m)
              (shiftContextN s.lastCtx (b * witnessSlotLen k B m) (mulPrefix z))
              (witnessN B m (b + 1))
              (sliceFin (mulSuffix z) 0 (witnessN B m (b + 1) * witnessTrialLen k B m)) = true) :=
            fun h ↦ hpass h.2
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfalse)]
          exact ih2.trans (by omega)
      · intro hge
        by_cases hpass : anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m)
            (shiftContextN s.lastCtx (b * witnessSlotLen k B m) (mulPrefix z))
            (witnessN B m (b + 1))
            (sliceFin (mulSuffix z) 0 (witnessN B m (b + 1) * witnessTrialLen k B m)) = true
        · exact ⟨b, by omega, by simp [hpass], (hpre_pass b (by omega) rfl) ▸ hpass⟩
        · have hfalse : ¬ (True ∧ anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m)
              (shiftContextN s.lastCtx (b * witnessSlotLen k B m) (mulPrefix z))
              (witnessN B m (b + 1))
              (sliceFin (mulSuffix z) 0 (witnessN B m (b + 1) * witnessTrialLen k B m)) = true) :=
            fun h ↦ hpass h.2
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfalse)] at hge ⊢
          obtain ⟨j, hj, hj_eq, hj_p⟩ := ih3 hge
          exact ⟨j, by omega, hj_eq, (hpass_cong j hj) ▸ hj_p⟩
      · intro j hj hp
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · have hle := ih4 j hlt ((hpass_cong j hlt).symm ▸ hp)
          by_cases hpass : anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m)
              (shiftContextN s.lastCtx (b * witnessSlotLen k B m) (mulPrefix z))
              (witnessN B m (b + 1))
              (sliceFin (mulSuffix z) 0 (witnessN B m (b + 1) * witnessTrialLen k B m)) = true
          · simp only [hpass, and_self, ↓reduceIte]; change j + 1 ≤ b + 1; omega
          · have hfalse : ¬ (True ∧ anyTrialPasses (ctxByIdx k c hc) m (witnessW k B m)
                (shiftContextN s.lastCtx (b * witnessSlotLen k B m) (mulPrefix z))
                (witnessN B m (b + 1))
                (sliceFin (mulSuffix z) 0
                  (witnessN B m (b + 1) * witnessTrialLen k B m)) = true) :=
              fun h ↦ hpass h.2
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfalse)]
            exact hle
        · rw [← hpre_pass j hj rfl] at hp; simp [hp]

private lemma runEpochStep_epoch {k B m : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B) (hm : 1 ≤ m)
    (hB0 : 0 < B) (s : RecurrentEstState k B) :
    ∀ (c : ℕ) (hc : c ≤ 2 ^ k), 0 < c → ∀ (z : Fin (c * witnessCtxSpan k B m) → Bool),
      (∀ (c' : ℕ) (hc' : c' < 2 ^ k), c ≤ c' →
        ((runEpochStep k B m hB0 0 s (c * witnessCtxSpan k B m) z).working
          (ctxByIdx k c' hc')).1 = 0) ∧
      (∀ (c' : ℕ) (hc' : c' < c),
        have hc'2 : c' < 2 ^ k := Nat.lt_of_lt_of_le hc' hc
        (1 ≤ ((runEpochStep k B m hB0 0 s (c * witnessCtxSpan k B m) z).working
            (ctxByIdx k c' hc'2)).1 →
          ∃ (j : ℕ), j < B - 1 ∧ j + 1 = ((runEpochStep k B m hB0 0 s (c * witnessCtxSpan k B m)
              z).working (ctxByIdx k c' hc'2)).1 ∧
            slotPasses k B m (ctxByIdx k c' hc'2) s.lastCtx z (slotOffset k B m c' j) j = true) ∧
        (∀ j < B - 1, slotPasses k B m (ctxByIdx k c' hc'2) s.lastCtx z
            (slotOffset k B m c' j) j = true →
          j + 1 ≤ ((runEpochStep k B m hB0 0 s (c * witnessCtxSpan k B m) z).working
            (ctxByIdx k c' hc'2)).1))
  | 0, _, hc0, _ => absurd hc0 (by omega)
  | c + 1, hc, _, z => by
    have hc_lt : c < 2 ^ k := by omega
    rw [runEpochStep_cast_add hB0 (Nat.succ_mul c (witnessCtxSpan k B m)).symm s z, zero_add]
    have hmp : (fun i : Fin (c * witnessCtxSpan k B m) ↦
        z ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [Nat.succ_mul]; omega)⟩) = mulPrefix z := rfl
    have hms : (fun j : Fin (witnessCtxSpan k B m) ↦
        z ⟨c * witnessCtxSpan k B m + j.1, by rw [Nat.succ_mul]; omega⟩) = mulSuffix z := rfl
    rw [hmp, hms]
    have hspan : witnessCtxSpan k B m = (B - 1) * witnessSlotLen k B m := witnessCtxSpan_def k B m
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨hc1, _, hc3, hc4⟩ := runEpochStep_ctx hk hB hm hB0 hc_lt s (Or.inl rfl) (B - 1)
        le_rfl (Or.inr (by omega)) (fun i ↦ mulSuffix z (Fin.cast hspan.symm i))
      simp only [zero_mul] at hc1 hc3 hc4
      have hpre0 : runEpochStep k B m hB0 0 s (witnessCtxSpan k B m) (mulSuffix z) =
          runEpochStep k B m hB0 0 s ((B - 1) * witnessSlotLen k B m)
            (fun i ↦ mulSuffix z (Fin.cast hspan.symm i)) :=
        runEpochStep_cast hB0 0 s hspan (mulSuffix z)
      have hc1' : ∀ v ≠ ctxByIdx k 0 hc_lt,
          (runEpochStep k B m hB0 0 s (witnessCtxSpan k B m) (mulSuffix z)).working v =
            ⟨0, hB0⟩ :=
        fun v hv ↦ by rw [hpre0]; exact hc1 v hv
      have hzw : 0 * witnessCtxSpan k B m = 0 := zero_mul _
      have hrw0 : runEpochStep k B m hB0 0 s (0 * witnessCtxSpan k B m) (mulPrefix z) = s := by
        rw [runEpochStep_cast hB0 0 s hzw (mulPrefix z), runEpochStep_zero]
      refine ⟨fun c' hc' hge ↦ ?_, fun c' hc' ↦ ?_⟩
      · rw [hrw0, zero_mul]
        exact congrArg Fin.val (hc1' _ (ctxByIdx_ne hc' hc_lt (by omega)))
      · have hc'_eq : c' = 0 := by omega
        subst hc'_eq
        have hsp_0 : ∀ j < B - 1, slotPasses k B m (ctxByIdx k 0 hc_lt) s.lastCtx
            (fun i ↦ mulSuffix z (Fin.cast hspan.symm i)) (j * witnessSlotLen k B m) j =
            slotPasses k B m (ctxByIdx k 0 hc_lt) s.lastCtx z (slotOffset k B m 0 j) j :=
          fun j hj ↦ by
            have hact0 := slot_act_le (k := k) (B := B) (m := m) hj (by omega : 0 < 1)
            have hact0' : j * witnessSlotLen k B m +
                witnessN B m (j + 1) * witnessTrialLen k B m ≤ (B - 1) * witnessSlotLen k B m := by
              rwa [slotOffset_def, zero_mul, zero_add, one_mul, hspan] at hact0
            have hact1 : slotOffset k B m 0 j +
                witnessN B m (j + 1) * witnessTrialLen k B m ≤ (0 + 1) * witnessCtxSpan k B m := by
              rw [Nat.succ_mul, zero_mul, zero_add]
              rw [one_mul] at hact0; exact hact0
            refine slotPasses_congr hact0' hact1
              (by
                have hso0 : slotOffset k B m 0 j = j * witnessSlotLen k B m := by
                  rw [slotOffset_def, zero_mul, zero_add]
                rw [hso0]; congr 1; ext i
                have hi1 : i.1 < (B - 1) * witnessSlotLen k B m := by
                  have hle_c : j * witnessSlotLen k B m ≤ (B - 1) * witnessSlotLen k B m :=
                    Nat.mul_le_mul_right _ hj.le
                  exact lt_of_lt_of_le i.2 hle_c
                have hi2 : i.1 < 1 * witnessCtxSpan k B m := by
                  rw [one_mul, hspan]; exact hi1
                simp only [sliceFin, zero_add, dite_eq_left hi1, dite_eq_left hi2, mulSuffix_apply,
                  Fin.val_cast, zero_mul])
              (fun i ↦ by
                have hso : slotOffset k B m 0 j = j * witnessSlotLen k B m := by
                  rw [slotOffset_def, zero_mul, zero_add]
                simp [mulSuffix_apply, hso])
        rw [hrw0, zero_mul, hpre0]
        refine ⟨fun h1 ↦ ?_, fun j hj hp ↦ hc4 j hj ((hsp_0 j hj).symm ▸ hp)⟩
        obtain ⟨j, hj, hj_eq, hj_p⟩ := hc3 h1
        exact ⟨j, hj, hj_eq, (hsp_0 j hj) ▸ hj_p⟩
    · obtain ⟨ih1, ih2⟩ := runEpochStep_epoch hk hB hm hB0 s c (by omega) (by omega) (mulPrefix z)
      obtain ⟨hc1, _, hc3, hc4⟩ := runEpochStep_ctx hk hB hm hB0 hc_lt
        (runEpochStep k B m hB0 0 s (c * witnessCtxSpan k B m) (mulPrefix z))
        (Or.inr (Fin.ext (ih1 c hc_lt le_rfl))) (B - 1) le_rfl (Or.inl (by omega))
        (fun i ↦ mulSuffix z (Fin.cast hspan.symm i))
      have hC : 0 < witnessCtxSpan k B m := by
        rw [witnessCtxSpan_def]; exact Nat.mul_pos (by omega) (witnessSlotLen_pos hk hB hm)
      have hcc_ne : c * witnessCtxSpan k B m ≠ 0 := Nat.mul_ne_zero hc0 hC.ne'
      simp only [hcc_ne, ↓reduceIte] at hc1 hc3 hc4
      have hpre_c : runEpochStep k B m hB0 (c * witnessCtxSpan k B m)
            (runEpochStep k B m hB0 0 s (c * witnessCtxSpan k B m) (mulPrefix z))
            (witnessCtxSpan k B m) (mulSuffix z) =
          runEpochStep k B m hB0 (c * witnessCtxSpan k B m)
            (runEpochStep k B m hB0 0 s (c * witnessCtxSpan k B m) (mulPrefix z))
            ((B - 1) * witnessSlotLen k B m) (fun i ↦ mulSuffix z (Fin.cast hspan.symm i)) :=
        runEpochStep_cast hB0 (c * witnessCtxSpan k B m) _ hspan (mulSuffix z)
      refine ⟨fun c' hc' hge ↦ ?_, fun c' hc' ↦ ?_⟩
      · rw [hpre_c, hc1 _ (ctxByIdx_ne hc' hc_lt (by omega)), ih1 c' hc' (by omega)]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
        · have hc'2 : c' < 2 ^ k := by omega
          rw [hpre_c]
          have hc_eq : (runEpochStep k B m hB0 (c * witnessCtxSpan k B m)
                (runEpochStep k B m hB0 0 s (c * witnessCtxSpan k B m) (mulPrefix z))
                ((B - 1) * witnessSlotLen k B m)
                (fun i ↦ mulSuffix z (Fin.cast hspan.symm i))).working (ctxByIdx k c' hc'2) =
              (runEpochStep k B m hB0 0 s (c * witnessCtxSpan k B m)
                (mulPrefix z)).working (ctxByIdx k c' hc'2) :=
            hc1 _ (ctxByIdx_ne hc'2 hc_lt (by omega))
          have hsp_p : ∀ j < B - 1, slotPasses k B m (ctxByIdx k c' hc'2) s.lastCtx
              (mulPrefix z) (slotOffset k B m c' j) j = slotPasses k B m (ctxByIdx k c' hc'2)
              s.lastCtx z (slotOffset k B m c' j) j := fun j hj ↦ by
            refine slotPasses_congr (slot_act_le hj hlt)
              (slot_act_le (k := k) (B := B) (m := m) hj hc')
              (by congr 1; ext i
                  have hi1 : 0 + i.1 < c * witnessCtxSpan k B m := by
                    have := i.2; have := slot_off_le (k := k) (B := B) (m := m) hj hlt; omega
                  have hi2 : 0 + i.1 < (c + 1) * witnessCtxSpan k B m := by
                    have := Nat.mul_le_mul_right (witnessCtxSpan k B m) (by omega : c ≤ c + 1)
                    omega
                  simp only [sliceFin, dite_eq_left hi1, dite_eq_left hi2, mulPrefix_apply])
              (fun _ ↦ rfl)
          dsimp only
          simp only [hc_eq]
          refine ⟨fun h1 ↦ ?_, fun j hj hp ↦ (ih2 c' hlt).2 j hj ((hsp_p j hj).symm ▸ hp)⟩
          obtain ⟨j, hj, hj_eq, hj_p⟩ := (ih2 c' hlt).1 h1
          exact ⟨j, hj, hj_eq, (hsp_p j hj) ▸ hj_p⟩
        · have hsp_c : ∀ j < B - 1, slotPasses k B m (ctxByIdx k c' hc_lt)
              (runEpochStep k B m hB0 0 s (c' * witnessCtxSpan k B m) (mulPrefix z)).lastCtx
              (fun i ↦ mulSuffix z (Fin.cast hspan.symm i)) (j * witnessSlotLen k B m) j =
              slotPasses k B m (ctxByIdx k c' hc_lt) s.lastCtx z (slotOffset k B m c' j) j :=
            fun j hj ↦ by
              have hact0 := slot_act_le (k := k) (B := B) (m := m) (c' := 0) (c := 1) hj
                (by omega)
              have hact0' : j * witnessSlotLen k B m +
                  witnessN B m (j + 1) * witnessTrialLen k B m ≤
                  (B - 1) * witnessSlotLen k B m := by
                rwa [slotOffset_def, zero_mul, zero_add, one_mul, hspan] at hact0
              have hact1 : slotOffset k B m c' j +
                  witnessN B m (j + 1) * witnessTrialLen k B m ≤
                  (c' + 1) * witnessCtxSpan k B m :=
                slot_act_le (k := k) (B := B) (m := m) hj hc'
              refine slotPasses_congr hact0' hact1
                (by rw [runEpochStep_lastCtx, ← shiftContextN_add]
                    have h_off : slotOffset k B m c' j =
                        c' * witnessCtxSpan k B m + j * witnessSlotLen k B m :=
                      slotOffset_def k B m c' j
                    rw [h_off]
                    congr 1; refine funext fun i ↦ ?_; rw [appendSeq_apply]
                    split_ifs with hi
                    · have hi3 : 0 + i.1 < (c' + 1) * witnessCtxSpan k B m := by
                        rw [Nat.succ_mul]; omega
                      simp only [sliceFin, dite_eq_left hi3, mulPrefix_apply]
                      exact congrArg z (Fin.ext (by dsimp; omega))
                    · have hi_sub : 0 + (i.1 - c' * witnessCtxSpan k B m) <
                          (B - 1) * witnessSlotLen k B m := by
                        have := i.2
                        have hle_b : j * witnessSlotLen k B m ≤ (B - 1) * witnessSlotLen k B m :=
                          Nat.mul_le_mul_right _ hj.le
                        omega
                      have hi3 : 0 + i.1 < (c' + 1) * witnessCtxSpan k B m := by
                        have := i.2; have := slot_off_le (k := k) (B := B) (m := m) hj hc'
                        rw [Nat.succ_mul]; omega
                      simp only [sliceFin, dite_eq_left hi_sub, dite_eq_left hi3, mulSuffix_apply,
                        Fin.val_cast]
                      exact congrArg z (Fin.ext (by dsimp; omega)))
                (fun i ↦ by
                  rw [mulSuffix_apply]
                  have hso := slotOffset_def k B m c' j
                  exact congrArg z (Fin.ext (by dsimp; omega)))
          rw [hpre_c]
          refine ⟨fun h1 ↦ ?_, fun j hj hp ↦ hc4 j hj ((hsp_c j hj).symm ▸ hp)⟩
          obtain ⟨j, hj, hj_eq, hj_p⟩ := hc3 h1
          exact ⟨j, hj, hj_eq, (hsp_c j hj) ▸ hj_p⟩

/-- Every active slot `(u, b)` in epoch `m ≥ 1` fits within `witnessEpochLen k B m`. -/
lemma slot_in_epoch_le {k B m : ℕ} (hm : 1 ≤ m) (u : Fin k → Bool) (b : Fin (B - 1)) :
    slotOffset k B m (Fintype.equivFin (Fin k → Bool) u).1 b.1 +
      witnessN B m (b.1 + 1) * witnessTrialLen k B m ≤ witnessEpochLen k B m := by
  rw [witnessEpochLen_eq hm]
  exact slot_act_le b.2 (by simpa [Fintype.card_fun] using (Fintype.equivFin (Fin k → Bool) u).2)

/-- Exact characterization of the committed bin values at the end of epoch `m ≥ 1`. -/
lemma runRecurrent_epoch_committed_spec {k B m : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B)
    (hm : 1 ≤ m) (hB0 : 0 < B) (x : Fin (epochStart k B (m + 1)) → Bool) (u : Fin k → Bool) :
    let s_end := runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0) (epochStart k B (m + 1)) x
    let c := (Fintype.equivFin (Fin k → Bool) u).1
    (1 ≤ (s_end.committed u).1 → ∃ (b : Fin (B - 1)), b.1 + 1 = (s_end.committed u).1 ∧
      let a := epochStart k B m + slotOffset k B m c b.1
      have hka : k ≤ a := by
        have := (epochStart_strictMono hk hB).monotone hm
        rw [epochStart_one] at this; omega
      anyTrialPasses u m (witnessW k B m)
        (lastContext k a hka (fun i : Fin a ↦ x ⟨i.1,
          lt_of_lt_of_le i.2 (by
            have hslot := slot_in_epoch_le (k := k) (B := B) hm u b
            have he := epochStart_succ k B m
            have : epochStart k B m + slotOffset k B m c b.1 ≤ epochStart k B (m + 1) := by
              dsimp only [c]; omega
            exact this)⟩))
        (witnessN B m (b.1 + 1))
        (fun i ↦ x ⟨a + i.1, by
          have hslot := slot_in_epoch_le (k := k) (B := B) hm u b
          have he := epochStart_succ k B m
          have hi := i.2
          have htr : witnessN B m (b.1 + 1) * (m * witnessW k B m) =
              witnessN B m (b.1 + 1) * witnessTrialLen k B m := rfl
          have : a + i.1 < epochStart k B (m + 1) := by dsimp only [a, c]; omega
          exact this⟩) = true) ∧
    (∀ b : Fin (B - 1),
      let a := epochStart k B m + slotOffset k B m c b.1
      have hka : k ≤ a := by
        have := (epochStart_strictMono hk hB).monotone hm
        rw [epochStart_one] at this; omega
      anyTrialPasses u m (witnessW k B m)
        (lastContext k a hka (fun i : Fin a ↦ x ⟨i.1,
          lt_of_lt_of_le i.2 (by
            have hslot := slot_in_epoch_le (k := k) (B := B) hm u b
            have he := epochStart_succ k B m
            have : epochStart k B m + slotOffset k B m c b.1 ≤ epochStart k B (m + 1) := by
              dsimp only [c]; omega
            exact this)⟩))
        (witnessN B m (b.1 + 1))
        (fun i ↦ x ⟨a + i.1, by
          have hslot := slot_in_epoch_le (k := k) (B := B) hm u b
          have he := epochStart_succ k B m
          have hi := i.2
          have htr : witnessN B m (b.1 + 1) * (m * witnessW k B m) =
              witnessN B m (b.1 + 1) * witnessTrialLen k B m := rfl
          have : a + i.1 < epochStart k B (m + 1) := by dsimp only [a, c]; omega
          exact this⟩) = true → b.1 + 1 ≤ (s_end.committed u).1) := by
  dsimp only
  set c := (Fintype.equivFin (Fin k → Bool) u).1
  have hE_def : witnessEpochLen k B m = 2 ^ k * witnessCtxSpan k B m := witnessEpochLen_eq hm
  have he_eq : epochStart k B (m + 1) = epochStart k B m + witnessEpochLen k B m :=
    epochStart_succ k B m
  let xPre : Fin (epochStart k B m) → Bool := fun i ↦ x ⟨i.1, by omega⟩
  let xEp : Fin (2 ^ k * witnessCtxSpan k B m) → Bool :=
    fun j ↦ x ⟨epochStart k B m + j.1, by omega⟩
  let sPre := runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0) (epochStart k B m) xPre
  have hrf := runRecurrentFrom_witnessH_eq_runEpochStep hk hB hm hB0 sPre (witnessEpochLen k B m) 0
    (fun j ↦ x (Fin.cast he_eq.symm ⟨epochStart k B m + j.1, by omega⟩)) (by omega)
  rw [Nat.add_zero] at hrf
  have hs_end_eq : runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0) (epochStart k B (m + 1)) x =
      runEpochStep k B m hB0 0 sPre (2 ^ k * witnessCtxSpan k B m) xEp := by
    rw [runRecurrent_cast_witnessH hB0 he_eq x, runRecurrent_add]
    change runRecurrentFrom (witnessH k B hB0) sPre (epochStart k B m) (witnessEpochLen k B m) _ = _
    rw [hrf, runEpochStep_cast hB0 0 sPre hE_def]
    rfl
  have hcomm_eq :
      (runRecurrent (witnessH k B hB0) (witnessS₀ k B hB0) (epochStart k B (m + 1)) x).committed =
        (runEpochStep k B m hB0 0 sPre (2 ^ k * witnessCtxSpan k B m) xEp).working := by
    rw [hs_end_eq]
    exact runEpochStep_committed_end hB0 _ 0 sPre xEp
      (by rw [← hE_def]; exact witnessEpochLen_pos hk hB m) (by rw [zero_add, hE_def])
  have hc_lt : c < 2 ^ k := by simpa [Fintype.card_fun] using (Fintype.equivFin (Fin k → Bool) u).2
  have hu_eq : ctxByIdx k c hc_lt = u := ctxByIdx_equivFin k u hc_lt
  obtain ⟨_, hwk⟩ := runEpochStep_epoch hk hB hm hB0 sPre (2 ^ k) le_rfl (by positivity) xEp
  obtain ⟨hwk1, hwk2⟩ := hwk c hc_lt
  rw [hu_eq] at hwk1 hwk2
  have hkm : k ≤ epochStart k B m := by
    have := (epochStart_strictMono hk hB).monotone hm
    rw [epochStart_one] at this; exact this
  have hsp_eq : ∀ (b : Fin (B - 1)) (hka : k ≤ epochStart k B m + slotOffset k B m c b.1)
      (hle1 : ∀ i : Fin (epochStart k B m + slotOffset k B m c b.1), i.1 < epochStart k B (m + 1))
      (hle2 : ∀ i : Fin (witnessN B m (b.1 + 1) * witnessTrialLen k B m),
        epochStart k B m + slotOffset k B m c b.1 + i.1 < epochStart k B (m + 1)),
      slotPasses k B m u sPre.lastCtx xEp (slotOffset k B m c b.1) b.1 =
        anyTrialPasses u m (witnessW k B m)
          (lastContext k (epochStart k B m + slotOffset k B m c b.1) hka (fun i ↦ x ⟨i.1, hle1 i⟩))
          (witnessN B m (b.1 + 1))
          (fun i ↦ x ⟨epochStart k B m + slotOffset k B m c b.1 + i.1, hle2 i⟩) := by
    intro b hka hle1 hle2; dsimp [slotPasses]
    have hslot : slotOffset k B m c b.1 + witnessN B m (b.1 + 1) * witnessTrialLen k B m ≤
        2 ^ k * witnessCtxSpan k B m := by
      have := slot_in_epoch_le (k := k) (B := B) hm u b
      rwa [witnessEpochLen_eq hm] at this
    have hctx : shiftContextN sPre.lastCtx (slotOffset k B m c b.1)
          (sliceFin xEp 0 (slotOffset k B m c b.1)) =
        lastContext k (epochStart k B m + slotOffset k B m c b.1) hka
          (fun i ↦ x ⟨i.1, hle1 i⟩) := by
      rw [runRecurrent_witnessH_lastCtx_ge hkm hB0 xPre, shiftContextN_lastContext]
      congr 1; ext i; rw [appendSeq_apply]; split_ifs with hi
      · rfl
      · have his : 0 + (i.1 - epochStart k B m) < 2 ^ k * witnessCtxSpan k B m := by
          have := i.2; omega
        simp only [sliceFin, dite_eq_left his, xEp]
        exact congrArg x (Fin.ext (by dsimp; omega))
    have hsl : sliceFin xEp (slotOffset k B m c b.1)
          (witnessN B m (b.1 + 1) * witnessTrialLen k B m) =
        fun i ↦ x ⟨epochStart k B m + slotOffset k B m c b.1 + i.1, hle2 i⟩ := by
      ext i; simp [sliceFin, xEp, show slotOffset k B m c b.1 + i.1 < 2 ^ k * witnessCtxSpan k B m
        by have := i.2; omega, add_assoc]
    rw [hctx, hsl]
  rw [hcomm_eq]
  refine ⟨fun h1 ↦ ?_, fun b hpass ↦ ?_⟩
  · obtain ⟨j, hj, hj_eq, hj_p⟩ := hwk1 h1
    refine ⟨⟨j, hj⟩, hj_eq, ?_⟩
    rw [← hsp_eq ⟨j, hj⟩ _ _ _]; exact hj_p
  · refine hwk2 b.1 b.2 ?_; rw [hsp_eq b _ _ _]; exact hpass

end Papers.arxiv_2502_10178
