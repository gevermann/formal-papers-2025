module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.ModelCheckingOps
import Mathlib.Tactic.Linarith

/-!
# Composable Pure-Symbolic Turing-Machine Programs (`SymProg`)

This module packages `SymTM` from `FlowProg.lean` into a composable pure-symbolic DSL
`SymProg Γ` independent of the semiring `K`, branch order `bo`, and register bank. Any `SymProg`
over `MCAlpha` lifts via `SymProg.toMCProg` and `SymProg.runs_toMCProg` to an `MCProg K bo` that
automatically preserves all registers and every tape cell outside `[lo, hi]` (including the
`K`-stack and the `K`-interpretation `π`).

## Main definitions

* `SymProg Γ`: bundled finite-state pure-symbolic Turing machine with `nop`, `write`, `move`,
  `scanR`, `scanL`, `seq`, `ite`, `while`, `switch`, and `writeList`.
* `SymProg.toMCProg`: embedding into `MCProg K bo`.
* `symEraseR`, `symEraseL`, `symCmpUnaryLtDom`: reusable Section-3 symbolic tape routines.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-- A bundled finite-state pure-symbolic Turing machine over alphabet `Γ`. -/
structure SymProg (Γ : Type) : Type 1 where
  /-- Finite state type. -/
  S : Type
  /-- Finiteness of states. -/
  [instFin : Fintype S]
  /-- Decidable equality on states. -/
  [instDec : DecidableEq S]
  /-- Underlying `SymTM`. -/
  tm : SymTM Γ S

namespace SymProg

variable {Γ : Type}

instance instFintypeS (P : SymProg Γ) : Fintype P.S := P.instFin
instance instDecidableEqS (P : SymProg Γ) : DecidableEq P.S := P.instDec

/-- Big-step execution predicate of a `SymProg Γ` within tape band `[lo, hi]`. -/
def Runs (P : SymProg Γ) (A : ℤ → Γ) (h : ℤ) (AFin : ℤ → Γ) (hFin lo hi : ℤ)
    (t : ℕ) : Prop :=
  P.tm.Eval lo hi P.tm.entry A h AFin hFin t

theorem Runs.mono_band {P : SymProg Γ} {A AFin : ℤ → Γ} {h hFin lo hi lo' hi' : ℤ} {t : ℕ}
    (hr : P.Runs A h AFin hFin lo hi t) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    P.Runs A h AFin hFin lo' hi' t :=
  SymTM.Eval.mono_band hr hlo hhi

private theorem eval_congr_tape {S : Type} [Fintype S] [DecidableEq S] {M : SymTM Γ S}
    {lo hi : ℤ} {s : Option S} {A A' AFin : ℤ → Γ} {h hFin : ℤ} {t : ℕ}
    (he : M.Eval lo hi s A h AFin hFin t)
    (hag : ∀ i : ℤ, lo ≤ i → i ≤ hi → A' i = A i) :
    M.Eval lo hi s A' h (fun i => if lo ≤ i ∧ i ≤ hi then AFin i else A' i) hFin t := by
  classical
  induction he generalizing A' with
  | exit A h h1 h2 =>
    have hEq : (fun i => if lo ≤ i ∧ i ≤ hi then A i else A' i) = A' := by
      funext i; split_ifs with hi'
      · exact (hag i hi'.1 hi'.2).symm
      · rfl
    rw [hEq]
    exact .exit A' h h1 h2
  | @step s A AFin h hFin t h1 h2 _ ih =>
    have hAh : A' h = A h := hag h h1 h2
    refine .step h1 h2 ?_
    rw [hAh]
    have hrec := ih (A' := Function.update A' h (M.delta s (A h)).2.1) (fun i hi1 hi2 => by
      by_cases hih : i = h
      · subst hih; simp
      · rw [Function.update_of_ne hih, Function.update_of_ne hih]; exact hag i hi1 hi2)
    have hFinEq :
        (fun i => if lo ≤ i ∧ i ≤ hi then AFin i
          else Function.update A' h (M.delta s (A h)).2.1 i) =
        (fun i => if lo ≤ i ∧ i ≤ hi then AFin i else A' i) := by
      funext i; split_ifs with hi'
      · rfl
      · exact Function.update_of_ne (fun hih => hi' (by subst hih; exact ⟨h1, h2⟩)) _ _
    rwa [hFinEq] at hrec

/-- Locality: if `A'` agrees with `A` on `[lo, hi]`, a `SymProg.Runs` transfers to `A'`. -/
theorem Runs.congr_tape {P : SymProg Γ} {A A' AFin : ℤ → Γ} {h hFin lo hi : ℤ} {t : ℕ}
    (hr : P.Runs A h AFin hFin lo hi t) (hag : ∀ i : ℤ, lo ≤ i → i ≤ hi → A' i = A i) :
    P.Runs A' h (fun i => if lo ≤ i ∧ i ≤ hi then AFin i else A' i) hFin lo hi t :=
  eval_congr_tape hr hag

/-- No-op symbolic program (0 steps). -/
def nop : SymProg Γ :=
  ⟨PEmpty, ⟨none, fun s _ => PEmpty.elim s⟩⟩

theorem runs_nop (A : ℤ → Γ) (h : ℤ) : (nop (Γ := Γ)).Runs A h A h h h 0 :=
  .exit A h (le_refl h) (le_refl h)

/-- Write `g` at the head and shift by `sh` (1 step). -/
def write (g : Γ) (sh : KTMShift) : SymProg Γ :=
  ⟨Unit, ⟨some (), fun _ _ => (none, g, sh)⟩⟩

theorem runs_write (g : Γ) (sh : KTMShift) (A : ℤ → Γ) (h : ℤ) :
    (write g sh).Runs A h (Function.update A h g) (h + sh.delta)
      (min h (h + sh.delta)) (max h (h + sh.delta)) 1 :=
  .step (min_le_left _ _) (le_max_left _ _)
    (.exit _ _ (min_le_right _ _) (le_max_right _ _))

/-- Leave the current cell unchanged and shift by `sh` (1 step). -/
def move (sh : KTMShift) : SymProg Γ :=
  ⟨Unit, ⟨some (), fun _ g => (none, g, sh)⟩⟩

theorem runs_move (sh : KTMShift) (A : ℤ → Γ) (h : ℤ) :
    (move (Γ := Γ) sh).Runs A h A (h + sh.delta)
      (min h (h + sh.delta)) (max h (h + sh.delta)) 1 := by
  refine .step (min_le_left _ _) (le_max_left _ _) ?_
  dsimp only [move]
  rw [Function.update_eq_self]
  exact .exit A (h + sh.delta) (min_le_right _ _) (le_max_right _ _)

/-- Scan right (`+1`, i.e., `KTMShift.left`) until `p` holds on the scanned cell (`d + 1` steps). -/
def scanR (p : Γ → Bool) : SymProg Γ :=
  ⟨Unit, ⟨some (), fun _ g => if p g then (none, g, .stay) else (some (), g, .left)⟩⟩

theorem runs_scanR (p : Γ → Bool) (A : ℤ → Γ) (h : ℤ) (d : ℕ)
    (hmiss : ∀ k : ℕ, k < d → p (A (h + (k : ℤ))) = false)
    (hhit : p (A (h + (d : ℤ))) = true) :
    (scanR p).Runs A h A (h + (d : ℤ)) h (h + (d : ℤ)) (d + 1) := by
  induction d generalizing h with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hhit ⊢
    refine .step (le_refl h) (le_refl h) ?_
    simp only [scanR, hhit, ↓reduceIte, Function.update_eq_self, KTMShift.delta_stay, add_zero]
    exact .exit A h (le_refl h) (le_refl h)
  | succ d ih =>
    have hm0 : p (A h) = false := by simpa using hmiss 0 (Nat.succ_pos d)
    refine .step (le_refl h) (by omega) ?_
    simp only [scanR, hm0, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self,
      KTMShift.delta_left]
    have hrec := ih (h + 1)
      (fun k hk => by
        have heq : h + 1 + (k : ℤ) = h + ((k + 1 : ℕ) : ℤ) := by omega
        rw [heq]; exact hmiss (k + 1) (Nat.succ_lt_succ hk))
      (by
        have heq : h + 1 + (d : ℤ) = h + ((d + 1 : ℕ) : ℤ) := by omega
        rw [heq]; exact hhit)
    have hpos : h + 1 + (d : ℤ) = h + ((d + 1 : ℕ) : ℤ) := by omega
    rw [hpos] at hrec
    exact hrec.mono_band (by omega) (le_refl _)

/-- Scan left (`-1`, i.e., `KTMShift.right`) until `p` holds on the scanned cell (`d + 1` steps). -/
def scanL (p : Γ → Bool) : SymProg Γ :=
  ⟨Unit, ⟨some (), fun _ g => if p g then (none, g, .stay) else (some (), g, .right)⟩⟩

theorem runs_scanL (p : Γ → Bool) (A : ℤ → Γ) (h : ℤ) (d : ℕ)
    (hmiss : ∀ k : ℕ, k < d → p (A (h - (k : ℤ))) = false)
    (hhit : p (A (h - (d : ℤ))) = true) :
    (scanL p).Runs A h A (h - (d : ℤ)) (h - (d : ℤ)) h (d + 1) := by
  induction d generalizing h with
  | zero =>
    simp only [Nat.cast_zero, sub_zero] at hhit ⊢
    refine .step (le_refl h) (le_refl h) ?_
    simp only [scanL, hhit, ↓reduceIte, Function.update_eq_self, KTMShift.delta_stay, add_zero]
    exact .exit A h (le_refl h) (le_refl h)
  | succ d ih =>
    have hm0 : p (A h) = false := by simpa using hmiss 0 (Nat.succ_pos d)
    refine .step (by omega) (le_refl h) ?_
    simp only [scanL, hm0, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self,
      KTMShift.delta_right]
    have hrec := ih (h - 1)
      (fun k hk => by
        have heq : h - 1 - (k : ℤ) = h - ((k + 1 : ℕ) : ℤ) := by omega
        rw [heq]; exact hmiss (k + 1) (Nat.succ_lt_succ hk))
      (by
        have heq : h - 1 - (d : ℤ) = h - ((d + 1 : ℕ) : ℤ) := by omega
        rw [heq]; exact hhit)
    have hpos : h - 1 - (d : ℤ) = h - ((d + 1 : ℕ) : ℤ) := by omega
    rw [hpos] at hrec
    have heq1 : h + -1 = h - 1 := by omega
    rw [heq1]
    exact hrec.mono_band (le_refl _) (by omega)

private def seqState {S₁ S₂ : Type} (e₂ : Option S₂) : Option S₁ → Option (S₁ ⊕ S₂)
  | some s => some (.inl s)
  | none => e₂.map Sum.inr

/-- Sequential composition `P₁ ; P₂`. -/
def seq (P₁ P₂ : SymProg Γ) : SymProg Γ :=
  ⟨P₁.S ⊕ P₂.S,
   ⟨seqState P₂.tm.entry P₁.tm.entry,
    fun s g =>
      match s with
      | .inl s₁ =>
        let r := P₁.tm.delta s₁ g
        (seqState P₂.tm.entry r.1, r.2.1, r.2.2)
      | .inr s₂ =>
        let r := P₂.tm.delta s₂ g
        (r.1.map Sum.inr, r.2.1, r.2.2)⟩⟩

private theorem eval_seq_right (P₁ P₂ : SymProg Γ) {lo hi : ℤ} {s₂ : Option P₂.S}
    {A AFin : ℤ → Γ} {h hFin : ℤ} {t : ℕ}
    (he : P₂.tm.Eval lo hi s₂ A h AFin hFin t) :
    (P₁.seq P₂).tm.Eval lo hi (s₂.map Sum.inr) A h AFin hFin t := by
  induction he with
  | exit A h h1 h2 => exact .exit A h h1 h2
  | step h1 h2 _ ih => exact .step h1 h2 ih

private theorem eval_seq_left (P₁ P₂ : SymProg Γ) {lo hi : ℤ} {s₁ : Option P₁.S}
    {A AMid AFin : ℤ → Γ} {h hMid hFin : ℤ} {t₁ t₂ : ℕ}
    (he₁ : P₁.tm.Eval lo hi s₁ A h AMid hMid t₁)
    (he₂ : P₂.tm.Eval lo hi P₂.tm.entry AMid hMid AFin hFin t₂) :
    (P₁.seq P₂).tm.Eval lo hi (seqState P₂.tm.entry s₁) A h AFin hFin (t₁ + t₂) := by
  revert he₂
  induction he₁ with
  | exit A h _ _ =>
    intro he₂
    rw [Nat.zero_add]
    exact eval_seq_right P₁ P₂ he₂
  | @step s A AMid h hMid t₁ h1 h2 _ ih =>
    intro he₂
    have ht : t₁ + 1 + t₂ = (t₁ + t₂) + 1 := by omega
    rw [ht]
    exact SymTM.Eval.step h1 h2 (ih he₂)

theorem Runs.seq {P₁ P₂ : SymProg Γ} {A AMid AFin : ℤ → Γ}
    {h hMid hFin lo hi : ℤ} {t₁ t₂ : ℕ}
    (hr₁ : P₁.Runs A h AMid hMid lo hi t₁)
    (hr₂ : P₂.Runs AMid hMid AFin hFin lo hi t₂) :
    (P₁.seq P₂).Runs A h AFin hFin lo hi (t₁ + t₂) :=
  eval_seq_left P₁ P₂ hr₁ hr₂

/-- Conditional branch on the current tape cell (`t + 1` steps). -/
def ite (p : Γ → Bool) (P₁ P₂ : SymProg Γ) : SymProg Γ :=
  ⟨Unit ⊕ P₁.S ⊕ P₂.S,
   ⟨some (.inl ()),
    fun s g =>
      match s with
      | .inl () =>
        let next := if p g then P₁.tm.entry.map (Sum.inr ∘ Sum.inl)
          else P₂.tm.entry.map (Sum.inr ∘ Sum.inr)
        (next, g, .stay)
      | .inr (.inl s₁) =>
        let r := P₁.tm.delta s₁ g
        (r.1.map (Sum.inr ∘ Sum.inl), r.2.1, r.2.2)
      | .inr (.inr s₂) =>
        let r := P₂.tm.delta s₂ g
        (r.1.map (Sum.inr ∘ Sum.inr), r.2.1, r.2.2)⟩⟩

private theorem eval_ite_left (p : Γ → Bool) (P₁ P₂ : SymProg Γ) {lo hi : ℤ}
    {s₁ : Option P₁.S} {A AFin : ℤ → Γ} {h hFin : ℤ} {t : ℕ}
    (he : P₁.tm.Eval lo hi s₁ A h AFin hFin t) :
    (ite p P₁ P₂).tm.Eval lo hi (s₁.map (Sum.inr ∘ Sum.inl)) A h AFin hFin t := by
  induction he with
  | exit A h h1 h2 => exact .exit A h h1 h2
  | step h1 h2 _ ih => exact .step h1 h2 ih

private theorem eval_ite_right (p : Γ → Bool) (P₁ P₂ : SymProg Γ) {lo hi : ℤ}
    {s₂ : Option P₂.S} {A AFin : ℤ → Γ} {h hFin : ℤ} {t : ℕ}
    (he : P₂.tm.Eval lo hi s₂ A h AFin hFin t) :
    (ite p P₁ P₂).tm.Eval lo hi (s₂.map (Sum.inr ∘ Sum.inr)) A h AFin hFin t := by
  induction he with
  | exit A h h1 h2 => exact .exit A h h1 h2
  | step h1 h2 _ ih => exact .step h1 h2 ih

theorem runs_ite_true (p : Γ → Bool) (P₁ P₂ : SymProg Γ) {A AFin : ℤ → Γ}
    {h hFin lo hi : ℤ} {t : ℕ} (hp : p (A h) = true) (hr : P₁.Runs A h AFin hFin lo hi t) :
    (ite p P₁ P₂).Runs A h AFin hFin (min lo h) (max hi h) (t + 1) := by
  refine .step (min_le_right _ _) (le_max_right _ _) ?_
  simp only [ite, hp, ↓reduceIte, Function.update_eq_self, KTMShift.delta_stay, add_zero]
  exact (eval_ite_left p P₁ P₂ hr).mono_band (min_le_left _ _) (le_max_left _ _)

theorem runs_ite_false (p : Γ → Bool) (P₁ P₂ : SymProg Γ) {A AFin : ℤ → Γ}
    {h hFin lo hi : ℤ} {t : ℕ} (hp : p (A h) = false) (hr : P₂.Runs A h AFin hFin lo hi t) :
    (ite p P₁ P₂).Runs A h AFin hFin (min lo h) (max hi h) (t + 1) := by
  refine .step (min_le_right _ _) (le_max_right _ _) ?_
  simp only [ite, hp, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self,
    KTMShift.delta_stay, add_zero]
  exact (eval_ite_right p P₁ P₂ hr).mono_band (min_le_left _ _) (le_max_left _ _)

private def loopState {Sb : Type} : Option Sb → Option (Unit ⊕ Sb)
  | some s => some (.inr s)
  | none => some (.inl ())

/-- While loop testing `p` on the current cell before executing `body`. -/
def loop (p : Γ → Bool) (body : SymProg Γ) : SymProg Γ :=
  ⟨Unit ⊕ body.S,
   ⟨some (.inl ()),
    fun s g =>
      match s with
      | .inl () => (if p g then loopState body.tm.entry else none, g, .stay)
      | .inr sb =>
        let r := body.tm.delta sb g
        (loopState r.1, r.2.1, r.2.2)⟩⟩

private theorem eval_loop_body (p : Γ → Bool) (body : SymProg Γ) {lo hi : ℤ}
    {sb : Option body.S} {A AMid AFin : ℤ → Γ} {h hMid hFin : ℤ} {t₁ t₂ : ℕ}
    (hb : body.tm.Eval lo hi sb A h AMid hMid t₁)
    (hrest : (loop p body).tm.Eval lo hi (some (.inl ())) AMid hMid AFin hFin t₂) :
    (loop p body).tm.Eval lo hi (loopState sb) A h AFin hFin (t₁ + t₂) := by
  revert hrest
  induction hb with
  | exit A h _ _ =>
    intro hrest
    rw [Nat.zero_add]
    exact hrest
  | @step s A AMid h hMid t₁ h1 h2 _ ih =>
    intro hrest
    have ht : t₁ + 1 + t₂ = (t₁ + t₂) + 1 := by omega
    rw [ht]
    exact SymTM.Eval.step h1 h2 (ih hrest)

theorem runs_loop_stop (p : Γ → Bool) (body : SymProg Γ) (A : ℤ → Γ) (h : ℤ)
    (hp : p (A h) = false) : (loop p body).Runs A h A h h h 1 := by
  refine .step (le_refl h) (le_refl h) ?_
  simp only [loop, hp, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self,
    KTMShift.delta_stay, add_zero]
  exact .exit A h (le_refl h) (le_refl h)

theorem runs_loop_step (p : Γ → Bool) (body : SymProg Γ) {A AMid AFin : ℤ → Γ}
    {h hMid hFin lo hi : ℤ} {t₁ t₂ : ℕ} (hp : p (A h) = true)
    (hb : body.Runs A h AMid hMid lo hi t₁)
    (hrest : (loop p body).Runs AMid hMid AFin hFin lo hi t₂) :
    (loop p body).Runs A h AFin hFin (min lo h) (max hi h) (t₁ + t₂ + 1) := by
  refine .step (min_le_right _ _) (le_max_right _ _) ?_
  simp only [loop, hp, ↓reduceIte, Function.update_eq_self, KTMShift.delta_stay, add_zero]
  exact (eval_loop_body p body hb hrest).mono_band (min_le_left _ _) (le_max_left _ _)

/-- Finite multi-way dispatch on `tag (A h)` (`t + 1` steps). -/
def switch {ι : Type} [Fintype ι] [DecidableEq ι] (tag : Γ → ι) (cases : ι → SymProg Γ) :
    SymProg Γ :=
  ⟨Unit ⊕ (Σ i : ι, (cases i).S),
   ⟨some (.inl ()),
    fun s g =>
      match s with
      | .inl () =>
        let i := tag g
        ((cases i).tm.entry.map (fun si => Sum.inr ⟨i, si⟩), g, .stay)
      | .inr ⟨i, si⟩ =>
        let r := (cases i).tm.delta si g
        (r.1.map (fun si' => Sum.inr ⟨i, si'⟩), r.2.1, r.2.2)⟩⟩

private theorem eval_switch_branch {ι : Type} [Fintype ι] [DecidableEq ι]
    (tag : Γ → ι) (cases : ι → SymProg Γ) (i : ι) {lo hi : ℤ}
    {si : Option (cases i).S} {A AFin : ℤ → Γ} {h hFin : ℤ} {t : ℕ}
    (he : (cases i).tm.Eval lo hi si A h AFin hFin t) :
    (switch tag cases).tm.Eval lo hi (si.map (fun s => Sum.inr ⟨i, s⟩)) A h AFin hFin t := by
  induction he with
  | exit A h h1 h2 => exact .exit A h h1 h2
  | step h1 h2 _ ih => exact .step h1 h2 ih

theorem runs_switch {ι : Type} [Fintype ι] [DecidableEq ι]
    (tag : Γ → ι) (cases : ι → SymProg Γ) {A AFin : ℤ → Γ}
    {h hFin lo hi : ℤ} {t : ℕ}
    (hr : (cases (tag (A h))).Runs A h AFin hFin lo hi t) :
    (switch tag cases).Runs A h AFin hFin (min lo h) (max hi h) (t + 1) := by
  refine .step (min_le_right _ _) (le_max_right _ _) ?_
  simp only [switch, Function.update_eq_self, KTMShift.delta_stay, add_zero]
  exact (eval_switch_branch tag cases (tag (A h)) hr).mono_band
    (min_le_left _ _) (le_max_left _ _)

/-- Write a constant list `l` left-to-right starting at the head, landing at `h + l.length`. -/
def writeList : List Γ → SymProg Γ
  | [] => nop
  | g :: gs => (write g .left).seq (writeList gs)

theorem runs_writeList (l : List Γ) (A : ℤ → Γ) (h : ℤ) :
    (writeList l).Runs A h (tapePatch A h l) (h + (l.length : ℤ)) h (h + (l.length : ℤ))
      l.length := by
  induction l generalizing A h with
  | nil =>
    simp only [writeList, tapePatch_nil, List.length_nil, Nat.cast_zero, add_zero]
    exact runs_nop A h
  | cons g gs ih =>
    simp only [writeList, tapePatch_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := runs_write g .left A h
    simp only [KTMShift.delta_left] at h1
    have h2 := ih (Function.update A h g) (h + 1)
    have hpos : h + 1 + (gs.length : ℤ) = h + ((gs.length : ℤ) + 1) := by omega
    rw [hpos] at h2
    have hcomb := (h1.mono_band (lo' := h) (hi' := h + ((gs.length : ℤ) + 1))
      (by omega) (by omega)).seq
      (h2.mono_band (lo' := h) (hi' := h + ((gs.length : ℤ) + 1)) (by omega) (by omega))
    simpa only [Nat.add_comm 1 gs.length] using hcomb

/-- Embed any `SymProg MCAlpha` into `MCProg K bo`. -/
def toMCProg {K : Type u} [Semiring K] {bo : BranchOrder K} (P : SymProg MCAlpha) : MCProg K bo :=
  P.tm.toFlowProg .rZero

/-- Lift any `SymProg.Runs` on `MCAlpha` to `FlowProg.Runs` on `P.toMCProg`, preserving all
registers and every tape cell outside `[lo, hi]`. -/
theorem runs_toMCProg {K : Type u} [Semiring K] {bo : BranchOrder K} (P : SymProg MCAlpha)
    {A AFin : ℤ → MCAlpha} {h hFin lo hi : ℤ} {t : ℕ}
    (hr : P.Runs A h AFin hFin lo hi t) (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K)
    (hag : ∀ i : ℤ, lo ≤ i → i ≤ hi → T i = .inl (A i)) :
    (P.toMCProg (K := K) (bo := bo)).Runs regs T h regs
      (fun i => if lo ≤ i ∧ i ≤ hi then .inl (AFin i) else T i) hFin lo hi t :=
  SymTM.runs_toFlowProg (K := K) (bo := bo) (blank := MCAlpha.blank) MCReg.rZero P.tm hr regs T hag

/-- Lift `SymProg.Runs` when the symbolic tape is unchanged (`AFin = A`). -/
theorem runs_toMCProg_unchanged {K : Type u} [Semiring K] {bo : BranchOrder K}
    (P : SymProg MCAlpha) {A : ℤ → MCAlpha} {h hFin lo hi : ℤ} {t : ℕ}
    (hr : P.Runs A h A hFin lo hi t) (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K)
    (hag : ∀ i : ℤ, lo ≤ i → i ≤ hi → T i = .inl (A i)) :
    (P.toMCProg (K := K) (bo := bo)).Runs regs T h regs T hFin lo hi t := by
  have hrun := runs_toMCProg (K := K) (bo := bo) P hr regs T hag
  have hTeq : (fun i => if lo ≤ i ∧ i ≤ hi then .inl (A i) else T i) = T := by
    funext i; split_ifs with hi'
    · exact (hag i hi'.1 hi'.2).symm
    · rfl
  rwa [hTeq] at hrun

/-- Lift `SymProg.Runs` when `AFin = tapePatch A p l` inside `[lo, hi]`. -/
theorem runs_toMCProg_patch {K : Type u} [Semiring K] {bo : BranchOrder K}
    (P : SymProg MCAlpha) {A : ℤ → MCAlpha} {p : ℤ} {l : List MCAlpha}
    {h hFin lo hi : ℤ} {t : ℕ}
    (hp1 : lo ≤ p) (hp2 : p + (l.length : ℤ) - 1 ≤ hi)
    (hr : P.Runs A h (tapePatch A p l) hFin lo hi t)
    (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K)
    (hag : ∀ i : ℤ, lo ≤ i → i ≤ hi → T i = .inl (A i)) :
    (P.toMCProg (K := K) (bo := bo)).Runs regs T h regs
      (tapePatch T p (l.map Sum.inl)) hFin lo hi t := by
  have hrun := runs_toMCProg (K := K) (bo := bo) P hr regs T hag
  have hTeq : (fun i => if lo ≤ i ∧ i ≤ hi then .inl (tapePatch A p l i) else T i) =
      tapePatch T p (l.map Sum.inl) := by
    funext i
    by_cases hmem : p ≤ i ∧ i < p + (l.length : ℤ)
    · have hin : lo ≤ i ∧ i ≤ hi := ⟨by omega, by omega⟩
      set k := (i - p).toNat
      have hk : k < l.length := by omega
      have hik : i = p + (k : ℤ) := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd hin h), hik, tapePatch_apply_of_mem A p l hk]
      have hk' : k < (l.map (Sum.inl (β := K))).length := by simp [hk]
      rw [tapePatch_apply_of_mem T p (l.map (Sum.inl (β := K))) hk', List.getElem_map]
    · have hout : i < p ∨ p + (l.length : ℤ) ≤ i := by omega
      rcases hout with hlt | hge
      · rw [tapePatch_apply_of_lt A p l hlt, tapePatch_apply_of_lt T p _ hlt]
        split_ifs with hi'
        · exact (hag i hi'.1 hi'.2).symm
        · rfl
      · rw [tapePatch_apply_of_ge A p l hge, tapePatch_apply_of_ge T p _ (by simpa using hge)]
        split_ifs with hi'
        · exact (hag i hi'.1 hi'.2).symm
        · rfl
  rwa [hTeq] at hrun

end SymProg

/-! ### Reusable `MCAlpha` Symbolic Predicates and Gadgets -/

/-- Decidable symbol-equality predicate on `MCAlpha`. -/
@[expose] def symEq (c g : MCAlpha) : Bool := decide (g = c)

theorem symEq_self (c : MCAlpha) : symEq c c = true := by simp [symEq]

theorem symEq_of_ne {c g : MCAlpha} (h : g ≠ c) : symEq c g = false := by simp [symEq, h]

@[simp] theorem symEq_eq_true (c g : MCAlpha) : symEq c g = true ↔ g = c := by simp [symEq]

@[simp] theorem symEq_eq_false (c g : MCAlpha) : symEq c g = false ↔ g ≠ c := by simp [symEq]

theorem symEq_decide (c g : MCAlpha) : symEq c g = decide (g = c) := rfl

/-- Overwrite cells rightward with `.blank` until `stop` holds (`2 * d + 1` steps). -/
def symEraseR (stop : MCAlpha → Bool) : SymProg MCAlpha :=
  SymProg.loop (fun g => !stop g) (SymProg.write MCAlpha.blank .left)

theorem runs_symEraseR (stop : MCAlpha → Bool) (A : ℤ → MCAlpha) (h : ℤ) (d : ℕ)
    (hmiss : ∀ k : ℕ, k < d → stop (A (h + (k : ℤ))) = false)
    (hhit : stop (A (h + (d : ℤ))) = true) :
    (symEraseR stop).Runs A h
      (tapePatch A h (List.replicate d MCAlpha.blank)) (h + (d : ℤ)) h (h + (d : ℤ))
      (2 * d + 1) := by
  induction d generalizing A h with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hhit
    simp only [Nat.cast_zero, add_zero, List.replicate_zero, tapePatch_nil, mul_zero, zero_add]
    exact SymProg.runs_loop_stop _ _ A h (by simp [hhit])
  | succ d ih =>
    have hm0 : stop (A h) = false := by simpa using hmiss 0 (Nat.succ_pos d)
    have hw := SymProg.runs_write MCAlpha.blank .left A h
    simp only [KTMShift.delta_left] at hw
    set A1 := Function.update A h MCAlpha.blank
    have hrec := ih A1 (h + 1)
      (fun k hk => by
        dsimp only [A1]; rw [Function.update_of_ne (by omega)]
        have heq : h + 1 + (k : ℤ) = h + ((k + 1 : ℕ) : ℤ) := by omega
        rw [heq]; exact hmiss (k + 1) (Nat.succ_lt_succ hk))
      (by
        dsimp only [A1]; rw [Function.update_of_ne (by omega)]
        have heq : h + 1 + (d : ℤ) = h + ((d + 1 : ℕ) : ℤ) := by omega
        rw [heq]; exact hhit)
    have hpos : h + 1 + (d : ℤ) = h + ((d + 1 : ℕ) : ℤ) := by omega
    rw [hpos] at hrec
    have hpatch : tapePatch A1 (h + 1) (List.replicate d MCAlpha.blank) =
        tapePatch A h (List.replicate (d + 1) MCAlpha.blank) := by
      simp [List.replicate_succ, tapePatch_cons, A1]
    rw [hpatch] at hrec
    have hcomb := SymProg.runs_loop_step (fun g => !stop g) _
      (by simp [hm0])
      (hw.mono_band (lo' := h) (hi' := h + ((d + 1 : ℕ) : ℤ)) (by omega) (by omega))
      (hrec.mono_band (lo' := h) (hi' := h + ((d + 1 : ℕ) : ℤ)) (by omega) (by omega))
    have ht : 1 + (2 * d + 1) + 1 = 2 * (d + 1) + 1 := by omega
    rw [ht] at hcomb
    exact hcomb.mono_band (by omega) (by omega)

/-- Overwrite cells leftward with `.blank` until `stop` holds (`2 * d + 1` steps). -/
def symEraseL (stop : MCAlpha → Bool) : SymProg MCAlpha :=
  SymProg.loop (fun g => !stop g) (SymProg.write MCAlpha.blank .right)

theorem runs_symEraseL (stop : MCAlpha → Bool) (A : ℤ → MCAlpha) (h : ℤ) (d : ℕ)
    (hmiss : ∀ k : ℕ, k < d → stop (A (h - (k : ℤ))) = false)
    (hhit : stop (A (h - (d : ℤ))) = true) :
    (symEraseL stop).Runs A h
      (tapePatch A (h - (d : ℤ) + 1) (List.replicate d MCAlpha.blank))
      (h - (d : ℤ)) (h - (d : ℤ)) h (2 * d + 1) := by
  induction d generalizing A h with
  | zero =>
    simp only [Nat.cast_zero, sub_zero] at hhit
    simp only [Nat.cast_zero, sub_zero, List.replicate_zero, tapePatch_nil, mul_zero, zero_add]
    exact SymProg.runs_loop_stop _ _ A h (by simp [hhit])
  | succ d ih =>
    have hm0 : stop (A h) = false := by simpa using hmiss 0 (Nat.succ_pos d)
    have hw := SymProg.runs_write MCAlpha.blank .right A h
    simp only [KTMShift.delta_right] at hw
    have hh1 : h + -1 = h - 1 := by omega
    rw [hh1] at hw
    set A1 := Function.update A h MCAlpha.blank
    have hrec := ih A1 (h - 1)
      (fun k hk => by
        dsimp only [A1]; rw [Function.update_of_ne (by omega)]
        have heq : h - 1 - (k : ℤ) = h - ((k + 1 : ℕ) : ℤ) := by omega
        rw [heq]; exact hmiss (k + 1) (Nat.succ_lt_succ hk))
      (by
        dsimp only [A1]; rw [Function.update_of_ne (by omega)]
        have heq : h - 1 - (d : ℤ) = h - ((d + 1 : ℕ) : ℤ) := by omega
        rw [heq]; exact hhit)
    have hpos : h - 1 - (d : ℤ) = h - ((d + 1 : ℕ) : ℤ) := by omega
    rw [hpos] at hrec
    have hpatch : tapePatch A1 (h - ((d + 1 : ℕ) : ℤ) + 1) (List.replicate d MCAlpha.blank) =
        tapePatch A (h - ((d + 1 : ℕ) : ℤ) + 1) (List.replicate (d + 1) MCAlpha.blank) := by
      funext i
      by_cases hlt : i < h - ((d + 1 : ℕ) : ℤ) + 1
      · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        dsimp only [A1]; exact Function.update_of_ne (by omega) _ _
      · by_cases hge : h - ((d + 1 : ℕ) : ℤ) + 1 + ((d + 1 : ℕ) : ℤ) ≤ i
        · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
            tapePatch_apply_of_ge _ _ _ (by simp; omega)]
          dsimp only [A1]; exact Function.update_of_ne (by omega) _ _
        · by_cases hih : i = h
          · subst i
            rw [tapePatch_apply_of_ge _ _ _ (by simp; omega)]
            dsimp only [A1]; rw [Function.update_self]
            have heq : h = (h - ((d + 1 : ℕ) : ℤ) + 1) + (d : ℤ) := by omega
            have hmem := tapePatch_apply_of_mem A (h - ((d + 1 : ℕ) : ℤ) + 1)
              (List.replicate (d + 1) MCAlpha.blank) (k := d) (by simp)
            rw [← heq] at hmem; simpa using hmem.symm
          · set k := (i - (h - ((d + 1 : ℕ) : ℤ) + 1)).toNat
            have hk : i = (h - ((d + 1 : ℕ) : ℤ) + 1) + (k : ℤ) := by omega
            rw [hk, tapePatch_apply_of_mem _ _ _ (by simp; omega),
              tapePatch_apply_of_mem _ _ _ (by simp; omega)]
            simp
    rw [hpatch] at hrec
    have hcomb := SymProg.runs_loop_step (fun g => !stop g) _
      (by simp [hm0])
      (hw.mono_band (lo' := h - ((d + 1 : ℕ) : ℤ)) (hi' := h) (by omega) (by omega))
      (hrec.mono_band (lo' := h - ((d + 1 : ℕ) : ℤ)) (hi' := h) (by omega) (by omega))
    have ht : 1 + (2 * d + 1) + 1 = 2 * (d + 1) + 1 := by omega
    rw [ht] at hcomb
    exact hcomb.mono_band (by omega) (by omega)

/-- Compare the unary tally `uOne^a` starting at the head against the domain tally
`domStart, uOne^m, vocabStart` strictly to the left. On `a < m`, restores all temporary `.uMark`
cells to `.uOne` and lands at `h + a` (the cell right after `uOne^a`) with the tape intact. On
`a ≥ m`, writes `.flagErr` at the head and halts. -/
def symCmpUnaryLtDom : SymProg MCAlpha :=
  (SymProg.loop (symEq (.tok .uOne false))
    ((SymProg.write (.sym .copyMark) .right).seq <|
     (SymProg.scanL (symEq (.tok .domStart false))).seq <|
     (SymProg.move .left).seq <|
     (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).seq <|
     SymProg.ite (symEq (.tok .uOne false))
       ((SymProg.write (.sym .uMark) .left).seq <|
        (SymProg.scanR (symEq (.sym .copyMark))).seq <|
        SymProg.write (.tok .uOne false) .left)
       (SymProg.write (.sym .flagErr) .stay))).seq <|
  SymProg.ite (symEq (.sym .flagErr))
    SymProg.nop
    (SymProg.switch id fun delim =>
      (SymProg.write (.sym .copyMark) .right).seq <|
      (SymProg.scanL (symEq (.tok .domStart false))).seq <|
      (SymProg.move .left).seq <|
      (SymProg.loop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)).seq <|
      SymProg.ite (symEq (.tok .uOne false))
        ((SymProg.scanR (symEq (.sym .copyMark))).seq <|
         SymProg.write delim .stay)
        (SymProg.write (.sym .flagErr) .stay))

theorem runs_symCmpUnaryLtDom (A : ℤ → MCAlpha) {domPos h : ℤ} {m a : ℕ}
    (hdom_lt : domPos + 1 + (m : ℤ) < h)
    (hdom : A domPos = .tok .domStart false)
    (hm : ∀ k : ℕ, k < m → A (domPos + 1 + (k : ℤ)) = .tok .uOne false)
    (hafterM : A (domPos + 1 + (m : ℤ)) ≠ .tok .uOne false)
    (ha : ∀ k : ℕ, k < a → A (h + (k : ℤ)) = .tok .uOne false)
    (hafterA : A (h + (a : ℤ)) ≠ .tok .uOne false)
    (hclean : ∀ i : ℤ, domPos < i → i ≤ h + (a : ℤ) →
      (i < h + (a : ℤ) → A i ≠ .tok .domStart false) ∧
      A i ≠ .sym .uMark ∧ A i ≠ .sym .copyMark ∧ A i ≠ .sym .flagErr) :
    let D := (h + (a : ℤ) - domPos).toNat
    ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (t : ℕ),
      t ≤ (min a m + 2) * (3 * D + 14) ∧
      symCmpUnaryLtDom.Runs A h AFin hFin domPos (h + (a : ℤ)) t ∧
      ((a < m ∧ AFin = A ∧ hFin = h + (a : ℤ)) ∨
       (m ≤ a ∧ domPos ≤ hFin ∧ hFin ≤ h + (a : ℤ) ∧ AFin hFin = .sym .flagErr)) := by
  dsimp only
  set D := (h + (a : ℤ) - domPos).toNat
  have hD_ge : (h + (a : ℤ) - domPos) = (D : ℤ) := by omega
  let mkA (j : ℕ) : ℤ → MCAlpha :=
    tapePatch A (domPos + 1) (List.replicate j (.sym .uMark))
  have hLoop : ∀ (rem : ℕ) (hrem : rem ≤ a),
      a - rem ≤ m →
      ∃ (ALoop : ℤ → MCAlpha) (hLoop : ℤ) (tL : ℕ),
        tL ≤ (min rem (m - (a - rem)) + 1) * (3 * D + 10) ∧
        (SymProg.loop (symEq (.tok .uOne false))
          ((SymProg.write (.sym .copyMark) .right).seq <|
           (SymProg.scanL (symEq (.tok .domStart false))).seq <|
           (SymProg.move .left).seq <|
           (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).seq <|
           SymProg.ite (symEq (.tok .uOne false))
             ((SymProg.write (.sym .uMark) .left).seq <|
              (SymProg.scanR (symEq (.sym .copyMark))).seq <|
              SymProg.write (.tok .uOne false) .left)
             (SymProg.write (.sym .flagErr) .stay))).Runs
          (mkA (a - rem)) (h + ((a - rem : ℕ) : ℤ)) ALoop hLoop domPos (h + (a : ℤ)) tL ∧
        ((a ≤ m ∧ ALoop = mkA a ∧ hLoop = h + (a : ℤ)) ∨
         (m < a ∧ domPos ≤ hLoop ∧ hLoop ≤ h + (a : ℤ) ∧
           ALoop hLoop = .sym .flagErr)) := by
    intro rem
    induction rem with
    | zero =>
      intro _ hjm
      simp only [Nat.sub_zero] at hjm ⊢
      have hcell : mkA a (h + (a : ℤ)) = A (h + (a : ℤ)) :=
        tapePatch_apply_of_ge A (domPos + 1) _ (by simp; omega)
      refine ⟨mkA a, h + (a : ℤ), 1, by simp, ?_, Or.inl ⟨hjm, rfl, rfl⟩⟩
      exact (SymProg.runs_loop_stop (symEq (.tok .uOne false)) _
        (mkA a) (h + (a : ℤ)) (by rw [hcell]; exact symEq_of_ne hafterA)).mono_band
        (by omega) (by omega)
    | succ rem ih =>
      intro hrem hjm
      set j := a - (rem + 1)
      have hj_lt : j < a := by omega
      have hj1 : a - rem = j + 1 := by omega
      have hcell : mkA j (h + (j : ℤ)) = .tok .uOne false := by
        dsimp only [mkA]; rw [tapePatch_apply_of_ge _ _ _ (by simp; omega)]; exact ha j hj_lt
      set A1 := Function.update (mkA j) (h + (j : ℤ)) (.sym .copyMark)
      have hs1 : (SymProg.write (.sym .copyMark) .right).Runs (mkA j) (h + (j : ℤ))
          A1 (h + (j : ℤ) - 1) domPos (h + (a : ℤ)) 1 := by
        have hw := SymProg.runs_write (.sym .copyMark) .right (mkA j) (h + (j : ℤ))
        simp only [KTMShift.delta_right] at hw
        have heq : h + (j : ℤ) + -1 = h + (j : ℤ) - 1 := by omega
        rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
      set dL := (h + (j : ℤ) - 1 - domPos).toNat
      have hdL : h + (j : ℤ) - 1 - (dL : ℤ) = domPos := by omega
      have hs2 : (SymProg.scanL (symEq (.tok .domStart false))).Runs A1 (h + (j : ℤ) - 1)
          A1 domPos domPos (h + (a : ℤ)) (dL + 1) := by
        have hsc := SymProg.runs_scanL (symEq (.tok .domStart false)) A1 (h + (j : ℤ) - 1) dL
          (fun k hk => by
            dsimp only [A1, mkA]; rw [Function.update_of_ne (by omega)]
            set i := h + (j : ℤ) - 1 - (k : ℤ)
            by_cases hlt : i < domPos + 1 + (j : ℤ)
            · set q := (i - (domPos + 1)).toNat
              have hq : i = domPos + 1 + (q : ℤ) := by omega
              rw [hq, tapePatch_apply_of_mem _ _ _ (by simp; omega)]; simp [symEq]
            · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega)]
              exact symEq_of_ne ((hclean i (by omega) (by omega)).1 (by omega)))
          (by rw [hdL]; dsimp only [A1, mkA]
              rw [Function.update_of_ne (by omega), tapePatch_apply_of_lt _ _ _ (by omega), hdom]
              simp)
        rw [hdL] at hsc; exact hsc.mono_band (by omega) (by omega)
      have hs3 : (SymProg.move .left).Runs A1 domPos A1 (domPos + 1) domPos (h + (a : ℤ)) 1 := by
        have hm' := SymProg.runs_move .left A1 domPos
        simp only [KTMShift.delta_left] at hm'; exact hm'.mono_band (by omega) (by omega)
      have hs4 : (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).Runs A1 (domPos + 1)
          A1 (domPos + 1 + (j : ℤ)) domPos (h + (a : ℤ)) (j + 1) := by
        have hsc := SymProg.runs_scanR (fun g => !symEq (.sym .uMark) g) A1 (domPos + 1) j
          (fun k hk => by
            dsimp only [A1, mkA]
            rw [Function.update_of_ne (by omega), tapePatch_apply_of_mem _ _ _ (by simp; omega)]
            simp)
          (by
            dsimp only [A1, mkA]
            rw [Function.update_of_ne (by omega), tapePatch_apply_of_ge _ _ _ (by simp)]
            have hne := (hclean (domPos + 1 + (j : ℤ)) (by omega) (by omega)).2.1
            simp [symEq_of_ne hne])
        exact hsc.mono_band (by omega) (by omega)
      by_cases hltm : j < m
      · have hcellD : A1 (domPos + 1 + (j : ℤ)) = .tok .uOne false := by
          dsimp only [A1, mkA]
          rw [Function.update_of_ne (by omega), tapePatch_apply_of_ge _ _ _ (by simp)]
          exact hm j hltm
        set A2 := Function.update A1 (domPos + 1 + (j : ℤ)) (.sym .uMark)
        have ht1 : (SymProg.write (.sym .uMark) .left).Runs A1 (domPos + 1 + (j : ℤ))
            A2 (domPos + 1 + (j : ℤ) + 1) domPos (h + (a : ℤ)) 1 := by
          have hw := SymProg.runs_write (.sym .uMark) .left A1 (domPos + 1 + (j : ℤ))
          simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
        set dR := (h + (j : ℤ) - (domPos + 1 + (j : ℤ) + 1)).toNat
        have hdR : domPos + 1 + (j : ℤ) + 1 + (dR : ℤ) = h + (j : ℤ) := by omega
        have ht2 : (SymProg.scanR (symEq (.sym .copyMark))).Runs A2 (domPos + 1 + (j : ℤ) + 1)
            A2 (h + (j : ℤ)) domPos (h + (a : ℤ)) (dR + 1) := by
          have hsc := SymProg.runs_scanR (symEq (.sym .copyMark)) A2 (domPos + 1 + (j : ℤ) + 1) dR
            (fun k hk => by
              dsimp only [A2, A1, mkA]
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                tapePatch_apply_of_ge _ _ _ (by simp; omega)]
              exact symEq_of_ne (hclean _ (by omega) (by omega)).2.2.1)
            (by rw [hdR]; dsimp only [A2, A1]
                rw [Function.update_of_ne (by omega), Function.update_self]; simp)
          rw [hdR] at hsc; exact hsc.mono_band (by omega) (by omega)
        have hA2upd : Function.update A2 (h + (j : ℤ)) (.tok .uOne false) = mkA (j + 1) := by
          funext i
          by_cases h1 : i = h + (j : ℤ)
          · subst h1; rw [Function.update_self]
            dsimp only [mkA]
            rw [tapePatch_apply_of_ge _ _ _ (by simp; omega)]; exact (ha j hj_lt).symm
          · rw [Function.update_of_ne h1]; dsimp only [A2]
            by_cases h2 : i = domPos + 1 + (j : ℤ)
            · subst h2; rw [Function.update_self]
              dsimp only [mkA]
              simpa using (tapePatch_apply_of_mem A (domPos + 1)
                (List.replicate (j + 1) (.sym .uMark)) (k := j) (by simp)).symm
            · rw [Function.update_of_ne h2]; dsimp only [A1]; rw [Function.update_of_ne h1]
              dsimp only [mkA]
              by_cases hlt : i < domPos + 1
              · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
              · by_cases hltj : i < domPos + 1 + (j : ℤ)
                · set q := (i - (domPos + 1)).toNat
                  have hq : i = domPos + 1 + (q : ℤ) := by omega
                  rw [hq, tapePatch_apply_of_mem _ _ _ (by simp; omega),
                    tapePatch_apply_of_mem _ _ _ (by simp; omega)]; simp
                · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                    tapePatch_apply_of_ge _ _ _ (by simp; omega)]
        have ht3 : (SymProg.write (.tok .uOne false) .left).Runs A2 (h + (j : ℤ))
            (mkA (j + 1)) (h + ((j + 1 : ℕ) : ℤ)) domPos (h + (a : ℤ)) 1 := by
          have hw := SymProg.runs_write (.tok .uOne false) .left A2 (h + (j : ℤ))
          simp only [KTMShift.delta_left, hA2upd] at hw
          have heq : h + (j : ℤ) + 1 = h + ((j + 1 : ℕ) : ℤ) := by omega
          rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
        have hIte := SymProg.runs_ite_true (symEq (.tok .uOne false)) _
          (SymProg.write (.sym .flagErr) .stay) (by rw [hcellD]; simp) (ht1.seq (ht2.seq ht3))
        have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hIte.mono_band (by omega) (by omega)))))
        obtain ⟨ALoop, hLoop, tR, htR, hRest, hres⟩ := ih (by omega) (by omega)
        rw [hj1] at hRest
        have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _
          (by rw [hcell]; simp) hbody hRest
        refine ⟨ALoop, hLoop, (1 + (dL + 1 + (1 + (j + 1 + (1 + (dR + 1 + 1) + 1))))) + tR + 1,
          ?_, hcomb.mono_band (by omega) (by omega), hres⟩
        have hdL_le : dL ≤ D := by omega
        have hdR_le : dR ≤ D := by omega
        have hj_le : j ≤ D := by omega
        have hminEq : min (rem + 1) (m - j) = min rem (m - (a - rem)) + 1 := by omega
        rw [hminEq]
        have hmul : (min rem (m - (a - rem)) + 1 + 1) * (3 * D + 10) =
            (min rem (m - (a - rem)) + 1) * (3 * D + 10) + (3 * D + 10) := by ring
        omega
      · have hjmEq : j = m := by omega
        have hcellD : A1 (domPos + 1 + (j : ℤ)) ≠ .tok .uOne false := by
          dsimp only [A1, mkA]
          rw [Function.update_of_ne (by omega), tapePatch_apply_of_ge _ _ _ (by simp), hjmEq]
          exact hafterM
        set AErr := Function.update A1 (domPos + 1 + (j : ℤ)) (.sym .flagErr)
        have hf1 := SymProg.runs_write (.sym .flagErr) .stay A1 (domPos + 1 + (j : ℤ))
        simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hf1
        have hIte := SymProg.runs_ite_false (symEq (.tok .uOne false))
          ((SymProg.write (.sym .uMark) .left).seq <|
           (SymProg.scanR (symEq (.sym .copyMark))).seq <|
           SymProg.write (.tok .uOne false) .left)
          (SymProg.write (.sym .flagErr) .stay) (symEq_of_ne hcellD) hf1
        have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hIte.mono_band (by omega) (by omega)))))
        have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _
          (by rw [hcell]; simp) hbody
          ((SymProg.runs_loop_stop (symEq (.tok .uOne false)) _ AErr (domPos + 1 + (j : ℤ))
            (by dsimp only [AErr]; rw [Function.update_self]; simp [symEq])).mono_band
            (lo' := domPos) (hi' := h + (a : ℤ)) (by omega) (by omega))
        refine ⟨AErr, domPos + 1 + (j : ℤ), (1 + (dL + 1 + (1 + (j + 1 + (1 + 1))))) + 1 + 1,
          ?_, hcomb.mono_band (by omega) (by omega),
          Or.inr ⟨by omega, by omega, by omega, Function.update_self _ _ _⟩⟩
        have hdL_le : dL ≤ D := by omega
        have hj_le : j ≤ D := by omega
        have hmin0 : min (rem + 1) (m - j) = 0 := by omega
        rw [hmin0]; omega
  obtain ⟨ALoop, hLoop, tL, htL, hL, hLres⟩ := hLoop a (le_refl a) (by simp)
  dsimp only [mkA] at hL
  simp only [Nat.sub_self, Nat.cast_zero, add_zero, Nat.sub_zero, List.replicate_zero,
    tapePatch_nil] at hL htL
  rcases hLres with ⟨ham, rfl, rfl⟩ | ⟨hma, hloE, hhiE, herr⟩
  · set delim := A (h + (a : ℤ))
    have hcellEnd : mkA a (h + (a : ℤ)) = delim :=
      tapePatch_apply_of_ge A (domPos + 1) _ (by simp; omega)
    have hneErr : delim ≠ .sym .flagErr := (hclean (h + (a : ℤ)) (by omega) (le_refl _)).2.2.2
    set B1 := Function.update (mkA a) (h + (a : ℤ)) (.sym .copyMark)
    have hb1 : (SymProg.write (.sym .copyMark) .right).Runs (mkA a) (h + (a : ℤ))
        B1 (h + (a : ℤ) - 1) domPos (h + (a : ℤ)) 1 := by
      have hw := SymProg.runs_write (.sym .copyMark) .right (mkA a) (h + (a : ℤ))
      simp only [KTMShift.delta_right] at hw
      have heq : h + (a : ℤ) + -1 = h + (a : ℤ) - 1 := by omega
      rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
    set dL := (h + (a : ℤ) - 1 - domPos).toNat
    have hdL : h + (a : ℤ) - 1 - (dL : ℤ) = domPos := by omega
    have hb2 : (SymProg.scanL (symEq (.tok .domStart false))).Runs B1 (h + (a : ℤ) - 1)
        B1 domPos domPos (h + (a : ℤ)) (dL + 1) := by
      have hsc := SymProg.runs_scanL (symEq (.tok .domStart false)) B1 (h + (a : ℤ) - 1) dL
        (fun k hk => by
          dsimp only [B1, mkA]; rw [Function.update_of_ne (by omega)]
          set i := h + (a : ℤ) - 1 - (k : ℤ)
          by_cases hlt : i < domPos + 1 + (a : ℤ)
          · set q := (i - (domPos + 1)).toNat
            have hq : i = domPos + 1 + (q : ℤ) := by omega
            rw [hq, tapePatch_apply_of_mem _ _ _ (by simp; omega)]; simp [symEq]
          · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega)]
            exact symEq_of_ne ((hclean i (by omega) (by omega)).1 (by omega)))
        (by rw [hdL]; dsimp only [B1, mkA]
            rw [Function.update_of_ne (by omega), tapePatch_apply_of_lt _ _ _ (by omega), hdom]
            simp)
      rw [hdL] at hsc; exact hsc.mono_band (by omega) (by omega)
    have hb3 : (SymProg.move .left).Runs B1 domPos B1 (domPos + 1) domPos (h + (a : ℤ)) 1 := by
      have hm' := SymProg.runs_move .left B1 domPos
      simp only [KTMShift.delta_left] at hm'; exact hm'.mono_band (by omega) (by omega)
    set BFin := Function.update A (h + (a : ℤ)) (.sym .copyMark)
    have hUnmark : ∀ (r : ℕ) (hr : r ≤ a),
        (SymProg.loop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)).Runs
          (tapePatch BFin (domPos + 1 + ((a - r : ℕ) : ℤ)) (List.replicate r (.sym .uMark)))
          (domPos + 1 + ((a - r : ℕ) : ℤ)) BFin (domPos + 1 + (a : ℤ)) domPos (h + (a : ℤ))
          (2 * r + 1) := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [Nat.sub_zero, List.replicate_zero, tapePatch_nil, mul_zero, zero_add]
        exact (SymProg.runs_loop_stop (symEq (.sym .uMark)) _ BFin (domPos + 1 + (a : ℤ))
          (by dsimp only [BFin]; rw [Function.update_of_ne (by omega)]
              exact symEq_of_ne (hclean _ (by omega) (by omega)).2.1)).mono_band
          (by omega) (by omega)
      | succ r ih =>
        intro hr
        set done := a - (r + 1)
        have hdone1 : a - r = done + 1 := by omega
        set Bcur := tapePatch BFin (domPos + 1 + (done : ℤ))
          (List.replicate (r + 1) (.sym .uMark))
        have hUpd : Function.update Bcur (domPos + 1 + (done : ℤ)) (.tok .uOne false) =
            tapePatch BFin (domPos + 1 + ((done + 1 : ℕ) : ℤ))
              (List.replicate r (.sym .uMark)) := by
          funext i; dsimp only [Bcur]
          by_cases h1 : i = domPos + 1 + (done : ℤ)
          · subst h1; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega)]
            dsimp only [BFin]; rw [Function.update_of_ne (by omega)]
            exact (hm done (by omega)).symm
          · rw [Function.update_of_ne h1]
            by_cases hlt : i < domPos + 1 + (done : ℤ)
            · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ (by omega)]
            · by_cases hltR : i < domPos + 1 + ((done + 1 : ℕ) : ℤ) + (r : ℤ)
              · set k := (i - (domPos + 1 + ((done + 1 : ℕ) : ℤ))).toNat
                have hk : i = domPos + 1 + ((done + 1 : ℕ) : ℤ) + (k : ℤ) := by omega
                have hk' : i = domPos + 1 + (done : ℤ) + ((k + 1 : ℕ) : ℤ) := by omega
                have hm1 := tapePatch_apply_of_mem BFin (domPos + 1 + (done : ℤ))
                  (List.replicate (r + 1) (.sym .uMark)) (k := k + 1) (by simp; omega)
                have hm2 := tapePatch_apply_of_mem BFin (domPos + 1 + ((done + 1 : ℕ) : ℤ))
                  (List.replicate r (.sym .uMark)) (k := k) (by simp; omega)
                rw [← hk'] at hm1; rw [← hk] at hm2; rw [hm1, hm2]; simp
              · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                  tapePatch_apply_of_ge _ _ _ (by simp; omega)]
        have hw := SymProg.runs_write (.tok .uOne false) .left Bcur (domPos + 1 + (done : ℤ))
        simp only [KTMShift.delta_left, hUpd] at hw
        have heq1 : domPos + 1 + (done : ℤ) + 1 =
            domPos + 1 + ((done + 1 : ℕ) : ℤ) := by omega
        rw [heq1] at hw
        have hRest := ih (by omega); rw [hdone1] at hRest
        have hcellM : Bcur (domPos + 1 + (done : ℤ)) = .sym .uMark := by
          dsimp only [Bcur]
          simpa using tapePatch_apply_of_mem BFin (domPos + 1 + (done : ℤ))
            (List.replicate (r + 1) (.sym .uMark)) (k := 0) (by simp)
        have hcomb := SymProg.runs_loop_step (symEq (.sym .uMark)) _
          (by rw [hcellM]; simp)
          (hw.mono_band (lo' := domPos) (hi' := h + (a : ℤ)) (by omega) (by omega)) hRest
        have ht : 1 + (2 * r + 1) + 1 = 2 * (r + 1) + 1 := by omega
        rw [ht] at hcomb; exact hcomb.mono_band (by omega) (by omega)
    have hb4 := hUnmark a (le_refl a)
    simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hb4
    have hB1eq : tapePatch BFin (domPos + 1) (List.replicate a (.sym .uMark)) = B1 := by
      funext i; dsimp only [B1, mkA, BFin]
      by_cases h1 : i = h + (a : ℤ)
      · subst h1; rw [tapePatch_apply_of_ge _ _ _ (by simp; omega), Function.update_self,
          Function.update_self]
      · rw [Function.update_of_ne h1]
        by_cases hlt : i < domPos + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
            Function.update_of_ne h1]
        · by_cases hlta : i < domPos + 1 + (a : ℤ)
          · set q := (i - (domPos + 1)).toNat
            have hq : i = domPos + 1 + (q : ℤ) := by omega
            rw [hq, tapePatch_apply_of_mem _ _ _ (by simp; omega),
              tapePatch_apply_of_mem _ _ _ (by simp; omega)]
          · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
              tapePatch_apply_of_ge _ _ _ (by simp; omega), Function.update_of_ne h1]
    rw [hB1eq] at hb4
    by_cases hlt : a < m
    · have hcellU : BFin (domPos + 1 + (a : ℤ)) = .tok .uOne false := by
        dsimp only [BFin]; rw [Function.update_of_ne (by omega)]; exact hm a hlt
      set dR := (h + (a : ℤ) - (domPos + 1 + (a : ℤ))).toNat
      have hdR : domPos + 1 + (a : ℤ) + (dR : ℤ) = h + (a : ℤ) := by omega
      have hb5a : (SymProg.scanR (symEq (.sym .copyMark))).Runs BFin (domPos + 1 + (a : ℤ))
          BFin (h + (a : ℤ)) domPos (h + (a : ℤ)) (dR + 1) := by
        have hsc := SymProg.runs_scanR (symEq (.sym .copyMark)) BFin (domPos + 1 + (a : ℤ)) dR
          (fun k hk => by
            dsimp only [BFin]; rw [Function.update_of_ne (by omega)]
            exact symEq_of_ne (hclean _ (by omega) (by omega)).2.2.1)
          (by rw [hdR]; dsimp only [BFin]; rw [Function.update_self]; simp)
        rw [hdR] at hsc; exact hsc.mono_band (by omega) (by omega)
      have hRestDelim : Function.update BFin (h + (a : ℤ)) delim = A := by
        funext i; dsimp only [BFin, delim]
        by_cases h1 : i = h + (a : ℤ)
        · subst h1; rw [Function.update_self]
        · rw [Function.update_of_ne h1, Function.update_of_ne h1]
      have hb5b : (SymProg.write delim .stay).Runs BFin (h + (a : ℤ)) A (h + (a : ℤ))
          domPos (h + (a : ℤ)) 1 := by
        have hw := SymProg.runs_write delim .stay BFin (h + (a : ℤ))
        simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hRestDelim] at hw
        exact hw.mono_band (by omega) (by omega)
      have hb5 := SymProg.runs_ite_true (symEq (.tok .uOne false)) _
        (SymProg.write (.sym .flagErr) .stay) (by rw [hcellU]; simp) (hb5a.seq hb5b)
      have hsw := SymProg.runs_switch id (fun d =>
        (SymProg.write (.sym .copyMark) .right).seq <|
        (SymProg.scanL (symEq (.tok .domStart false))).seq <|
        (SymProg.move .left).seq <|
        (SymProg.loop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)).seq <|
        SymProg.ite (symEq (.tok .uOne false))
          ((SymProg.scanR (symEq (.sym .copyMark))).seq <| SymProg.write d .stay)
          (SymProg.write (.sym .flagErr) .stay))
        (A := mkA a) (h := h + (a : ℤ))
        (by
          have hbr := hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.mono_band (by omega) (by omega)))))
          simpa only [id, hcellEnd] using hbr)
      have hIte := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
        (by rw [hcellEnd]; exact symEq_of_ne hneErr)
        (hsw.mono_band (lo' := domPos) (hi' := h + (a : ℤ)) (by omega) (by omega))
      refine ⟨A, h + (a : ℤ), _, ?_, hL.seq (hIte.mono_band (by omega) (by omega)),
        Or.inl ⟨hlt, rfl, rfl⟩⟩
      have hdL_le : dL ≤ D := by omega
      have hdR_le : dR ≤ D := by omega
      have ha_le : a ≤ D := by omega
      have hmul : (min a m + 2) * (3 * D + 14) =
          (min a m + 1) * (3 * D + 14) + (3 * D + 14) := by ring
      have hmono : (min a m + 1) * (3 * D + 10) ≤ (min a m + 1) * (3 * D + 14) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2a : 2 * a + dL + dR ≤ 3 * D := by omega
      omega
    · have hamEq : a = m := by omega
      have hcellNotU : BFin (domPos + 1 + (a : ℤ)) ≠ .tok .uOne false := by
        dsimp only [BFin]; rw [Function.update_of_ne (by omega), hamEq]; exact hafterM
      set BFinErr := Function.update BFin (domPos + 1 + (a : ℤ)) (.sym .flagErr)
      have hb5f := SymProg.runs_write (.sym .flagErr) .stay BFin (domPos + 1 + (a : ℤ))
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hb5f
      have hb5 := SymProg.runs_ite_false (symEq (.tok .uOne false))
        ((SymProg.scanR (symEq (.sym .copyMark))).seq <| SymProg.write delim .stay)
        (SymProg.write (.sym .flagErr) .stay) (symEq_of_ne hcellNotU) hb5f
      have hsw := SymProg.runs_switch id (fun d =>
        (SymProg.write (.sym .copyMark) .right).seq <|
        (SymProg.scanL (symEq (.tok .domStart false))).seq <|
        (SymProg.move .left).seq <|
        (SymProg.loop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)).seq <|
        SymProg.ite (symEq (.tok .uOne false))
          ((SymProg.scanR (symEq (.sym .copyMark))).seq <| SymProg.write d .stay)
          (SymProg.write (.sym .flagErr) .stay))
        (A := mkA a) (h := h + (a : ℤ))
        (by
          have hbr := hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.mono_band (by omega) (by omega)))))
          simpa only [id, hcellEnd] using hbr)
      have hIte := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
        (by rw [hcellEnd]; exact symEq_of_ne hneErr)
        (hsw.mono_band (lo' := domPos) (hi' := h + (a : ℤ)) (by omega) (by omega))
      refine ⟨BFinErr, domPos + 1 + (a : ℤ), _, ?_,
        hL.seq (hIte.mono_band (by omega) (by omega)),
        Or.inr ⟨by omega, by omega, by omega, Function.update_self _ _ _⟩⟩
      have hdL_le : dL ≤ D := by omega
      have ha_le : a ≤ D := by omega
      have hmul : (min a m + 2) * (3 * D + 14) =
          (min a m + 1) * (3 * D + 14) + (3 * D + 14) := by ring
      have hmono : (min a m + 1) * (3 * D + 10) ≤ (min a m + 1) * (3 * D + 14) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2a : 2 * a + dL ≤ 3 * D := by omega
      omega
  · refine ⟨ALoop, hLoop, _, ?_,
      hL.seq ((SymProg.runs_ite_true (symEq (.sym .flagErr)) SymProg.nop _
        (by rw [herr]; simp) (SymProg.runs_nop ALoop hLoop)).mono_band (by omega) (by omega)),
      Or.inr ⟨by omega, hloE, hhiE, herr⟩⟩
    have hmul : (min a m + 2) * (3 * D + 14) =
        (min a m + 1) * (3 * D + 14) + (3 * D + 14) := by ring
    have hmono : (min a m + 1) * (3 * D + 10) ≤ (min a m + 1) * (3 * D + 14) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-! ### Error-Guarded Composition, AST Cursor Marks, and Right-Shift -/

/-- Run `P₁`, then run `P₂` unless `P₁` landed on `.sym .flagErr`. -/
def symSeqGuard (P₁ P₂ : SymProg MCAlpha) : SymProg MCAlpha :=
  P₁.seq (SymProg.ite (symEq (.sym .flagErr)) SymProg.nop P₂)

theorem runs_symSeqGuard_ok {P₁ P₂ : SymProg MCAlpha} {A AMid AFin : ℤ → MCAlpha}
    {h hMid hFin lo hi : ℤ} {t₁ t₂ : ℕ}
    (h1 : P₁.Runs A h AMid hMid lo hi t₁)
    (hok : AMid hMid ≠ .sym .flagErr)
    (h2 : P₂.Runs AMid hMid AFin hFin lo hi t₂)
    (hlo : lo ≤ hMid) (hhi : hMid ≤ hi) :
    (symSeqGuard P₁ P₂).Runs A h AFin hFin lo hi (t₁ + (t₂ + 1)) := by
  have hIte := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop P₂
    (symEq_of_ne hok) h2
  exact h1.seq (hIte.mono_band (by omega) (by omega))

theorem runs_symSeqGuard_err {P₁ P₂ : SymProg MCAlpha} {A AMid : ℤ → MCAlpha}
    {h hMid lo hi : ℤ} {t₁ : ℕ}
    (h1 : P₁.Runs A h AMid hMid lo hi t₁)
    (herr : AMid hMid = .sym .flagErr)
    (hlo : lo ≤ hMid) (hhi : hMid ≤ hi) :
    (symSeqGuard P₁ P₂).Runs A h AMid hMid lo hi (t₁ + 1) := by
  have hIte := SymProg.runs_ite_true (symEq (.sym .flagErr)) SymProg.nop P₂
    (by rw [herr]; simp) (SymProg.runs_nop AMid hMid)
  exact h1.seq (hIte.mono_band (by omega) (by omega))

/-- Test whether a tape cell carries the AST cursor mark (`.tok _ true` or `.sym .hdrEndCur`). -/
@[expose] def isCur : MCAlpha → Bool
  | .tok _ true => true
  | .sym .hdrEndCur => true
  | _ => false

@[simp] theorem isCur_tok (t : HdrTok) (b : Bool) : isCur (.tok t b) = b := by cases b <;> rfl
@[simp] theorem isCur_sym_hdrEndCur : isCur (.sym .hdrEndCur) = true := rfl
@[simp] theorem isCur_sym_of_ne {s : MCSym} (h : s ≠ .hdrEndCur) : isCur (.sym s) = false := by
  cases s <;> first | exact False.elim (h rfl) | rfl
@[simp] theorem isCur_mBin (second : Bool) (op : BinOp) : isCur (.mBin second op) = false := rfl
@[simp] theorem isCur_blank : isCur MCAlpha.blank = false := rfl

/-- Mark an unmarked header token `.tok t false` or `.sym .hdrEnd` as the active cursor. -/
def setCur : SymProg MCAlpha :=
  SymProg.switch id fun g =>
    match g with
    | .tok t false => SymProg.write (.tok t true) .stay
    | .sym .hdrEnd => SymProg.write (.sym .hdrEndCur) .stay
    | _ => SymProg.write (.sym .flagErr) .stay

theorem runs_setCur_tok (A : ℤ → MCAlpha) (h : ℤ) (t : HdrTok) (ht : A h = .tok t false) :
    setCur.Runs A h (Function.update A h (.tok t true)) h h h 2 := by
  have hw := SymProg.runs_write (.tok t true) .stay A h
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
  have hsw := SymProg.runs_switch id (fun g =>
    match g with
    | .tok t false => SymProg.write (.tok t true) .stay
    | .sym .hdrEnd => SymProg.write (.sym .hdrEndCur) .stay
    | _ => SymProg.write (.sym .flagErr) .stay) (A := A) (h := h)
    (by simpa only [id, ht] using hw)
  exact hsw.mono_band (by omega) (by omega)

theorem runs_setCur_hdrEnd (A : ℤ → MCAlpha) (h : ℤ) (ht : A h = .sym .hdrEnd) :
    setCur.Runs A h (Function.update A h (.sym .hdrEndCur)) h h h 2 := by
  have hw := SymProg.runs_write (.sym .hdrEndCur) .stay A h
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
  have hsw := SymProg.runs_switch id (fun g =>
    match g with
    | .tok t false => SymProg.write (.tok t true) .stay
    | .sym .hdrEnd => SymProg.write (.sym .hdrEndCur) .stay
    | _ => SymProg.write (.sym .flagErr) .stay) (A := A) (h := h)
    (by simpa only [id, ht] using hw)
  exact hsw.mono_band (by omega) (by omega)

/-- Clear the active cursor mark back to `.tok t false` or `.sym .hdrEnd`. -/
def clearCur : SymProg MCAlpha :=
  SymProg.switch id fun g =>
    match g with
    | .tok t true => SymProg.write (.tok t false) .stay
    | .sym .hdrEndCur => SymProg.write (.sym .hdrEnd) .stay
    | _ => SymProg.nop

theorem runs_clearCur_tok (A : ℤ → MCAlpha) (h : ℤ) (t : HdrTok) (ht : A h = .tok t true) :
    clearCur.Runs A h (Function.update A h (.tok t false)) h h h 2 := by
  have hw := SymProg.runs_write (.tok t false) .stay A h
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
  have hsw := SymProg.runs_switch id (fun g =>
    match g with
    | .tok t true => SymProg.write (.tok t false) .stay
    | .sym .hdrEndCur => SymProg.write (.sym .hdrEnd) .stay
    | _ => SymProg.nop) (A := A) (h := h) (by simpa only [id, ht] using hw)
  exact hsw.mono_band (by omega) (by omega)

theorem runs_clearCur_hdrEnd (A : ℤ → MCAlpha) (h : ℤ) (ht : A h = .sym .hdrEndCur) :
    clearCur.Runs A h (Function.update A h (.sym .hdrEnd)) h h h 2 := by
  have hw := SymProg.runs_write (.sym .hdrEnd) .stay A h
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
  have hsw := SymProg.runs_switch id (fun g =>
    match g with
    | .tok t true => SymProg.write (.tok t false) .stay
    | .sym .hdrEndCur => SymProg.write (.sym .hdrEnd) .stay
    | _ => SymProg.nop) (A := A) (h := h) (by simpa only [id, ht] using hw)
  exact hsw.mono_band (by omega) (by omega)

/-- Shift the contiguous segment `[p .. p + l.length - 1]` right by 1 cell into
`[p + 1 .. p + l.length]` (leaving `MCAlpha.blank` at `p`), starting at `p + l.length` and
stopping at `p - 1` where `stopL (A (p - 1)) = true`. Runs in exact `5 * l.length + 2` steps. -/
def symShiftRightOne (stopL : MCAlpha → Bool) : SymProg MCAlpha :=
  (SymProg.move .right).seq <|
  SymProg.loop (fun g => !stopL g)
    (SymProg.switch id fun c =>
      (SymProg.write MCAlpha.blank .left).seq <|
      (SymProg.write c .right).seq <|
      SymProg.move .right)

theorem runs_symShiftRightOne (stopL : MCAlpha → Bool) (A : ℤ → MCAlpha) (p : ℤ)
    (l : List MCAlpha) (hstop : stopL (A (p - 1)) = true)
    (hseg : ∀ k : ℕ, (hk : k < l.length) → A (p + (k : ℤ)) = l[k]'hk)
    (hblank : A (p + (l.length : ℤ)) = MCAlpha.blank)
    (hmiss : ∀ g ∈ l, stopL g = false) :
    (symShiftRightOne stopL).Runs A (p + (l.length : ℤ))
      (tapePatch A p (MCAlpha.blank :: l)) (p - 1) (p - 1) (p + (l.length : ℤ))
      (5 * l.length + 2) := by
  set lo := p - 1
  set hi := p + (l.length : ℤ)
  have hm0 : (SymProg.move .right).Runs A hi A (hi - 1) lo hi 1 := by
    have hm := SymProg.runs_move .right A hi
    simp only [KTMShift.delta_right] at hm
    have heq : hi + -1 = hi - 1 := by omega
    rw [heq] at hm; exact hm.mono_band (by omega) (by omega)
  let mkS (rem : ℕ) : ℤ → MCAlpha :=
    tapePatch A (p + (rem : ℤ)) (MCAlpha.blank :: l.drop rem)
  have hLoop : ∀ (rem : ℕ) (hrem : rem ≤ l.length),
      (SymProg.loop (fun g => !stopL g)
        (SymProg.switch id fun c =>
          (SymProg.write MCAlpha.blank .left).seq <|
          (SymProg.write c .right).seq <|
          SymProg.move .right)).Runs
        (mkS rem) (p + (rem : ℤ) - 1) (tapePatch A p (MCAlpha.blank :: l)) lo lo hi
        (5 * rem + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro _
      simp only [Nat.cast_zero, add_zero, mul_zero, zero_add]
      have hmk0 : mkS 0 = tapePatch A p (MCAlpha.blank :: l) := by simp [mkS]
      rw [hmk0]
      have hcell : tapePatch A p (MCAlpha.blank :: l) (p - 1) = A (p - 1) :=
        tapePatch_apply_of_lt A p _ (by omega)
      exact (SymProg.runs_loop_stop (fun g => !stopL g) _ _ lo
        (by dsimp only [lo]; rw [hcell, hstop]; rfl)).mono_band (by omega) (by omega)
    | succ rem ih =>
      intro hrem
      set c := l[rem]'(by omega)
      have hpos : p + ((rem + 1 : ℕ) : ℤ) - 1 = p + (rem : ℤ) := by omega
      have hcell : mkS (rem + 1) (p + (rem : ℤ)) = c := by
        dsimp only [mkS]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]; exact hseg rem (by omega)
      have hcMiss : stopL c = false := hmiss c (List.getElem_mem _)
      set A1 := Function.update (mkS (rem + 1)) (p + (rem : ℤ)) MCAlpha.blank
      have hb1 : (SymProg.write MCAlpha.blank .left).Runs (mkS (rem + 1)) (p + (rem : ℤ))
          A1 (p + (rem : ℤ) + 1) lo hi 1 := by
        have hw := SymProg.runs_write MCAlpha.blank .left (mkS (rem + 1)) (p + (rem : ℤ))
        simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
      have hA2eq : Function.update A1 (p + (rem : ℤ) + 1) c = mkS rem := by
        funext i
        have hdrop : l.drop rem = c :: l.drop (rem + 1) :=
          List.drop_eq_getElem_cons (by omega : rem < l.length)
        by_cases h1 : i = p + (rem : ℤ) + 1
        · subst h1; rw [Function.update_self]; dsimp only [mkS]
          rw [hdrop]
          have hmem := tapePatch_apply_of_mem A (p + (rem : ℤ))
            (MCAlpha.blank :: c :: l.drop (rem + 1)) (k := 1) (by simp)
          simpa using hmem.symm
        · rw [Function.update_of_ne h1]; dsimp only [A1]
          by_cases h2 : i = p + (rem : ℤ)
          · subst h2; rw [Function.update_self]; dsimp only [mkS]
            simpa using (tapePatch_apply_of_mem A (p + (rem : ℤ))
              (MCAlpha.blank :: l.drop rem) (k := 0) (by simp)).symm
          · rw [Function.update_of_ne h2]; dsimp only [mkS]; rw [hdrop]
            have hcons : tapePatch A (p + (rem : ℤ)) (MCAlpha.blank :: c :: l.drop (rem + 1)) =
                tapePatch (Function.update (Function.update A (p + (rem : ℤ)) MCAlpha.blank)
                  (p + (rem : ℤ) + 1) c) (p + ((rem + 1 : ℕ) : ℤ) + 1) (l.drop (rem + 1)) := by
              rw [tapePatch_cons, tapePatch_cons]
              have heq : p + (rem : ℤ) + 1 + 1 = p + ((rem + 1 : ℕ) : ℤ) + 1 := by omega
              rw [heq]
            have hcons2 : tapePatch A (p + ((rem + 1 : ℕ) : ℤ))
                (MCAlpha.blank :: l.drop (rem + 1)) =
                tapePatch (Function.update A (p + ((rem + 1 : ℕ) : ℤ)) MCAlpha.blank)
                  (p + ((rem + 1 : ℕ) : ℤ) + 1) (l.drop (rem + 1)) := by
              rw [tapePatch_cons]
            rw [hcons, hcons2]
            by_cases hlt : i < p + ((rem + 1 : ℕ) : ℤ) + 1
            · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]
            · by_cases hltR : i < p + ((rem + 1 : ℕ) : ℤ) + 1 + ((l.drop (rem + 1)).length : ℤ)
              · set k := (i - (p + ((rem + 1 : ℕ) : ℤ) + 1)).toNat
                have hk : i = p + ((rem + 1 : ℕ) : ℤ) + 1 + (k : ℤ) := by omega
                have hkl : k < (l.drop (rem + 1)).length := by omega
                rw [hk, tapePatch_apply_of_mem _ _ _ hkl, tapePatch_apply_of_mem _ _ _ hkl]
              · rw [tapePatch_apply_of_ge _ _ _ (by omega),
                  tapePatch_apply_of_ge _ _ _ (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega)]
      have hb2 : (SymProg.write c .right).Runs A1 (p + (rem : ℤ) + 1)
          (mkS rem) (p + (rem : ℤ)) lo hi 1 := by
        have hw := SymProg.runs_write c .right A1 (p + (rem : ℤ) + 1)
        simp only [KTMShift.delta_right, hA2eq] at hw
        have heq : p + (rem : ℤ) + 1 + -1 = p + (rem : ℤ) := by omega
        rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
      have hb3 : (SymProg.move .right).Runs (mkS rem) (p + (rem : ℤ))
          (mkS rem) (p + (rem : ℤ) - 1) lo hi 1 := by
        have hm := SymProg.runs_move .right (mkS rem) (p + (rem : ℤ))
        simp only [KTMShift.delta_right] at hm
        have heq : p + (rem : ℤ) + -1 = p + (rem : ℤ) - 1 := by omega
        rw [heq] at hm; exact hm.mono_band (by omega) (by omega)
      have hsw := SymProg.runs_switch id (fun g =>
        (SymProg.write MCAlpha.blank .left).seq <|
        (SymProg.write g .right).seq <|
        SymProg.move .right) (A := mkS (rem + 1)) (h := p + (rem : ℤ))
        (by simpa only [id, hcell] using hb1.seq (hb2.seq hb3))
      have hRest := ih (by omega)
      have hcomb := SymProg.runs_loop_step (fun g => !stopL g) _
        (A := mkS (rem + 1)) (h := p + (rem : ℤ))
        (by rw [hcell]; simp [hcMiss])
        (hsw.mono_band (lo' := lo) (hi' := hi) (by omega) (by omega)) hRest
      have ht : (1 + (1 + 1) + 1) + (5 * rem + 1) + 1 = 5 * (rem + 1) + 1 := by omega
      rw [ht] at hcomb
      rw [hpos]
      exact hcomb.mono_band (by omega) (by omega)
  have hL := hLoop l.length (le_refl _)
  have hmkL : mkS l.length = A := by
    simp only [mkS, List.drop_length, tapePatch_cons, tapePatch_nil]
    exact Function.update_eq_self_iff.mpr hblank.symm
  rw [hmkL] at hL
  have htot := hm0.seq hL
  have ht : 1 + (5 * l.length + 1) = 5 * l.length + 2 := by omega
  rwa [ht] at htot

end Papers.arxiv_2502_12939
