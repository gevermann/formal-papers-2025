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

public import Papers.arxiv_2502_12939.BSSMachine
public import Papers.arxiv_2502_12939.ModelCheckingLoop
public import Papers.arxiv_2502_12939.ModelCheckingHdrFull
public import Papers.arxiv_2502_12939.ModelCheckingVal
public import Papers.arxiv_2502_12939.ModelCheckingSplice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# End-to-End `K`-Turing Machines for Model Checking (`ModelCheckingAlgo`)

This module assembles the complete Section 3 (`main.tex:1170-1240`) `K`-Turing machines for
combined evaluation (`evalMCProg`), combined decision `FOKMC(O)` (`decideMCProg`), and
fixed-formula decision `FOKMC_φ` (`fixedMCProg`):

* `evalMCProg_halts_valid`: on any valid encoded tuple `xs = encodeMCInput τ φ s π` (`0 < m`),
  `(evalMCProg O hO).toMachine .rZero` halts with `[evalFOPartial bo π s φ]` in time
  `O(n² · |φ| · (max m 1)^{|φ|})` and space `O(n + |φ| · m)`.
* `decideMCProg_computes_FOKMC`: `(decideMCProg O hO).toMachine .rZero` computes
  `BSSMachine.charFun (FOKMC K bo O)` in `O(n²)` space (with exact per-input time/space bounds).
* `fixedMCProg_computes_FOKMCFixed`: `(fixedMCProg τ φ hO).toMachine .rZero` computes
  `BSSMachine.charFun (FOKMCFixed K bo φ)` in polynomial time `O((n + 1)^{|φ| + 2})` and linear
  space `O(n)`.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section GuardAndDecodeHelpers

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}

/-- Output `[c]` in place at any tape position `h` in 2 steps: write `c` at `h`, write `blank` at
`h + 1`, and return head to `h`. -/
def writeOutputConstHere (c : K) : MCProg K bo :=
  (mcWriteConst c .left).seq <| mcWriteSym MCAlpha.blank .right

theorem runs_writeOutputConstHere (c : K) (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K) (h : ℤ) :
    let TFin := Function.update (Function.update T h (.inr c)) (h + 1) (.inl MCAlpha.blank)
    (writeOutputConstHere (K := K) (bo := bo) c).Runs regs T h regs TFin h h (h + 1) 2 ∧
    TFin h = .inr c ∧ TFin (h + 1) = .inl MCAlpha.blank := by
  dsimp only
  set T1 := Function.update T h (.inr c)
  set TFin := Function.update T1 (h + 1) (.inl MCAlpha.blank)
  have h1 : (mcWriteConst (K := K) (bo := bo) c .left).Runs regs T h regs T1 (h + 1) h (h + 1)
      1 := by
    have hw := FlowProg.runs_writeConst (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero c .left regs T h
    simp only [KTMShift.delta_left] at hw
    exact hw.mono_band (by omega) (by omega)
  have h2 : (mcWriteSym (K := K) (bo := bo) MCAlpha.blank .right).Runs regs T1 (h + 1) regs TFin h
      h (h + 1) 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero MCAlpha.blank .right regs T1 (h + 1)
    simp only [KTMShift.delta_right, show h + 1 + -1 = h by omega] at hw
    exact hw.mono_band (by omega) (by omega)
  refine ⟨h1.seq h2, ?_, Function.update_self (h + 1) _ T1⟩
  dsimp only [TFin, T1]
  rw [Function.update_of_ne (by omega), Function.update_self]

/-- Guarded sequential composition for `MCProg`: run `P₁`; if the landing cell is `.flagErr` then
output `[0]` in place via `writeOutputConstHere 0`, else run `P₂`. -/
def mcGuardErr (P₁ P₂ : MCProg K bo) : MCProg K bo :=
  P₁.seq <| mcIteCell (isSym (.sym .flagErr)) (writeOutputConstHere 0) P₂

theorem runs_mcGuardErr_err {P₁ P₂ : MCProg K bo}
    {regs regs1 : MCReg → K} {T T1 : ℤ → MCAlpha ⊕ K} {h h1 lo hi : ℤ} {t₁ : ℕ}
    (h1Run : P₁.Runs regs T h regs1 T1 h1 lo hi t₁)
    (herr : T1 h1 = .inl (.sym .flagErr))
    (hlo : lo ≤ h1) (hhi : h1 + 1 ≤ hi) :
    let TFin := Function.update (Function.update T1 h1 (.inr 0)) (h1 + 1) (.inl MCAlpha.blank)
    (mcGuardErr P₁ P₂).Runs regs T h regs1 TFin h1 lo hi (t₁ + 3) ∧
    TFin h1 = .inr 0 ∧ TFin (h1 + 1) = .inl MCAlpha.blank := by
  obtain ⟨hW, hW0, hW1⟩ := runs_writeOutputConstHere (K := K) (bo := bo) 0 regs1 T1 h1
  have hI := (FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero (isSym (.sym .flagErr))
    (writeOutputConstHere 0) P₂ (by rw [herr]; simp) hW).mono_band
    (lo' := lo) (hi' := hi) (by omega) (by omega)
  exact ⟨h1Run.seq hI, hW0, hW1⟩

theorem runs_mcGuardErr_ok {P₁ P₂ : MCProg K bo}
    {regs regs1 regs2 : MCReg → K} {T T1 T2 : ℤ → MCAlpha ⊕ K} {h h1 h2 lo hi : ℤ} {t₁ t₂ : ℕ}
    (h1Run : P₁.Runs regs T h regs1 T1 h1 lo hi t₁)
    (hok : T1 h1 ≠ .inl (.sym .flagErr))
    (h2Run : P₂.Runs regs1 T1 h1 regs2 T2 h2 lo hi t₂)
    (hlo : lo ≤ h1) (hhi : h1 ≤ hi) :
    (mcGuardErr P₁ P₂).Runs regs T h regs2 T2 h2 lo hi (t₁ + (t₂ + 1)) := by
  have hI := (FlowProg.runs_iteCell_false (K := K) (bo := bo) (R := MCReg) .rZero
    (isSym (.sym .flagErr)) (writeOutputConstHere 0) P₂ (T := T1) (h := h1)
    (by
      rcases hc : T1 h1 with g | v
      · simp only [isSym_inl_decide, decide_eq_false_iff_not]; intro he; exact hok (by rw [hc, he])
      · rfl) h2Run).mono_band
    (lo' := lo) (hi' := hi) (by omega) (by omega)
  exact h1Run.seq hI

omit [CommSemiring K] in
/-- Extract `HdrTape (symView T) toks wSepPos` from `PostPhase0 T toks pi piStartPos`. -/
private theorem postPhase0_hdrTape {T : ℤ → MCAlpha ⊕ K} {toks : List HdrTok} {pi : List K}
    {piStartPos : ℤ} (hP : PostPhase0 T toks pi piStartPos)
    (hnoEnd : ∀ t ∈ toks, t ≠ .endHdr) :
    HdrTape (symView T) toks (piStartPos + (pi.length : ℤ) + 1) where
  hwSep := by simp [symView_apply, hP.hwSep]
  hnoEnd := hnoEnd
  htoks k hk := by simp [symView_apply, hP.htoks k hk]
  hhdrEnd := by simp [symView_apply, hP.hhdrEnd]
  hbl i hi := by simp [symView_apply, hP.hbl i hi]

omit [CommSemiring K] in
/-- Every cell of `T` at `i ≥ wSepPos` is `.inl (symView T i)` under `PostPhase0`. -/
private theorem postPhase0_symView_eq {T : ℤ → MCAlpha ⊕ K} {toks : List HdrTok} {pi : List K}
    {piStartPos : ℤ} (hP : PostPhase0 T toks pi piStartPos) {i : ℤ}
    (hi : piStartPos + (pi.length : ℤ) + 1 ≤ i) : T i = .inl (symView T i) := by
  set wSepPos := piStartPos + (pi.length : ℤ) + 1
  by_cases h1 : i = wSepPos
  · subst h1; simp [symView_apply, wSepPos, hP.hwSep]
  · by_cases h2 : i < wSepPos + (toks.length : ℤ) + 1
    · set k := (i - (wSepPos + 1)).toNat
      have hk : k < toks.length := by omega
      rw [show i = wSepPos + 1 + (k : ℤ) by omega]
      simp [symView_apply, wSepPos, hP.htoks k hk]
    · by_cases h3 : i = wSepPos + (toks.length : ℤ) + 1
      · subst h3; simp [symView_apply, wSepPos, hP.hhdrEnd]
      · simp [symView_apply, hP.hbl i (by dsimp only [wSepPos] at h2 h3; omega)]

omit [CommSemiring K] in
/-- Updating the symbolic region `[wSepPos, hi]` of a `PostPhase0` tape with a new `HdrTape`
`AFin` for `toks'` (with `toks.length ≤ toks'.length` and `wSepPos + toks'.length + 1 ≤ hi`)
yields `PostPhase0` for `toks'`. -/
private theorem postPhase0_of_hdrTape {T : ℤ → MCAlpha ⊕ K} {toks toks' : List HdrTok} {pi : List K}
    {piStartPos hi : ℤ} {AFin : ℤ → MCAlpha}
    (hP : PostPhase0 T toks pi piStartPos)
    (hlen : toks.length ≤ toks'.length)
    (hhi : piStartPos + (pi.length : ℤ) + 1 + (toks'.length : ℤ) + 1 ≤ hi)
    (hH : HdrTape AFin toks' (piStartPos + (pi.length : ℤ) + 1)) :
    let wSepPos := piStartPos + (pi.length : ℤ) + 1
    PostPhase0 (fun i => if wSepPos ≤ i ∧ i ≤ hi then .inl (AFin i) else T i)
      toks' pi piStartPos where
  hpiStart_ge_one := hP.hpiStart_ge_one
  hstk := hP.hstk.congr_nonpos fun i hi =>
    ite_eq_right_iff.mpr fun h => by have := hP.hpiStart_ge_one; omega
  hpad i hi1 hi2 := by
    rw [ite_eq_right_iff.mpr (fun h => by omega)]
    exact hP.hpad i hi1 hi2
  hpiStart := by
    rw [ite_eq_right_iff.mpr (fun h => by omega)]
    exact hP.hpiStart
  hpi k hk := by
    rw [ite_eq_right_iff.mpr (fun h => by omega)]
    exact hP.hpi k hk
  hwSep := by
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨le_refl _, by omega⟩ h), hH.hwSep]
  htoks k hk := by
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, by omega⟩ h), hH.htoks k hk]
  hhdrEnd := by
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, by omega⟩ h), hH.hhdrEnd]
  hbl i hi' := by
    by_cases hle : i ≤ hi
    · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, hle⟩ h), hH.hbl i hi']
    · rw [ite_eq_right_iff.mpr (fun h => by omega)]
      exact hP.hbl i (by omega)

/-- Splitting two lists around a separator token `sep` that occurs neither before nor after its
slot on the right-hand side. -/
private theorem list_split_unique_sep {α : Type*} (sep : α)
    {l₁ l₂ r₁ r₂ : List α} (hl₂ : sep ∉ l₂) (hr₂ : sep ∉ r₂)
    (h : l₁ ++ sep :: r₁ = l₂ ++ sep :: r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  classical
  have hl₁ : sep ∉ l₁ := by
    intro hmem
    have hc := congrArg (List.count sep) h
    simp only [List.count_append, List.count_cons_self] at hc
    have hc2 : List.count sep l₂ = 0 := List.count_eq_zero.mpr hl₂
    have hcr2 : List.count sep r₂ = 0 := List.count_eq_zero.mpr hr₂
    have hc1 : 1 ≤ List.count sep l₁ := List.count_pos_iff.mpr hmem
    omega
  have haux : ∀ a b : List α, sep ∉ a → sep ∉ b →
      a ++ sep :: r₁ = b ++ sep :: r₂ → a = b ∧ r₁ = r₂ := by
    intro a
    induction a with
    | nil =>
      intro b _ hb heq
      cases b with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        exact ⟨rfl, heq.2⟩
      | cons x t =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        exact False.elim (hb (heq.1 ▸ List.mem_cons_self))
    | cons x t ih =>
      intro b ha hb heq
      cases b with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        exact False.elim (ha (heq.1.symm ▸ List.mem_cons_self))
      | cons y u =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, htail⟩ := heq
        obtain ⟨ht, hr⟩ := ih u (fun hm => ha (List.mem_cons_of_mem _ hm))
          (fun hm => hb (List.mem_cons_of_mem _ hm)) htail
        exact ⟨congrArg (x :: ·) ht, hr⟩
  exact haux l₁ l₂ hl₁ hl₂ h

/-- `encodeVocab` is injective on `RelVocab`. -/
private theorem encodeVocab_injective {τ₁ τ₂ : RelVocab}
    (h : encodeVocab τ₁ = encodeVocab τ₂) : τ₁ = τ₂ := by
  have hAr : ∀ (l₁ l₂ : List ℕ),
      (l₁.map fun a => HdrTok.relTok :: encodeUnary a).flatten ++ [.envStart] =
      (l₂.map fun a => HdrTok.relTok :: encodeUnary a).flatten ++ [.envStart] → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ heq
      cases l₂ with
      | nil => rfl
      | cons a t => simp at heq
    | cons a₁ t₁ ih =>
      intro l₂ heq
      cases l₂ with
      | nil => simp at heq
      | cons a₂ t₂ =>
        simp only [List.map_cons, List.flatten_cons, List.cons_append, List.append_assoc,
          List.cons.injEq] at heq
        have hhd (l : List ℕ) : ∃ d rest, d ≠ .uOne ∧
            (l.map fun a => HdrTok.relTok :: encodeUnary a).flatten ++ [.envStart] = d :: rest := by
          cases l with
          | nil => exact ⟨.envStart, [], by decide, by simp⟩
          | cons b u =>
            exact ⟨.relTok, encodeUnary b ++
              ((u.map fun a => HdrTok.relTok :: encodeUnary a).flatten ++ [.envStart]),
              by decide, by simp [List.append_assoc]⟩
        obtain ⟨d₁, r₁, hd₁, h1⟩ := hhd t₁
        obtain ⟨d₂, r₂, hd₂, h2⟩ := hhd t₂
        have heq' : encodeUnary a₁ ++ d₁ :: r₁ = encodeUnary a₂ ++ d₂ :: r₂ := by
          rw [← h1, ← h2]; exact heq.2
        obtain ⟨ha, hdEq, hrEq⟩ := encodeUnary_delim_inj hd₁ hd₂ heq'
        have htail : (t₁.map fun a => HdrTok.relTok :: encodeUnary a).flatten ++ [.envStart] =
            (t₂.map fun a => HdrTok.relTok :: encodeUnary a).flatten ++ [.envStart] := by
          rw [h1, h2, hdEq, hrEq]
        rw [ha, ih t₂ htail]
  have hofFn (τ : RelVocab) : encodeVocab τ =
      ((List.ofFn τ.arity).map fun a => HdrTok.relTok :: encodeUnary a).flatten := by
    simp [encodeVocab_eq, List.ofFn_eq_map, List.map_map, Function.comp_def]
  have hList : List.ofFn τ₁.arity = List.ofFn τ₂.arity :=
    hAr _ _ (by rw [← hofFn τ₁, ← hofFn τ₂, h])
  rcases τ₁ with ⟨n₁, a₁⟩
  rcases τ₂ with ⟨n₂, a₂⟩
  have hn : n₁ = n₂ := by
    have hl := congrArg List.length hList
    simpa [List.length_ofFn] using hl
  subst hn
  congr 1
  funext i
  have hi := congrArg (fun l => l[i.val]?) hList
  simpa [List.getElem?_ofFn, i.isLt] using hi

private theorem encodeFormula_not_mem_formStart {τ : RelVocab} {O : Set RelOp}
    (φ : FOFormula τ O) : HdrTok.formStart ∉ encodeFormula φ := by
  have hU : ∀ n, HdrTok.formStart ∉ encodeUnary n := fun n hm => by
    simp only [encodeUnary_eq_replicate, List.mem_replicate] at hm; cases hm.2
  have hVT : ∀ {k} (vs : Fin k → ℕ), HdrTok.formStart ∉ encodeVarTuple vs := fun vs hm => by
    rcases List.mem_append.mp hm with h1 | h2
    · simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at h1
      rcases h1 with ⟨_, ⟨i, rfl⟩, ht⟩
      rcases List.mem_cons.mp ht with h | hu
      · cases h
      · exact hU (vs i) hu
    · simp only [List.mem_singleton] at h2; cases h2
  induction φ with
  | eqVar x y =>
    intro hm
    simp only [encodeFormula_eqVar, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hm
    rcases hm with ((h | h) | (h | h)) | h
    · cases h
    · exact hU x h
    · cases h
    · exact hU y h
    · cases h
  | neqVar x y =>
    intro hm
    simp only [encodeFormula_neqVar, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hm
    rcases hm with ((h | h) | (h | h)) | h
    · cases h
    · exact hU x h
    · cases h
    · exact hU y h
    · cases h
  | relAtom R vs =>
    intro hm
    simp only [encodeFormula_relAtom, List.mem_append, List.mem_cons] at hm
    rcases hm with (h | h) | h
    · cases h
    · exact hU R.val h
    · exact hVT vs h
  | negRelAtom R vs =>
    intro hm
    simp only [encodeFormula_negRelAtom, List.mem_append, List.mem_cons] at hm
    rcases hm with (h | h) | h
    · cases h
    · exact hU R.val h
    · exact hVT vs h
  | and _ _ ih1 ih2 =>
    intro hm; simp only [encodeFormula_and, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h
    · cases h
    · exact ih1 h
    · exact ih2 h
  | or _ _ ih1 ih2 =>
    intro hm; simp only [encodeFormula_or, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h
    · cases h
    · exact ih1 h
    · exact ih2 h
  | exists_ x _ ih =>
    intro hm; simp only [encodeFormula_exists, List.mem_append, List.mem_cons] at hm
    rcases hm with (h | h) | (h | h)
    · cases h
    · exact hU x h
    · cases h
    · exact ih h
  | forall_ x _ ih =>
    intro hm; simp only [encodeFormula_forall, List.mem_append, List.mem_cons] at hm
    rcases hm with (h | h) | (h | h)
    · cases h
    · exact hU x h
    · cases h
    · exact ih h
  | cmp op _ _ _ ih1 ih2 =>
    intro hm; simp only [encodeFormula_cmp, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h
    · cases op <;> cases h
    · exact ih1 h
    · exact ih2 h

private theorem encodeHdrBody_cast_ops {τ : RelVocab} {m : ℕ} {O₁ O₂ : Set RelOp}
    (hO : O₁ = O₂) (φ : FOFormula τ O₁) (s : List (ℕ × Fin m)) :
    encodeHdrBody τ m (hO ▸ φ) s = encodeHdrBody τ m φ s := by
  cases hO; rfl

private theorem ktm_tracePos_add_of_halted
    (M : KTuringMachine K bo) (t₁ k : ℕ) (cfg : M.Config) (pos : ℤ)
    (h : (M.run t₁ cfg).state = none) :
    M.tracePos (t₁ + k) cfg pos = M.tracePos t₁ cfg pos := by
  induction t₁ generalizing cfg pos with
  | zero =>
    rw [Nat.zero_add, M.tracePos_zero]
    rw [M.run_zero] at h
    rcases cfg with ⟨st, regs, tape⟩
    simp only at h; subst h
    induction k with
    | zero => exact M.tracePos_zero _ pos
    | succ k ih => rw [M.tracePos_succ, M.step_halted, M.stepDelta_halted, add_zero, ih]
  | succ t₁ ih =>
    rw [Nat.succ_add, M.tracePos_succ, M.tracePos_succ]
    rw [M.run_succ] at h
    exact ih (M.step cfg) (pos + M.stepDelta cfg) h

private theorem ktm_traceCells_add_of_halted
    (M : KTuringMachine K bo) (t₁ k : ℕ) (cfg : M.Config) (pos : ℤ)
    (h : (M.run t₁ cfg).state = none) :
    M.traceCells (t₁ + k) cfg pos = M.traceCells t₁ cfg pos := by
  induction t₁ generalizing cfg pos with
  | zero =>
    rw [Nat.zero_add, M.traceCells_zero]
    rw [M.run_zero] at h
    rcases cfg with ⟨st, regs, tape⟩
    simp only at h; subst h
    induction k with
    | zero => exact M.traceCells_zero _ pos
    | succ k ih =>
      rw [M.traceCells_succ, M.step_halted, M.stepDelta_halted, add_zero, ih,
        Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
  | succ t₁ ih =>
    rw [Nat.succ_add, M.traceCells_succ, M.traceCells_succ]
    rw [M.run_succ] at h
    rw [ih (M.step cfg) (pos + M.stepDelta cfg) h]

private theorem ktm_spaceUsed_le_of_haltsWith_mono
    (M : KTuringMachine K bo) {xs ys : List K} {t₁ t₂ : ℕ}
    (h : M.HaltsWith xs ys t₁) (hle : t₁ ≤ t₂) :
    M.spaceUsed xs t₂ ≤ M.spaceUsed xs t₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨hst, _⟩ := M.haltsWith_iff.mp h
  have hrun : M.run (t₁ + k) (M.initConfig xs) = M.run t₁ (M.initConfig xs) := by
    rw [M.run_add]
    have hcfg : M.run t₁ (M.initConfig xs) =
        ⟨none, (M.run t₁ (M.initConfig xs)).regs, (M.run t₁ (M.initConfig xs)).tape⟩ :=
      KTuringMachine.Config.ext hst rfl rfl
    rw [hcfg, M.run_halted]
  have hpos := ktm_tracePos_add_of_halted M t₁ k (M.initConfig xs) 0 hst
  have htr := ktm_traceCells_add_of_halted M t₁ k (M.initConfig xs) 0 hst
  obtain ⟨lo, hi, hlo1, hhi1, hIn, hTr1, hOut, hCard⟩ := M.exists_Icc_usedCells xs t₁
  have hTr2 : M.traceCells (t₁ + k) (M.initConfig xs) 0 ⊆ Finset.Icc lo hi := by
    rw [htr]; exact hTr1
  have hSp := M.spaceUsed_le_of_traceCells_subset xs hTr2
  rw [hpos, hrun] at hSp
  have hxsLe : (xs.length : ℤ) ≤ hi := by
    cases hxsL : xs.length with
    | zero => omega
    | succ n =>
      have hm : ((n + 1 : ℕ) : ℤ) ∈ Finset.Icc lo hi :=
        hIn (Finset.mem_Icc.mpr ⟨by omega, by rw [hxsL]⟩)
      exact (Finset.mem_Icc.mp hm).2
  have hOutLe : M.tracePos t₁ (M.initConfig xs) 0 +
      (M.outputLength (M.run t₁ (M.initConfig xs)).tape : ℤ) ≤ hi := by
    set fPos := M.tracePos t₁ (M.initConfig xs) 0
    set outL := M.outputLength (M.run t₁ (M.initConfig xs)).tape
    cases hout : outL with
    | zero =>
      have hm : fPos + 1 ∈ Finset.Icc lo hi :=
        hTr1 (M.end_mem_traceCells t₁ (M.initConfig xs) 0)
      have := (Finset.mem_Icc.mp hm).2; omega
    | succ m =>
      have hm : fPos + ((m + 1 : ℕ) : ℤ) ∈ Finset.Icc lo hi :=
        hOut (Finset.mem_Icc.mpr ⟨by omega, by rw [hout]⟩)
      have := (Finset.mem_Icc.mp hm).2; omega
  rw [← hCard]
  exact hSp.trans (by
    have : max hi (max (xs.length : ℤ) (M.tracePos t₁ (M.initConfig xs) 0 +
        (M.outputLength (M.run t₁ (M.initConfig xs)).tape : ℤ))) = hi := by omega
    rw [this, min_eq_left hlo1])

/-- Decode a spliced fixed-formula header `toks' = encodeHdrBody τ' m' φ' s'`. -/
private theorem fixed_splice_decode {τ τ' : RelVocab} {m m' : ℕ} {O : Set RelOp}
    {φ : FOFormula τ O} {φ' : FOFormula τ' O} {s' : List (ℕ × Fin m')} {rest : List HdrTok}
    (h : (.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
      (.envStart :: rest) ++ (.formStart :: encodeFormula φ) =
      encodeHdrBody τ' m' φ' s') :
    m' = m ∧ τ' = τ ∧ rest = encodeEnv s' ∧ HEq φ' φ := by
  simp only [encodeHdrBody_eq, List.append_assoc, List.cons_append, List.cons.injEq] at h
  obtain ⟨hmEq, _, h1⟩ := encodeUnary_delim_inj (by decide) (by decide) h.2
  subst hmEq
  -- Split at `.envStart`
  have h1' : encodeVocab τ ++ .envStart :: (rest ++ .formStart :: encodeFormula φ) =
      encodeVocab τ' ++ .envStart :: (encodeEnv s' ++ .formStart :: encodeFormula φ') := by
    simpa [List.append_assoc] using h1
  have hnoEnv1 : HdrTok.envStart ∉ encodeVocab τ := fun hm => by
    rcases encodeVocab_mem_tokens hm with h' | h' <;> cases h'
  have hnoEnv2 : HdrTok.envStart ∉ encodeVocab τ' := fun hm => by
    rcases encodeVocab_mem_tokens hm with h' | h' <;> cases h'
  have hVocEq : encodeVocab τ = encodeVocab τ' ∧
      rest ++ .formStart :: encodeFormula φ = encodeEnv s' ++ .formStart :: encodeFormula φ' := by
    -- Induction on `encodeVocab τ` (standard unique-delimiter split)
    have haux : ∀ {a b c d : List HdrTok}, HdrTok.envStart ∉ a → HdrTok.envStart ∉ b →
        a ++ .envStart :: c = b ++ .envStart :: d → a = b ∧ c = d := by
      intro a
      induction a with
      | nil =>
        intro b c d _ hb heq
        cases b with
        | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact ⟨rfl, heq.2⟩
        | cons x t =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          exact False.elim (hb (heq.1 ▸ List.mem_cons_self))
      | cons x t ih =>
        intro b c d ha hb heq
        cases b with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          exact False.elim (ha (heq.1.symm ▸ List.mem_cons_self))
        | cons y u =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, htail⟩ := heq
          obtain ⟨h1, h2⟩ := ih (fun hm => ha (List.mem_cons_of_mem _ hm))
            (fun hm => hb (List.mem_cons_of_mem _ hm)) htail
          exact ⟨congrArg (x :: ·) h1, h2⟩
    exact haux hnoEnv1 hnoEnv2 h1'
  have hτEq : τ = τ' := encodeVocab_injective hVocEq.1
  subst hτEq
  have hnoF1 : HdrTok.formStart ∉ encodeEnv s' := fun hm => by
    rcases encodeEnv_mem_tokens hm with h' | h' | h' <;> cases h'
  have hnoF2 : HdrTok.formStart ∉ encodeFormula φ' := encodeFormula_not_mem_formStart φ'
  obtain ⟨hRest, hForm⟩ := list_split_unique_sep HdrTok.formStart hnoF1 hnoF2 hVocEq.2
  have hφEq : φ = φ' := (encodeFormula_prefix_free (r₁ := []) (r₂ := []) (by simpa using hForm)).1
  subst hφEq
  exact ⟨rfl, rfl, hRest, HEq.rfl⟩

end GuardAndDecodeHelpers

/-! ### Part 1: Combined Evaluation (`evalMCProg`) and Combined Decision (`decideMCProg`) -/

section CombinedMachines

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}

/-- Combined `K`-Turing machine program parameterized by final value handler `onVal` (`outputTopK`
for value computation, `outputTopKNonzero` for deciding `FOKMC(O)`). -/
noncomputable def combinedMCProg (O : Set RelOp) (hO : bo.AllowsSet O) (onVal : MCProg K bo) :
    MCProg K bo :=
  mcGuardErr decode5BitPhase <|
  mcGuardErr (validateHdr (allowOpOf O)).toMCProg <|
  mcGuardErr validatePi <|
  (evalBodyMC (allowLeOf O) (allowLeOf_spec hO)).seq onVal

/-- Combined value-computing `K`-TM program: outputs `[evalFOPartial bo π s φ]` on valid
`encodeMCInput τ φ s π` (`0 < m`), else `[0]`. -/
noncomputable def evalMCProg (O : Set RelOp) (hO : bo.AllowsSet O) : MCProg K bo :=
  combinedMCProg O hO outputTopK

/-- Combined decision `K`-TM program deciding `FOKMC K bo O`. -/
noncomputable def decideMCProg (O : Set RelOp) (hO : bo.AllowsSet O) : MCProg K bo :=
  combinedMCProg O hO outputTopKNonzero

/-- Total execution theorem for `combinedMCProg` covering BOTH `outputTopK` (`isDecide = false`)
and `outputTopKNonzero` (`isDecide = true`) on every input `xs : List K`. -/
private theorem runs_combinedMCProg_total [Nontrivial K] (O : Set RelOp) (hO : bo.AllowsSet O)
    (isDecide : Bool) (xs : List K) :
    let onVal : MCProg K bo := if isDecide then outputTopKNonzero else outputTopK
    let M := (combinedMCProg (K := K) (bo := bo) O hO onVal).toMachine .rZero
    let N := xs.length
    (∀ (τ : RelVocab) (m : ℕ) (_ : 0 < m) (φ : FOFormula τ O) (s : List (ℕ × Fin m))
        (π : KInterp τ (Fin m) K),
      xs = encodeMCInput τ φ s π →
      let val := evalFOPartial bo π s φ
      let out : K := by classical exact if isDecide then (if val = 0 then 0 else 1) else val
      ∃ t ≤ 500000 * (N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size,
        M.HaltsWith xs [out] t ∧
        M.spaceUsed xs t ≤ 12 * N + φ.size * m + 40) ∧
    ((¬ ∃ (τ : RelVocab) (m : ℕ) (_ : 0 < m) (φ : FOFormula τ O) (s : List (ℕ × Fin m))
          (π : KInterp τ (Fin m) K), xs = encodeMCInput τ φ s π) →
      ∃ t ≤ 6000 * (N + 1) ^ 2 + 4000,
        M.HaltsWith xs [0] t ∧
        M.spaceUsed xs t ≤ 8 * N + 30) := by
  classical
  dsimp only
  set onVal : MCProg K bo := if isDecide then outputTopKNonzero else outputTopK
  set P := combinedMCProg (K := K) (bo := bo) O hO onVal
  set M := P.toMachine .rZero
  set N := xs.length
  set Tin := M.inputTape xs
  have hTin_le0 : ∀ i : ℤ, i ≤ 0 → Tin i = .inl MCAlpha.blank := fun i hi =>
    M.inputTape_apply_le_zero xs hi
  have hTin_xs : ∀ k : ℕ, (hk : k < N) → Tin (1 + (k : ℤ)) = .inr (xs[k]'hk) := fun k hk => by
    simpa [add_comm] using M.inputTape_apply_pos xs hk
  have hTin_gt : ∀ i : ℤ, (N : ℤ) < i → Tin i = .inl MCAlpha.blank := fun i hi =>
    M.inputTape_apply_gt xs hi
  -- Phase 1: `decode5BitPhase`.
  obtain ⟨T1, h1, t0, ht0, hrun0, hstk0, hres0⟩ :=
    runs_decode5BitPhase_total (K := K) (bo := bo) xs Tin hTin_le0 hTin_xs hTin_gt
  change t0 ≤ 12 * (N + 1) ^ 2 + 40 * (N + 1) + 40 at ht0
  set regs1 := Function.update (fun _ : MCReg => (0 : K)) .rOne 1
  have hr1_0 : regs1 .rZero = 0 := by simp [regs1]
  have hr1_1 : regs1 .rOne = 1 := by simp [regs1]
  have hValidToOut : ∀ {τ : RelVocab} {m : ℕ} (hm : 0 < m) {φ : FOFormula τ O}
      {s : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K},
      xs = encodeMCInput τ φ s π →
      let val := evalFOPartial bo π s φ
      let out : K := if isDecide then (if val = 0 then 0 else 1) else val
      ∃ t ≤ 500000 * (N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size,
        M.HaltsWith xs [out] t ∧ M.spaceUsed xs t ≤ 12 * N + φ.size * m + 40 := by
    intro τ m hm φ s π hxs
    dsimp only
    rcases hres0 with ⟨_, _, _, _, hnoDec⟩ | ⟨toks, pi, hnoEnd, hxsDec, hPost, hh1⟩
    · exact False.elim (hnoDec ⟨encodeHdrBody τ m φ s, encodeInterpFin τ π,
        encodeHdrBody_no_endHdr τ m φ s, hxs⟩)
    · obtain ⟨htoksEq, hpiEq⟩ := encodeToks_prefix_eq hnoEnd (encodeHdrBody_no_endHdr τ m φ s)
        (hxsDec.symm.trans hxs)
      subst htoksEq; subst hpiEq
      set toks := encodeHdrBody τ m φ s
      set pi := encodeInterpFin τ π
      set piStartPos : ℤ := (5 * (toks.length + 1) : ℤ)
      set wSepPos : ℤ := (N : ℤ) + 1
      have hN_eq : N = 5 * (toks.length + 1) + pi.length := by
        dsimp only [N]; rw [hxsDec, List.length_append, encodeToks_length]; simp
      have hwSepEq : piStartPos + (pi.length : ℤ) + 1 = wSepPos := by
        dsimp only [piStartPos, wSepPos]; omega
      have htoksLeN : toks.length ≤ N := by omega
      have hpiLeN : pi.length ≤ N := by omega
      have hmLeN : m ≤ N := by dsimp only [N]; rw [hxs]; exact m_le_encodeMCInput_length τ φ s π
      have hSizeLeN : φ.size ≤ N := by
        dsimp only [N]; rw [hxs]; exact size_le_encodeMCInput_length τ φ s π
      have hqLeS : φ.quantCount + 1 ≤ φ.size := quantCount_add_one_le_size φ
      have hqLeN : φ.quantCount ≤ N := by omega
      -- Build `ctx`.
      let ctx : EvalCtx τ m O φ s π := ⟨piStartPos, T1, hm, hPost⟩
      have hctxW : ctx.wSepPos = wSepPos := by
        dsimp only [EvalCtx.wSepPos_eq, EvalCtx.P_eq, ctx]
        rw [← encodeInterpFin_length τ π]; exact hwSepEq
      have hB_le : ctx.hdrEndPos.toNat ≤ 2 * N + 2 := by
        have := ctx.piStartPos_ge_one
        dsimp only [EvalCtx.hdrEndPos_eq]; rw [hctxW]
        have htoksEq : toks = encodeHdrBody τ m φ s := rfl
        rw [htoksEq] at htoksLeN
        dsimp only [wSepPos, EvalCtx.toks_eq]; omega
      set LTop := (rtEnvBody s []).length + envFrameBudget m φ
      set loAll := evalStepLo (φ.size + 1)
      set hiAll := max (6 * (N : ℤ) + 10) (evalStepHi ctx LTop)
      -- Phase 2: `validateHdr`.
      have hHdrT : HdrTape (symView T1) toks wSepPos :=
        hwSepEq ▸ postPhase0_hdrTape hPost (encodeHdrBody_no_endHdr τ m φ s)
      obtain ⟨AH, hH, t1, ht1, hrunH, hresH⟩ := runs_validateHdr_total (allowOpOf O) hHdrT
      rcases hresH with ⟨_, _, _, _, _, _, hAH, hhH⟩ | ⟨_, _, _, hnoH⟩
      · subst hAH; subst hhH
        have hrunHM := (SymProg.runs_toMCProg (K := K) (bo := bo) (validateHdr (allowOpOf O))
          hrunH regs1 T1 (fun i hi1 _ => postPhase0_symView_eq hPost (by omega))).mono_band
          (lo' := loAll) (hi' := hiAll)
          (by dsimp only [loAll, evalStepLo_eq, wSepPos]; omega)
          (by dsimp only [hiAll, wSepPos]; omega)
        have hT1Eq : (fun i => if wSepPos ≤ i ∧ i ≤ wSepPos + 2 * (toks.length : ℤ) + 4 then
            .inl (symView T1 i) else T1 i) = T1 := by
          funext i; split_ifs with h
          · exact (postPhase0_symView_eq hPost (by omega)).symm
          · rfl
        rw [hT1Eq] at hrunHM
        -- Phase 3: `validatePi`.
        obtain ⟨regs2, T2, h2, t2, hr2_0, hr2_1, ht2, hrunPi, hresPi⟩ :=
          runs_validatePi_total (K := K) (bo := bo) regs1 T1 hm hPost
        rw [hwSepEq] at hrunPi hresPi
        rcases hresPi with ⟨_, _, hT2Eq, hh2Eq⟩ | ⟨_, _, _, hnoPi⟩
        · subst T2; subst hh2Eq
          have hrunPi' := hrunPi.mono_band (lo' := loAll) (hi' := hiAll)
            (by dsimp only [loAll, evalStepLo_eq, piStartPos]; omega)
            (by dsimp only [hiAll, piStartPos, wSepPos, toks] at htoksLeN hpiLeN ⊢; omega)
          -- Phase 4: `evalBodyMC`.
          obtain ⟨regs3, T3, t3, hr3_0, hr3_1, ht3, hstk3, hrunEval⟩ :=
            runs_evalBodyMC (K := K) (bo := bo) hO ctx regs2
          change t3 ≤ 26000 * (ctx.hdrEndPos.toNat + 1) * (ctx.hdrEndPos.toNat + LTop + 1) *
            φ.size * m ^ φ.quantCount at ht3
          rw [hctxW] at hrunEval
          have hrunEval' := hrunEval.mono_band (lo' := loAll) (hi' := hiAll)
            (le_refl _) (le_max_right _ _)
          -- Phase 5: `onVal`.
          set val := evalFOPartial bo π s φ
          set out : K := if isDecide then (if val = 0 then 0 else 1) else val
          obtain ⟨TFin, tOut, htOut, hrunOut, hOut0, hOut1⟩ :
              ∃ (TFin : ℤ → MCAlpha ⊕ K) (tOut : ℕ), tOut ≤ 3 ∧
                onVal.Runs regs3 T3 0 regs3 TFin (-1) loAll hiAll tOut ∧
                TFin (-1) = .inr out ∧ TFin 0 = .inl MCAlpha.blank := by
            cases isDecide with
            | false =>
              obtain ⟨ho, h0, h1⟩ := runs_outputTopK (K := K) (bo := bo) regs3 T3 val hstk3
              exact ⟨_, 1, by omega,
                ho.mono_band (by dsimp only [loAll, evalStepLo_eq]; omega)
                  (by dsimp only [hiAll]; omega), h0, h1⟩
            | true =>
              obtain ⟨ho, h0, h1⟩ := runs_outputTopKNonzero (K := K) (bo := bo) regs3
                (by rw [hr3_0, hr2_0, hr1_0]) T3 val hstk3
              exact ⟨_, 3, le_refl 3,
                ho.mono_band (by dsimp only [loAll, evalStepLo_eq]; omega)
                  (by dsimp only [hiAll]; omega), h0, h1⟩
          -- Assemble full run of `P`!
          have hT1wSep : T1 wSepPos = .inl (.sym .wSep) := hwSepEq ▸ hPost.hwSep
          have hneErr : T1 wSepPos ≠ .inl (.sym .flagErr) := by rw [hT1wSep]; simp
          have hrun0' := hrun0.mono_band (lo' := loAll) (hi' := hiAll)
            (by dsimp only [loAll, evalStepLo_eq]; omega) (by dsimp only [hiAll]; omega)
          rw [hh1] at hrun0'
          have hFull := runs_mcGuardErr_ok hrun0' hneErr
            (runs_mcGuardErr_ok hrunHM hneErr
              (runs_mcGuardErr_ok hrunPi' hneErr (hrunEval'.seq hrunOut)
                (by dsimp only [loAll, evalStepLo_eq, wSepPos]; omega)
                (by dsimp only [hiAll, wSepPos]; omega))
              (by dsimp only [loAll, evalStepLo_eq, wSepPos]; omega)
              (by dsimp only [hiAll, wSepPos]; omega))
            (by dsimp only [loAll, evalStepLo_eq, wSepPos]; omega)
            (by dsimp only [hiAll, wSepPos]; omega)
          obtain ⟨hHaltM, hSpaceM⟩ := P.toMachine_halts_and_space .rZero xs [out] hFull
            (fun k hk => by
              have hk0 : k = 0 := by simp at hk; omega
              subst hk0; simpa using hOut0)
            (by simpa using hOut1)
          -- Time and space bounds!
          have hLTop_le : LTop ≤ N + φ.quantCount * m := by
            have h1 : (rtEnvBody s []).length = (encodeEnv s).length := by
              simp [rtEnvBody_eq, rtStaticEnv_eq, encodeEnv_eq, Function.comp_def]
            have h2 := envFrameBudget_le m φ
            have h3 : (encodeEnv s).length + (encodeFormula φ).length ≤ toks.length := by
              simp only [toks, encodeHdrBody_eq, List.length_append, List.length_cons,
                encodeUnary_length]
              omega
            dsimp only [LTop]; omega
          have hPaper := evalTime_le_paperBound (n := N) (m := m) (q := φ.quantCount)
            (s := φ.size) hqLeS hqLeN
          have hmaxM : max m 1 = m := max_eq_left hm
          have hB1 : ctx.hdrEndPos.toNat + 1 ≤ 3 * (N + 1) := by omega
          have hWTop : ctx.hdrEndPos.toNat + LTop + 1 ≤ 3 * (N + φ.quantCount * m + 1) := by omega
          have ht3Bound : t3 ≤ 468000 * (N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size := by
            have hmul1 : (ctx.hdrEndPos.toNat + 1) * (ctx.hdrEndPos.toNat + LTop + 1) ≤
                9 * ((N + 1) * (N + φ.quantCount * m + 1)) := by
              have := Nat.mul_le_mul hB1 hWTop
              have hr : 3 * (N + 1) * (3 * (N + φ.quantCount * m + 1)) =
                  9 * ((N + 1) * (N + φ.quantCount * m + 1)) := by ring
              omega
            have hmul2 := Nat.mul_le_mul_right (φ.size * m ^ φ.quantCount)
              (Nat.mul_le_mul_left 26000 hmul1)
            have hr1 : 26000 * ((ctx.hdrEndPos.toNat + 1) * (ctx.hdrEndPos.toNat + LTop + 1)) *
                (φ.size * m ^ φ.quantCount) =
                26000 * (ctx.hdrEndPos.toNat + 1) * (ctx.hdrEndPos.toNat + LTop + 1) *
                φ.size * m ^ φ.quantCount := by ring
            have hr2 : 26000 * (9 * ((N + 1) * (N + φ.quantCount * m + 1))) *
                (φ.size * m ^ φ.quantCount) =
                234000 * ((N + 1) * (N + φ.quantCount * m + 1) * φ.size *
                (max m 1) ^ φ.quantCount) := by rw [hmaxM]; ring
            have hmul3 := Nat.mul_le_mul_left 234000 hPaper
            have hr3 : 234000 * (2 * (N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size) =
                468000 * (N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size := by ring
            omega
          have hNsqPos : 1 ≤ φ.size * (max m 1) ^ φ.size :=
            Nat.mul_pos (FOFormula.size_pos φ) (Nat.one_le_pow _ _ (le_max_right m 1))
          have htoksLenEq : (encodeHdrBody τ m φ s).length = toks.length := rfl
          have hPreBound : t0 + t1 + t2 + 10 ≤ 6000 * (N + 1) ^ 2 := by
            have ht1' : t1 ≤ (N + 3) * (15 * N + 120) :=
              ht1.trans (Nat.mul_le_mul (by omega) (by omega))
            have ht2' : t2 ≤ (24 * N + 30) * (40 * N + 100) :=
              ht2.trans (Nat.mul_le_mul (by omega) (by omega))
            have hexp1 : (N + 3) * (15 * N + 120) + (24 * N + 30) * (40 * N + 100) +
                (12 * (N + 1) ^ 2 + 40 * (N + 1) + 40) + 10 ≤ 6000 * (N + 1) ^ 2 := by
              nlinarith only
            omega
          have hPreMul : 6000 * (N + 1) ^ 2 ≤
              6000 * (N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size := by
            have h1 := Nat.le_mul_of_pos_right (6000 * (N + 1) ^ 2) hNsqPos
            simpa [mul_assoc] using h1
          have hSpaceBound : (max hiAll (max (N : ℤ) (-1 + (1 : ℤ) - 1)) - min loAll 1 + 1).toNat ≤
              12 * N + φ.size * m + 40 := by
            have hhiEval : evalStepHi ctx LTop ≤ 10 * (N : ℤ) + (φ.size * m : ℕ) + 28 := by
              have hP_le : ctx.P ≤ N := by
                dsimp only [EvalCtx.P_eq, ctx]; rw [← encodeInterpFin_length τ π]; exact hpiLeN
              have hqm : φ.quantCount * m ≤ φ.size * m :=
                Nat.mul_le_mul_right m (by omega)
              have hB_Z : ctx.hdrEndPos ≤ 2 * (N : ℤ) + 2 := by
                have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.hdrEndPos_eq]; rw [hctxW]
                dsimp only [wSepPos, EvalCtx.toks_eq]; omega
              dsimp only [evalStepHi_eq, EvalCtx.toks_eq]; omega
            have hhiAll : hiAll ≤ 10 * (N : ℤ) + (φ.size * m : ℕ) + 28 := by
              dsimp only [hiAll]; omega
            have hloAll : -(N : ℤ) - 4 ≤ loAll := by dsimp only [loAll, evalStepLo_eq]; omega
            omega
          have hSumTime : 6000 * (N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size +
              468000 * (N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size ≤
              500000 * (N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size := by
            have h1 := Nat.mul_le_mul_right ((N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size)
              (show 474000 ≤ 500000 by omega)
            have h2 : 474000 * ((N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size) =
                6000 * (N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size +
                468000 * (N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size := by ring
            have h3 : 500000 * ((N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size) =
                500000 * (N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size := by ring
            linarith only [h1, h2, h3]
          refine ⟨_, ?_, hHaltM, hSpaceM.trans (by simpa using hSpaceBound)⟩
          linarith only [hPreBound, hPreMul, ht3Bound, htOut, hSumTime]
        · exact False.elim (hnoPi ⟨π, rfl⟩)
      · exact False.elim (hnoH ⟨m, τ, allowOpOf_set (O := O).symm ▸ φ, s, hm, by
          rw [encodeHdrBody_cast_ops]⟩)
  refine ⟨fun τ m hm φ s π hxs => hValidToOut hm hxs, fun hInvalid => ?_⟩
  -- Invalid input branch: at least one of Phases 1–3 outputs `.flagErr` and `mcGuardErr` halts
  -- with `[0]` in `O(N²)` time and `O(N)` space.
  set loE : ℤ := -1
  set hiE : ℤ := 6 * (N : ℤ) + 12
  rcases hres0 with ⟨h1lo, h1hi, herr0, _, _⟩ | ⟨toks, pi, hnoEnd, hxsDec, hPost, hh1⟩
  · have hrun0' := hrun0.mono_band (lo' := loE) (hi' := hiE) (le_refl _)
      (by dsimp only [hiE]; omega)
    obtain ⟨hG, hG0, hG1⟩ := runs_mcGuardErr_err
      (P₂ := mcGuardErr (validateHdr (allowOpOf O)).toMCProg
      (mcGuardErr validatePi ((evalBodyMC (allowLeOf O) (allowLeOf_spec hO)).seq onVal)))
      hrun0' herr0 (by dsimp only [loE]; omega) (by dsimp only [hiE]; omega)
    obtain ⟨hHaltM, hSpaceM⟩ := P.toMachine_halts_and_space .rZero xs [0] hG
      (fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simp)
      (by simp)
    refine ⟨t0 + 3 + 1, by nlinarith only [ht0], hHaltM, hSpaceM.trans (by
      simp only [List.length_singleton, Nat.cast_one]
      dsimp only [loE, hiE]; omega)⟩
  · set piStartPos : ℤ := (5 * (toks.length + 1) : ℤ)
    set wSepPos : ℤ := (N : ℤ) + 1
    have hN_eq : N = 5 * (toks.length + 1) + pi.length := by
      dsimp only [N]; rw [hxsDec, List.length_append, encodeToks_length]; simp
    have hwSepEq : piStartPos + (pi.length : ℤ) + 1 = wSepPos := by
      dsimp only [piStartPos, wSepPos]; omega
    have htoksLeN : toks.length ≤ N := by omega
    have hpiLeN : pi.length ≤ N := by omega
    have hT1wSep : T1 wSepPos = .inl (.sym .wSep) := hwSepEq ▸ hPost.hwSep
    have hneErr : T1 wSepPos ≠ .inl (.sym .flagErr) := by rw [hT1wSep]; simp
    have hrun0' := hrun0.mono_band (lo' := loE) (hi' := hiE) (le_refl _)
      (by dsimp only [hiE]; omega)
    rw [hh1] at hrun0'
    have hHdrT : HdrTape (symView T1) toks wSepPos := hwSepEq ▸ postPhase0_hdrTape hPost hnoEnd
    obtain ⟨AH, hH, t1, ht1, hrunH, hresH⟩ := runs_validateHdr_total (allowOpOf O) hHdrT
    have hrunHM := (SymProg.runs_toMCProg (K := K) (bo := bo) (validateHdr (allowOpOf O))
      hrunH regs1 T1 (fun i hi1 _ => postPhase0_symView_eq hPost (by omega))).mono_band
      (lo' := loE) (hi' := hiE) (by dsimp only [loE, wSepPos]; omega)
      (by dsimp only [hiE, wSepPos]; omega)
    rcases hresH with ⟨m, τ, φ, s, hm, htoksEq, hAH, hhH⟩ | ⟨hHlo, hHhi, herrH, _⟩
    · subst hAH; subst hhH
      have hT1Eq : (fun i => if wSepPos ≤ i ∧ i ≤ wSepPos + 2 * (toks.length : ℤ) + 4 then
          .inl (symView T1 i) else T1 i) = T1 := by
        funext i; split_ifs with h
        · exact (postPhase0_symView_eq hPost (by omega)).symm
        · rfl
      rw [hT1Eq] at hrunHM
      let hφO : FOFormula τ O := allowOpOf_set (O := O) ▸ φ
      have htoksEq' : toks = encodeHdrBody τ m hφO s := by
        rw [htoksEq, encodeHdrBody_cast_ops]
      rw [htoksEq'] at hPost
      obtain ⟨regs2, T2, h2, t2, _, _, ht2, hrunPi, hresPi⟩ :=
        runs_validatePi_total (K := K) (bo := bo) regs1 T1 hm hPost
      rw [hwSepEq] at hrunPi hresPi
      rw [← htoksEq'] at hrunPi hresPi ht2
      rcases hresPi with ⟨π, hpiEq, _, _⟩ | ⟨h2lo, h2hi, herrPi, _⟩
      · exact False.elim (hInvalid ⟨τ, m, hm, hφO, s, π, by
          rw [hxsDec, htoksEq', ← hpiEq]; rfl⟩)
      · have hrunPi' := hrunPi.mono_band (lo' := loE) (hi' := hiE)
          (by dsimp only [loE, piStartPos]; omega)
          (by dsimp only [hiE, piStartPos, wSepPos]; omega)
        obtain ⟨hG3, hG0, hG1⟩ := runs_mcGuardErr_err
          (P₂ := (evalBodyMC (allowLeOf O) (allowLeOf_spec hO)).seq onVal)
          hrunPi' herrPi (by dsimp only [loE, piStartPos] at h2lo ⊢; omega)
          (by dsimp only [hiE, piStartPos, wSepPos] at h2hi ⊢; omega)
        have hFull := runs_mcGuardErr_ok hrun0' hneErr
          (runs_mcGuardErr_ok hrunHM hneErr hG3
            (by dsimp only [loE, wSepPos]; omega) (by dsimp only [hiE, wSepPos]; omega))
          (by dsimp only [loE, wSepPos]; omega) (by dsimp only [hiE, wSepPos]; omega)
        obtain ⟨hHaltM, hSpaceM⟩ := P.toMachine_halts_and_space .rZero xs [0] hFull
          (fun k hk => by
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0; simp)
          (by simp)
        have ht1' : t1 ≤ (N + 3) * (15 * N + 120) :=
          ht1.trans (Nat.mul_le_mul (by omega) (by omega))
        have ht2' : t2 ≤ (24 * N + 30) * (40 * N + 100) :=
          ht2.trans (Nat.mul_le_mul (by omega) (by omega))
        refine ⟨_, by nlinarith only [ht0, ht1', ht2'], hHaltM, hSpaceM.trans (by
          simp only [List.length_singleton, Nat.cast_one]
          dsimp only [loE, hiE, piStartPos, wSepPos] at h2lo h2hi ⊢; omega)⟩
    · have herrM : (fun i => if wSepPos ≤ i ∧ i ≤ wSepPos + 2 * (toks.length : ℤ) + 4 then
          .inl (AH i) else T1 i) hH = .inl (.sym .flagErr) := by
        dsimp only; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hHlo, hHhi⟩ h), herrH]
      obtain ⟨hG2, hG0, hG1⟩ := runs_mcGuardErr_err
        (P₂ := mcGuardErr validatePi ((evalBodyMC (allowLeOf O) (allowLeOf_spec hO)).seq onVal))
        hrunHM herrM (by dsimp only [loE, wSepPos] at hHlo ⊢; omega)
        (by dsimp only [hiE, wSepPos] at hHhi ⊢; omega)
      have hFull := runs_mcGuardErr_ok hrun0' hneErr hG2
        (by dsimp only [loE, wSepPos]; omega) (by dsimp only [hiE, wSepPos]; omega)
      obtain ⟨hHaltM, hSpaceM⟩ := P.toMachine_halts_and_space .rZero xs [0] hFull
        (fun k hk => by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; simp)
        (by simp)
      have ht1' : t1 ≤ (N + 3) * (15 * N + 120) :=
        ht1.trans (Nat.mul_le_mul (by omega) (by omega))
      refine ⟨_, by nlinarith only [ht0, ht1'], hHaltM, hSpaceM.trans (by
        simp only [List.length_singleton, Nat.cast_one]
        dsimp only [loE, hiE, wSepPos] at hHlo hHhi ⊢; omega)⟩

/-- On any valid encoded input `xs = encodeMCInput τ φ s π` (`0 < m`), the `K`-Turing machine
`(evalMCProg O hO).toMachine .rZero` computes `[evalFOPartial bo π s φ]` in time
`O(n² · |φ| · (max m 1)^{|φ|})` and space `O(n + |φ| · m)`. -/
theorem evalMCProg_halts_valid [Nontrivial K] (O : Set RelOp) (hO : bo.AllowsSet O)
    (τ : RelVocab) {m : ℕ} (hm : 0 < m) (φ : FOFormula τ O) (s : List (ℕ × Fin m))
    (π : KInterp τ (Fin m) K) :
    let M := (evalMCProg (K := K) (bo := bo) O hO).toMachine .rZero
    let xs := encodeMCInput τ φ s π
    ∃ t ≤ 500000 * (xs.length + 1) ^ 2 * φ.size * (max m 1) ^ φ.size,
      M.HaltsWith xs [evalFOPartial bo π s φ] t ∧
      M.spaceUsed xs t ≤ 12 * xs.length + φ.size * m + 40 := by
  have h := (runs_combinedMCProg_total (K := K) (bo := bo) O hO false
    (encodeMCInput τ φ s π)).1 τ m hm φ s π rfl
  simpa [evalMCProg, combinedMCProg] using h

/-- `(decideMCProg O hO).toMachine .rZero` decides `FOKMC K bo O` in `O(n²)` space (with explicit
time bound for `ComputesInTimeAndSpace`). -/
theorem decideMCProg_computes_FOKMC [Nontrivial K] (O : Set RelOp) (hO : bo.AllowsSet O) :
    let M := (decideMCProg (K := K) (bo := bo) O hO).toMachine .rZero
    M.ComputesInTimeAndSpace (BSSMachine.charFun (FOKMC K bo O))
      (fun n => 500000 * (n + 1) ^ 3 * (n + 1) ^ n + 6000 * (n + 1) ^ 2 + 4000)
      (fun n => 13 * (n + 1) ^ 2 + 40) := by
  classical
  dsimp only
  rw [KTuringMachine.computesInTimeAndSpace_iff]
  intro xs
  set N := xs.length
  obtain ⟨hVal, hInv⟩ := runs_combinedMCProg_total (K := K) (bo := bo) O hO true xs
  by_cases hEnc : ∃ (τ : RelVocab) (m : ℕ) (_ : 0 < m) (φ : FOFormula τ O)
      (s : List (ℕ × Fin m)) (π : KInterp τ (Fin m) K), xs = encodeMCInput τ φ s π
  · obtain ⟨τ, m, hm, φ, s, π, hxs⟩ := hEnc
    obtain ⟨t, ht, hHalt, hSpace⟩ := hVal τ m hm φ s π hxs
    simp only [↓reduceIte] at hHalt hSpace
    have hmLeN : m ≤ N := by dsimp only [N]; rw [hxs]; exact m_le_encodeMCInput_length τ φ s π
    have hSizeLeN : φ.size ≤ N := by
      dsimp only [N]; rw [hxs]; exact size_le_encodeMCInput_length τ φ s π
    have hMemIff : xs ∈ FOKMC K bo O ↔ evalFOPartial bo π s φ ≠ 0 := by
      constructor
      · rintro ⟨τ', m', hm', φ', s', π', hxs', hne⟩
        obtain ⟨hτ, hmEq, hφ, hs, hpi⟩ := encodeMCInput_injective (hxs.symm.trans hxs')
        subst hτ; subst hmEq; cases hφ; cases hs
        have hπEq := encodeInterpFin_injective τ hm hpi
        subst hπEq; exact hne
      · intro hne; exact ⟨τ, m, hm, φ, s, π, hxs, hne⟩
    have hCharEq : [if evalFOPartial bo π s φ = 0 then (0 : K) else 1] =
        BSSMachine.charFun (FOKMC K bo O) xs := by
      simp only [BSSMachine.charFun_eq_ite, hMemIff]
      by_cases hv : evalFOPartial bo π s φ = 0 <;> simp [hv]
    rw [hCharEq] at hHalt
    have htLe : t ≤ 500000 * (N + 1) ^ 3 * (N + 1) ^ N + 6000 * (N + 1) ^ 2 + 4000 := by
      have h1 : φ.size ≤ N + 1 := by omega
      have h2 : (max m 1) ^ φ.size ≤ (N + 1) ^ N := by
        calc (max m 1) ^ φ.size ≤ (N + 1) ^ φ.size := Nat.pow_le_pow_left (by omega) _
          _ ≤ (N + 1) ^ N := Nat.pow_le_pow_right (by omega) hSizeLeN
      have h3 : 500000 * (N + 1) ^ 2 * φ.size * (max m 1) ^ φ.size ≤
          500000 * (N + 1) ^ 3 * (N + 1) ^ N := by
        have hm1 := Nat.mul_le_mul (Nat.mul_le_mul_left (500000 * (N + 1) ^ 2) h1) h2
        have hpow : 500000 * (N + 1) ^ 2 * (N + 1) * (N + 1) ^ N =
            500000 * (N + 1) ^ 3 * (N + 1) ^ N := by ring
        omega
      dsimp only [N] at ht h3 ⊢; omega
    have hSpLe : 12 * N + φ.size * m + 40 ≤ 13 * (N + 1) ^ 2 + 40 := by
      have : φ.size * m ≤ N * N := Nat.mul_le_mul hSizeLeN hmLeN
      nlinarith only [this]
    dsimp only [decideMCProg]
    exact ⟨hHalt.mono htLe,
      (ktm_spaceUsed_le_of_haltsWith_mono _ hHalt htLe).trans (hSpace.trans hSpLe)⟩
  · obtain ⟨t, ht, hHalt, hSpace⟩ := hInv hEnc
    simp only [↓reduceIte] at hHalt hSpace
    have hnotMem : xs ∉ FOKMC K bo O := fun ⟨τ, m, hm, φ, s, π, hxs, _⟩ =>
      hEnc ⟨τ, m, hm, φ, s, π, hxs⟩
    have hCharEq : [(0 : K)] = BSSMachine.charFun (FOKMC K bo O) xs := by
      simp [BSSMachine.charFun_eq_ite, hnotMem]
    rw [hCharEq] at hHalt
    have htLe : t ≤ 500000 * (N + 1) ^ 3 * (N + 1) ^ N + 6000 * (N + 1) ^ 2 + 4000 := by
      dsimp only [N] at ht ⊢; omega
    have hSpLe : 8 * N + 30 ≤ 13 * (N + 1) ^ 2 + 40 := by nlinarith only
    dsimp only [decideMCProg]
    exact ⟨hHalt.mono htLe,
      (ktm_spaceUsed_le_of_haltsWith_mono _ hHalt htLe).trans (hSpace.trans hSpLe)⟩

end CombinedMachines

/-! ### Part 2: Fixed-Formula Decision (`fixedMCProg` for `FOKMCFixed`) -/

section FixedFormulaMachine

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}

/-- Fixed-formula `K`-Turing machine program deciding `FOKMCFixed K bo φ` in polynomial time. -/
noncomputable def fixedMCProg (τ : RelVocab) {O : Set RelOp} (φ : FOFormula τ O)
    (hO : bo.AllowsSet O) : MCProg K bo :=
  mcGuardErr decode5BitPhase <|
  mcGuardErr (spliceFixedHdr τ φ).toMCProg <|
  mcGuardErr (validateHdr (allowOpOf O)).toMCProg <|
  mcGuardErr validatePi <|
  (evalBodyMC (allowLeOf O) (allowLeOf_spec hO)).seq outputTopKNonzero

private theorem fixed_pre_time_le {N Kφ t0 tSp t1 t2 : ℕ}
    (hKφ : 4 ≤ Kφ)
    (ht0 : t0 ≤ 12 * (N + 1) ^ 2 + 40 * (N + 1) + 40)
    (htSp : tSp ≤ (Kφ + 4) * (6 * N + 12) + 2 * Kφ + 20)
    (ht1 : t1 ≤ (N + Kφ + 3) * (15 * (N + Kφ) + 120))
    (ht2 : t2 ≤ (24 * N + 12 * Kφ + 30) * (40 * N + 20 * Kφ + 100)) :
    t0 + tSp + t1 + t2 + 20 ≤ 100000 * (Kφ + 10) ^ 2 * (N + 1) ^ 2 := by
  have hSum : N + Kφ + 10 ≤ (Kφ + 10) * (N + 1) := by nlinarith only [hKφ]
  have hSq : (N + Kφ + 10) ^ 2 ≤ (Kφ + 10) ^ 2 * (N + 1) ^ 2 := by
    calc (N + Kφ + 10) ^ 2 ≤ ((Kφ + 10) * (N + 1)) ^ 2 := Nat.pow_le_pow_left hSum 2
      _ = (Kφ + 10) ^ 2 * (N + 1) ^ 2 := by ring
  have h1 : t0 + tSp + t1 + t2 + 20 ≤ 10000 * (N + Kφ + 10) ^ 2 := by
    nlinarith only [ht0, htSp, ht1, ht2, hKφ]
  have h2 := Nat.mul_le_mul_left 10000 hSq
  have h3 := Nat.mul_le_mul_right ((Kφ + 10) ^ 2 * (N + 1) ^ 2) (show 10000 ≤ 100000 by omega)
  have hEq : 100000 * ((Kφ + 10) ^ 2 * (N + 1) ^ 2) =
      100000 * (Kφ + 10) ^ 2 * (N + 1) ^ 2 := by ring
  linarith only [h1, h2, h3, hEq]

/-- `(fixedMCProg τ φ hO).toMachine .rZero` decides `FOKMCFixed K bo φ` in polynomial time
`O((n + 1)^{|φ| + 2})` and linear space `O(n)`. -/
theorem fixedMCProg_computes_FOKMCFixed [Nontrivial K] (τ : RelVocab) {O : Set RelOp}
    (φ : FOFormula τ O) (hO : bo.AllowsSet O) :
    let Kφ := (encodeVocab τ).length + (encodeFormula φ).length + 4
    let Cφ := 500000 * (Kφ + 10) ^ 2 * (φ.size + 4) ^ 2
    let M := (fixedMCProg (K := K) (bo := bo) τ φ hO).toMachine .rZero
    M.ComputesInTimeAndSpace (BSSMachine.charFun (FOKMCFixed K bo φ))
      (fun n => Cφ * (n + 1) ^ (φ.size + 2) + Cφ)
      (fun n => (φ.size + 14) * n + 6 * Kφ + 60) := by
  classical
  dsimp only
  set Kφ := (encodeVocab τ).length + (encodeFormula φ).length + 4
  set Cφ := 500000 * (Kφ + 10) ^ 2 * (φ.size + 4) ^ 2
  set P := fixedMCProg (K := K) (bo := bo) τ φ hO
  set M := P.toMachine .rZero
  rw [KTuringMachine.computesInTimeAndSpace_iff]
  intro xs
  set N := xs.length
  set Tin := M.inputTape xs
  have hTin_le0 : ∀ i : ℤ, i ≤ 0 → Tin i = .inl MCAlpha.blank := fun i hi =>
    M.inputTape_apply_le_zero xs hi
  have hTin_xs : ∀ k : ℕ, (hk : k < N) → Tin (1 + (k : ℤ)) = .inr (xs[k]'hk) := fun k hk => by
    simpa [add_comm] using M.inputTape_apply_pos xs hk
  have hTin_gt : ∀ i : ℤ, (N : ℤ) < i → Tin i = .inl MCAlpha.blank := fun i hi =>
    M.inputTape_apply_gt xs hi
  -- Phase 1: `decode5BitPhase`.
  obtain ⟨T1, h1, t0, ht0, hrun0, _, hres0⟩ :=
    runs_decode5BitPhase_total (K := K) (bo := bo) xs Tin hTin_le0 hTin_xs hTin_gt
  change t0 ≤ 12 * (N + 1) ^ 2 + 40 * (N + 1) + 40 at ht0
  set regs1 := Function.update (fun _ : MCReg => (0 : K)) .rOne 1
  have hr1_0 : regs1 .rZero = 0 := by simp [regs1]
  have hKφ_ge : 4 ≤ Kφ := by dsimp only [Kφ]; omega
  have hNpow2 : (N + 1) ^ 2 ≤ (N + 1) ^ (φ.size + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hSize1 : 1 ≤ φ.size := FOFormula.size_pos φ
  have h100kLeC : 100000 * (Kφ + 10) ^ 2 ≤ Cφ := by
    have h1 : 100000 ≤ 500000 * (φ.size + 4) ^ 2 := by nlinarith only [hSize1]
    have hm := Nat.mul_le_mul_left ((Kφ + 10) ^ 2) h1
    have hr : (Kφ + 10) ^ 2 * (500000 * (φ.size + 4) ^ 2) = Cφ := by dsimp only [Cφ]; ring
    linarith only [hm, hr]
  set loAll : ℤ := evalStepLo (φ.size + 1)
  set hiAll : ℤ := (((φ.size + 11) * N + 5 * Kφ + 40 : ℕ) : ℤ)
  have hmulN11 : (φ.size + 11) * N = φ.size * N + 11 * N := by ring
  have hmulN14 : (φ.size + 14) * N = φ.size * N + 14 * N := by ring
  have h12N : 12 * N ≤ (φ.size + 11) * N := Nat.mul_le_mul_right N (by omega)
  have hSpaceAll : ∀ {hFin : ℤ} {c : K}, loAll ≤ hFin → hFin ≤ hiAll →
      (max hiAll (max (N : ℤ) (hFin + ([c].length : ℤ) - 1)) - min loAll 1 + 1).toNat ≤
        (φ.size + 14) * N + 6 * Kφ + 60 := by
    intro hFin c _ hhF
    simp only [List.length_singleton, Nat.cast_one]
    have hsz : φ.size ≤ Kφ := by
      have := size_le_encodeFormula_length φ; dsimp only [Kφ]; omega
    dsimp only [loAll, hiAll, evalStepLo_eq] at hhF ⊢; omega
  rcases hres0 with ⟨h1lo, h1hi, herr0, _, hnoDec⟩ | ⟨toks, pi, hnoEnd, hxsDec, hPost, hh1⟩
  · have hnotMem : xs ∉ FOKMCFixed K bo φ := fun ⟨m, _, s, π, hxs, _⟩ =>
      hnoDec ⟨encodeFixedHdrBody m s, encodeInterpFin τ π, encodeFixedHdrBody_no_endHdr m s, hxs⟩
    have hrun0' := hrun0.mono_band (lo' := loAll) (hi' := hiAll)
      (by dsimp only [loAll, evalStepLo_eq]; omega) (by dsimp only [hiAll]; omega)
    obtain ⟨hG, hG0, hG1⟩ := runs_mcGuardErr_err
      (P₂ := mcGuardErr (spliceFixedHdr τ φ).toMCProg
        (mcGuardErr (validateHdr (allowOpOf O)).toMCProg
          (mcGuardErr validatePi
            ((evalBodyMC (allowLeOf O) (allowLeOf_spec hO)).seq outputTopKNonzero))))
      hrun0' herr0 (by dsimp only [loAll, evalStepLo_eq]; omega) (by dsimp only [hiAll]; omega)
    obtain ⟨hHaltM, hSpaceM⟩ := P.toMachine_halts_and_space .rZero xs [0] hG
      (fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simp)
      (by simp)
    have hChar : [(0 : K)] = BSSMachine.charFun (FOKMCFixed K bo φ) xs := by
      simp [BSSMachine.charFun_eq_ite, hnotMem]
    rw [hChar] at hHaltM
    have htLe : t0 + 3 + 1 ≤ Cφ * (N + 1) ^ (φ.size + 2) + Cφ := by
      have h1 : t0 + 4 ≤ 100 * (N + 1) ^ 2 := by nlinarith only [ht0]
      have h2 : 100 ≤ Cφ := by nlinarith only [h100kLeC, hKφ_ge]
      exact h1.trans ((Nat.mul_le_mul h2 hNpow2).trans (Nat.le_add_right _ _))
    exact ⟨hHaltM.mono htLe, (ktm_spaceUsed_le_of_haltsWith_mono _ hHaltM htLe).trans
      (hSpaceM.trans (hSpaceAll (by dsimp only [loAll, evalStepLo_eq]; omega)
        (by dsimp only [hiAll]; omega)))⟩
  · set piStartPos : ℤ := (5 * (toks.length + 1) : ℤ)
    set wSepPos : ℤ := (N : ℤ) + 1
    have hN_eq : N = 5 * (toks.length + 1) + pi.length := by
      dsimp only [N]; rw [hxsDec, List.length_append, encodeToks_length]; simp
    have hwSepEq : piStartPos + (pi.length : ℤ) + 1 = wSepPos := by
      dsimp only [piStartPos, wSepPos]; omega
    have htoksLeN : toks.length ≤ N := by omega
    have hpiLeN : pi.length ≤ N := by omega
    have hT1wSep : T1 wSepPos = .inl (.sym .wSep) := hwSepEq ▸ hPost.hwSep
    have hneErr1 : T1 wSepPos ≠ .inl (.sym .flagErr) := by rw [hT1wSep]; simp
    have hloW : loAll ≤ wSepPos := by dsimp only [loAll, evalStepLo_eq, wSepPos]; omega
    have hhiW : wSepPos ≤ hiAll := by dsimp only [hiAll, wSepPos]; omega
    have hrun0' := hrun0.mono_band (lo' := loAll) (hi' := hiAll)
      (by dsimp only [loAll, evalStepLo_eq]; omega) (by dsimp only [hiAll]; omega)
    rw [hh1] at hrun0'
    -- Phase 2: `spliceFixedHdr τ φ`.
    have hHdrT : HdrTape (symView T1) toks wSepPos := hwSepEq ▸ postPhase0_hdrTape hPost hnoEnd
    obtain ⟨ASp, hSp, tSp, htSp, hrunSp, hresSp⟩ := runs_spliceFixedHdr τ φ hHdrT
    have htSp' : tSp ≤ (Kφ + 4) * (6 * N + 12) + 2 * Kφ + 20 := by
      have h1 : 1 + (encodeVocab τ).length + 4 ≤ Kφ + 4 := by dsimp only [Kφ]; omega
      have h2 : 1 + (encodeFormula φ).length ≤ Kφ := by dsimp only [Kφ]; omega
      have hm1 := Nat.mul_le_mul h1 (show 6 * toks.length + 12 ≤ 6 * N + 12 by omega)
      exact htSp.trans (Nat.add_le_add_right (Nat.add_le_add hm1 (Nat.mul_le_mul_left 2 h2)) 20)
    set hiSp := wSepPos + (toks.length : ℤ) + ((1 + (encodeVocab τ).length : ℕ) : ℤ) +
      ((1 + (encodeFormula φ).length : ℕ) : ℤ) + 2
    have hrunSpM := (SymProg.runs_toMCProg (K := K) (bo := bo) (spliceFixedHdr τ φ) hrunSp
      regs1 T1 (fun i hi1 _ => postPhase0_symView_eq hPost (by omega))).mono_band
      (lo' := loAll) (hi' := hiAll) hloW
      (by dsimp only [hiAll, hiSp, wSepPos, Kφ]; omega)
    set TSp := fun i => if wSepPos ≤ i ∧ i ≤ hiSp then .inl (ASp i) else T1 i
    rcases hresSp with ⟨m, rest, hm, htoksSp, hHdrSp, hhSp⟩ | ⟨hSplo, hSphi, herrSp, hnoSp⟩
    · subst hhSp
      set toks' := (HdrTok.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
        (.envStart :: rest) ++ (.formStart :: encodeFormula φ)
      have htoks'Len : toks'.length = toks.length + (1 + (encodeVocab τ).length) +
          (1 + (encodeFormula φ).length) := by
        rw [htoksSp]; simp [toks', List.length_append, List.length_cons]; omega
      have htoks'Le : toks'.length ≤ N + Kφ := by dsimp only [Kφ]; omega
      have hPostSp : PostPhase0 TSp toks' pi piStartPos := by
        simpa only [hwSepEq] using postPhase0_of_hdrTape hPost (by omega)
          (by dsimp only [hiSp]; omega) (hwSepEq.symm ▸ hHdrSp)
      have hTSpwSep : TSp wSepPos = .inl (.sym .wSep) := hwSepEq ▸ hPostSp.hwSep
      have hneErrSp : TSp wSepPos ≠ .inl (.sym .flagErr) := by rw [hTSpwSep]; simp
      have hnoEnd' : ∀ t ∈ toks', t ≠ .endHdr := by
        intro t ht
        simp only [toks', List.mem_append, List.mem_cons] at ht
        rcases ht with (((rfl | hm') | (rfl | hv)) | (rfl | hr)) | (rfl | hf)
        · decide
        · exact encodeUnary_no_endHdr m t hm'
        · decide
        · exact encodeVocab_no_endHdr τ t hv
        · decide
        · exact hnoEnd t (by rw [htoksSp]; simp [hr])
        · decide
        · exact encodeFormula_no_endHdr φ t hf
      -- Phase 3: `validateHdr (allowOpOf O)`.
      have hHdrSp' : HdrTape (symView TSp) toks' wSepPos :=
        hwSepEq ▸ postPhase0_hdrTape hPostSp hnoEnd'
      obtain ⟨AH, hH, t1, ht1, hrunH, hresH⟩ := runs_validateHdr_total (allowOpOf O) hHdrSp'
      have ht1' : t1 ≤ (N + Kφ + 3) * (15 * (N + Kφ) + 120) :=
        ht1.trans (Nat.mul_le_mul (by linarith only [htoks'Le]) (by linarith only [htoks'Le]))
      have hrunHM := (SymProg.runs_toMCProg (K := K) (bo := bo) (validateHdr (allowOpOf O))
        hrunH regs1 TSp (fun i hi1 _ => postPhase0_symView_eq hPostSp (by omega))).mono_band
        (lo' := loAll) (hi' := hiAll) hloW
        (by dsimp only [hiAll, wSepPos, Kφ]; omega)
      rcases hresH with ⟨m', τ', φ', s', hm', htoks'Eq, hAH, hhH⟩ | ⟨hHlo, hHhi, herrH, hnoH⟩
      · subst hAH; subst hhH
        have hTSpEq : (fun i => if wSepPos ≤ i ∧ i ≤ wSepPos + 2 * (toks'.length : ℤ) + 4 then
            .inl (symView TSp i) else TSp i) = TSp := by
          funext i; split_ifs with h
          · exact (postPhase0_symView_eq hPostSp (by omega)).symm
          · rfl
        rw [hTSpEq] at hrunHM
        let hφ'O : FOFormula τ' O := allowOpOf_set (O := O) ▸ φ'
        have htoks'Eq' : toks' = encodeHdrBody τ' m' hφ'O s' := by
          rw [htoks'Eq, encodeHdrBody_cast_ops]
        obtain ⟨hmEq, hτEq, hRestEq, hφHEq⟩ := fixed_splice_decode htoks'Eq'
        subst hmEq; subst hτEq; cases hφHEq
        have htoksFixed : toks = encodeFixedHdrBody m' s' := by
          rw [htoksSp, hRestEq]; rfl
        rw [htoks'Eq'] at hPostSp
        -- Phase 4: `validatePi`.
        obtain ⟨regs2, T2, h2, t2, hr2_0, hr2_1, ht2, hrunPi, hresPi⟩ :=
          runs_validatePi_total (K := K) (bo := bo) regs1 TSp hm' hPostSp
        rw [hwSepEq] at hrunPi hresPi
        rw [← htoks'Eq'] at hrunPi hresPi ht2
        have ht2' : t2 ≤ (24 * N + 12 * Kφ + 30) * (40 * N + 20 * Kφ + 100) :=
          ht2.trans (Nat.mul_le_mul (by linarith only [hpiLeN, htoks'Le])
            (by linarith only [hpiLeN, htoks'Le]))
        have hrunPi' := hrunPi.mono_band (lo' := loAll) (hi' := hiAll)
          (by dsimp only [loAll, evalStepLo_eq, piStartPos]; omega)
          (by dsimp only [hiAll, piStartPos, wSepPos, Kφ]; omega)
        rcases hresPi with ⟨π, hpiEq, hT2Eq, hh2Eq⟩ | ⟨h2lo, h2hi, herrPi, hnoPi⟩
        · subst T2; subst hh2Eq
          -- Phase 5: `evalBodyMC` + `outputTopKNonzero`.
          let ctx : EvalCtx τ' m' O hφ'O s' π :=
            ⟨piStartPos, TSp, hm', by simpa only [hpiEq] using hPostSp⟩
          have hctxW : ctx.wSepPos = wSepPos := by
            dsimp only [EvalCtx.wSepPos_eq, EvalCtx.P_eq, ctx]
            rw [← encodeInterpFin_length τ' π, hpiEq]; exact hwSepEq
          have hmLeN : m' ≤ N := by
            have hl := congrArg List.length htoksFixed
            simp [encodeFixedHdrBody_eq, encodeUnary_eq_replicate] at hl; omega
          have hB_le : ctx.hdrEndPos.toNat ≤ 2 * N + Kφ + 2 := by
            have := ctx.piStartPos_ge_one
            dsimp only [EvalCtx.hdrEndPos_eq]; rw [hctxW]; dsimp only [wSepPos, EvalCtx.toks_eq]
            rw [← htoks'Eq']; omega
          set LTop := (rtEnvBody s' []).length + envFrameBudget m' hφ'O
          have hLTop_le : LTop ≤ N + Kφ + hφ'O.quantCount * m' := by
            have h1 : (rtEnvBody s' []).length = (encodeEnv s').length := by
              simp [rtEnvBody_eq, rtStaticEnv_eq, encodeEnv_eq, Function.comp_def]
            have h2 := envFrameBudget_le m' hφ'O
            have h3 : (encodeEnv s').length + (encodeFormula hφ'O).length ≤ toks'.length := by
              rw [htoks'Eq']
              simp [encodeHdrBody_eq, encodeUnary_eq_replicate]; omega
            dsimp only [LTop]; omega
          have hqLeS : hφ'O.quantCount + 1 ≤ hφ'O.size := quantCount_add_one_le_size hφ'O
          have hhiEval : evalStepHi ctx LTop ≤ hiAll := by
            have hP_le : ctx.P ≤ N := by
              dsimp only [EvalCtx.P_eq, ctx]; rw [← encodeInterpFin_length τ' π,
                hpiEq]; exact hpiLeN
            have hqm : hφ'O.quantCount * m' ≤ hφ'O.size * N :=
              Nat.mul_le_mul (by omega) hmLeN
            have hB_Z : ctx.hdrEndPos ≤ 2 * (N : ℤ) + (Kφ : ℤ) + 2 := by
              have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.hdrEndPos_eq]; rw [hctxW]
              dsimp only [wSepPos, EvalCtx.toks_eq]; rw [← htoks'Eq']; omega
            dsimp only [evalStepHi_eq, EvalCtx.toks_eq, hiAll]; rw [← htoks'Eq']; omega
          obtain ⟨regs3, T3, t3, hr3_0, _, ht3, hstk3, hrunEval⟩ :=
            runs_evalBodyMC (K := K) (bo := bo) hO ctx regs2
          change t3 ≤ 26000 * (ctx.hdrEndPos.toNat + 1) * (ctx.hdrEndPos.toNat + LTop + 1) *
            hφ'O.size * m' ^ hφ'O.quantCount at ht3
          rw [hctxW] at hrunEval
          have hrunEval' := hrunEval.mono_band (lo' := loAll) (hi' := hiAll) (le_refl _) hhiEval
          set val := evalFOPartial bo π s' hφ'O
          set bit : K := if val = 0 then 0 else 1
          obtain ⟨hOut, _, _⟩ := runs_outputTopKNonzero (K := K) (bo := bo) regs3
            (by rw [hr3_0, hr2_0, hr1_0]) T3 val hstk3
          have hOut' := hOut.mono_band (lo' := loAll) (hi' := hiAll)
            (by dsimp only [loAll, evalStepLo_eq]; omega) (by dsimp only [hiAll]; omega)
          have hFull := runs_mcGuardErr_ok hrun0' hneErr1
            (runs_mcGuardErr_ok hrunSpM hneErrSp
              (runs_mcGuardErr_ok hrunHM hneErrSp
                (runs_mcGuardErr_ok hrunPi' hneErrSp (hrunEval'.seq hOut') hloW hhiW)
                hloW hhiW)
              hloW hhiW)
            hloW hhiW
          obtain ⟨hHaltM, hSpaceM⟩ := P.toMachine_halts_and_space .rZero xs [bit] hFull
            (fun k hk => by
              have hk0 : k = 0 := by simp at hk; omega
              subst hk0; simp [bit])
            (by simp)
          have hxsFixed : xs = encodeFixedMCInput τ' s' π := by
            rw [hxsDec, htoksFixed, ← hpiEq]; rfl
          have hMemIff : xs ∈ FOKMCFixed K bo hφ'O ↔ val ≠ 0 := by
            constructor
            · rintro ⟨m'', hm'', s'', π'', hxs'', hne⟩
              obtain ⟨hmE, hsE, hpiE⟩ := encodeFixedMCInput_injective τ' (hxsFixed.symm.trans hxs'')
              subst hmE; cases hsE
              have hπE := encodeInterpFin_injective τ' hm' hpiE
              subst hπE; exact hne
            · intro hne; exact ⟨m', hm', s', π, hxsFixed, hne⟩
          have hChar : [bit] = BSSMachine.charFun (FOKMCFixed K bo hφ'O) xs := by
            simp only [BSSMachine.charFun_eq_ite, hMemIff, bit]
            by_cases hv : val = 0 <;> simp [hv]
          rw [hChar] at hHaltM
          -- Polynomial time bound `≤ Cφ * (N + 1) ^ (hφ'O.size + 2) + Cφ`.
          have ht3Le : t3 ≤
              260000 * (Kφ + 10) ^ 2 * (hφ'O.size + 2) ^ 2 * (N + 1) ^ (hφ'O.size + 2) := by
            have h1 : ctx.hdrEndPos.toNat + 1 ≤ (Kφ + 3) * (N + 1) := by nlinarith only [hB_le]
            have h2 : ctx.hdrEndPos.toNat + LTop + 1 ≤
                (hφ'O.size + 3) * (Kφ + 3) * (N + 1) := by
              have hqm : hφ'O.quantCount * m' ≤ hφ'O.size * N := Nat.mul_le_mul (by omega) hmLeN
              have hA1 : hφ'O.size + 3 + (2 * Kφ + 3) ≤ (hφ'O.size + 3) * (Kφ + 3) := by
                nlinarith only [hKφ_ge, hSize1]
              have hA2 : (hφ'O.size + 3) * N + (2 * Kφ + 3) ≤
                  (hφ'O.size + 3 + (2 * Kφ + 3)) * (N + 1) := by nlinarith only
              have hA3 := Nat.mul_le_mul_right (N + 1) hA1
              linarith only [hB_le, hLTop_le, hqm, hA2, hA3]
            have h3 : m' ^ hφ'O.quantCount ≤ (N + 1) ^ hφ'O.size := by
              calc m' ^ hφ'O.quantCount ≤ (N + 1) ^ hφ'O.quantCount :=
                    Nat.pow_le_pow_left (by omega) _
                _ ≤ (N + 1) ^ hφ'O.size := Nat.pow_le_pow_right (by omega) (by omega)
            have h4 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul_left hφ'O.size h3)
            have h5 : 26000 * ((ctx.hdrEndPos.toNat + 1) * (ctx.hdrEndPos.toNat + LTop + 1) *
                (hφ'O.size * m' ^ hφ'O.quantCount)) =
                26000 * (ctx.hdrEndPos.toNat + 1) * (ctx.hdrEndPos.toNat + LTop + 1) *
                hφ'O.size * m' ^ hφ'O.quantCount := by ring
            have h6 : 26000 * ((Kφ + 3) * (N + 1) * ((hφ'O.size + 3) * (Kφ + 3) * (N + 1)) *
                (hφ'O.size * (N + 1) ^ hφ'O.size)) =
                26000 * (Kφ + 3) ^ 2 * (hφ'O.size * (hφ'O.size + 3)) *
                (N + 1) ^ (hφ'O.size + 2) := by rw [pow_add, pow_two]; ring
            have h7 : 26000 * (Kφ + 3) ^ 2 * (hφ'O.size * (hφ'O.size + 3)) ≤
                260000 * (Kφ + 10) ^ 2 * (hφ'O.size + 2) ^ 2 := by
              have hK : (Kφ + 3) ^ 2 ≤ (Kφ + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
              have hS : hφ'O.size * (hφ'O.size + 3) ≤ 10 * (hφ'O.size + 2) ^ 2 := by
                nlinarith only [hSize1]
              have hm2 := Nat.mul_le_mul_left 26000 (Nat.mul_le_mul hK hS)
              have hl : 26000 * ((Kφ + 3) ^ 2 * (hφ'O.size * (hφ'O.size + 3))) =
                  26000 * (Kφ + 3) ^ 2 * (hφ'O.size * (hφ'O.size + 3)) := by ring
              have hr : 26000 * ((Kφ + 10) ^ 2 * (10 * (hφ'O.size + 2) ^ 2)) =
                  260000 * (Kφ + 10) ^ 2 * (hφ'O.size + 2) ^ 2 := by ring
              linarith only [hm2, hl, hr]
            have h8 := Nat.mul_le_mul_right ((N + 1) ^ (hφ'O.size + 2)) h7
            have h9 := Nat.mul_le_mul_left 26000 h4
            rw [← h5] at ht3; rw [h6] at h9
            exact ht3.trans (h9.trans h8)
          have hPreLe : t0 + tSp + t1 + t2 + 20 ≤ 100000 * (Kφ + 10) ^ 2 * (N + 1) ^ 2 :=
            fixed_pre_time_le hKφ_ge ht0 htSp' ht1' ht2'
          have htLe : t0 + (tSp + (t1 + (t2 + (t3 + 3 + 1) + 1) + 1) + 1) + 1 ≤
              Cφ * (N + 1) ^ (hφ'O.size + 2) + Cφ := by
            have hPrePow : 100000 * (Kφ + 10) ^ 2 * (N + 1) ^ 2 ≤
                100000 * (Kφ + 10) ^ 2 * (N + 1) ^ (hφ'O.size + 2) :=
              Nat.mul_le_mul_left _ hNpow2
            have hCoeff : 260000 * (Kφ + 10) ^ 2 * (hφ'O.size + 2) ^ 2 +
                100000 * (Kφ + 10) ^ 2 ≤ Cφ := by
              have hS : 260000 * (hφ'O.size + 2) ^ 2 + 100000 ≤
                  500000 * (hφ'O.size + 4) ^ 2 := by nlinarith only [hSize1]
              have hm := Nat.mul_le_mul_left ((Kφ + 10) ^ 2) hS
              have hr : (Kφ + 10) ^ 2 * (500000 * (hφ'O.size + 4) ^ 2) = Cφ := by
                dsimp only [Cφ]; ring
              have hl : (Kφ + 10) ^ 2 * (260000 * (hφ'O.size + 2) ^ 2 + 100000) =
                  260000 * (Kφ + 10) ^ 2 * (hφ'O.size + 2) ^ 2 + 100000 * (Kφ + 10) ^ 2 := by ring
              linarith only [hm, hl, hr]
            have hSum : (260000 * (Kφ + 10) ^ 2 * (hφ'O.size + 2) ^ 2 +
                100000 * (Kφ + 10) ^ 2) * (N + 1) ^ (hφ'O.size + 2) =
                260000 * (Kφ + 10) ^ 2 * (hφ'O.size + 2) ^ 2 * (N + 1) ^ (hφ'O.size + 2) +
                100000 * (Kφ + 10) ^ 2 * (N + 1) ^ (hφ'O.size + 2) := by ring
            have hmul := Nat.mul_le_mul_right ((N + 1) ^ (hφ'O.size + 2)) hCoeff
            linarith only [ht3Le, hPreLe, hPrePow, hSum, hmul]
          exact ⟨hHaltM.mono htLe, (ktm_spaceUsed_le_of_haltsWith_mono _ hHaltM htLe).trans
            (hSpaceM.trans (hSpaceAll (by dsimp only [loAll, evalStepLo_eq]; omega)
              (by dsimp only [hiAll]; omega)))⟩
        · -- `validatePi` error on fixed formula
          have hnotMem : xs ∉ FOKMCFixed K bo hφ'O := by
            rintro ⟨m'', _, s'', π'', hxs'', _⟩
            obtain ⟨htEq, hpEq⟩ := encodeToks_prefix_eq hnoEnd
              (encodeFixedHdrBody_no_endHdr m'' s'') (hxsDec.symm.trans hxs'')
            have hmEq' : m' = m'' := by
              rw [htoksFixed] at htEq
              simp only [encodeFixedHdrBody_eq, List.cons_append, List.cons.injEq] at htEq
              exact (encodeUnary_delim_inj (by decide) (by decide) htEq.2).1
            subst hmEq'
            exact hnoPi ⟨π'', hpEq.symm⟩
          have h2lo' : loAll ≤ h2 := by
            dsimp only [loAll, evalStepLo_eq, piStartPos] at h2lo ⊢; omega
          have h2hi' : h2 + 1 ≤ hiAll := by
            dsimp only [hiAll, piStartPos, wSepPos, Kφ] at h2hi ⊢; omega
          obtain ⟨hG4, hG0, hG1⟩ := runs_mcGuardErr_err
            (P₂ := (evalBodyMC (allowLeOf O) (allowLeOf_spec hO)).seq outputTopKNonzero)
            hrunPi' herrPi h2lo' h2hi'
          have hFull := runs_mcGuardErr_ok hrun0' hneErr1
            (runs_mcGuardErr_ok hrunSpM hneErrSp
              (runs_mcGuardErr_ok hrunHM hneErrSp hG4 hloW hhiW) hloW hhiW) hloW hhiW
          obtain ⟨hHaltM, hSpaceM⟩ := P.toMachine_halts_and_space .rZero xs [0] hFull
            (fun k hk => by
              have hk0 : k = 0 := by simp at hk; omega
              subst hk0; simp)
            (by simp)
          have hChar : [(0 : K)] = BSSMachine.charFun (FOKMCFixed K bo hφ'O) xs := by
            simp [BSSMachine.charFun_eq_ite, hnotMem]
          rw [hChar] at hHaltM
          have htLe : t0 + (tSp + (t1 + (t2 + 3 + 1) + 1) + 1) + 1 ≤
              Cφ * (N + 1) ^ (hφ'O.size + 2) + Cφ := by
            have h1 : t0 + (tSp + (t1 + (t2 + 3 + 1) + 1) + 1) + 1 ≤
                100000 * (Kφ + 10) ^ 2 * (N + 1) ^ 2 := by
              have := fixed_pre_time_le hKφ_ge ht0 htSp' ht1' ht2'
              linarith only [this]
            exact h1.trans ((Nat.mul_le_mul h100kLeC hNpow2).trans (Nat.le_add_right _ _))
          exact ⟨hHaltM.mono htLe, (ktm_spaceUsed_le_of_haltsWith_mono _ hHaltM htLe).trans
            (hSpaceM.trans (hSpaceAll h2lo' (by linarith only [h2hi'])))⟩
      · -- `validateHdr` error on spliced header
        have hnotMem : xs ∉ FOKMCFixed K bo φ := by
          rintro ⟨m'', hm'', s'', π'', hxs'', _⟩
          obtain ⟨htEq, _⟩ := encodeToks_prefix_eq hnoEnd
            (encodeFixedHdrBody_no_endHdr m'' s'') (hxsDec.symm.trans hxs'')
          rw [htoksSp] at htEq
          simp only [encodeFixedHdrBody_eq, List.cons_append, List.cons.injEq] at htEq
          obtain ⟨hmEq, _, hrestEq⟩ := encodeUnary_delim_inj (by decide) (by decide) htEq.2
          subst hmEq
          exact hnoH ⟨m, τ, allowOpOf_set (O := O).symm ▸ φ, s'', hm, by
            dsimp only [toks']; rw [hrestEq, encodeHdrBody_cast_ops]
            simp [encodeHdrBody_eq, List.append_assoc]⟩
        have herrM : (fun i => if wSepPos ≤ i ∧ i ≤ wSepPos + 2 * (toks'.length : ℤ) + 4 then
            .inl (AH i) else TSp i) hH = .inl (.sym .flagErr) := by
          dsimp only; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hHlo, hHhi⟩ h), herrH]
        have hHlo' : loAll ≤ hH := by dsimp only [loAll, evalStepLo_eq, wSepPos] at hHlo ⊢; omega
        have hHhi' : hH + 1 ≤ hiAll := by dsimp only [hiAll, wSepPos, Kφ] at hHhi ⊢; omega
        obtain ⟨hG3, hG0, hG1⟩ := runs_mcGuardErr_err
          (P₂ := mcGuardErr validatePi
            ((evalBodyMC (allowLeOf O) (allowLeOf_spec hO)).seq outputTopKNonzero))
          hrunHM herrM hHlo' hHhi'
        have hFull := runs_mcGuardErr_ok hrun0' hneErr1
          (runs_mcGuardErr_ok hrunSpM hneErrSp hG3 hloW hhiW) hloW hhiW
        obtain ⟨hHaltM, hSpaceM⟩ := P.toMachine_halts_and_space .rZero xs [0] hFull
          (fun k hk => by
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0; simp)
          (by simp)
        have hChar : [(0 : K)] = BSSMachine.charFun (FOKMCFixed K bo φ) xs := by
          simp [BSSMachine.charFun_eq_ite, hnotMem]
        rw [hChar] at hHaltM
        have htLe : t0 + (tSp + (t1 + 3 + 1) + 1) + 1 ≤ Cφ * (N + 1) ^ (φ.size + 2) + Cφ := by
          have h1 : t0 + (tSp + (t1 + 3 + 1) + 1) + 1 ≤
              100000 * (Kφ + 10) ^ 2 * (N + 1) ^ 2 := by
            have := fixed_pre_time_le (t2 := 0) hKφ_ge ht0 htSp' ht1' (Nat.zero_le _)
            linarith only [this]
          exact h1.trans ((Nat.mul_le_mul h100kLeC hNpow2).trans (Nat.le_add_right _ _))
        exact ⟨hHaltM.mono htLe, (ktm_spaceUsed_le_of_haltsWith_mono _ hHaltM htLe).trans
          (hSpaceM.trans (hSpaceAll hHlo' (by linarith only [hHhi'])))⟩
    · -- `spliceFixedHdr` error
      have hnotMem : xs ∉ FOKMCFixed K bo φ := by
        rintro ⟨m'', hm'', s'', π'', hxs'', _⟩
        obtain ⟨htEq, _⟩ := encodeToks_prefix_eq hnoEnd
          (encodeFixedHdrBody_no_endHdr m'' s'') (hxsDec.symm.trans hxs'')
        exact hnoSp ⟨m'', encodeEnv s'', hm'', htEq⟩
      have herrM : TSp hSp = .inl (.sym .flagErr) := by
        dsimp only [TSp]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hSplo, hSphi⟩ h), herrSp]
      have hSplo' : loAll ≤ hSp := by dsimp only [loAll, evalStepLo_eq, wSepPos] at hSplo ⊢; omega
      have hSphi' : hSp + 1 ≤ hiAll := by dsimp only [hiAll, hiSp, wSepPos, Kφ] at hSphi ⊢; omega
      obtain ⟨hG2, hG0, hG1⟩ := runs_mcGuardErr_err
        (P₂ := mcGuardErr (validateHdr (allowOpOf O)).toMCProg
          (mcGuardErr validatePi
            ((evalBodyMC (allowLeOf O) (allowLeOf_spec hO)).seq outputTopKNonzero)))
        hrunSpM herrM hSplo' hSphi'
      have hFull := runs_mcGuardErr_ok hrun0' hneErr1 hG2 hloW hhiW
      obtain ⟨hHaltM, hSpaceM⟩ := P.toMachine_halts_and_space .rZero xs [0] hFull
        (fun k hk => by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; simp)
        (by simp)
      have hChar : [(0 : K)] = BSSMachine.charFun (FOKMCFixed K bo φ) xs := by
        simp [BSSMachine.charFun_eq_ite, hnotMem]
      rw [hChar] at hHaltM
      have htLe : t0 + (tSp + 3 + 1) + 1 ≤ Cφ * (N + 1) ^ (φ.size + 2) + Cφ := by
        have h1 : t0 + (tSp + 3 + 1) + 1 ≤ 100000 * (Kφ + 10) ^ 2 * (N + 1) ^ 2 := by
          have := fixed_pre_time_le (t1 := 0) (t2 := 0) hKφ_ge ht0 htSp'
            (Nat.zero_le _) (Nat.zero_le _)
          linarith only [this]
        exact h1.trans ((Nat.mul_le_mul h100kLeC hNpow2).trans (Nat.le_add_right _ _))
      exact ⟨hHaltM.mono htLe, (ktm_spaceUsed_le_of_haltsWith_mono _ hHaltM htLe).trans
        (hSpaceM.trans (hSpaceAll hSplo' (by linarith only [hSphi'])))⟩

end FixedFormulaMachine

end Papers.arxiv_2502_12939
