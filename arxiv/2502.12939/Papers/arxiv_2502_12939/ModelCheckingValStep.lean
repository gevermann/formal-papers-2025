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

public import Papers.arxiv_2502_12939.ModelCheckingPiMul
public import Papers.arxiv_2502_12939.ModelCheckingHdrFull
public import Papers.arxiv_2502_12939.ModelCheckingSplice
import Mathlib.Tactic.Linarith

/-!
# Total `π`-Section Validation (`validatePi`)

Validates the raw `K`-valued interpretation block `pi : List K` on a `PostPhase0` tape whose header
has already passed `validateHdr` (`toks = encodeHdrBody τ m φ s` with `0 < m`). Specifically:

* Verifies `pi.length = encLength τ m` using `measurePiLen`, `subRemByDom`, `mulIdxByDom`,
  `subRemByIdx`, and `erasePiWork` in `O((|pi| + |toks|)²)` time and `O(|pi| + |toks|)` space.
* Verifies that every arity-`0` relation's positive and negative `m`-blocks are constant using
  `checkBlockConst`.
* On success, restores the exact `PostPhase0` tape at `wSepPos` and yields
  `encodeInterpFin τ (decodeInterp τ hm pi hlen) = pi`. On any length or arity-`0` constancy
  violation, halts on `.flagErr` without writing `.kSep`.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section ValidatePi

variable {K : Type u} [Semiring K] {bo : BranchOrder K}

/-! ### Part 1: Program Definitions -/

/-- Validate one relation entry `.relTok, uOne^a` in `encodeVocab τ` (starting at `.relTok`).
On success, consumes `2 * m ^ max a 1` from `rem`, advances `.piMark` by `2 * m ^ max a 1`
(checking block constancy for both `m`-blocks when `a = 0`), restores `.relTok`, and lands right
after `uOne^a`. On failure, halts on `.flagErr`. -/
@[expose] def validatePiRelStep : MCProg K bo :=
  (mcWriteSym (.sym .vMark) .left).seq <|
  mcIteCell (isSym (.tok .uOne false))
    -- Arity `a ≥ 1`: compute `cur = m^a` capped at `rem`, subtract & advance twice, erase `idx`.
    ((mcScanR (isSym (.sym .idxSep))).seq <|
     (mcMove .left).seq <|
     mcIteCell (isSym (.tok .uOne false))
       ((mcScanR (isSym (.sym .idxEnd))).seq <|
        (mcMove .left).seq <|
        ((SymProg.writeList [.sym .idxStart, .tok .uOne false, .sym .qEnd]).toMCProg).seq <|
        (mcScanL (isSym (.sym .vMark))).seq <|
        (mcMove .left).seq <|
        (mcWhile (isSym (.tok .uOne false))
          ((mcWriteSym (.sym .copyMark) .left).seq <|
           (mcScanR (isSym (.sym .idxStart))).seq <|
           (mulIdxByDom.toMCProg).seq <|
           mcIteCell (isSym (.sym .flagErr))
             FlowProg.nop
             ((mcScanL (isSym (.sym .copyMark))).seq <|
              mcWriteSym (.tok .uOne false) .left))).seq <|
        mcIteCell (isSym (.sym .flagErr))
          FlowProg.nop
          ((mcScanR (isSym (.sym .idxStart))).seq <|
           (subRemByIdx.toMCProg).seq <|
           mcIteCell (isSym (.sym .flagErr))
             FlowProg.nop
             (advancePiByIdx.seq <|
              (mcScanL (isSym (.sym .idxStart))).seq <|
              (subRemByIdx.toMCProg).seq <|
              mcIteCell (isSym (.sym .flagErr))
                FlowProg.nop
                (advancePiByIdx.seq <|
                 ((symEraseL (symEq (.sym .idxEnd))).toMCProg).seq <|
                 (mcScanL (isSym (.sym .vMark))).seq <|
                 (mcWriteSym (.tok .relTok false) .left).seq <|
                 mcScanR (fun x => !isSym (.tok .uOne false) x)))))
       (mcWriteSym (.sym .flagErr) .stay))
    -- Arity `a = 0`: subtract `m` and check constant `m`-block twice.
    ((mcScanL (isSym (.sym .wSep))).seq <|
     (subRemByDom.toMCProg).seq <|
     mcIteCell (isSym (.sym .flagErr))
       FlowProg.nop
       (checkBlockConst.seq <|
        mcIteCell (isSym (.sym .flagErr))
          FlowProg.nop
          ((subRemByDom.toMCProg).seq <|
           mcIteCell (isSym (.sym .flagErr))
             FlowProg.nop
             (checkBlockConst.seq <|
              mcIteCell (isSym (.sym .flagErr))
                FlowProg.nop
                ((mcScanR (isSym (.sym .vMark))).seq <|
                 mcWriteSym (.tok .relTok false) .left)))))

theorem runs_validatePiRelStep_pos_of {regs rF : MCReg → K}
    {T0 T1 TF : ℤ → MCAlpha ⊕ K} {pRel hF lo hi : ℤ} {tR' : ℕ}
    (hs1 : (mcWriteSym (K := K) (bo := bo) (.sym .vMark) .left).Runs regs T0 pRel regs T1
      (pRel + 1) lo hi 1)
    (hcell : T1 (pRel + 1) = .inl (.tok .uOne false))
    (hlo : lo ≤ pRel + 1) (hhi : pRel + 1 ≤ hi)
    (hrest : ((mcScanR (K := K) (bo := bo) (isSym (.sym .idxSep))).seq <|
       (mcMove .left).seq <|
       mcIteCell (isSym (.tok .uOne false))
         ((mcScanR (isSym (.sym .idxEnd))).seq <|
          (mcMove .left).seq <|
          ((SymProg.writeList [.sym .idxStart, .tok .uOne false, .sym .qEnd]).toMCProg).seq <|
          (mcScanL (isSym (.sym .vMark))).seq <|
          (mcMove .left).seq <|
          (mcWhile (isSym (.tok .uOne false))
            ((mcWriteSym (.sym .copyMark) .left).seq <|
             (mcScanR (isSym (.sym .idxStart))).seq <|
             (mulIdxByDom.toMCProg).seq <|
             mcIteCell (isSym (.sym .flagErr))
               FlowProg.nop
               ((mcScanL (isSym (.sym .copyMark))).seq <|
                mcWriteSym (.tok .uOne false) .left))).seq <|
          mcIteCell (isSym (.sym .flagErr))
            FlowProg.nop
            ((mcScanR (isSym (.sym .idxStart))).seq <|
             (subRemByIdx.toMCProg).seq <|
             mcIteCell (isSym (.sym .flagErr))
               FlowProg.nop
               (advancePiByIdx.seq <|
                (mcScanL (isSym (.sym .idxStart))).seq <|
                (subRemByIdx.toMCProg).seq <|
                mcIteCell (isSym (.sym .flagErr))
                  FlowProg.nop
                  (advancePiByIdx.seq <|
                   ((symEraseL (symEq (.sym .idxEnd))).toMCProg).seq <|
                   (mcScanL (isSym (.sym .vMark))).seq <|
                   (mcWriteSym (.tok .relTok false) .left).seq <|
                   mcScanR (fun x => !isSym (.tok .uOne false) x)))))
         (mcWriteSym (.sym .flagErr) .stay)).Runs
        regs T1 (pRel + 1) rF TF hF lo hi tR') :
    (validatePiRelStep (K := K) (bo := bo)).Runs regs T0 pRel rF TF hF lo hi (1 + (tR' + 1)) := by
  dsimp only [validatePiRelStep]
  exact hs1.seq ((FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero
    (isSym (.tok .uOne false)) _ _ (by rw [hcell]; simp) hrest).mono_band
    (by omega) (by omega))

/-- Full `π`-section validator starting and ending at `wSepPos` on a `PostPhase0` tape with a
validated header. Restores the tape to `T` iff `∃ π, encodeInterpFin τ π = pi`; otherwise halts on
`.flagErr`. -/
@[expose] def validatePi : MCProg K bo :=
  measurePiLen.seq <|
  initPiMark.seq <|
  (mcScanR (isSym (.tok .vocabStart false))).seq <|
  (mcMove .left).seq <|
  (mcWhile (isSym (.tok .relTok false)) validatePiRelStep).seq <|
  mcIteCell (isSym (.sym .flagErr))
    FlowProg.nop
    ((mcScanL (isSym (.sym .wSep))).seq <|
     erasePiWork.toMCProg)

/-! ### Part 2: Header & Tape Helper Lemmas -/

omit [Semiring K] bo in
theorem encodeFormula_no_domStart {τ : RelVocab} {O : Set RelOp} (φ : FOFormula τ O) :
    ∀ t ∈ encodeFormula φ, t ≠ .domStart := by
  induction φ with
  | eqVar x y | neqVar x y =>
    intro t ht
    simp only [encodeFormula_eqVar, encodeFormula_neqVar, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with ((rfl | hu1) | (rfl | hu2)) | rfl
    · decide
    · rw [encodeUnary_eq_replicate, List.mem_replicate] at hu1; rw [hu1.2]; decide
    · decide
    · rw [encodeUnary_eq_replicate, List.mem_replicate] at hu2; rw [hu2.2]; decide
    · decide
  | relAtom R vs | negRelAtom R vs =>
    intro t ht
    simp only [encodeFormula_relAtom, encodeFormula_negRelAtom, List.mem_append,
      List.mem_cons] at ht
    rcases ht with (rfl | hu) | hvt
    · decide
    · rw [encodeUnary_eq_replicate, List.mem_replicate] at hu; rw [hu.2]; decide
    · have hvt' : ∀ (k : ℕ) (ws : Fin k → ℕ), ∀ u ∈ encodeVarTuple ws, u ≠ .domStart := by
        intro k ws u hu
        simp only [encodeVarTuple_eq, List.mem_append, List.mem_flatten, List.mem_map,
          List.mem_singleton] at hu
        rcases hu with ⟨l, ⟨i, _, rfl⟩, hl⟩ | rfl
        · simp only [List.mem_cons] at hl
          rcases hl with rfl | h1
          · decide
          · rw [encodeUnary_eq_replicate, List.mem_replicate] at h1; rw [h1.2]; decide
        · decide
      exact hvt' _ vs t hvt
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    intro t ht
    simp only [encodeFormula_and, encodeFormula_or, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | h1 | h2
    · decide
    · exact ih1 t h1
    · exact ih2 t h2
  | exists_ x _ ih | forall_ x _ ih =>
    intro t ht
    simp only [encodeFormula_exists, encodeFormula_forall, List.mem_append, List.mem_cons] at ht
    rcases ht with (rfl | hu) | (rfl | hφ)
    · decide
    · rw [encodeUnary_eq_replicate, List.mem_replicate] at hu; rw [hu.2]; decide
    · decide
    · exact ih t hφ
  | cmp op _ _ _ ih1 ih2 =>
    intro t ht
    simp only [encodeFormula_cmp, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | h1 | h2
    · cases op <;> decide
    · exact ih1 t h1
    · exact ih2 t h2

omit [Semiring K] bo in
theorem encodeHdrBody_no_domStart_pos (τ : RelVocab) (m : ℕ) {O : Set RelOp} (φ : FOFormula τ O)
    (s : List (ℕ × Fin m)) {j : ℕ} (hj0 : 0 < j) (hj : j < (encodeHdrBody τ m φ s).length) :
    (encodeHdrBody τ m φ s)[j]'hj ≠ .domStart := by
  have hmem : (encodeHdrBody τ m φ s)[j]'hj ∈
      encodeUnary m ++ (.vocabStart :: encodeVocab τ) ++ (.envStart :: encodeEnv s) ++
        (.formStart :: encodeFormula φ) := by
    have hsplit : encodeHdrBody τ m φ s = .domStart ::
        (encodeUnary m ++ (.vocabStart :: encodeVocab τ) ++ (.envStart :: encodeEnv s) ++
          (.formStart :: encodeFormula φ)) := by
      simp [encodeHdrBody_eq, List.append_assoc]
    cases j with
    | zero => omega
    | succ j' =>
      have hget : (encodeHdrBody τ m φ s)[j' + 1]'hj =
          (encodeUnary m ++ (.vocabStart :: encodeVocab τ) ++ (.envStart :: encodeEnv s) ++
            (.formStart :: encodeFormula φ))[j']'(by rw [hsplit] at hj; simpa using hj) := by
        simp only [hsplit, List.getElem_cons_succ]
      rw [hget]; exact List.getElem_mem _
  simp only [List.mem_append, List.mem_cons] at hmem
  rcases hmem with ((hm | h | hv) | (h | he)) | (h | hf)
  · rw [encodeUnary_eq_replicate, List.mem_replicate] at hm; rw [hm.2]; decide
  · rw [h]; decide
  · rcases encodeVocab_mem_tokens hv with h | h <;> (rw [h]; decide)
  · rw [h]; decide
  · rcases encodeEnv_mem_tokens he with h | h | h <;> (rw [h]; decide)
  · rw [h]; decide
  · exact encodeFormula_no_domStart φ _ hf

/-- Base tape with fixed-width remaining-length tally `.idxSep, uOne^rem, pad^(P - rem), .idxEnd`
placed immediately after `hdrEndPos`. -/
@[expose] def piBaseTape (T : ℤ → MCAlpha ⊕ K) (hdrEndPos : ℤ) (P rem : ℕ) : ℤ → MCAlpha ⊕ K :=
  tapePatch T (hdrEndPos + 1)
    (([MCAlpha.sym .idxSep] ++ List.replicate rem (MCAlpha.tok .uOne false) ++
      List.replicate (P - rem) (MCAlpha.sym .pad) ++ [MCAlpha.sym .idxEnd]).map Sum.inl)

omit [Semiring K] in
theorem piBaseTape_eq (T : ℤ → MCAlpha ⊕ K) (hdrEndPos : ℤ) (P rem : ℕ) :
    piBaseTape T hdrEndPos P rem =
      tapePatch T (hdrEndPos + 1)
        (([MCAlpha.sym .idxSep] ++ List.replicate rem (MCAlpha.tok .uOne false) ++
          List.replicate (P - rem) (MCAlpha.sym .pad) ++ [MCAlpha.sym .idxEnd]).map Sum.inl) := rfl

/-- Loop tape invariant: `piBaseTape` at `rem = P - pos`, plus `.piMark` at `piStartPos + 1 + pos`
when `pos < P` (and untouched `π` when `pos = P`). -/
@[expose] def piLoopTape (T : ℤ → MCAlpha ⊕ K) (piStartPos hdrEndPos : ℤ) (P pos : ℕ) :
    ℤ → MCAlpha ⊕ K :=
  if pos < P then
    Function.update (piBaseTape T hdrEndPos P (P - pos))
      (piStartPos + 1 + (pos : ℤ)) (.inl (.sym .piMark))
  else
    piBaseTape T hdrEndPos P (P - pos)

omit [Semiring K] in
theorem piLoopTape_eq (T : ℤ → MCAlpha ⊕ K) (piStartPos hdrEndPos : ℤ) (P pos : ℕ) :
    piLoopTape T piStartPos hdrEndPos P pos =
      if pos < P then
        Function.update (piBaseTape T hdrEndPos P (P - pos))
          (piStartPos + 1 + (pos : ℤ)) (.inl (.sym .piMark))
      else
        piBaseTape T hdrEndPos P (P - pos) := rfl

omit [Semiring K] in
theorem piLoopTape_of_lt {T : ℤ → MCAlpha ⊕ K} {piStartPos hdrEndPos : ℤ} {P pos : ℕ}
    (h : pos < P) :
    piLoopTape T piStartPos hdrEndPos P pos =
      Function.update (piBaseTape T hdrEndPos P (P - pos))
        (piStartPos + 1 + (pos : ℤ)) (.inl (.sym .piMark)) := by
  simp [piLoopTape, h]

omit [Semiring K] in
theorem piLoopTape_of_ge {T : ℤ → MCAlpha ⊕ K} {piStartPos hdrEndPos : ℤ} {P pos : ℕ}
    (h : P ≤ pos) :
    piLoopTape T piStartPos hdrEndPos P pos = piBaseTape T hdrEndPos P (P - pos) := by
  simp [piLoopTape, Nat.not_lt.mpr h]

/-- Extract the symbolic view `A : ℤ → MCAlpha` of `T` on `[wSepPos .. ∞)` (`blank` outside). -/
@[expose] def symView (T : ℤ → MCAlpha ⊕ K) : ℤ → MCAlpha := fun i =>
  match T i with
  | .inl g => g
  | .inr _ => MCAlpha.blank

omit [Semiring K] in
theorem symView_eq_of_inl {T : ℤ → MCAlpha ⊕ K} {i : ℤ} {g : MCAlpha}
    (h : T i = .inl g) : symView T i = g := by
  simp [symView, h]

omit [Semiring K] in
theorem symView_eq_of_inr {T : ℤ → MCAlpha ⊕ K} {i : ℤ} {v : K}
    (h : T i = .inr v) : symView T i = MCAlpha.blank := by
  simp [symView, h]

omit [Semiring K] in
theorem symView_apply (T : ℤ → MCAlpha ⊕ K) (i : ℤ) :
    symView T i = match T i with | .inl g => g | .inr _ => MCAlpha.blank := rfl

omit [Semiring K] bo in
theorem PostPhase0.symView_ge {T : ℤ → MCAlpha ⊕ K} {toks : List HdrTok} {pi : List K}
    {piStartPos : ℤ} (hP : PostPhase0 T toks pi piStartPos) {i : ℤ}
    (hi : piStartPos + (pi.length : ℤ) + 1 ≤ i) :
    T i = .inl (symView T i) := by
  set wSepPos := piStartPos + (pi.length : ℤ) + 1
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  by_cases h1 : i = wSepPos
  · subst h1; simp [symView, wSepPos, hP.hwSep]
  · by_cases h2 : i < hdrEndPos
    · set k := (i - (wSepPos + 1)).toNat
      have hk : i = wSepPos + 1 + (k : ℤ) := by omega
      have htk := hP.htoks k (by omega)
      rw [hk]; simp only [symView, wSepPos, htk]
    · by_cases h3 : i = hdrEndPos
      · subst h3; simp [symView, hdrEndPos, wSepPos, hP.hhdrEnd]
      · simp [symView, hP.hbl i (by omega)]

omit [Semiring K] bo in
theorem piBaseTape_eq_symView {T : ℤ → MCAlpha ⊕ K} {toks : List HdrTok} {pi : List K}
    {piStartPos : ℤ} (hP : PostPhase0 T toks pi piStartPos) (rem : ℕ) {i : ℤ}
    (hi : piStartPos + (pi.length : ℤ) + 1 ≤ i) :
    piBaseTape T (piStartPos + (pi.length : ℤ) + 1 + (toks.length : ℤ) + 1) pi.length rem i =
      .inl (piRemTape (symView T)
        (piStartPos + (pi.length : ℤ) + 1 + (toks.length : ℤ) + 1) pi.length rem i) := by
  set wSepPos := piStartPos + (pi.length : ℤ) + 1
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  dsimp only [piBaseTape, piRemTape_eq]
  set l : List MCAlpha := [MCAlpha.sym .idxSep] ++ List.replicate rem (.tok .uOne false) ++
    List.replicate (pi.length - rem) (.sym .pad) ++ [.sym .idxEnd]
  by_cases hlt : i < hdrEndPos + 1
  · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
    exact hP.symView_ge hi
  · by_cases hmem : i < hdrEndPos + 1 + (l.length : ℤ)
    · set u := (i - (hdrEndPos + 1)).toNat
      have hu : i = hdrEndPos + 1 + (u : ℤ) := by omega
      have huLt : u < l.length := by omega
      rw [hu, tapePatch_apply_of_mem T (hdrEndPos + 1) (l.map Sum.inl) (by simpa using huLt),
        tapePatch_apply_of_mem (symView T) (hdrEndPos + 1) l huLt, List.getElem_map]
    · have hge : hdrEndPos + 1 + (l.length : ℤ) ≤ i := by omega
      rw [tapePatch_apply_of_ge T (hdrEndPos + 1) (l.map Sum.inl) (by simpa using hge),
        tapePatch_apply_of_ge (symView T) (hdrEndPos + 1) l hge]
      exact hP.symView_ge hi

omit [Semiring K] bo in
theorem piBaseTape_lt {T : ℤ → MCAlpha ⊕ K} {hdrEndPos : ℤ} {P rem : ℕ} {i : ℤ}
    (hi : i < hdrEndPos + 1) : piBaseTape T hdrEndPos P rem i = T i :=
  tapePatch_apply_of_lt _ _ _ hi

omit [Semiring K] bo in
theorem piLoopTape_ge_wSep {T : ℤ → MCAlpha ⊕ K} {piStartPos hdrEndPos : ℤ}
    {P pos : ℕ} (_hord : piStartPos + (P : ℤ) + 1 ≤ hdrEndPos) {i : ℤ}
    (hi : piStartPos + (P : ℤ) + 1 ≤ i) :
    piLoopTape T piStartPos hdrEndPos P pos i = piBaseTape T hdrEndPos P (P - pos) i := by
  dsimp only [piLoopTape]
  split_ifs with hlt
  · rw [Function.update_of_ne (by omega)]
  · rfl

omit [Semiring K] bo in
/-- Token-position offset of relation `R` inside `encodeVocab τ`. -/
@[expose] def vocabRelPos (τ : RelVocab) (r : ℕ) : ℕ :=
  ((List.finRange τ.numRels).take r).foldl (fun acc R => acc + (1 + τ.arity R)) 0

omit [Semiring K] bo in
theorem vocabRelPos_zero (τ : RelVocab) : vocabRelPos τ 0 = 0 := rfl

omit [Semiring K] bo in
theorem vocabRelPos_succ (τ : RelVocab) {r : ℕ} (hr : r < τ.numRels) :
    vocabRelPos τ (r + 1) = vocabRelPos τ r + (1 + τ.arity ⟨r, hr⟩) := by
  dsimp only [vocabRelPos]
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hr]), Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp

omit [Semiring K] bo in
theorem encodeVocab_drop_vocabRelPos (τ : RelVocab) {r : ℕ} (hr : r ≤ τ.numRels) :
    (encodeVocab τ).drop (vocabRelPos τ r) =
      (((List.finRange τ.numRels).drop r).map fun R =>
        .relTok :: encodeUnary (τ.arity R)).flatten := by
  induction r with
  | zero => simp [vocabRelPos_zero, encodeVocab_eq]
  | succ r ih =>
    have hr' : r < τ.numRels := by omega
    rw [vocabRelPos_succ τ hr', ← List.drop_drop, ih (by omega)]
    have hdp : (List.finRange τ.numRels).drop r =
        ⟨r, hr'⟩ :: (List.finRange τ.numRels).drop (r + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hr'])]; simp
    rw [hdp, List.map_cons, List.flatten_cons]
    have hlen : (HdrTok.relTok :: encodeUnary (τ.arity ⟨r, hr'⟩)).length =
        1 + τ.arity ⟨r, hr'⟩ := by simp [encodeUnary_eq_replicate]; omega
    rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero, ← hlen, List.drop_length,
      List.nil_append]

omit [Semiring K] bo in
theorem vocabRelPos_numRels (τ : RelVocab) :
    vocabRelPos τ τ.numRels = (encodeVocab τ).length := by
  have haux : ∀ (l : List (Fin τ.numRels)) (acc : ℕ),
      l.foldl (fun a R => a + (1 + τ.arity R)) acc =
        acc + (l.map fun R => HdrTok.relTok :: encodeUnary (τ.arity R)).flatten.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons R ls ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.flatten_cons, List.length_append,
        List.length_cons, encodeUnary_eq_replicate, List.length_replicate, ih]
      omega
  dsimp only [vocabRelPos, encodeVocab_eq]
  rw [List.take_of_length_le (by simp), haux _ 0, zero_add]

omit [Semiring K] bo in
theorem vocabRelPos_le_length (τ : RelVocab) {r : ℕ} (hr : r ≤ τ.numRels) :
    vocabRelPos τ r ≤ (encodeVocab τ).length := by
  suffices h : ∀ k : ℕ, r + k ≤ τ.numRels → vocabRelPos τ r ≤ vocabRelPos τ (r + k) by
    have := h (τ.numRels - r) (by omega)
    rw [show r + (τ.numRels - r) = τ.numRels by omega, vocabRelPos_numRels] at this
    exact this
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hle
    have h1 := ih (by omega)
    have h2 : vocabRelPos τ (r + k + 1) =
        vocabRelPos τ (r + k) + (1 + τ.arity ⟨r + k, by omega⟩) := vocabRelPos_succ τ (by omega)
    rw [show r + (k + 1) = r + k + 1 by omega, h2]; omega

omit [Semiring K] bo in
/-- Prefix sum of relation block lengths `relOffsetSum τ m r = ∑_{j < r} m ^ max (τ.arity j) 1 * 2`.
-/
@[expose] def relOffsetSum (τ : RelVocab) (m r : ℕ) : ℕ :=
  ((List.finRange τ.numRels).take r).foldl (fun acc R => acc + m ^ max (τ.arity R) 1 * 2) 0

omit [Semiring K] bo in
theorem relOffsetSum_zero (τ : RelVocab) (m : ℕ) : relOffsetSum τ m 0 = 0 := rfl

omit [Semiring K] bo in
theorem relOffsetSum_succ (τ : RelVocab) (m : ℕ) {r : ℕ} (hr : r < τ.numRels) :
    relOffsetSum τ m (r + 1) = relOffsetSum τ m r + m ^ max (τ.arity ⟨r, hr⟩) 1 * 2 := by
  dsimp only [relOffsetSum]
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hr]), Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp

omit [Semiring K] bo in
private theorem relOffsetSum_eq_sum (τ : RelVocab) (m : ℕ) :
    ∀ (r : ℕ), r ≤ τ.numRels →
      relOffsetSum τ m r =
        ∑ S : Fin τ.numRels, if S.val < r then m ^ max (τ.arity S) 1 * 2 else 0 := by
  intro r
  induction r with
  | zero => intro _; simp [relOffsetSum_zero]
  | succ r ih =>
    intro hr
    rw [relOffsetSum_succ τ m (by omega), ih (by omega)]
    have hsingle : m ^ max (τ.arity ⟨r, by omega⟩) 1 * 2 =
        ∑ S : Fin τ.numRels, if S = ⟨r, by omega⟩ then m ^ max (τ.arity S) 1 * 2 else 0 := by
      simp
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hlt : S.val < r
    · have hne : S ≠ ⟨r, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [hlt, show S.val < r + 1 by omega, hne]
    · by_cases heq : S = ⟨r, by omega⟩
      · simp [heq]
      · have hv : S.val ≠ r := fun h => heq (Fin.ext h)
        have hnot : ¬ S.val < r + 1 := by omega
        simp [hlt, heq, hnot]

omit [Semiring K] bo in
theorem relOffsetSum_eq_relOffset (τ : RelVocab) (m : ℕ) (R : Fin τ.numRels) :
    relOffsetSum τ m R.val = relOffset τ m R := by
  rw [relOffsetSum_eq_sum τ m R.val (by omega), relOffset_eq_sum]
  rfl

omit [Semiring K] bo in
theorem relOffsetSum_numRels (τ : RelVocab) (m : ℕ) :
    relOffsetSum τ m τ.numRels = encLength τ m := by
  rw [relOffsetSum_eq_sum τ m τ.numRels (le_refl _), encLength_eq_sum]
  refine Finset.sum_congr rfl fun S _ => by simp [S.isLt]

/-! ### Part 3: Verification of `validatePiRelStep` -/

theorem runs_validatePiRelStep_zero (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K)
    {toks rest : List HdrTok} {pi : List K} {piStartPos : ℤ} {m : ℕ} {τ : RelVocab}
    (hP : PostPhase0 T toks pi piStartPos) (hm : 1 ≤ m)
    (htoks : toks = (.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
      .envStart :: rest)
    (hnoDom : ∀ j : ℕ, 0 < j → (hj : j < toks.length) → toks[j]'hj ≠ .domStart)
    {r pos : ℕ} (hr : r < τ.numRels) (hpos : pos ≤ pi.length)
    (hSave : ∀ hlt : pos < pi.length, regs .rSave = pi[pos]'hlt)
    (ha0 : τ.arity ⟨r, hr⟩ = 0) :
    let P := pi.length
    let wSepPos := piStartPos + (P : ℤ) + 1
    let hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    let hi := hdrEndPos + 3 * (P : ℤ) + 6
    let posV := 1 + m
    let pRel := wSepPos + 1 + ((posV + 1 + vocabRelPos τ r : ℕ) : ℤ)
    let a := τ.arity ⟨r, hr⟩
    let blk := m ^ max a 1
    let rem := P - pos
    let C := 20 * (P + toks.length + 1) + 80
    ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (t : ℕ),
      regsFin .rZero = regs .rZero ∧ regsFin .rOne = regs .rOne ∧
      (validatePiRelStep (K := K) (bo := bo)).Runs regs
        (piLoopTape T piStartPos hdrEndPos P pos) pRel regsFin TFin hFin piStartPos hi t ∧
      ((blk * 2 ≤ rem ∧
        (a = 0 → ∀ (h2m : pos + 2 * m ≤ P),
          (∀ (j : ℕ) (hj : j < m), pi[pos + j]'(by omega) = pi[pos]'(by omega)) ∧
          (∀ (j : ℕ) (hj : j < m), pi[pos + m + j]'(by omega) = pi[pos + m]'(by omega))) ∧
        t ≤ (20 * blk + 10 * (1 + a)) * C ∧
        TFin = piLoopTape T piStartPos hdrEndPos P (pos + blk * 2) ∧
        hFin = wSepPos + 1 + ((posV + 1 + vocabRelPos τ (r + 1) : ℕ) : ℤ) ∧
        (∀ hlt : pos + blk * 2 < P, regsFin .rSave = pi[pos + blk * 2]'hlt)) ∨
       ((rem < blk * 2 ∨
          (∃ _ : a = 0, ∃ h2m : pos + 2 * m ≤ P,
            ¬ ((∀ (j : ℕ) (hj : j < m), pi[pos + j]'(by omega) = pi[pos]'(by omega)) ∧
               (∀ (j : ℕ) (hj : j < m),
                 pi[pos + m + j]'(by omega) = pi[pos + m]'(by omega))))) ∧
        t ≤ (10 * rem + 10 * a + 16) * C ∧
        piStartPos ≤ hFin ∧ hFin ≤ hi ∧ TFin hFin = .inl (.sym .flagErr))) := by
  dsimp only
  set P := pi.length
  set wSepPos := piStartPos + (P : ℤ) + 1
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  set idxPos := hdrEndPos + (P : ℤ) + 3
  set hi := hdrEndPos + 3 * (P : ℤ) + 6
  set posV := 1 + m
  set pRel := wSepPos + 1 + ((posV + 1 + vocabRelPos τ r : ℕ) : ℤ)
  set a := τ.arity ⟨r, hr⟩
  set blk := m ^ max a 1
  set rem := P - pos
  set C := 20 * (P + toks.length + 1) + 80
  set T0 := piLoopTape T piStartPos hdrEndPos P pos
  set A := symView T
  have hposNext_le : posV + 1 + vocabRelPos τ (r + 1) < toks.length := by
    have hvr : vocabRelPos τ (r + 1) ≤ (encodeVocab τ).length :=
      vocabRelPos_le_length τ (by omega)
    have hl := congrArg List.length htoks; simp [encodeUnary_eq_replicate] at hl; omega
  have hposRel_lt : posV + 1 + vocabRelPos τ r < toks.length := by
    rw [vocabRelPos_succ τ hr] at hposNext_le; omega
  have hdropRel : toks.drop (posV + 1 + vocabRelPos τ r) =
      .relTok :: encodeUnary a ++
        (((List.finRange τ.numRels).drop (r + 1)).map fun R =>
          .relTok :: encodeUnary (τ.arity R)).flatten ++ .envStart :: rest := by
    have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++ [HdrTok.vocabStart]).length =
        posV + 1 := by simp [encodeUnary_eq_replicate, posV]; omega
    have hsub : toks = ((HdrTok.domStart :: encodeUnary m) ++ [HdrTok.vocabStart]) ++
        (encodeVocab τ ++ .envStart :: rest) := by rw [htoks]; simp [List.append_assoc]
    have hdropV1 : toks.drop (posV + 1) = encodeVocab τ ++ .envStart :: rest := by
      rw [hsub, List.drop_append, hlen1, Nat.sub_self, List.drop_zero, ← hlen1, List.drop_length,
        List.nil_append]
    have hvrLe : vocabRelPos τ r ≤ (encodeVocab τ).length := vocabRelPos_le_length τ (by omega)
    rw [← List.drop_drop, hdropV1, List.drop_append_of_le_length hvrLe,
      encodeVocab_drop_vocabRelPos τ (by omega)]
    have hdp : (List.finRange τ.numRels).drop r =
        ⟨r, hr⟩ :: (List.finRange τ.numRels).drop (r + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hr])]; simp
    rw [hdp, List.map_cons, List.flatten_cons, List.append_assoc]
  have htokRel : toks[posV + 1 + vocabRelPos τ r]'hposRel_lt = .relTok := by
    have hd := List.drop_eq_getElem_cons hposRel_lt
    rw [hdropRel] at hd; exact (List.cons.inj hd).1.symm
  have htokU : ∀ (k : ℕ) (hk : k < a),
      toks[posV + 1 + vocabRelPos τ r + 1 + k]'(by
        rw [vocabRelPos_succ τ hr] at hposNext_le; dsimp only [a] at hk; omega) = .uOne := by
    intro k hk
    have hlt : posV + 1 + vocabRelPos τ r + 1 + k < toks.length := by
      rw [vocabRelPos_succ τ hr] at hposNext_le; dsimp only [a] at hk; omega
    have h1 : (toks.drop (posV + 1 + vocabRelPos τ r))[1 + k]'(by simp; omega) =
        toks[posV + 1 + vocabRelPos τ r + (1 + k)]'(by omega) := List.getElem_drop
    have h2 : (toks.drop (posV + 1 + vocabRelPos τ r))[1 + k]'(by simp; omega) = .uOne := by
      simp only [hdropRel, List.cons_append, Nat.add_comm 1 k, List.getElem_cons_succ,
        List.append_assoc]
      rw [List.getElem_append_left (by simp [encodeUnary_eq_replicate, hk])]
      simp [encodeUnary_eq_replicate]
    simpa only [← Nat.add_assoc] using h1.symm.trans h2
  have htokAfterA :
      toks[posV + 1 + vocabRelPos τ (r + 1)]'hposNext_le = .relTok ∨
      toks[posV + 1 + vocabRelPos τ (r + 1)]'hposNext_le = .envStart := by
    have hidx : posV + 1 + vocabRelPos τ r + (1 + a) = posV + 1 + vocabRelPos τ (r + 1) := by
      rw [vocabRelPos_succ τ hr]; dsimp only [a]; omega
    have h1 : (toks.drop (posV + 1 + vocabRelPos τ r))[1 + a]'(by simp; omega) =
        toks[posV + 1 + vocabRelPos τ r + (1 + a)]'(by omega) := List.getElem_drop
    have h2 : (toks.drop (posV + 1 + vocabRelPos τ r))[1 + a]'(by simp; omega) =
        ((((List.finRange τ.numRels).drop (r + 1)).map fun R =>
          .relTok :: encodeUnary (τ.arity R)).flatten ++ .envStart :: rest)[0]'(by simp) := by
      simp only [hdropRel, List.cons_append, Nat.add_comm 1 a, List.getElem_cons_succ,
        List.append_assoc]
      rw [List.getElem_append_right (by simp [encodeUnary_eq_replicate])]
      simp [encodeUnary_eq_replicate]
    have hEq : toks[posV + 1 + vocabRelPos τ (r + 1)]'hposNext_le =
        ((((List.finRange τ.numRels).drop (r + 1)).map fun R =>
          .relTok :: encodeUnary (τ.arity R)).flatten ++ .envStart :: rest)[0]'(by simp) := by
      rw [← h2, h1]; congr 1; exact hidx.symm
    rw [hEq]
    have haux : ∀ l : List (Fin τ.numRels),
        ((l.map fun R => HdrTok.relTok :: encodeUnary (τ.arity R)).flatten ++
          HdrTok.envStart :: rest)[0]'(by simp) = .relTok ∨
        ((l.map fun R => HdrTok.relTok :: encodeUnary (τ.arity R)).flatten ++
          HdrTok.envStart :: rest)[0]'(by simp) = .envStart := fun l => by cases l <;> simp
    exact haux _
  have htokAfterA_neU : toks[posV + 1 + vocabRelPos τ (r + 1)]'hposNext_le ≠ .uOne := by
    rcases htokAfterA with h | h <;> (rw [h]; decide)
  -- Helper properties of `A = symView T` and `Am = Function.update A pRel (.sym .vMark)`.
  have hAwSep : A wSepPos = .sym .wSep := by simp [A, symView, wSepPos, P, hP.hwSep]
  have hADom : A (wSepPos + 1) = .tok .domStart false := by
    have h0 : 0 < toks.length := by omega
    have ht0 : toks[0]'h0 = .domStart := by
      simp only [htoks, List.cons_append, List.getElem_cons_zero]
    have hT0 := hP.htoks 0 h0
    simp only [Nat.cast_zero, add_zero, ht0] at hT0
    simp [A, symView, wSepPos, P, hT0]
  have hAmU : ∀ k : ℕ, k < m → A (wSepPos + 2 + (k : ℤ)) = .tok .uOne false := by
    intro k hk
    have hlt : 1 + k < toks.length := by omega
    have htk : toks[1 + k]'hlt = .uOne := by
      simp only [htoks, List.cons_append, Nat.add_comm 1 k, List.getElem_cons_succ,
        List.append_assoc]
      rw [List.getElem_append_left (by simp [encodeUnary_eq_replicate, hk])]
      simp [encodeUnary_eq_replicate]
    have hTk := hP.htoks (1 + k) hlt
    rw [show piStartPos + (pi.length : ℤ) + 1 + 1 + ((1 + k : ℕ) : ℤ) = wSepPos + 2 + (k : ℤ) by
      simp [wSepPos, P]; omega, htk] at hTk
    simp [A, symView, hTk]
  have hAVocab : A (wSepPos + 2 + (m : ℤ)) = .tok .vocabStart false := by
    have hlt : 1 + m < toks.length := by omega
    have htk : toks[1 + m]'hlt = .vocabStart := by
      simp only [htoks, List.cons_append, Nat.add_comm 1 m, List.getElem_cons_succ,
        List.append_assoc]
      rw [List.getElem_append_right (by simp [encodeUnary_eq_replicate])]
      simp [encodeUnary_eq_replicate]
    have hTk := hP.htoks (1 + m) hlt
    rw [show piStartPos + (pi.length : ℤ) + 1 + 1 + ((1 + m : ℕ) : ℤ) = wSepPos + 2 + (m : ℤ) by
      simp [wSepPos, P]; omega, htk] at hTk
    simp [A, symView, hTk]
  have hAbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank := fun i hi' => by
    simp [A, symView, hP.hbl i (by dsimp only [hdrEndPos, wSepPos, P] at hi'; exact hi')]
  set Am := Function.update A pRel (.sym .vMark)
  have hAm_clean : ∀ i : ℤ, wSepPos < i → i ≤ hdrEndPos →
      Am i ≠ .sym .wSep ∧ Am i ≠ .sym .idxSep ∧ Am i ≠ .sym .idxStart ∧
      Am i ≠ .sym .varMark ∧ Am i ≠ .sym .flagErr ∧
      (wSepPos + 1 < i → Am i ≠ .tok .domStart false) := by
    intro i hi1 hi2
    dsimp only [Am]
    by_cases h1 : i = pRel
    · subst h1; rw [Function.update_self]
      exact ⟨by simp, by simp, by simp, by simp, by simp, fun _ => by simp⟩
    · rw [Function.update_of_ne h1]
      by_cases hE : i = hdrEndPos
      · subst hE; simp only [A, symView, hdrEndPos, wSepPos, P, hP.hhdrEnd]
        exact ⟨by simp, by simp, by simp, by simp, by simp, fun _ => by simp⟩
      · set q := (i - (wSepPos + 1)).toNat
        have hq : q < toks.length := by omega
        have hiq : i = wSepPos + 1 + (q : ℤ) := by omega
        have hTq := hP.htoks q hq
        rw [hiq]; simp only [A, symView, wSepPos, P, hTq]
        refine ⟨by simp, by simp, by simp, by simp, by simp, fun hgt => ?_⟩
        intro hc; exact hnoDom q (by omega) hq (MCAlpha.tok.inj hc).1
  -- Step 1: Write `.vMark` at `pRel`, stepping to `pRel + 1`.
  set T1 := Function.update T0 pRel (.inl (.sym .vMark))
  have hs1 : (mcWriteSym (K := K) (bo := bo) (.sym .vMark) .left).Runs regs T0 pRel regs T1
      (pRel + 1) piStartPos hi 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .vMark) .left regs T0 pRel
    simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
  have hT1_ge : ∀ i : ℤ, wSepPos ≤ i → T1 i = .inl (piRemTape Am hdrEndPos P rem i) := by
    intro i hi'
    dsimp only [T1, T0]
    by_cases h1 : i = pRel
    · subst h1; rw [Function.update_self]; dsimp only [piRemTape_eq]
      rw [tapePatch_apply_of_lt _ _ _ (by simp [pRel, hdrEndPos]; omega)]; simp [Am]
    · rw [Function.update_of_ne h1, piLoopTape_ge_wSep (by omega) hi',
        piBaseTape_eq_symView hP rem hi']
      congr 1; dsimp only [piRemTape_eq]
      by_cases hlt : i < hdrEndPos + 1
      · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        dsimp only [Am]; rw [Function.update_of_ne h1]
      · set l : List MCAlpha := [MCAlpha.sym .idxSep] ++ List.replicate rem (.tok .uOne false) ++
          List.replicate (P - rem) (.sym .pad) ++ [.sym .idxEnd]
        by_cases hmem : i < hdrEndPos + 1 + (l.length : ℤ)
        · set u := (i - (hdrEndPos + 1)).toNat
          rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
        · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega)]
          dsimp only [Am]; rw [Function.update_of_ne h1]
  have hT1_lt : ∀ i : ℤ, i < wSepPos → T1 i = T0 i := fun i hi' => by
    dsimp only [T1]; rw [Function.update_of_ne (by simp [pRel]; omega)]
  have hT1_next : T1 (pRel + 1) = .inl (.tok (toks[posV + 1 + vocabRelPos τ r + 1]'(by
      rw [vocabRelPos_succ τ hr] at hposNext_le; omega)) false) := by
    rw [hT1_ge (pRel + 1) (by simp [pRel]; omega)]
    dsimp only [piRemTape_eq]; rw [tapePatch_apply_of_lt _ _ _ (by simp [pRel, hdrEndPos]; omega)]
    dsimp only [Am]; rw [Function.update_of_ne (by omega)]
    have hlt : posV + 1 + vocabRelPos τ r + 1 < toks.length := by
      rw [vocabRelPos_succ τ hr] at hposNext_le; omega
    have hEq := hP.htoks (posV + 1 + vocabRelPos τ r + 1) hlt
    rw [show pRel + 1 = piStartPos + (pi.length : ℤ) + 1 + 1 +
      ((posV + 1 + vocabRelPos τ r + 1 : ℕ) : ℤ) by simp [pRel, wSepPos, P]; omega]
    simp only [A, symView, hEq]
  -- Case `a = 0`: `T1 (pRel + 1)` is NOT `.uOne`, so `iteCell` takes the `false` branch!
  have hblkEq : blk = m := by simp [blk, ha0]
  have hnextEq : posV + 1 + vocabRelPos τ r + 1 = posV + 1 + vocabRelPos τ (r + 1) := by
    rw [vocabRelPos_succ τ hr]; dsimp only [a] at ha0; omega
  have hcellNotU : T1 (pRel + 1) ≠ .inl (.tok .uOne false) := by
    rw [hT1_next]; intro hc; exact htokAfterA_neU (by
      have := (MCAlpha.tok.inj (Sum.inl.inj hc)).1
      simpa only [hnextEq] using this)
  -- Step 2: `scanL (.wSep)` from `pRel + 1` to `wSepPos`.
  set dW := (pRel + 1 - wSepPos).toNat
  have hdW : pRel + 1 - (dW : ℤ) = wSepPos := by simp [pRel]; omega
  have hscW : (mcScanL (K := K) (bo := bo) (isSym (.sym .wSep))).Runs regs T1 (pRel + 1)
      regs T1 wSepPos piStartPos hi (dW + 1) := by
    have hr' := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .wSep)) regs T1 (pRel + 1) dW
      (fun q hq => by
        rw [hT1_ge _ (by omega)]; dsimp only [piRemTape_eq]
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pRel, hdrEndPos]; omega)]
        have hne := (hAm_clean (pRel + 1 - (q : ℤ)) (by omega) (by simp [pRel, hdrEndPos]; omega)).1
        simp [hne])
      (by rw [hdW, hT1_ge wSepPos (le_refl _)]; dsimp only [piRemTape_eq]
          rw [tapePatch_apply_of_lt _ _ _ (by omega)]
          dsimp only [Am]
          rw [Function.update_of_ne (by simp [pRel]; omega), hAwSep]; simp)
    rw [hdW] at hr'; exact hr'.mono_band (by omega) (by omega)
  -- Step 3: First `subRemByDom.toMCProg`.
  have hAm_wSep : Am wSepPos = .sym .wSep := by
    dsimp only [Am]; rw [Function.update_of_ne (by simp [pRel]; omega), hAwSep]
  have hAm_mU : ∀ k : ℕ, k < m → Am (wSepPos + 2 + (k : ℤ)) = .tok .uOne false := fun k hk => by
    dsimp only [Am]; rw [Function.update_of_ne (by simp [pRel, posV]; omega), hAmU k hk]
  have hAm_afterM : Am (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false := by
    dsimp only [Am]; rw [Function.update_of_ne (by simp [pRel, posV]; omega), hAVocab]; simp
  obtain ⟨AD1, hD1, tD1, htD1, hrunD1, hresD1⟩ :=
    runs_subRemByDom (A := Am) (wSepPos := wSepPos) (hdrEndPos := hdrEndPos)
      (m := m) (P := P) (rem := rem) (by omega) (by simp [hdrEndPos]; omega)
      hAm_wSep hAm_mU hAm_afterM
      (fun i h1 h2 => ⟨(hAm_clean i h1 h2).1, (hAm_clean i h1 h2).2.1,
        (hAm_clean i h1 h2).2.2.2.1, (hAm_clean i h1 h2).2.2.2.2.1⟩)
  have hrunD1M := (SymProg.runs_toMCProg (K := K) (bo := bo) subRemByDom hrunD1 regs T1
    (fun i hi1 _ => hT1_ge i hi1)).mono_band (lo' := piStartPos) (hi' := hi) (by omega) (by omega)
  have hwrapFalse : ∀ {rF : MCReg → K} {TF : ℤ → MCAlpha ⊕ K} {hF : ℤ} {tR : ℕ},
      ((mcScanL (K := K) (bo := bo) (isSym (.sym .wSep))).seq <|
       (subRemByDom.toMCProg).seq <|
       mcIteCell (isSym (.sym .flagErr))
         FlowProg.nop
         (checkBlockConst.seq <|
          mcIteCell (isSym (.sym .flagErr))
            FlowProg.nop
            ((subRemByDom.toMCProg).seq <|
             mcIteCell (isSym (.sym .flagErr))
               FlowProg.nop
               (checkBlockConst.seq <|
                mcIteCell (isSym (.sym .flagErr))
                  FlowProg.nop
                  ((mcScanR (isSym (.sym .vMark))).seq <|
                   mcWriteSym (.tok .relTok false) .left))))).Runs
        regs T1 (pRel + 1) rF TF hF piStartPos hi tR →
      (validatePiRelStep (K := K) (bo := bo)).Runs regs T0 pRel rF TF hF
        piStartPos hi (1 + (tR + 1)) := fun hrest => by
    dsimp only [validatePiRelStep]
    refine hs1.seq ((FlowProg.runs_iteCell_false .rZero (isSym (.tok .uOne false)) _ _
      (by rw [hT1_next]; simp only [isSym_inl_decide, decide_eq_false_iff_not]; intro hc
          exact hcellNotU (by rw [hT1_next, hc])) hrest).mono_band (by omega) (by omega))
  rcases hresD1 with ⟨hmLe1, rfl, rfl⟩ | ⟨hremLt1, hloE1, hhiE1, herrE1⟩
  · -- `m ≤ rem`: tape after first `subRemByDom` is `Function.update (piLoopTape pos) pRel vMark`
    -- with `rem ↦ rem - m`, i.e. `.piMark` at `pos` (`pos < P`)!
    set T2 := fun i => if wSepPos ≤ i ∧ i ≤ hdrEndPos + (P : ℤ) + 2 then
        .inl (piRemTape Am hdrEndPos P (rem - m) i) else T1 i
    have hposLt1 : pos < P := by omega
    have hT2_pi : ∀ k : ℕ, (hk : k < P) →
        T2 (piStartPos + 1 + (k : ℤ)) =
          if k = pos then .inl (.sym .piMark) else .inr (pi[k]'hk) := by
      intro k hk
      dsimp only [T2]; rw [ite_eq_right_iff.mpr (fun h => by omega), hT1_lt _ (by omega)]
      dsimp only [T0, piLoopTape]; simp only [hposLt1, ↓reduceIte]
      by_cases hke : k = pos
      · subst hke; rw [Function.update_self]; simp
      · rw [Function.update_of_ne (by omega), piBaseTape_lt (by omega), hP.hpi k hk]; simp [hke]
    have hT2_wSep : T2 wSepPos = .inl (.sym .wSep) := by
      dsimp only [T2]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨le_refl _, by omega⟩ h)]
      dsimp only [piRemTape_eq]; rw [tapePatch_apply_of_lt _ _ _ (by omega), hAm_wSep]
    have hT2_dom : T2 (wSepPos + 1) = .inl (.tok .domStart false) := by
      dsimp only [T2]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, by omega⟩ h)]
      dsimp only [piRemTape_eq]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
      dsimp only [Am]; rw [Function.update_of_ne (by simp [pRel]; omega), hADom]
    have hT2_mU : ∀ k : ℕ, k < m → T2 (wSepPos + 2 + (k : ℤ)) = .inl (.tok .uOne false) := by
      intro k hk
      dsimp only [T2]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, by omega⟩ h)]
      dsimp only [piRemTape_eq]; rw [tapePatch_apply_of_lt _ _ _ (by omega), hAm_mU k hk]
    have hT2_afterDom : T2 (wSepPos + 2 + (m : ℤ)) = .inl (.tok .vocabStart false) := by
      dsimp only [T2]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, by omega⟩ h)]
      dsimp only [piRemTape_eq]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
      dsimp only [Am]; rw [Function.update_of_ne (by simp [pRel, posV]; omega), hAVocab]
    -- Step 4: First `checkBlockConst`!
    obtain ⟨rC1, TC1, hC1, tC1, hrC1_0, hrC1_1, htC1, hrunC1, houtC1, hresC1⟩ :=
      runs_checkBlockConst (K := K) (bo := bo) (pi := pi) (piStartPos := piStartPos) (hi := hi)
        (pos := pos) (m := m) regs T2 hm (by dsimp only [P, rem] at *; omega)
        (by dsimp only [P, rem, hi, hdrEndPos, wSepPos] at *; omega)
        (hSave hposLt1) hT2_pi hT2_wSep
        (by rw [show piStartPos + (pi.length : ℤ) + 2 = wSepPos + 1 by simp [wSepPos, P]; omega]
            exact hT2_dom)
        (fun k hk => by
          rw [show piStartPos + (pi.length : ℤ) + 3 + (k : ℤ) = wSepPos + 2 + (k : ℤ) by
            simp [wSepPos, P]; omega]
          exact hT2_mU k hk)
        (by rw [show piStartPos + (pi.length : ℤ) + 3 + (m : ℤ) = wSepPos + 2 + (m : ℤ) by
              simp [wSepPos, P]; omega]
            exact hT2_afterDom)
    have hrunC1' := hrunC1.mono_band (lo' := piStartPos) (hi' := hi) (by omega) (by omega)
    rcases hresC1 with ⟨hconst1, rfl, hTC1_spec⟩ | ⟨hnotC1, hloC1, hhiC1, herrC1, _⟩
    · -- First block constant! Tape `TC1` has `.piMark` at `pos + m` (or none if `pos + m = P`),
      -- and agrees with `T2` on `[wSepPos .. hi]`!
      have hTC1_ge : ∀ i : ℤ, wSepPos ≤ i →
          TC1 i = .inl (piRemTape Am hdrEndPos P (rem - m) i) := by
        intro i hi'
        have hBase_ge : Function.update T2 (piStartPos + 1 + (pos : ℤ))
            (.inr (pi[pos]'hposLt1)) i = T2 i :=
          Function.update_of_ne (by omega) _ _
        have hEqT2 : TC1 i = T2 i := by
          split_ifs at hTC1_spec with hlt
          · rw [hTC1_spec.2, Function.update_of_ne (by omega), hBase_ge]
          · rw [hTC1_spec, hBase_ge]
        rw [hEqT2]; dsimp only [T2]
        by_cases hle : i ≤ hdrEndPos + (P : ℤ) + 2
        · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hi', hle⟩ h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hle), hT1_ge i hi']
          congr 1; dsimp only [piRemTape_eq]
          rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
            tapePatch_apply_of_ge _ _ _ (by simp; omega)]
      -- Step 5: Second `subRemByDom.toMCProg`!
      obtain ⟨AD2, hD2, tD2, htD2, hrunD2, hresD2⟩ :=
        runs_subRemByDom (A := Am) (wSepPos := wSepPos) (hdrEndPos := hdrEndPos)
          (m := m) (P := P) (rem := rem - m) (by omega) (by simp [hdrEndPos]; omega)
          hAm_wSep hAm_mU hAm_afterM
          (fun i h1 h2 => ⟨(hAm_clean i h1 h2).1, (hAm_clean i h1 h2).2.1,
            (hAm_clean i h1 h2).2.2.2.1, (hAm_clean i h1 h2).2.2.2.2.1⟩)
      have hrunD2M := (SymProg.runs_toMCProg (K := K) (bo := bo) subRemByDom hrunD2 rC1 TC1
        (fun i hi1 _ => hTC1_ge i hi1)).mono_band (lo' := piStartPos) (hi' := hi)
        (by omega) (by omega)
      rcases hresD2 with ⟨hmLe2, rfl, rfl⟩ | ⟨hremLt2, hloE2, hhiE2, herrE2⟩
      · -- `2 * m ≤ rem`, so `pos + m < P` and `.piMark` IS at `pos + m`!
        have hposLt2 : pos + m < P := by omega
        have hposLt2' : pos + m < pi.length := hposLt2
        simp only [hposLt2', ↓reduceDIte] at hTC1_spec
        set T3 := fun i => if wSepPos ≤ i ∧ i ≤ hdrEndPos + (P : ℤ) + 2 then
            .inl (piRemTape Am hdrEndPos P (rem - m - m) i) else TC1 i
        have hT3_pi : ∀ k : ℕ, (hk : k < P) →
            T3 (piStartPos + 1 + (k : ℤ)) =
              if k = pos + m then .inl (.sym .piMark) else .inr (pi[k]'hk) := by
          intro k hk
          dsimp only [T3]; rw [ite_eq_right_iff.mpr (fun h => by omega), hTC1_spec.2]
          by_cases hke : k = pos + m
          · subst hke; rw [Function.update_self]; simp
          · rw [Function.update_of_ne (by omega)]
            by_cases hkp : k = pos
            · subst hkp; rw [Function.update_self]; simp [show m ≠ 0 by omega]
            · rw [Function.update_of_ne (by omega), hT2_pi k hk]; simp [hkp, hke]
        have hT3_wSep : T3 wSepPos = .inl (.sym .wSep) := by
          dsimp only [T3]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨le_refl _, by omega⟩ h)]
          dsimp only [piRemTape_eq]; rw [tapePatch_apply_of_lt _ _ _ (by omega), hAm_wSep]
        have hT3_dom : T3 (wSepPos + 1) = .inl (.tok .domStart false) := by
          dsimp only [T3]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, by omega⟩ h)]
          dsimp only [piRemTape_eq]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
          dsimp only [Am]; rw [Function.update_of_ne (by simp [pRel]; omega), hADom]
        have hT3_mU : ∀ k : ℕ, k < m → T3 (wSepPos + 2 + (k : ℤ)) = .inl (.tok .uOne false) := by
          intro k hk
          dsimp only [T3]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, by omega⟩ h)]
          dsimp only [piRemTape_eq]; rw [tapePatch_apply_of_lt _ _ _ (by omega), hAm_mU k hk]
        have hT3_afterDom : T3 (wSepPos + 2 + (m : ℤ)) = .inl (.tok .vocabStart false) := by
          dsimp only [T3]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, by omega⟩ h)]
          dsimp only [piRemTape_eq]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
          dsimp only [Am]; rw [Function.update_of_ne (by simp [pRel, posV]; omega), hAVocab]
        -- Step 6: Second `checkBlockConst`!
        obtain ⟨rC2, TC2, hC2, tC2, hrC2_0, hrC2_1, htC2, hrunC2, houtC2, hresC2⟩ :=
          runs_checkBlockConst (K := K) (bo := bo) (pi := pi) (piStartPos := piStartPos) (hi := hi)
            (pos := pos + m) (m := m) rC1 T3 hm (by dsimp only [P, rem] at *; omega)
            (by dsimp only [P, rem, hi, hdrEndPos, wSepPos] at *; omega) hTC1_spec.1 hT3_pi hT3_wSep
            (by rw [show piStartPos + (pi.length : ℤ) + 2 = wSepPos + 1 by simp [wSepPos, P]; omega]
                exact hT3_dom)
            (fun k hk => by
              rw [show piStartPos + (pi.length : ℤ) + 3 + (k : ℤ) = wSepPos + 2 + (k : ℤ) by
                simp [wSepPos, P]; omega]
              exact hT3_mU k hk)
            (by rw [show piStartPos + (pi.length : ℤ) + 3 + (m : ℤ) = wSepPos + 2 + (m : ℤ) by
                  simp [wSepPos, P]; omega]
                exact hT3_afterDom)
        have hrunC2' := hrunC2.mono_band (lo' := piStartPos) (hi' := hi) (by omega) (by omega)
        rcases hresC2 with ⟨hconst2, rfl, hTC2_spec⟩ | ⟨hnotC2, hloC2, hhiC2, herrC2, _⟩
        · -- Both blocks constant! Scan right to `.vMark` and restore `.relTok`!
          have hTC2_ge : ∀ i : ℤ, wSepPos ≤ i →
              TC2 i = .inl (piRemTape Am hdrEndPos P (rem - m - m) i) := by
            intro i hi'
            have hBase_ge : Function.update T3 (piStartPos + 1 + ((pos + m : ℕ) : ℤ))
                (.inr (pi[pos + m]'hposLt2)) i = T3 i := Function.update_of_ne (by omega) _ _
            have hEqT3 : TC2 i = T3 i := by
              split_ifs at hTC2_spec with hlt
              · rw [hTC2_spec.2, Function.update_of_ne (by omega), hBase_ge]
              · rw [hTC2_spec, hBase_ge]
            rw [hEqT3]; dsimp only [T3]
            by_cases hle : i ≤ hdrEndPos + (P : ℤ) + 2
            · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hi', hle⟩ h)]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hle), hTC1_ge i hi']
              congr 1; dsimp only [piRemTape_eq]
              rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                tapePatch_apply_of_ge _ _ _ (by simp; omega)]
          set dV := (pRel - wSepPos).toNat
          have hdV : wSepPos + (dV : ℤ) = pRel := by simp [pRel]; omega
          have hscV : (mcScanR (K := K) (bo := bo) (isSym (.sym .vMark))).Runs rC2 TC2 wSepPos
              rC2 TC2 pRel piStartPos hi (dV + 1) := by
            have hr' := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
              .rZero (isSym (.sym .vMark)) rC2 TC2 wSepPos dV
              (fun q hq => by
                rw [hTC2_ge _ (by omega)]; dsimp only [piRemTape_eq]
                rw [tapePatch_apply_of_lt _ _ _ (by simp [hdrEndPos]; omega)]
                dsimp only [Am]; rw [Function.update_of_ne (by omega)]
                by_cases h0 : q = 0
                · subst h0; simp [hAwSep]
                · set idx := q - 1
                  have hqlt : idx < toks.length := by simp [dV, pRel] at hq; omega
                  have hEq := hP.htoks idx hqlt
                  rw [show wSepPos + (q : ℤ) = piStartPos + (pi.length : ℤ) + 1 + 1 + (idx : ℤ) by
                    simp [wSepPos, P]; omega]
                  simp [A, symView, hEq])
              (by rw [hdV, hTC2_ge pRel (by simp [pRel]; omega)]; dsimp only [piRemTape_eq]
                  rw [tapePatch_apply_of_lt _ _ _ (by simp [pRel, hdrEndPos]; omega)]
                  simp [Am])
            rw [hdV] at hr'; exact hr'.mono_band (by omega) (by omega)
          have hRestT : Function.update TC2 pRel (.inl (.tok .relTok false)) =
              piLoopTape T piStartPos hdrEndPos P (pos + blk * 2) := by
            have h2m : pos + blk * 2 = pos + m + m := by omega
            have hremEq : P - (pos + blk * 2) = rem - m - m := by omega
            funext i
            by_cases hiW : wSepPos ≤ i
            · rw [piLoopTape_ge_wSep (by omega) hiW, hremEq,
                piBaseTape_eq_symView hP (rem - m - m) hiW]
              by_cases h1 : i = pRel
              · subst h1; rw [Function.update_self]; congr 1
                dsimp only [piRemTape_eq]
                rw [tapePatch_apply_of_lt _ _ _ (by simp [pRel]; omega)]
                have hEq := hP.htoks (posV + 1 + vocabRelPos τ r) hposRel_lt
                rw [show pRel = piStartPos + (pi.length : ℤ) + 1 + 1 +
                  ((posV + 1 + vocabRelPos τ r : ℕ) : ℤ) by simp [pRel, wSepPos, P]]
                simp only [symView, hEq, htokRel]
              · rw [Function.update_of_ne h1, hTC2_ge i hiW]; congr 1
                dsimp only [piRemTape_eq]
                by_cases hlt : i < hdrEndPos + 1
                · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
                  dsimp only [Am]; rw [Function.update_of_ne h1]
                · set l : List MCAlpha :=
                    [MCAlpha.sym .idxSep] ++ List.replicate (rem - m - m) (.tok .uOne false) ++
                      List.replicate (P - (rem - m - m)) (.sym .pad) ++ [.sym .idxEnd]
                  by_cases hmem : i < hdrEndPos + 1 + (l.length : ℤ)
                  · set u := (i - (hdrEndPos + 1)).toNat
                    rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
                      tapePatch_apply_of_mem _ _ _ (by omega),
                      tapePatch_apply_of_mem _ _ _ (by omega)]
                  · rw [tapePatch_apply_of_ge _ _ _ (by omega),
                      tapePatch_apply_of_ge _ _ _ (by omega)]
                    dsimp only [Am]; rw [Function.update_of_ne h1]
            · rw [Function.update_of_ne (by simp [pRel]; omega)]
              dsimp only [piLoopTape]; rw [hremEq, h2m]
              by_cases hltPi : piStartPos + 1 ≤ i
              · set k := (i - (piStartPos + 1)).toNat
                have hk : k < P := by omega
                have hik : i = piStartPos + 1 + (k : ℤ) := by omega
                rw [hik]
                split_ifs at hTC2_spec with hlt2
                · dsimp only [P]; simp only [hlt2, ↓reduceIte]
                  rw [hTC2_spec.2]
                  by_cases hk2 : k = pos + m + m
                  · simp only [hk2, Function.update_self]
                  · have hne2 : piStartPos + 1 + (k : ℤ) ≠
                        piStartPos + 1 + ((pos + m + m : ℕ) : ℤ) := by omega
                    rw [Function.update_of_ne hne2, Function.update_of_ne hne2,
                      piBaseTape_lt (by omega), hP.hpi k hk]
                    by_cases hk1 : k = pos + m
                    · simp only [hk1, Function.update_self]
                    · rw [Function.update_of_ne (by omega), hT3_pi k hk]; simp [hk1]
                · dsimp only [P]; simp only [hlt2, ↓reduceIte]
                  rw [hTC2_spec, piBaseTape_lt (by omega), hP.hpi k hk]
                  by_cases hk1 : k = pos + m
                  · simp only [hk1, Function.update_self]
                  · rw [Function.update_of_ne (by omega), hT3_pi k hk]; simp [hk1]
              · -- `i < piStartPos + 1`: untouched by `checkBlockConst`, `subRemByDom`, etc.!
                have hlt1 : i ≠ piStartPos + 1 + ((pos + m + m : ℕ) : ℤ) := by omega
                have hTC2_i : TC2 i = T3 i := houtC2 i (Or.inl (by omega))
                have hT3_i : T3 i = TC1 i := by
                  dsimp only [T3]; rw [ite_eq_right_iff.mpr (fun h => by omega)]
                have hTC1_i : TC1 i = T2 i := houtC1 i (Or.inl (by omega))
                have hT2_i : T2 i = T1 i := by
                  dsimp only [T2]; rw [ite_eq_right_iff.mpr (fun h => by omega)]
                have hT1_i : T1 i = T0 i := hT1_lt i (by omega)
                have hT0_i : T0 i = T i := by
                  dsimp only [T0, piLoopTape]
                  simp only [hposLt1, ↓reduceIte]
                  rw [Function.update_of_ne (by omega), piBaseTape_lt (by omega)]
                rw [hTC2_i, hT3_i, hTC1_i, hT2_i, hT1_i, hT0_i]
                split_ifs
                · rw [Function.update_of_ne hlt1, piBaseTape_lt (by omega)]
                · rw [piBaseTape_lt (by omega)]
          have hwrR : (mcWriteSym (K := K) (bo := bo) (.tok .relTok false) .left).Runs rC2 TC2
              pRel rC2 (piLoopTape T piStartPos hdrEndPos P (pos + blk * 2))
              (wSepPos + 1 + ((posV + 1 + vocabRelPos τ (r + 1) : ℕ) : ℤ))
              piStartPos hi 1 := by
            have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
              .rZero (.tok .relTok false) .left rC2 TC2 pRel
            simp only [KTMShift.delta_left, hRestT,
              show pRel + 1 = wSepPos + 1 + ((posV + 1 + vocabRelPos τ (r + 1) : ℕ) : ℤ) by
                simp [pRel]; omega] at hw
            exact hw.mono_band (by omega) (by omega)
          have hI4 := FlowProg.runs_iteCell_false .rZero (isSym (.sym .flagErr)) FlowProg.nop _
            (by rw [hTC2_ge wSepPos (le_refl _)]; dsimp only [piRemTape_eq]
                rw [tapePatch_apply_of_lt _ _ _ (by omega), hAm_wSep]; simp)
            (hscV.seq hwrR)
          have hI3 := FlowProg.runs_iteCell_false .rZero (isSym (.sym .flagErr)) FlowProg.nop _
            (by rw [hT3_wSep]; simp)
            (hrunC2'.seq (hI4.mono_band (by omega) (by omega)))
          have hI2 := FlowProg.runs_iteCell_false .rZero (isSym (.sym .flagErr)) FlowProg.nop _
            (by rw [hTC1_ge wSepPos (le_refl _)]; dsimp only [piRemTape_eq]
                rw [tapePatch_apply_of_lt _ _ _ (by omega), hAm_wSep]; simp)
            (hrunD2M.seq (hI3.mono_band (by omega) (by omega)))
          have hI1 := FlowProg.runs_iteCell_false .rZero (isSym (.sym .flagErr)) FlowProg.nop _
            (by rw [hT2_wSep]; simp)
            (hrunC1'.seq (hI2.mono_band (by omega) (by omega)))
          have htot := hwrapFalse (hscW.seq (hrunD1M.seq (hI1.mono_band (by omega) (by omega))))
          refine ⟨rC2, piLoopTape T piStartPos hdrEndPos P (pos + blk * 2),
            wSepPos + 1 + ((posV + 1 + vocabRelPos τ (r + 1) : ℕ) : ℤ), _,
            by rw [hrC2_0, hrC1_0], by rw [hrC2_1, hrC1_1], htot,
            Or.inl ⟨by omega, fun _ _ => ⟨hconst1, hconst2⟩, ?_, rfl, rfl, fun hlt => ?_⟩⟩
          · have hD_le : (hdrEndPos - wSepPos).toNat ≤ toks.length + 1 := by
              simp [hdrEndPos]; omega
            have hdW_le : dW ≤ toks.length + 1 := by simp [dW, pRel]; omega
            have hdV_le : dV ≤ toks.length + 1 := by simp [dV, pRel]; omega
            have h1 : (min m rem + 2) * (2 * (hdrEndPos - wSepPos).toNat + 2 * P + 16) ≤
                (m + 2) * C := Nat.mul_le_mul (by omega) (by simp [C]; omega)
            have h2 : (min m (rem - m) + 2) * (2 * (hdrEndPos - wSepPos).toNat + 2 * P + 16) ≤
                (m + 2) * C := Nat.mul_le_mul (by omega) (by simp [C]; omega)
            have h3 : m * (2 * (pi.length + m + 4) + 15) + 4 * (pi.length + m + 4) + 25 ≤
                (m + 2) * C := by
              have hm_le : m ≤ toks.length := by omega
              have ha' : 2 * (pi.length + m + 4) + 15 ≤ C := by simp [C, P]; omega
              have hb' : 4 * (pi.length + m + 4) + 25 ≤ 2 * C := by simp [C, P]; omega
              have hc' := Nat.mul_le_mul_left m ha'
              have hd' : (m + 2) * C = m * C + 2 * C := by ring
              omega
            have h4 : (20 * blk + 10 * (1 + a)) * C ≥ (4 * m + 9) * C := by
              apply Nat.mul_le_mul_right; omega
            have hexp : (4 * m + 9) * C =
                (m + 2) * C + (m + 2) * C + (m + 2) * C + (m + 2) * C + C := by ring
            omega
          · have hlt2 : pos + m + m < pi.length := by omega
            simp only [hlt2, ↓reduceDIte] at hTC2_spec
            simpa only [show pos + blk * 2 = pos + m + m by omega] using hTC2_spec.1
        · -- Second `checkBlockConst` failed (arity-0 neg block non-constant)!
          have hI4 := FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero
            (isSym (.sym .flagErr)) FlowProg.nop
            ((mcScanR (isSym (.sym .vMark))).seq (mcWriteSym (.tok .relTok false) .left))
            (by rw [herrC2]; simp) (FlowProg.runs_nop rC2 TC2 hC2)
          have hI3 := FlowProg.runs_iteCell_false .rZero (isSym (.sym .flagErr)) FlowProg.nop _
            (by rw [hT3_wSep]; simp)
            (hrunC2'.seq (hI4.mono_band (by omega) (by omega)))
          have hI2 := FlowProg.runs_iteCell_false .rZero (isSym (.sym .flagErr)) FlowProg.nop _
            (by rw [hTC1_ge wSepPos (le_refl _)]; dsimp only [piRemTape_eq]
                rw [tapePatch_apply_of_lt _ _ _ (by omega), hAm_wSep]; simp)
            (hrunD2M.seq (hI3.mono_band (by omega) (by omega)))
          have hI1 := FlowProg.runs_iteCell_false .rZero (isSym (.sym .flagErr)) FlowProg.nop _
            (by rw [hT2_wSep]; simp)
            (hrunC1'.seq (hI2.mono_band (by omega) (by omega)))
          have htot := hwrapFalse (hscW.seq (hrunD1M.seq (hI1.mono_band (by omega) (by omega))))
          refine ⟨rC2, TC2, hC2, _, by rw [hrC2_0, hrC1_0], by rw [hrC2_1, hrC1_1], htot,
            Or.inr ⟨Or.inr ⟨ha0, by omega, fun hc => hnotC2 hc.2⟩, ?_,
              by omega, by omega, herrC2⟩⟩
          have hD_le : (hdrEndPos - wSepPos).toNat ≤ toks.length + 1 := by
            simp [hdrEndPos]; omega
          have hdW_le : dW ≤ toks.length + 1 := by simp [dW, pRel]; omega
          have h1 : (min m rem + 2) * (2 * (hdrEndPos - wSepPos).toNat + 2 * P + 16) ≤
              (m + 2) * C := Nat.mul_le_mul (by omega) (by simp [C]; omega)
          have h2 : (min m (rem - m) + 2) * (2 * (hdrEndPos - wSepPos).toNat + 2 * P + 16) ≤
              (m + 2) * C := Nat.mul_le_mul (by omega) (by simp [C]; omega)
          have h3 : m * (2 * (pi.length + m + 4) + 15) + 4 * (pi.length + m + 4) + 25 ≤
              (m + 2) * C := by
            have hm_le : m ≤ toks.length := by omega
            have ha' : 2 * (pi.length + m + 4) + 15 ≤ C := by simp [C, P]; omega
            have hb' : 4 * (pi.length + m + 4) + 25 ≤ 2 * C := by simp [C, P]; omega
            have hc' := Nat.mul_le_mul_left m ha'
            have hd' : (m + 2) * C = m * C + 2 * C := by ring
            omega
          have h4 : (10 * rem + 10 * a + 16) * C ≥ (4 * m + 9) * C := by
            apply Nat.mul_le_mul_right; omega
          have hexp : (4 * m + 9) * C =
              (m + 2) * C + (m + 2) * C + (m + 2) * C + (m + 2) * C + C := by ring
          omega
      · -- Second `subRemByDom` failed (`rem < 2 * m`)!
        set TE2 := fun i => if wSepPos ≤ i ∧ i ≤ hdrEndPos + (P : ℤ) + 2 then
            .inl (AD2 i) else TC1 i
        have herrTE2 : TE2 hD2 = .inl (.sym .flagErr) := by
          dsimp only [TE2]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hloE2, hhiE2⟩ h), herrE2]
        have hI3 := FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero
          (isSym (.sym .flagErr)) FlowProg.nop
          (checkBlockConst.seq <| mcIteCell (isSym (.sym .flagErr)) FlowProg.nop
            ((mcScanR (isSym (.sym .vMark))).seq (mcWriteSym (.tok .relTok false) .left)))
          (by rw [herrTE2]; simp) (FlowProg.runs_nop rC1 TE2 hD2)
        have hI2 := FlowProg.runs_iteCell_false .rZero (isSym (.sym .flagErr)) FlowProg.nop _
          (by rw [hTC1_ge wSepPos (le_refl _)]; dsimp only [piRemTape_eq]
              rw [tapePatch_apply_of_lt _ _ _ (by omega), hAm_wSep]; simp)
          (hrunD2M.seq (hI3.mono_band (by omega) (by omega)))
        have hI1 := FlowProg.runs_iteCell_false .rZero (isSym (.sym .flagErr)) FlowProg.nop _
          (by rw [hT2_wSep]; simp)
          (hrunC1'.seq (hI2.mono_band (by omega) (by omega)))
        have htot := hwrapFalse (hscW.seq (hrunD1M.seq (hI1.mono_band (by omega) (by omega))))
        refine ⟨rC1, TE2, hD2, _, hrC1_0, hrC1_1, htot,
          Or.inr ⟨Or.inl (by omega), ?_, by omega, by omega, herrTE2⟩⟩
        have hD_le : (hdrEndPos - wSepPos).toNat ≤ toks.length + 1 := by simp [hdrEndPos]; omega
        have hdW_le : dW ≤ toks.length + 1 := by simp [dW, pRel]; omega
        have h1 : (min m rem + 2) * (2 * (hdrEndPos - wSepPos).toNat + 2 * P + 16) ≤
            (rem + 2) * C := Nat.mul_le_mul (by omega) (by simp [C]; omega)
        have h2 : (min m (rem - m) + 2) * (2 * (hdrEndPos - wSepPos).toNat + 2 * P + 16) ≤
            (rem + 2) * C := Nat.mul_le_mul (by omega) (by simp [C]; omega)
        have h3 : m * (2 * (pi.length + m + 4) + 15) + 4 * (pi.length + m + 4) + 25 ≤
            (rem + 2) * C := by
          have hm_le : m ≤ toks.length := by omega
          have ha' : 2 * (pi.length + m + 4) + 15 ≤ C := by simp [C, P]; omega
          have hb' : 4 * (pi.length + m + 4) + 25 ≤ 2 * C := by simp [C, P]; omega
          have hc' : m * (2 * (pi.length + m + 4) + 15) ≤ rem * C := Nat.mul_le_mul (by omega) ha'
          have hd' : (rem + 2) * C = rem * C + 2 * C := by ring
          omega
        have h4 : (10 * rem + 10 * a + 16) * C ≥ (3 * rem + 7) * C := by
          apply Nat.mul_le_mul_right; omega
        have hexp : (3 * rem + 7) * C = (rem + 2) * C + (rem + 2) * C + (rem + 2) * C + C := by
          ring
        omega
    · -- First `checkBlockConst` failed (arity-0 pos block non-constant)!
      have hI2 := FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero
        (isSym (.sym .flagErr)) FlowProg.nop
        ((subRemByDom.toMCProg).seq <| mcIteCell (isSym (.sym .flagErr)) FlowProg.nop
          (checkBlockConst.seq <| mcIteCell (isSym (.sym .flagErr)) FlowProg.nop
            ((mcScanR (isSym (.sym .vMark))).seq (mcWriteSym (.tok .relTok false) .left))))
        (by rw [herrC1]; simp) (FlowProg.runs_nop rC1 TC1 hC1)
      have hI1 := FlowProg.runs_iteCell_false .rZero (isSym (.sym .flagErr)) FlowProg.nop _
        (by rw [hT2_wSep]; simp)
        (hrunC1'.seq (hI2.mono_band (by omega) (by omega)))
      have htot := hwrapFalse (hscW.seq (hrunD1M.seq (hI1.mono_band (by omega) (by omega))))
      refine ⟨rC1, TC1, hC1, _, hrC1_0, hrC1_1, htot,
        Or.inr ⟨?_, ?_, by omega, by omega, herrC1⟩⟩
      · by_cases h2m : pos + 2 * m ≤ P
        · exact Or.inr ⟨ha0, h2m, fun hc => hnotC1 hc.1⟩
        · exact Or.inl (by omega)
      · have hD_le : (hdrEndPos - wSepPos).toNat ≤ toks.length + 1 := by simp [hdrEndPos]; omega
        have hdW_le : dW ≤ toks.length + 1 := by simp [dW, pRel]; omega
        have h1 : (min m rem + 2) * (2 * (hdrEndPos - wSepPos).toNat + 2 * P + 16) ≤
            (rem + 2) * C := Nat.mul_le_mul (by omega) (by simp [C]; omega)
        have h3 : m * (2 * (pi.length + m + 4) + 15) + 4 * (pi.length + m + 4) + 25 ≤
            (rem + 2) * C := by
          have hm_le : m ≤ toks.length := by omega
          have ha' : 2 * (pi.length + m + 4) + 15 ≤ C := by simp [C, P]; omega
          have hb' : 4 * (pi.length + m + 4) + 25 ≤ 2 * C := by simp [C, P]; omega
          have hc' : m * (2 * (pi.length + m + 4) + 15) ≤ rem * C := Nat.mul_le_mul (by omega) ha'
          have hd' : (rem + 2) * C = rem * C + 2 * C := by ring
          omega
        have h4 : (10 * rem + 10 * a + 16) * C ≥ (2 * rem + 5) * C := by
          apply Nat.mul_le_mul_right; omega
        have hexp : (2 * rem + 5) * C = (rem + 2) * C + (rem + 2) * C + C := by ring
        omega
  · -- First `subRemByDom` failed (`rem < m`, so `rem < 2 * m`)!
    set TE1 := fun i => if wSepPos ≤ i ∧ i ≤ hdrEndPos + (P : ℤ) + 2 then .inl (AD1 i) else T1 i
    have herrTE1 : TE1 hD1 = .inl (.sym .flagErr) := by
      dsimp only [TE1]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hloE1, hhiE1⟩ h), herrE1]
    have hI1 := FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero
      (isSym (.sym .flagErr)) FlowProg.nop
      (checkBlockConst.seq <| mcIteCell (isSym (.sym .flagErr)) FlowProg.nop
        ((subRemByDom.toMCProg).seq <| mcIteCell (isSym (.sym .flagErr)) FlowProg.nop
          (checkBlockConst.seq <| mcIteCell (isSym (.sym .flagErr)) FlowProg.nop
            ((mcScanR (isSym (.sym .vMark))).seq (mcWriteSym (.tok .relTok false) .left)))))
      (by rw [herrTE1]; simp) (FlowProg.runs_nop regs TE1 hD1)
    have htot := hwrapFalse (hscW.seq (hrunD1M.seq (hI1.mono_band (by omega) (by omega))))
    refine ⟨regs, TE1, hD1, _, rfl, rfl, htot,
      Or.inr ⟨Or.inl (by omega), ?_, by omega, by omega, herrTE1⟩⟩
    have hD_le : (hdrEndPos - wSepPos).toNat ≤ toks.length + 1 := by simp [hdrEndPos]; omega
    have hdW_le : dW ≤ toks.length + 1 := by simp [dW, pRel]; omega
    have h1 : (min m rem + 2) * (2 * (hdrEndPos - wSepPos).toNat + 2 * P + 16) ≤
        (rem + 2) * C := Nat.mul_le_mul (by omega) (by simp [C]; omega)
    have h4 : (10 * rem + 10 * a + 16) * C ≥ (rem + 3) * C := by
      apply Nat.mul_le_mul_right; omega
    have hexp : (rem + 3) * C = (rem + 2) * C + C := by ring
    omega

end ValidatePi

end Papers.arxiv_2502_12939
