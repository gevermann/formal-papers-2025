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

public import Papers.arxiv_2502_12939.ModelCheckingRelOff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symbolic Relational-Atom Literal-Index Computation (`ModelCheckingIdx`)

This module completes the symbolic relational-atom literal-index computation for Algorithm 1
(`ModelCheckingAlgo`):

* `hornerArgBody`: processes one argument `.tSep, uOne^(vs j)` of `encodeVarTuple vs`, looking up
  `vs j` in `rtEnvTape` via `lookupVarOver .idxEnd`, updating the Horner accumulator
  `acc ↦ acc * m + a_j` using `mulSuffixByDom` and `appendHitToIdxEnd`, and advancing to the next
  `.tSep` or `.tEnd` (or aborting cleanly with `.flagErr` at `envEnd + 1` if `vs j` is unbound).
* `computeRelIdxSym neg`: composes `computeRelOffsetSym neg`, the Horner loop over `encodeVarTuple
  vs`, and `absorbIdxSepDrop`, leaving `[.idxStart, uOne^(literalIndex τ m l), .idxEnd]` at
  `envEnd + 1` when all variables `vs i` are bound (or `.flagErr` at `envEnd + 1` when some
  `vs i` is unbound), in `O((encLength τ m + |toks|) · (D + encLength τ m))` time.
-/

public section

namespace Papers.arxiv_2502_12939

/-! ### Part 1: Program Definitions and VarTuple Offset Helpers -/

private def hornerThenBranch : SymProg MCAlpha :=
  (SymProg.scanR (symEq (.sym .idxSep))).seq <|
  mulSuffixByDom.seq <|
  (SymProg.scanL (symEq (.sym .valHit))).seq <|
  appendHitToIdxEnd.seq <|
  (SymProg.scanL (symEq (.sym .vMark))).seq <|
  (SymProg.write (.tok .tSep false) .left).seq <|
  SymProg.scanR (fun g => symEq (.tok .tSep false) g || symEq (.tok .tEnd false) g)

private def hornerElseBranch : SymProg MCAlpha :=
  (SymProg.scanL (symEq (.sym .vMark))).seq <|
  (SymProg.write (.tok .tSep false) .left).seq <|
  (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
  (symEraseL (symEq (.sym .envEnd))).seq <|
  (SymProg.move .left).seq <|
  SymProg.write (.sym .flagErr) .stay

private def hornerArgBody : SymProg MCAlpha :=
  (SymProg.write (.sym .vMark) .left).seq <|
  (lookupVarOver .idxEnd).seq <|
  scanValHit.seq <|
  SymProg.ite (symEq (.sym .valHit)) hornerThenBranch hornerElseBranch

/-- Compute the unary literal index `[.idxStart, uOne^(literalIndex τ m l), .idxEnd]` at
`envEnd + 1` for a positive (`neg = false`) or negative (`neg = true`) relational atom starting at
`pA` (`.mAtomPos`/`.mAtomNeg`), or write `.flagErr` at `envEnd + 1` if some argument variable is
unbound in `s₀ ++ qs`. -/
def computeRelIdxSym (neg : Bool) : SymProg MCAlpha :=
  (computeRelOffsetSym neg).seq <|
  (SymProg.loop (symEq (.tok .tSep false)) hornerArgBody).seq <|
  SymProg.ite (symEq (.sym .flagErr))
    SymProg.nop
    ((SymProg.scanR (symEq (.sym .idxSep))).seq absorbIdxSepDrop)

/-- Token-position offset of argument `j` inside `encodeVarTuple vs`. -/
@[expose] def varTuplePos {k : ℕ} (vs : Fin k → ℕ) (j : ℕ) : ℕ :=
  ((List.finRange k).take j).foldl (fun acc i => acc + (1 + vs i)) 0

theorem varTuplePos_zero {k : ℕ} (vs : Fin k → ℕ) : varTuplePos vs 0 = 0 := rfl

theorem varTuplePos_succ {k : ℕ} (vs : Fin k → ℕ) {j : ℕ} (hj : j < k) :
    varTuplePos vs (j + 1) = varTuplePos vs j + (1 + vs ⟨j, hj⟩) := by
  dsimp only [varTuplePos]
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hj]), Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp

theorem varTuplePos_mono {k : ℕ} (vs : Fin k → ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    varTuplePos vs a ≤ varTuplePos vs b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_refl _
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; exact le_refl _
    · have := ih (by omega) (by omega); rw [varTuplePos_succ vs (by omega)]; omega

theorem varTuplePos_end {k : ℕ} (vs : Fin k → ℕ) :
    varTuplePos vs k + 1 = (encodeVarTuple vs).length := by
  have haux : ∀ (l : List (Fin k)) (acc : ℕ),
      l.foldl (fun a i => a + (1 + vs i)) acc =
        acc + (l.map fun i => HdrTok.tSep :: encodeUnary (vs i)).flatten.length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons i ls ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.flatten_cons, List.length_append,
        List.length_cons, encodeUnary_length, ih]
      omega
  dsimp only [varTuplePos, encodeVarTuple_eq]
  rw [List.take_of_length_le (by simp), haux _ 0, zero_add, List.length_append]
  simp

theorem encodeVarTuple_drop {k : ℕ} (vs : Fin k → ℕ) {j : ℕ} (hj : j ≤ k) :
    (encodeVarTuple vs).drop (varTuplePos vs j) =
      (((List.finRange k).drop j).map fun i => .tSep :: encodeUnary (vs i)).flatten ++ [.tEnd] := by
  induction j with
  | zero => simp [varTuplePos_zero, encodeVarTuple_eq]
  | succ j ih =>
    have hj' : j < k := by omega
    rw [varTuplePos_succ vs hj', ← List.drop_drop, ih (by omega)]
    have hdp : (List.finRange k).drop j = ⟨j, hj'⟩ :: (List.finRange k).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hj'])]; simp
    rw [hdp, List.map_cons, List.flatten_cons, List.append_assoc]
    have hlen : (HdrTok.tSep :: encodeUnary (vs ⟨j, hj'⟩)).length = 1 + vs ⟨j, hj'⟩ := by
      simp [encodeUnary_eq_replicate]; omega
    rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero, ← hlen, List.drop_length,
      List.nil_append]

/-- Prefix Horner accumulator on the first `j ≤ k` bound arguments. -/
private def tupleHornerPrefix (m : ℕ) {k : ℕ} (vals : Fin k → Fin m) :
    ∀ j : ℕ, j ≤ k → ℕ
  | 0, _ => 0
  | j + 1, hj => tupleHornerPrefix m vals j (by omega) * m + (vals ⟨j, by omega⟩).val

/-- Suffix Horner accumulator starting from index `j` and accumulator `a`. -/
private def hornerFoldAcc {m k : ℕ} (j : ℕ) (vals : ∀ i : Fin k, j ≤ i.val → Fin m) :
    ∀ r : ℕ, j + r ≤ k → ℕ → ℕ
  | 0, _, a => a
  | r + 1, hr, a =>
    hornerFoldAcc j vals r (by omega) a * m +
      (vals ⟨j + r, by omega⟩ (show j ≤ j + r by omega)).val

private theorem tupleHornerPrefix_eq_finPowEquiv_symm {m k : ℕ} (vals : Fin k → Fin m) :
    tupleHornerPrefix m vals k (le_refl k) = ((finPowEquiv m k).symm vals).val := by
  induction k with
  | zero =>
    have hlt := ((finPowEquiv m 0).symm vals).isLt
    have h1 : m ^ 0 = 1 := pow_zero m
    simp only [tupleHornerPrefix]; omega
  | succ k ih =>
    rw [finPowEquiv_symm_succ_val]
    simp only [tupleHornerPrefix]
    have hEq : ∀ j (hj : j ≤ k),
        tupleHornerPrefix m vals j (by omega) = tupleHornerPrefix m (Fin.init vals) j hj := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hj; simp only [tupleHornerPrefix, ihj (by omega)]; rfl
    rw [hEq k (le_refl k), ih (Fin.init vals)]
    rfl

/-! ### Part 2: Horner Loop Verification -/

private theorem tapePatch_rtEnvTape_update_lt {A : ℤ → MCAlpha} {hdrEndPos pArg pStart : ℤ}
    {m : ℕ} {s₀ qs : List (ℕ × Fin m)} {tr : List MCAlpha} {v : MCAlpha}
    (hpArg : pArg ≤ hdrEndPos)
    (hpStart : hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) < pStart) :
    Function.update (tapePatch (rtEnvTape A hdrEndPos s₀ qs) pStart tr) pArg v =
      tapePatch (rtEnvTape (Function.update A pArg v) hdrEndPos s₀ qs) pStart tr := by
  funext i
  by_cases h1 : i = pArg
  · subst i
    rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega),
      rtEnvTape_lt _ _ _ _ hpArg, Function.update_self]
  · rw [Function.update_of_ne h1]
    by_cases hlt : i < pStart
    · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
      by_cases hle : i ≤ hdrEndPos
      · rw [rtEnvTape_lt _ _ _ _ hle, rtEnvTape_lt _ _ _ _ hle, Function.update_of_ne h1]
      · by_cases hS : i = hdrEndPos + 1
        · subst hS; rw [rtEnvTape_start, rtEnvTape_start]
        · by_cases hE : i = hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
          · subst hE; rw [rtEnvTape_end, rtEnvTape_end]
          · by_cases hgt : hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) < i
            · rw [rtEnvTape_gt _ _ _ _ hgt, rtEnvTape_gt _ _ _ _ hgt, Function.update_of_ne h1]
            · set u := (i - (hdrEndPos + 2)).toNat
              have hu : u < (rtEnvBody s₀ qs).length := by omega
              rw [show i = hdrEndPos + 2 + (u : ℤ) by omega,
                rtEnvTape_body A hdrEndPos s₀ qs hu,
                rtEnvTape_body (Function.update A pArg v) hdrEndPos s₀ qs hu]
    · by_cases hlt2 : i < pStart + (tr.length : ℤ)
      · set u := (i - pStart).toNat
        rw [show i = pStart + (u : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
      · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega),
          rtEnvTape_gt _ _ _ _ (by omega), rtEnvTape_gt _ _ _ _ (by omega),
          Function.update_of_ne h1]

private theorem runs_hornerElseBranch {A : ℤ → MCAlpha} {wSepPos hdrEndPos pArg : ℤ}
    {m baseOff acc : ℕ} {s₀ qs : List (ℕ × Fin m)}
    (hdomOrd : wSepPos + 1 + (m : ℤ) + 1 < pArg) (hpArg : pArg < hdrEndPos)
    (hcellA : A pArg = .tok .tSep false)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank)
    (hcleanA : ∀ i : ℤ, wSepPos + 1 < i → i ≤ hdrEndPos →
      A i ≠ .tok .domStart false ∧ A i ≠ .sym .envEnd ∧ A i ≠ .sym .idxSep ∧
      A i ≠ .sym .idxEnd ∧ A i ≠ .sym .varMark ∧ A i ≠ .sym .copyMark ∧
      A i ≠ .sym .qStart ∧ A i ≠ .sym .qEnd ∧ A i ≠ .sym .argMark ∧ A i ≠ .sym .vMark)
    {hi : ℤ} (hhi : hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) + 1 +
      ((baseOff + acc + 3 : ℕ) : ℤ) ≤ hi) :
    let lo := wSepPos + 1
    let T0 := rtEnvTape A hdrEndPos s₀ qs
    let AV := Function.update A pArg (.sym .vMark)
    let TV := rtEnvTape AV hdrEndPos s₀ qs
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let pStart := envEnd + 1
    let tr := offSufList baseOff acc
    let stopPos := envEnd + (tr.length : ℤ)
    let dLV := (hdrEndPos + 1 - pArg).toNat
    let dEnd := (stopPos - (pArg + 1)).toNat
    hornerElseBranch.Runs (tapePatch TV pStart tr) (hdrEndPos + 1)
      (Function.update T0 pStart (.sym .flagErr)) pStart lo hi
      ((dLV + 1) + (1 + ((dEnd + 1) + ((2 * tr.length + 1) + (1 + 1))))) := by
  dsimp only
  set lo := wSepPos + 1
  set T0 := rtEnvTape A hdrEndPos s₀ qs
  set AV := Function.update A pArg (.sym .vMark)
  set TV := rtEnvTape AV hdrEndPos s₀ qs
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set pStart := envEnd + 1
  set tr := offSufList baseOff acc
  have htrLen : tr.length = baseOff + acc + 3 := offSufList_length baseOff acc
  set stopPos := envEnd + (tr.length : ℤ)
  set dLV := (hdrEndPos + 1 - pArg).toNat
  have hdLV : hdrEndPos + 1 - (dLV : ℤ) = pArg := by simp [dLV]; omega
  have hcellSep : tapePatch T0 pStart tr pArg = .tok .tSep false := by
    rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega)]
    dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by omega), hcellA]
  have hTV_eq : Function.update (tapePatch T0 pStart tr) pArg (.sym .vMark) =
      tapePatch TV pStart tr :=
    tapePatch_rtEnvTape_update_lt (by omega) (by simp [pStart, envEnd])
  have he1 : (SymProg.scanL (symEq (.sym .vMark))).Runs (tapePatch TV pStart tr)
      (hdrEndPos + 1) (tapePatch TV pStart tr) pArg lo hi (dLV + 1) := by
    have hr' := SymProg.runs_scanL (symEq (.sym .vMark)) (tapePatch TV pStart tr)
      (hdrEndPos + 1) dLV
      (fun q hq => by
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega)]
        cases q with
        | zero =>
          simp only [Nat.cast_zero, sub_zero]
          dsimp only [TV]; rw [rtEnvTape_start]; simp
        | succ q' =>
          dsimp only [TV]; rw [rtEnvTape_lt _ _ _ _ (by omega)]
          dsimp only [AV]; rw [Function.update_of_ne (by omega)]
          have hne := hcleanA (hdrEndPos + 1 - ((q' + 1 : ℕ) : ℤ))
            (by dsimp only [lo, dLV] at hq hdLV ⊢; omega) (by omega)
          exact symEq_of_ne hne.2.2.2.2.2.2.2.2.2)
      (by rw [hdLV, tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega)]
          dsimp only [TV]; rw [rtEnvTape_lt _ _ _ _ (by omega)]; simp [AV])
    rw [hdLV] at hr'
    exact hr'.mono_band (by simp [lo]; omega) (by simp [pStart, envEnd] at hhi ⊢; omega)
  have hRestT0 : Function.update (tapePatch TV pStart tr) pArg (.tok .tSep false) =
      tapePatch T0 pStart tr := by
    rw [← hTV_eq]; funext i
    by_cases h1' : i = pArg
    · subst i; rw [Function.update_self, hcellSep]
    · rw [Function.update_of_ne h1', Function.update_of_ne h1']
  have he2 : (SymProg.write (.tok .tSep false) .left).Runs (tapePatch TV pStart tr) pArg
      (tapePatch T0 pStart tr) (pArg + 1) lo hi 1 := by
    have hw := SymProg.runs_write (.tok .tSep false) .left (tapePatch TV pStart tr) pArg
    simp only [KTMShift.delta_left, hRestT0] at hw
    exact hw.mono_band (by simp [lo]; omega) (by omega)
  set dEnd := (stopPos - (pArg + 1)).toNat
  have hdEnd : pArg + 1 + (dEnd : ℤ) = stopPos := by
    simp [dEnd, stopPos, envEnd, htrLen]; omega
  have he3 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs (tapePatch T0 pStart tr)
      (pArg + 1) (tapePatch T0 pStart tr) stopPos lo hi (dEnd + 1) := by
    have hr' := SymProg.runs_scanR (symEq (.sym .idxEnd)) (tapePatch T0 pStart tr)
      (pArg + 1) dEnd
      (fun q hq => by
        by_cases hlt : pArg + 1 + (q : ℤ) < pStart
        · rw [tapePatch_apply_of_lt _ _ _ hlt]; dsimp only [T0]
          by_cases hle : pArg + 1 + (q : ℤ) ≤ hdrEndPos
          · rw [rtEnvTape_lt _ _ _ _ hle]
            exact symEq_of_ne (hcleanA _ (by omega) hle).2.2.2.1
          · by_cases hS : pArg + 1 + (q : ℤ) = hdrEndPos + 1
            · rw [hS, rtEnvTape_start]; simp
            · by_cases hE : pArg + 1 + (q : ℤ) = envEnd
              · rw [hE, rtEnvTape_end]; simp
              · set u := (pArg + 1 + (q : ℤ) - (hdrEndPos + 2)).toNat
                have hu : u < (rtEnvBody s₀ qs).length := by
                  simp [u, pStart, envEnd] at hlt hE ⊢; omega
                rw [show pArg + 1 + (q : ℤ) = hdrEndPos + 2 + (u : ℤ) by omega,
                  rtEnvTape_body A hdrEndPos s₀ qs hu]
                rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
                  (rw [h]; simp)
        · set u := (pArg + 1 + (q : ℤ) - pStart).toNat
          rw [show pArg + 1 + (q : ℤ) = pStart + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp [stopPos, dEnd] at hq ⊢; omega),
            offSufList_getElem]
          have hle : u ≤ baseOff + 1 + acc := by
            simp [u, stopPos, pStart, dEnd, htrLen] at hq ⊢; omega
          split_ifs <;> first | omega | simp)
      (by rw [hdEnd, show stopPos = pStart + ((baseOff + acc + 2 : ℕ) : ℤ) by
            simp [stopPos, pStart, htrLen]; omega,
          tapePatch_apply_of_mem _ _ _ (by rw [htrLen]; omega), offSufList_getElem]
          split_ifs <;> first | omega | contradiction | simp)
    rw [hdEnd] at hr'
    exact hr'.mono_band (by simp [lo]; omega) (by simp [stopPos, envEnd, htrLen] at hhi ⊢; omega)
  have he4Raw := runs_symEraseL (symEq (.sym .envEnd)) (tapePatch T0 pStart tr) stopPos
    tr.length
    (fun q hq => by
      set u := tr.length - 1 - q
      rw [show stopPos - (q : ℤ) = pStart + (u : ℤ) by simp [stopPos, pStart, u]; omega,
        tapePatch_apply_of_mem _ _ _ (by omega), offSufList_getElem]
      split_ifs <;> simp)
    (by rw [show stopPos - (tr.length : ℤ) = envEnd by simp [stopPos],
          tapePatch_apply_of_lt _ _ _ (by simp [pStart])]
        dsimp only [T0]; rw [rtEnvTape_end]; simp)
  have hErEq : tapePatch (tapePatch T0 pStart tr) pStart
      (List.replicate tr.length MCAlpha.blank) = T0 := by
    funext i
    by_cases hlt : i < pStart
    · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
    · by_cases hlt2 : i < pStart + (tr.length : ℤ)
      · set u := (i - pStart).toNat
        rw [show i = pStart + (u : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp; omega), List.getElem_replicate]
        dsimp only [T0]; rw [rtEnvTape_gt _ _ _ _ (by simp [pStart, envEnd] at hlt ⊢; omega)]
        exact (hbl _ (by simp [pStart, envEnd] at hlt ⊢; omega)).symm
      · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
          tapePatch_apply_of_ge _ _ _ (by omega)]
  rw [show stopPos - (tr.length : ℤ) = envEnd by simp [stopPos],
    show envEnd + 1 = pStart from rfl, hErEq] at he4Raw
  have he4 := he4Raw.mono_band (lo' := lo) (hi' := hi)
    (by simp [lo, envEnd]; omega) (by simp [stopPos, envEnd, htrLen] at hhi ⊢; omega)
  have he5 : (SymProg.move .left).Runs T0 envEnd T0 pStart lo hi 1 := by
    have hm' := SymProg.runs_move .left T0 envEnd
    simp only [KTMShift.delta_left] at hm'
    exact hm'.mono_band (by simp [lo, envEnd]; omega) (by simp [pStart, envEnd] at hhi ⊢; omega)
  have he6 : (SymProg.write (.sym .flagErr) .stay).Runs T0 pStart
      (Function.update T0 pStart (.sym .flagErr)) pStart lo hi 1 := by
    have hw := SymProg.runs_write (.sym .flagErr) .stay T0 pStart
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    exact hw.mono_band (by simp [lo, pStart, envEnd]; omega)
      (by simp [pStart, envEnd] at hhi ⊢; omega)
  exact he1.seq (he2.seq (he3.seq (he4.seq (he5.seq he6))))

private theorem runs_hornerThenBranch {A : ℤ → MCAlpha} {wSepPos hdrEndPos pArg : ℤ}
    {m baseOff acc x : ℕ} {s₀ qs : List (ℕ × Fin m)} {a : Fin m} {pref suf : List MCAlpha}
    (hm : 1 ≤ m) (hdomOrd : wSepPos + 1 + (m : ℤ) + 1 < pArg)
    (hpArgNext : pArg + 1 + (x : ℤ) ≤ hdrEndPos)
    (hDom : A (wSepPos + 1) = .tok .domStart false)
    (hmU : ∀ j : ℕ, j < m → A (wSepPos + 2 + (j : ℤ)) = .tok .uOne false)
    (hafterM : A (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false)
    (hcellA : A pArg = .tok .tSep false)
    (hargU : ∀ q : ℕ, q < x → A (pArg + 1 + (q : ℤ)) = .tok .uOne false)
    (hafterArg : A (pArg + 1 + (x : ℤ)) = .tok .tSep false ∨
      A (pArg + 1 + (x : ℤ)) = .tok .tEnd false)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank)
    (hcleanA : ∀ i : ℤ, wSepPos + 1 < i → i ≤ hdrEndPos →
      A i ≠ .tok .domStart false ∧ A i ≠ .sym .envEnd ∧ A i ≠ .sym .idxSep ∧
      A i ≠ .sym .idxEnd ∧ A i ≠ .sym .varMark ∧ A i ≠ .sym .copyMark ∧
      A i ≠ .sym .qStart ∧ A i ≠ .sym .qEnd ∧ A i ≠ .sym .argMark ∧ A i ≠ .sym .vMark)
    (hH : entriesMarkHit (rtEnvEntries s₀ qs) x =
      pref ++ [.sym .valHit] ++ List.replicate a.val (.tok .uOne false) ++ suf)
    (hB : entriesBody (rtEnvEntries s₀ qs) =
      pref ++ [.tok .valTok false] ++ List.replicate a.val (.tok .uOne false) ++ suf)
    (hhd : ∀ g, suf.head? = some g → g ≠ .tok .uOne false)
    {hi : ℤ} (hhi : hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) + 1 + (baseOff : ℤ) +
      ((acc + acc * m + a.val + 5 : ℕ) : ℤ) ≤ hi) :
    let lo := wSepPos + 1
    let T0 := rtEnvTape A hdrEndPos s₀ qs
    let AV := Function.update A pArg (.sym .vMark)
    let TH := rtEnvHitTape AV hdrEndPos s₀ qs x
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let pStart := envEnd + 1
    let pHit := hdrEndPos + 2 + (pref.length : ℤ)
    let pSep := pStart + 1 + (baseOff : ℤ)
    let dS1 := (pSep - pHit).toNat
    let pEndNew := pStart + ((baseOff + acc * m + a.val + 2 : ℕ) : ℤ)
    let dBackV := (pEndNew - pArg).toNat
    ∃ tMul tApp : ℕ,
      tMul ≤ (acc * m + 2 * acc + 3) * (2 * (pSep - wSepPos).toNat + 2 * (acc * m) + 2 * acc + 24) ∧
      tApp ≤ (a.val + 1) * (2 * (pEndNew - (hdrEndPos + 1)).toNat + 10) +
        2 * (pEndNew - (hdrEndPos + 1)).toNat + 10 ∧
      hornerThenBranch.Runs (tapePatch TH pStart (offSufList baseOff acc)) pHit
        (tapePatch T0 pStart (offSufList baseOff (acc * m + a.val))) (pArg + 1 + (x : ℤ))
        lo hi ((dS1 + 1) + (tMul + ((dS1 + 1) + (tApp + ((dBackV + 1) + (1 + (x + 1))))))) := by
  dsimp only
  set lo := wSepPos + 1
  set T0 := rtEnvTape A hdrEndPos s₀ qs
  set AV := Function.update A pArg (.sym .vMark)
  set TV := rtEnvTape AV hdrEndPos s₀ qs
  set TH := rtEnvHitTape AV hdrEndPos s₀ qs x
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set pStart := envEnd + 1
  set tr := offSufList baseOff acc
  have htrLen : tr.length = baseOff + acc + 3 := offSufList_length baseOff acc
  set pHit := hdrEndPos + 2 + (pref.length : ℤ)
  have hlenEq : (rtEnvBody s₀ qs).length = pref.length + 1 + a.val + suf.length := by
    rw [rtEnvBody_eq_entriesBody, hB]; simp; omega
  have hlenH : (entriesMarkHit (rtEnvEntries s₀ qs) x).length = (rtEnvBody s₀ qs).length := by
    rw [entriesMarkHit_length, ← rtEnvBody_eq_entriesBody]
  set pSep := pStart + 1 + (baseOff : ℤ)
  set dS1 := (pSep - pHit).toNat
  have hdS1 : pHit + (dS1 : ℤ) = pSep := by
    simp [dS1, pSep, pStart, envEnd, pHit, hlenEq]; omega
  have ht1 : (SymProg.scanR (symEq (.sym .idxSep))).Runs (tapePatch TH pStart tr) pHit
      (tapePatch TH pStart tr) pSep lo hi (dS1 + 1) := by
    have hr' := SymProg.runs_scanR (symEq (.sym .idxSep)) (tapePatch TH pStart tr) pHit dS1
      (fun q hq => by
        by_cases hlt : pHit + (q : ℤ) < pStart
        · rw [tapePatch_apply_of_lt _ _ _ hlt]; dsimp only [TH, rtEnvHitTape_eq]
          by_cases hE : pHit + (q : ℤ) = envEnd
          · rw [hE, show envEnd = hdrEndPos + 1 + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by
                simp [envEnd]; omega,
              tapePatch_apply_of_mem _ _ _ (by simp [hlenH])]
            simp [hlenH]
          · set u := (pHit + (q : ℤ) - (hdrEndPos + 2)).toNat
            have hu : u < (rtEnvBody s₀ qs).length := by
              simp [u, pHit, pStart, envEnd] at hlt hE ⊢; omega
            rw [show pHit + (q : ℤ) = hdrEndPos + 1 + ((u + 1 : ℕ) : ℤ) by simp [pHit]; omega,
              tapePatch_apply_of_mem _ _ _ (by simp [hlenH]; omega)]
            simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
            rw [List.getElem_append_left (by rw [hlenH]; exact hu)]
            rcases entriesMarkHit_mem
              (List.getElem_mem (by rw [hlenH]; exact hu)) with h | h | h | h | h <;>
              (rw [h]; simp)
        · set u := (pHit + (q : ℤ) - pStart).toNat
          rw [show pHit + (q : ℤ) = pStart + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by rw [htrLen]; simp [dS1, pSep] at hq ⊢; omega),
            offSufList_getElem]
          have hne : u ≠ baseOff + 1 := by simp [u, dS1, pSep] at hq ⊢; omega
          split_ifs <;> first | omega | simp)
      (by rw [hdS1, show pSep = pStart + ((baseOff + 1 : ℕ) : ℤ) by simp [pSep]; omega,
            tapePatch_apply_of_mem _ _ _ (by rw [htrLen]; omega), offSufList_getElem]; simp)
    rw [hdS1] at hr'
    exact hr'.mono_band (by simp [lo, pHit]; omega)
      (by dsimp only [pSep, pStart, envEnd] at hhi ⊢; omega)
  have hSplitTH (c : ℕ) : tapePatch TH pStart (offSufList baseOff c) =
      tapePatch (tapePatch TH pStart (idxPrefList baseOff)) pSep
        ([.sym .idxSep] ++ List.replicate c (.tok .uOne false) ++ [.sym .idxEnd]) := by
    rw [offSufList_eq_append, ← tapePatch_cat, idxPrefList_length]
    congr 1; simp [pSep]; omega
  set Tpref := tapePatch TH pStart (idxPrefList baseOff)
  obtain ⟨tMul, htMul, hMul⟩ := runs_mulSuffixByDom (T := Tpref) (wSepPos := wSepPos)
    (pSep := pSep) (m := m) (cur := acc) hm (by simp [pSep, pStart, envEnd]; omega)
    (by dsimp only [Tpref, TH, rtEnvHitTape_eq]
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega),
          tapePatch_apply_of_lt _ _ _ (by omega)]
        dsimp only [AV]; rw [Function.update_of_ne (by omega)]; exact hDom)
    (fun q hq => by
      dsimp only [Tpref, TH, rtEnvHitTape_eq]
      rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega),
        tapePatch_apply_of_lt _ _ _ (by omega)]
      dsimp only [AV]; rw [Function.update_of_ne (by omega)]; exact hmU q hq)
    (by dsimp only [Tpref, TH, rtEnvHitTape_eq]
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega),
          tapePatch_apply_of_lt _ _ _ (by omega)]
        dsimp only [AV]; rw [Function.update_of_ne (by omega)]; exact hafterM)
    (fun i hi' => by
      dsimp only [Tpref, TH, rtEnvHitTape_eq]
      rw [tapePatch_apply_of_ge _ _ _ (by rw [idxPrefList_length]; simp [pSep] at hi'; omega),
        tapePatch_apply_of_ge _ _ _ (by simp [hlenH, pSep, pStart, envEnd] at hi' ⊢; omega)]
      dsimp only [AV]
      rw [Function.update_of_ne (by simp [pSep, pStart, envEnd] at hi' ⊢; omega)]
      exact hbl i (by simp [pSep, pStart, envEnd] at hi' ⊢; omega))
    (fun i h1' h2' => by
      dsimp only [Tpref]
      by_cases hlt : i < pStart
      · rw [tapePatch_apply_of_lt _ _ _ hlt]; dsimp only [TH, rtEnvHitTape_eq]
        by_cases hle : i ≤ hdrEndPos
        · rw [tapePatch_apply_of_lt _ _ _ (by omega)]; dsimp only [AV]
          by_cases hA' : i = pArg
          · subst hA'; simp
          · rw [Function.update_of_ne hA']
            have hc := hcleanA i h1' hle
            exact ⟨hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1⟩
        · by_cases hS : i = hdrEndPos + 1
          · subst hS
            have hStart := tapePatch_apply_of_mem AV (hdrEndPos + 1)
              ([MCAlpha.sym .envWorkStart] ++ entriesMarkHit (rtEnvEntries s₀ qs) x ++
                [.sym .envEnd]) (k := 0) (by simp)
            simp only [Nat.cast_zero, add_zero, List.cons_append, List.nil_append,
              List.getElem_cons_zero] at hStart
            simp [hStart]
          · by_cases hE : i = envEnd
            · subst hE
              rw [show envEnd = hdrEndPos + 1 + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by
                    simp [envEnd]; omega,
                tapePatch_apply_of_mem _ _ _ (by simp [hlenH])]; simp [hlenH]
            · set u := (i - (hdrEndPos + 2)).toNat
              have hu : u < (rtEnvBody s₀ qs).length := by
                simp [u, pStart, envEnd] at hlt hE ⊢; omega
              rw [show i = hdrEndPos + 1 + ((u + 1 : ℕ) : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by simp [hlenH]; omega)]
              simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
              rw [List.getElem_append_left (by rw [hlenH]; exact hu)]
              rcases entriesMarkHit_mem
                (List.getElem_mem (by rw [hlenH]; exact hu)) with h | h | h | h | h <;>
                (rw [h]; simp)
      · set u := (i - pStart).toNat
        rw [show i = pStart + (u : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _
            (by rw [idxPrefList_length]; simp [pSep] at h2'; omega),
          idxPrefList_getElem]
        split_ifs <;> simp)
  rw [← hSplitTH acc, ← hSplitTH (acc * m)] at hMul
  have ht2 := hMul.mono_band (lo' := lo) (hi' := hi) (le_refl _)
    (by simp [pSep, pStart, envEnd] at hhi ⊢; omega)
  have ht3 : (SymProg.scanL (symEq (.sym .valHit))).Runs
      (tapePatch TH pStart (offSufList baseOff (acc * m))) pSep
      (tapePatch TH pStart (offSufList baseOff (acc * m))) pHit lo hi (dS1 + 1) := by
    have hr' := SymProg.runs_scanL (symEq (.sym .valHit))
      (tapePatch TH pStart (offSufList baseOff (acc * m))) pSep dS1
      (fun q hq => by
        by_cases hlt : pSep - (q : ℤ) < pStart
        · rw [tapePatch_apply_of_lt _ _ _ hlt]; dsimp only [TH, rtEnvHitTape_eq]
          by_cases hE : pSep - (q : ℤ) = envEnd
          · rw [hE, show envEnd = hdrEndPos + 1 + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by
                simp [envEnd]; omega,
              tapePatch_apply_of_mem _ _ _ (by simp [hlenH])]; simp [hlenH]
          · set u := (pSep - (q : ℤ) - (hdrEndPos + 2)).toNat
            have hu : u < (rtEnvBody s₀ qs).length := by
              simp [u, pHit, pStart, envEnd] at hlt hE hdS1 ⊢; omega
            have huGt : pref.length < u := by simp [u, pHit] at hdS1 ⊢; omega
            rw [show pSep - (q : ℤ) = hdrEndPos + 1 + ((u + 1 : ℕ) : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by simp [hlenH]; omega)]
            simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
            rw [List.getElem_append_left (by rw [hlenH]; exact hu)]
            have hneH : (entriesMarkHit (rtEnvEntries s₀ qs) x)[u]'(by rw [hlenH]; exact hu) ≠
                .sym .valHit := by
              have hGetEq :
                  (entriesMarkHit (rtEnvEntries s₀ qs) x)[u]'(by rw [hlenH]; exact hu) =
                  (entriesBody (rtEnvEntries s₀ qs))[u]'(by
                    rw [← rtEnvBody_eq_entriesBody]; exact hu) := by
                simp only [hH, hB, List.append_assoc]
                have hleP : pref.length ≤ u := Nat.le_of_lt huGt
                rw [List.getElem_append_right hleP, List.getElem_append_right hleP]
                have hne0 : u - pref.length ≠ 0 := by omega
                simp only [List.cons_append, List.nil_append, List.getElem_cons, hne0, ↓reduceDIte]
              rw [hGetEq]
              set x0 := (entriesBody (rtEnvEntries s₀ qs))[u]'(by
                rw [← rtEnvBody_eq_entriesBody]; exact hu)
              have hmem' : x0 ∈ rtEnvBody s₀ qs := by
                rw [rtEnvBody_eq_entriesBody]; exact List.getElem_mem _
              rcases rtEnvBody_mem hmem' with h | h | h | h <;> (rw [h]; simp)
            exact symEq_of_ne hneH
        · set u := (pSep - (q : ℤ) - pStart).toNat
          rw [show pSep - (q : ℤ) = pStart + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _
              (by rw [offSufList_length]; simp [pSep] at hlt ⊢; omega),
            offSufList_getElem]
          split_ifs <;> simp)
      (by rw [show pSep - (dS1 : ℤ) = pHit by omega,
            tapePatch_apply_of_lt _ _ _ (by simp [pHit, pStart, envEnd, hlenEq]; omega)]
          dsimp only [TH, rtEnvHitTape_eq]
          rw [show pHit = hdrEndPos + 1 + ((pref.length + 1 : ℕ) : ℤ) by simp [pHit]; omega,
            tapePatch_apply_of_mem _ _ _ (by simp [hH])]; simp [hH])
    rw [show pSep - (dS1 : ℤ) = pHit by omega] at hr'
    exact hr'.mono_band (by simp [lo, pHit]; omega)
      (by dsimp only [pSep, pStart, envEnd] at hhi ⊢; omega)
  set prefIdx := [MCAlpha.sym .idxStart] ++ List.replicate baseOff (.tok .uOne false) ++
    [.sym .idxSep] ++ List.replicate (acc * m) (.tok .uOne false)
  have hprefIdx_len : prefIdx.length = baseOff + acc * m + 2 := by simp [prefIdx]; omega
  have hprefIdx_clean : ∀ g ∈ prefIdx,
      g ≠ .sym .idxEnd ∧ g ≠ .sym .copyMark ∧ g ≠ .sym .valHit := by
    intro g hg; simp only [prefIdx, List.mem_append, List.mem_singleton, List.mem_replicate] at hg
    rcases hg with ((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩ <;> simp
  obtain ⟨tApp, htApp, hApp⟩ := runs_appendHitToIdxEnd (A := AV) (hdrEndPos := hdrEndPos)
    (x := x) (a := a) (s₀ := s₀) (qs := qs) prefIdx hH hB hhd hprefIdx_clean
  have hAppIn : prefIdx ++ [.sym .idxEnd] = offSufList baseOff (acc * m) := by
    simp [prefIdx, offSufList_eq]
  have hAppOut : prefIdx ++ List.replicate a.val (.tok .uOne false) ++ [.sym .idxEnd] =
      offSufList baseOff (acc * m + a.val) := by
    simp only [prefIdx, offSufList_eq, List.append_assoc, List.replicate_append_replicate]
  rw [hAppIn, hAppOut] at hApp
  set pEndNew := pStart + ((baseOff + acc * m + a.val + 2 : ℕ) : ℤ)
  have hpEndEq : envEnd + 1 + (prefIdx.length : ℤ) + (a.val : ℤ) = pEndNew := by
    simp [pEndNew, pStart, hprefIdx_len]; omega
  rw [hpEndEq] at hApp htApp
  have ht4 := hApp.mono_band (lo' := lo) (hi' := hi)
    (by simp [lo]; omega) (by simp [pEndNew, pStart, envEnd] at hhi ⊢; omega)
  set dBackV := (pEndNew - pArg).toNat
  have hdBackV : pEndNew - (dBackV : ℤ) = pArg := by
    simp [dBackV, pEndNew, pStart, envEnd]; omega
  have ht5 : (SymProg.scanL (symEq (.sym .vMark))).Runs
      (tapePatch TV pStart (offSufList baseOff (acc * m + a.val))) pEndNew
      (tapePatch TV pStart (offSufList baseOff (acc * m + a.val))) pArg
      lo hi (dBackV + 1) := by
    have hr' := SymProg.runs_scanL (symEq (.sym .vMark))
      (tapePatch TV pStart (offSufList baseOff (acc * m + a.val))) pEndNew dBackV
      (fun q hq => by
        by_cases hlt : pEndNew - (q : ℤ) < pStart
        · rw [tapePatch_apply_of_lt _ _ _ hlt]; dsimp only [TV]
          by_cases hle : pEndNew - (q : ℤ) ≤ hdrEndPos
          · rw [rtEnvTape_lt _ _ _ _ hle]; dsimp only [AV]; rw [Function.update_of_ne (by omega)]
            have hne := hcleanA _ (by omega) hle
            exact symEq_of_ne hne.2.2.2.2.2.2.2.2.2
          · by_cases hS : pEndNew - (q : ℤ) = hdrEndPos + 1
            · rw [hS, rtEnvTape_start]; simp
            · by_cases hE : pEndNew - (q : ℤ) = envEnd
              · rw [hE, rtEnvTape_end]; simp
              · set u := (pEndNew - (q : ℤ) - (hdrEndPos + 2)).toNat
                have hu : u < (rtEnvBody s₀ qs).length := by
                  simp [u, pStart, envEnd] at hlt hE ⊢; omega
                rw [show pEndNew - (q : ℤ) = hdrEndPos + 2 + (u : ℤ) by omega,
                  rtEnvTape_body AV hdrEndPos s₀ qs hu]
                rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
                  (rw [h]; simp)
        · set u := (pEndNew - (q : ℤ) - pStart).toNat
          rw [show pEndNew - (q : ℤ) = pStart + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _
              (by rw [offSufList_length]; simp [pEndNew] at hlt ⊢; omega),
            offSufList_getElem]
          split_ifs <;> simp)
      (by rw [hdBackV, tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega)]
          dsimp only [TV]; rw [rtEnvTape_lt _ _ _ _ (by omega)]; simp [AV])
    rw [hdBackV] at hr'
    exact hr'.mono_band (by simp [lo]; omega) (by simp [pEndNew, pStart, envEnd] at hhi ⊢; omega)
  have hRestTV : Function.update
      (tapePatch TV pStart (offSufList baseOff (acc * m + a.val))) pArg (.tok .tSep false) =
      tapePatch T0 pStart (offSufList baseOff (acc * m + a.val)) := by
    rw [tapePatch_rtEnvTape_update_lt (by omega) (by simp [pStart, envEnd])]
    have hAeq : Function.update AV pArg (.tok .tSep false) = A := by
      funext i; by_cases h1' : i = pArg
      · subst i; simp [AV, hcellA]
      · simp [AV, h1']
    rw [hAeq]
  have ht6 : (SymProg.write (.tok .tSep false) .left).Runs
      (tapePatch TV pStart (offSufList baseOff (acc * m + a.val))) pArg
      (tapePatch T0 pStart (offSufList baseOff (acc * m + a.val))) (pArg + 1) lo hi 1 := by
    have hw := SymProg.runs_write (.tok .tSep false) .left
      (tapePatch TV pStart (offSufList baseOff (acc * m + a.val))) pArg
    simp only [KTMShift.delta_left, hRestTV] at hw
    exact hw.mono_band (by simp [lo]; omega) (by omega)
  have ht7 : (SymProg.scanR
      (fun g => symEq (.tok .tSep false) g || symEq (.tok .tEnd false) g)).Runs
      (tapePatch T0 pStart (offSufList baseOff (acc * m + a.val))) (pArg + 1)
      (tapePatch T0 pStart (offSufList baseOff (acc * m + a.val))) (pArg + 1 + (x : ℤ))
      lo hi (x + 1) := by
    have hr' := SymProg.runs_scanR
      (fun g => symEq (.tok .tSep false) g || symEq (.tok .tEnd false) g)
      (tapePatch T0 pStart (offSufList baseOff (acc * m + a.val))) (pArg + 1) x
      (fun q hq => by
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega)]
        dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by omega), hargU q hq]; simp)
      (by rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega)]
          dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ hpArgNext]
          rcases hafterArg with h | h <;> simp [h])
    exact hr'.mono_band (by simp [lo]; omega) (by omega)
  exact ⟨tMul, tApp, htMul, htApp, ht1.seq (ht2.seq (ht3.seq (ht4.seq (ht5.seq (ht6.seq ht7)))))⟩

private theorem runs_hornerLoop {A : ℤ → MCAlpha} {wSepPos hdrEndPos pVt : ℤ} {m k baseOff : ℕ}
    {s₀ qs : List (ℕ × Fin m)} {vs : Fin k → ℕ} (hm : 1 ≤ m)
    (hdomOrd : wSepPos + 1 + (m : ℤ) + 1 < pVt)
    (hvtOrd : pVt + ((encodeVarTuple vs).length : ℤ) ≤ hdrEndPos)
    (hDom : A (wSepPos + 1) = .tok .domStart false)
    (hmU : ∀ j : ℕ, j < m → A (wSepPos + 2 + (j : ℤ)) = .tok .uOne false)
    (hafterM : A (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false)
    (hVt : ∀ q : ℕ, (hq : q < (encodeVarTuple vs).length) →
      A (pVt + (q : ℤ)) = .tok ((encodeVarTuple vs)[q]'hq) false)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank)
    (hcleanA : ∀ i : ℤ, wSepPos + 1 < i → i ≤ hdrEndPos →
      A i ≠ .tok .domStart false ∧ A i ≠ .sym .envEnd ∧ A i ≠ .sym .idxSep ∧
      A i ≠ .sym .idxEnd ∧ A i ≠ .sym .varMark ∧ A i ≠ .sym .copyMark ∧
      A i ≠ .sym .qStart ∧ A i ≠ .sym .qEnd ∧ A i ≠ .sym .argMark ∧ A i ≠ .sym .vMark)
    (j : ℕ) (hj : j ≤ k) (acc : ℕ) (hacc : acc < m ^ j)
    (hbound : baseOff + m ^ max k 1 ≤ baseOff + m ^ max k 1) :
    let lo := wSepPos + 1
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let pStart := envEnd + 1
    let blk := m ^ max k 1
    let hi := pStart + (baseOff : ℤ) + 2 * (blk : ℤ) + ((encodeVarTuple vs).length : ℤ) + 8
    let D := (envEnd - wSepPos).toNat
    let L := (rtEnvBody s₀ qs).length + 2
    let remVt := varTuplePos vs k - varTuplePos vs j
    let K := 4 * D + 84 * L + 88 * baseOff + 92 * blk + 4 * (encodeVarTuple vs).length + 280
    ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (tL : ℕ),
      tL ≤ (remVt + 3 * (∑ q ∈ Finset.range (k - j), m ^ (j + q + 1)) +
              (k - j) * (m + 7) + 4) * K ∧
      (SymProg.loop (symEq (.tok .tSep false)) hornerArgBody).Runs
        (tapePatch (rtEnvTape A hdrEndPos s₀ qs) pStart (offSufList baseOff acc))
        (pVt + (varTuplePos vs j : ℤ)) AFin hFin lo hi tL ∧
      ((∃ (vals : ∀ i : Fin k, j ≤ i.val → Fin m),
          (∀ i (hi' : j ≤ i.val), envLookup (s₀ ++ qs) (vs i) = some (vals i hi')) ∧
          AFin = tapePatch (rtEnvTape A hdrEndPos s₀ qs) pStart
            (offSufList baseOff (hornerFoldAcc j vals (k - j) (by omega) acc)) ∧
          hFin = pVt + (varTuplePos vs k : ℤ)) ∨
       ((∃ i : Fin k, j ≤ i.val ∧ envLookup (s₀ ++ qs) (vs i) = none) ∧
        AFin = Function.update (rtEnvTape A hdrEndPos s₀ qs) pStart (.sym .flagErr) ∧
        hFin = pStart)) := by
  -- Induction on remaining arguments `r = k - j`.
  dsimp only
  set lo := wSepPos + 1
  set T0 := rtEnvTape A hdrEndPos s₀ qs
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set pStart := envEnd + 1
  set blk := m ^ max k 1
  set hi := pStart + (baseOff : ℤ) + 2 * (blk : ℤ) + ((encodeVarTuple vs).length : ℤ) + 8
  set D := (envEnd - wSepPos).toNat
  set L := (rtEnvBody s₀ qs).length + 2
  set K := 4 * D + 84 * L + 88 * baseOff + 92 * blk + 4 * (encodeVarTuple vs).length + 280
  have hblk1 : 1 ≤ blk := Nat.one_le_pow _ _ hm
  have hVtGet (q : ℕ) (hq : q < k) :
      varTuplePos vs q + 1 + vs ⟨q, hq⟩ ≤ varTuplePos vs k ∧
      (encodeVarTuple vs)[varTuplePos vs q]'(by
        have := varTuplePos_mono vs (a := q) (b := k) (by omega) (le_refl k)
        have := varTuplePos_end vs; omega) = .tSep ∧
      (∀ (u : ℕ) (hu : u < vs ⟨q, hq⟩),
        (encodeVarTuple vs)[varTuplePos vs q + 1 + u]'(by
          have := varTuplePos_succ vs hq
          have := varTuplePos_mono vs (a := q + 1) (b := k) (by omega) (le_refl k)
          have := varTuplePos_end vs; omega) = .uOne) := by
    have hsucc := varTuplePos_succ vs hq
    have hmono := varTuplePos_mono vs (a := q + 1) (b := k) (by omega) (le_refl k)
    have hend := varTuplePos_end vs
    have hdrop := encodeVarTuple_drop vs (j := q) (by omega)
    have hdp : (List.finRange k).drop q = ⟨q, hq⟩ :: (List.finRange k).drop (q + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hq])]; simp
    rw [hdp, List.map_cons, List.flatten_cons, List.append_assoc] at hdrop
    refine ⟨by omega, ?_, fun u hu => ?_⟩
    · have h0 := congrArg (fun l => l[0]?) hdrop
      rw [List.getElem?_drop, add_zero, List.getElem?_eq_getElem (by omega)] at h0
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h0
      exact h0
    · have hu' := congrArg (fun l => l[u + 1]?) hdrop
      rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)] at hu'
      simp only [List.cons_append, List.getElem?_cons_succ] at hu'
      rw [List.getElem?_append_left (by simp [encodeUnary_eq_replicate, hu]),
        List.getElem?_eq_getElem (by simp [encodeUnary_eq_replicate, hu])] at hu'
      simp only [encodeUnary_eq_replicate, List.getElem_replicate, Option.some.injEq] at hu'
      have hidx : varTuplePos vs q + 1 + u = varTuplePos vs q + (u + 1) := by omega
      simpa only [hidx] using hu'
  have hVtEnd : (encodeVarTuple vs)[varTuplePos vs k]'(by have := varTuplePos_end vs; omega) =
      .tEnd := by
    have hdrop := encodeVarTuple_drop vs (j := k) (le_refl k)
    have h0 := congrArg (fun l => l[0]?) hdrop
    have hend := varTuplePos_end vs
    rw [List.getElem?_drop, add_zero, List.getElem?_eq_getElem (by omega)] at h0
    simp only [List.drop_eq_nil_of_le (show (List.finRange k).length ≤ k by simp), List.map_nil,
      List.flatten_nil, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at h0
    exact h0
  have hVtNext (q : ℕ) (hq : q < k) :
      A (pVt + (varTuplePos vs (q + 1) : ℤ)) =
        if q + 1 < k then .tok .tSep false else .tok .tEnd false := by
    have hend := varTuplePos_end vs
    have hmono := varTuplePos_mono vs (a := q + 1) (b := k) (by omega) (le_refl k)
    rw [hVt (varTuplePos vs (q + 1)) (by omega)]
    split_ifs with hlt
    · rw [(hVtGet (q + 1) hlt).2.1]
    · have hEq : q + 1 = k := by omega
      subst hEq; rw [hVtEnd]
  have hAux : ∀ r : ℕ, ∀ (j : ℕ) (hj : j + r = k) (acc : ℕ) (hacc : acc < m ^ j),
      let remVt := varTuplePos vs k - varTuplePos vs j
      ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (tL : ℕ),
        tL ≤ (remVt + 3 * (∑ q ∈ Finset.range r, m ^ (j + q + 1)) + r * (m + 7) + 4) * K ∧
        (SymProg.loop (symEq (.tok .tSep false)) hornerArgBody).Runs
          (tapePatch T0 pStart (offSufList baseOff acc)) (pVt + (varTuplePos vs j : ℤ))
          AFin hFin lo hi tL ∧
        ((∃ (vals : ∀ i : Fin k, j ≤ i.val → Fin m),
            (∀ i (hi' : j ≤ i.val), envLookup (s₀ ++ qs) (vs i) = some (vals i hi')) ∧
            AFin = tapePatch T0 pStart
              (offSufList baseOff (hornerFoldAcc j vals r (by omega) acc)) ∧
            hFin = pVt + (varTuplePos vs k : ℤ)) ∨
         ((∃ i : Fin k, j ≤ i.val ∧ envLookup (s₀ ++ qs) (vs i) = none) ∧
          AFin = Function.update T0 pStart (.sym .flagErr) ∧
          hFin = pStart)) := by
    intro r; induction r with
    | zero =>
      intro j hj acc hacc; dsimp only
      have hjEq : j = k := by omega
      subst j
      have hend := varTuplePos_end vs
      have hcellEnd : tapePatch T0 pStart (offSufList baseOff acc)
          (pVt + (varTuplePos vs k : ℤ)) = .tok .tEnd false := by
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega)]
        dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by omega), hVt _ (by omega), hVtEnd]
      have hs := SymProg.runs_loop_stop (symEq (.tok .tSep false)) hornerArgBody
        (A := tapePatch T0 pStart (offSufList baseOff acc)) (h := pVt + (varTuplePos vs k : ℤ))
        (by rw [hcellEnd]; simp)
      refine ⟨_, _, 1, by simp [K]; omega,
        hs.mono_band (by simp [lo]; omega) (by simp [hi, pStart, envEnd]; omega),
        Or.inl ⟨fun i hi' => absurd hi' (by have := i.isLt; omega),
          fun i hi' => absurd hi' (by have := i.isLt; omega), rfl, rfl⟩⟩
    | succ r ih =>
      intro j hj acc hacc; dsimp only
      have hjLt : j < k := by omega
      have hpowJ : m ^ j ≤ m ^ (j + 1) := Nat.pow_le_pow_right hm (by omega)
      have hpowJ1 : m ^ (j + 1) ≤ blk := by
        have : j + 1 ≤ max k 1 := le_trans (by omega) (le_max_left k 1)
        exact Nat.pow_le_pow_right hm this
      set x := vs ⟨j, hjLt⟩
      set pArg := pVt + (varTuplePos vs j : ℤ)
      set pArgNext := pVt + (varTuplePos vs (j + 1) : ℤ)
      have hsuccVt : varTuplePos vs (j + 1) = varTuplePos vs j + (1 + x) := varTuplePos_succ vs hjLt
      have hVtLen := varTuplePos_end vs
      have hmonoVt := varTuplePos_mono vs (a := j + 1) (b := k) (by omega) (le_refl k)
      have hxLeVt : 1 + x ≤ (encodeVarTuple vs).length := by omega
      have hcellSep : tapePatch T0 pStart (offSufList baseOff acc) pArg = .tok .tSep false := by
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd, pArg]; omega)]
        dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by simp [pArg]; omega),
          hVt _ (by omega), (hVtGet j hjLt).2.1]
      set AV := Function.update A pArg (.sym .vMark)
      set TV := rtEnvTape AV hdrEndPos s₀ qs
      have hTV_eq : Function.update (tapePatch T0 pStart (offSufList baseOff acc)) pArg
          (.sym .vMark) = tapePatch TV pStart (offSufList baseOff acc) :=
        tapePatch_rtEnvTape_update_lt (by simp [pArg]; omega) (by simp [pStart, envEnd])
      have h1 : (SymProg.write (.sym .vMark) .left).Runs
          (tapePatch T0 pStart (offSufList baseOff acc)) pArg
          (tapePatch TV pStart (offSufList baseOff acc)) (pArg + 1) lo hi 1 := by
        have hw := SymProg.runs_write (.sym .vMark) .left
          (tapePatch T0 pStart (offSufList baseOff acc)) pArg
        simp only [KTMShift.delta_left, hTV_eq] at hw
        exact hw.mono_band (by simp [lo, pArg]; omega) (by simp [hi, pStart, envEnd, pArg]; omega)
      -- Run `lookupVarOver .idxEnd` on `AV` starting at `pArg + 1` with trailer `offSufList baseOff
      -- acc`.
      set tr := offSufList baseOff acc
      have htrLen : tr.length = baseOff + acc + 3 := offSufList_length baseOff acc
      have htrClean : ∀ g ∈ tr, g ≠ .tok .bindTok false ∧ g ≠ .sym .envWorkStart ∧
          g ≠ .sym .qStart ∧ g ≠ .sym .qEnd ∧ g ≠ .sym .varMark ∧ g ≠ .sym .copyMark ∧
          g ≠ MCAlpha.blank := by
        intro g hg
        obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hg
        rw [offSufList_getElem]; split_ifs <;> simp
      have htrBefore : ∀ q : ℕ, (hq : q < tr.length) →
          ([MCAlpha.sym .envEnd] ++ tr)[q]'(by simp; omega) ≠ .sym .idxEnd := by
        intro q hq
        cases q with
        | zero => simp
        | succ q' =>
          simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
          rw [offSufList_getElem]; rw [htrLen] at hq
          have hle : q' ≤ baseOff + 1 + acc := by omega
          split_ifs <;> first | omega | simp
      have htrEnd : ([MCAlpha.sym .envEnd] ++ tr)[tr.length]'(by simp) = .sym .idxEnd := by
        rw [List.getElem_append_right (by simp [htrLen])]
        simp only [List.length_singleton, tr]
        have hlen' : (offSufList baseOff acc).length - 1 = baseOff + acc + 2 := by
          rw [offSufList_length]; omega
        have hget := offSufList_getElem (off := baseOff) (k := acc) (u := baseOff + acc + 2)
          (by rw [offSufList_length]; omega)
        rw [show (offSufList baseOff acc)[(offSufList baseOff acc).length - 1]'(by
              rw [offSufList_length]; omega) =
            (offSufList baseOff acc)[baseOff + acc + 2]'(by rw [offSufList_length]; omega) by
              congr 1, hget]
        split_ifs <;> first | omega | contradiction | rfl
      obtain ⟨tLk, htLk, hLk⟩ := runs_lookupVarOver (A := AV) (lo := lo) (hdrEndPos := hdrEndPos)
        (p := pArg + 1) (x := x) .idxEnd (s₀ := s₀) (qs := qs) tr (by simp [lo, pArg]; omega)
        (by dsimp only [pArg]; omega)
        (fun q hq => by
          dsimp only [AV]; rw [Function.update_of_ne (by omega),
            show pArg + 1 + (q : ℤ) = pVt + ((varTuplePos vs j + 1 + q : ℕ) : ℤ) by
              simp [pArg]; omega, hVt _ (by omega), (hVtGet j hjLt).2.2 q hq])
        (by dsimp only [AV]; rw [Function.update_of_ne (by omega),
              show pArg + 1 + (x : ℤ) = pVt + (varTuplePos vs (j + 1) : ℤ) by
                simp [pArg, hsuccVt]; omega, hVtNext j hjLt]; split_ifs <;> simp)
        (fun i hi' => by
          dsimp only [AV]; rw [Function.update_of_ne (by simp [pArg]; omega)]; exact hbl i hi')
        (by simp) htrClean htrBefore htrEnd
        (fun i h1' h2' => by
          dsimp only [AV]; rw [Function.update_of_ne (by omega)]
          have hc := hcleanA i (by simp [pArg] at h1'; omega) h2'
          exact ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1⟩)
      have h2 := hLk.mono_band (lo' := lo) (hi' := hi) (le_refl _)
        (by simp [hi, pStart, htrLen]; omega)
      set stopPos := envEnd + (tr.length : ℤ)
      have hhtrClean : ∀ g ∈ tr, g ≠ .sym .valHit ∧ g ≠ .sym .envWorkStart := by
        intro g hg
        obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hg
        rw [offSufList_getElem]; split_ifs <;> simp
      -- Branch on `envLookup (s₀ ++ qs) x`.
      cases hlook : envLookup (s₀ ++ qs) x with
      | none =>
        have hHitNone : rtEnvHitTape AV hdrEndPos s₀ qs x = TV :=
          rtEnvHitTape_eq_of_none AV hdrEndPos s₀ qs hlook
        have h3 := (runs_scanValHit_none (A := AV) (hdrEndPos := hdrEndPos) (x := x)
          (s₀ := s₀) (qs := qs) tr hlook hhtrClean).mono_band (lo' := lo) (hi' := hi)
          (by simp [lo]; omega) (by simp [hi, pStart, htrLen]; omega)
        rw [hHitNone] at h2 h3
        have hcellA : A pArg = .tok .tSep false := by
          dsimp only [pArg]; rw [hVt _ (by omega), (hVtGet j hjLt).2.1]
        have hElse := runs_hornerElseBranch (A := A) (wSepPos := wSepPos) (hdrEndPos := hdrEndPos)
          (pArg := pArg) (m := m) (baseOff := baseOff) (acc := acc) (s₀ := s₀) (qs := qs)
          (by simp [pArg]; omega) (by simp [pArg]; omega) hcellA hbl hcleanA (hi := hi)
          (by simp [hi, pStart, envEnd]; omega)
        set dLV := (hdrEndPos + 1 - pArg).toNat
        set dEnd := (stopPos - (pArg + 1)).toNat
        have hI := SymProg.runs_ite_false (symEq (.sym .valHit)) hornerThenBranch hornerElseBranch
          (by rw [tapePatch_apply_of_lt _ _ _ (by omega), rtEnvTape_start]; simp)
          hElse
        have hStop := SymProg.runs_loop_stop (symEq (.tok .tSep false)) hornerArgBody
          (A := Function.update T0 pStart (.sym .flagErr)) (h := pStart)
          (by rw [Function.update_self]; simp)
        have hcomb := SymProg.runs_loop_step (symEq (.tok .tSep false)) hornerArgBody
          (by rw [hcellSep]; simp)
          (h1.seq (h2.seq (h3.seq (hI.mono_band (by simp [lo]; omega)
            (by simp [hi, pStart, envEnd]; omega)))))
          (hStop.mono_band (by simp [lo, pStart, envEnd]; omega) (by simp [hi]; omega))
        have hKl : 4 * (stopPos - lo).toNat + 2 * x + 84 * (L + tr.length) + 100 ≤ K := by
          simp [K, D, L, stopPos, envEnd, lo, htrLen]; omega
        have htLk' : tLk ≤ (x + 1) * K := Nat.le_trans htLk (Nat.mul_le_mul_left _ hKl)
        have hRestE : (L + tr.length) + (dLV + 1) + 1 + (dEnd + 1) + (2 * tr.length + 1) + 8 ≤
            2 * K := by
          have hd1 : dLV ≤ D := by simp [dLV, D, pArg, envEnd]; omega
          have hd2 : dEnd ≤ D + tr.length := by simp [dEnd, D, stopPos, envEnd, pArg]; omega
          simp [K, L, htrLen]; omega
        have hrem1 : x + 1 ≤ varTuplePos vs k - varTuplePos vs j := by omega
        have hAlg : (x + 1) * K + 2 * K ≤
            ((varTuplePos vs k - varTuplePos vs j) + 3 * (∑ q ∈ Finset.range (r + 1), m ^ (j + q +
              1)) +
              (r + 1) * (m + 7) + 4) * K := by
          have : (x + 1) * K + 2 * K = (x + 3) * K := by ring
          rw [this]; exact Nat.mul_le_mul_right K (by omega)
        have hTimeE : 1 + (tLk + ((rtEnvBody s₀ qs).length + tr.length + 2 +
            ((dLV + 1) + (1 + ((dEnd + 1) + ((2 * tr.length + 1) + (1 + 1)))) + 1))) + 1 + 1 ≤
            ((varTuplePos vs k - varTuplePos vs j) + 3 * (∑ q ∈ Finset.range (r + 1), m ^ (j + q +
              1)) + (r + 1) * (m + 7) + 4) * K := by
          dsimp only [L] at hRestE; linarith only [htLk', hRestE, hAlg]
        exact ⟨_, _, _, hTimeE,
          hcomb.mono_band (by simp [lo, pArg]; omega) (by simp [hi, pStart, envEnd, pArg]; omega),
          Or.inr ⟨⟨⟨j, hjLt⟩, le_refl _, hlook⟩, rfl, rfl⟩⟩
      | some a =>
        have hEnvEq : envLookup (s₀ ++ qs) x = some a := hlook
        obtain ⟨pref, suf, hH, hB, hhd⟩ :=
          entriesMarkHit_body_split_of_some (rtEnvEntries s₀ qs)
            (by rw [rtEnvEntries_snd]; exact hEnvEq)
        obtain ⟨tSc, htSc, hSc⟩ := runs_scanValHit_some (A := AV) (hdrEndPos := hdrEndPos)
          (x := x) (a := a) (s₀ := s₀) (qs := qs) tr hH hB hhtrClean
        have h3 := hSc.mono_band (lo' := lo) (hi' := hi)
          (by simp [lo]; omega) (by simp [hi, pStart, htrLen]; omega)
        set pHit := hdrEndPos + 2 + (pref.length : ℤ)
        have hlenEq : (rtEnvBody s₀ qs).length = pref.length + 1 + a.val + suf.length := by
          rw [rtEnvBody_eq_entriesBody, hB]; simp; omega
        have hcellHit : tapePatch (rtEnvHitTape AV hdrEndPos s₀ qs x) pStart tr pHit =
            .sym .valHit := by
          rw [tapePatch_apply_of_lt _ _ _ (by simp [pHit, pStart, envEnd, hlenEq]; omega)]
          dsimp only [rtEnvHitTape_eq]
          rw [show pHit = hdrEndPos + 1 + ((pref.length + 1 : ℕ) : ℤ) by simp [pHit]; omega,
            tapePatch_apply_of_mem _ _ _ (by simp [hH])]
          simp [hH]
        have haccM_le : acc * m + a.val < m ^ (j + 1) := by
          have haLt : a.val < m := a.isLt
          have h1' : (acc + 1) * m ≤ m ^ j * m := Nat.mul_le_mul_right m hacc
          have h2' : (acc + 1) * m = acc * m + m := by ring
          rw [pow_succ]; omega
        have hcellA : A pArg = .tok .tSep false := by
          dsimp only [pArg]; rw [hVt _ (by omega), (hVtGet j hjLt).2.1]
        have hargU : ∀ q : ℕ, q < x → A (pArg + 1 + (q : ℤ)) = .tok .uOne false := fun q hq => by
          rw [show pArg + 1 + (q : ℤ) = pVt + ((varTuplePos vs j + 1 + q : ℕ) : ℤ) by
                simp [pArg]; omega, hVt _ (by omega), (hVtGet j hjLt).2.2 q hq]
        have hafterArg : A (pArg + 1 + (x : ℤ)) = .tok .tSep false ∨
            A (pArg + 1 + (x : ℤ)) = .tok .tEnd false := by
          rw [show pArg + 1 + (x : ℤ) = pVt + (varTuplePos vs (j + 1) : ℤ) by
                simp [pArg, hsuccVt]; omega, hVtNext j hjLt]
          split_ifs <;> simp
        obtain ⟨tMul, tApp, htMul, htApp, hThen⟩ := runs_hornerThenBranch (A := A)
          (wSepPos := wSepPos) (hdrEndPos := hdrEndPos) (pArg := pArg) (m := m) (baseOff := baseOff)
          (acc := acc) (x := x) (s₀ := s₀) (qs := qs) (a := a) hm (by simp [pArg]; omega)
          (by simp [pArg]; omega) hDom hmU hafterM hcellA hargU hafterArg hbl hcleanA hH hB hhd
          (hi := hi) (by simp [hi, pStart, envEnd]; omega)
        have hNextEq : pArg + 1 + (x : ℤ) = pArgNext := by simp [pArg, pArgNext, hsuccVt]; omega
        rw [hNextEq] at hThen
        set pSep := pStart + 1 + (baseOff : ℤ)
        set dS1 := (pSep - pHit).toNat
        set pEndNew := pStart + ((baseOff + acc * m + a.val + 2 : ℕ) : ℤ)
        set dBackV := (pEndNew - pArg).toNat
        have hI := SymProg.runs_ite_true (symEq (.sym .valHit)) hornerThenBranch hornerElseBranch
          (by rw [hcellHit]; simp) hThen
        have hbody := h1.seq (h2.seq (h3.seq (hI.mono_band (by simp [lo]; omega)
          (by simp [hi, pStart, envEnd, hlenEq]; omega))))
        obtain ⟨AFin, hFin, tR, htR, hRest, hRes⟩ :=
          ih (j + 1) (by omega) (acc * m + a.val) haccM_le
        have hcomb := SymProg.runs_loop_step (symEq (.tok .tSep false)) hornerArgBody
          (by rw [hcellSep]; simp) hbody hRest
        -- Arithmetic time bound for one Horner step!
        have hK1 : 4 * (stopPos - lo).toNat + 2 * x + 84 * (L + tr.length) + 100 ≤ K := by
          simp [K, D, L, stopPos, envEnd, lo, htrLen]; omega
        have htLk' : tLk ≤ (x + 1) * K := Nat.le_trans htLk (Nat.mul_le_mul_left _ hK1)
        have hK2 : 2 * (pSep - wSepPos).toNat + 2 * (acc * m) + 2 * acc + 24 ≤ K := by
          simp [K, D, pSep, pStart, envEnd]; omega
        have htMul' : tMul ≤ (3 * m ^ (j + 1) + 3) * K := by
          have h1' : acc * m + 2 * acc + 3 ≤ 3 * m ^ (j + 1) + 3 := by
            have : acc < m ^ (j + 1) := lt_of_lt_of_le hacc hpowJ
            omega
          exact Nat.le_trans htMul (Nat.mul_le_mul h1' hK2)
        have hK3 : 2 * (pEndNew - (hdrEndPos + 1)).toNat + 10 ≤ K := by
          simp [K, L, pEndNew, pStart, envEnd]; omega
        have htApp' : tApp ≤ (m + 1) * K := by
          have haLt : a.val < m := a.isLt
          have h1' : (a.val + 1) * (2 * (pEndNew - (hdrEndPos + 1)).toNat + 10) ≤ m * K :=
            Nat.mul_le_mul (by omega) hK3
          have h2' : (m + 1) * K = m * K + K := by ring
          omega
        have hScRest : tSc + (dS1 + 1) + (dS1 + 1) + (dBackV + 1) + (x + 1) + 5 ≤ 3 * K := by
          have h1' : dS1 ≤ L + baseOff + 4 := by
            simp [dS1, L, pSep, pStart, envEnd, pHit]; omega
          have h2' : dBackV ≤ D + baseOff + blk + 4 := by
            simp [dBackV, D, pEndNew, pStart, envEnd, pArg]; omega
          have h3' : tSc ≤ L + baseOff + blk + 6 := by simp [htrLen] at htSc; omega
          simp [K]; omega
        have hsumSplit : (∑ q ∈ Finset.range (r + 1), m ^ (j + q + 1)) =
            m ^ (j + 1) + ∑ q ∈ Finset.range r, m ^ (j + 1 + q + 1) := by
          rw [Finset.sum_range_succ']; simp only [add_zero]; rw [add_comm]
          congr 1; exact Finset.sum_congr rfl fun q _ => by congr 1; omega
        have hremSplit : varTuplePos vs k - varTuplePos vs j =
            (varTuplePos vs k - varTuplePos vs (j + 1)) + (1 + x) := by omega
        have hAlg : ((varTuplePos vs k - varTuplePos vs j) +
              3 * (∑ q ∈ Finset.range (r + 1), m ^ (j + q + 1)) + (r + 1) * (m + 7) + 4) * K =
            ((varTuplePos vs k - varTuplePos vs (j + 1)) +
              3 * (∑ q ∈ Finset.range r, m ^ (j + 1 + q + 1)) + r * (m + 7) + 4) * K +
            (x + 1) * K + (3 * m ^ (j + 1) + 3) * K + (m + 1) * K + 3 * K := by
          rw [hremSplit, hsumSplit]; ring
        refine ⟨AFin, hFin, _, by linarith only [htLk', htMul', htApp', hScRest, htR, hAlg],
          hcomb.mono_band (by simp [lo, pArg]; omega) (by simp [hi, pStart, envEnd, pArg]; omega),
          ?_⟩
        rcases hRes with ⟨vals', hvals', hAF, hhF⟩ | ⟨⟨i0, hi0, hnone⟩, hAF, hhF⟩
        · refine Or.inl ⟨fun i hi' => if hEq : i.val = j then a else vals' i (by omega),
            ?_, ?_, hhF⟩
          · intro i hi'
            by_cases hEq : i.val = j
            · simp only [hEq, ↓reduceDIte]
              have : i = ⟨j, hjLt⟩ := Fin.ext hEq
              rw [this]; exact hlook
            · simp only [hEq, ↓reduceDIte]; exact hvals' i (by omega)
          · rw [hAF]; congr 1; congr 1
            set valsFull : ∀ i : Fin k, j ≤ i.val → Fin m :=
              fun i hi' => if hEq : i.val = j then a else vals' i (by omega)
            have hfoldStep : ∀ (r' : ℕ) (hr' : j + 1 + r' ≤ k),
                hornerFoldAcc j valsFull (r' + 1) (by omega) acc =
                  hornerFoldAcc (j + 1) vals' r' hr' (acc * m + a.val) := by
              intro r'; induction r' with
              | zero => intro _; simp [hornerFoldAcc, valsFull]
              | succ r' ihr =>
                intro hr'
                have hlt1 : j + (r' + 1) < k := by omega
                have hlt2 : j + 1 + r' < k := by omega
                change hornerFoldAcc j valsFull (r' + 1) (by omega) acc * m +
                    (valsFull ⟨j + (r' + 1), hlt1⟩ (Nat.le_add_right j (r' + 1))).val =
                  hornerFoldAcc (j + 1) vals' r' (by omega) (acc * m + a.val) * m +
                    (vals' ⟨j + 1 + r', hlt2⟩ (Nat.le_add_right (j + 1) r')).val
                rw [ihr (by omega)]
                congr 1
                dsimp only [valsFull]
                have hne : j + (r' + 1) ≠ j := by omega
                simp only [hne, ↓reduceDIte]
                have hval : ∀ (i1 i2 : Fin k) (h1 : j + 1 ≤ i1.val) (h2 : j + 1 ≤ i2.val),
                    i1 = i2 → vals' i1 h1 = vals' i2 h2 := by
                  rintro i _ h1 h2 rfl; rfl
                exact congrArg Fin.val (hval _ _ _ _ (Fin.ext (by dsimp only; omega)))
            exact (hfoldStep r (by omega)).symm
        · exact Or.inr ⟨⟨i0, by omega, hnone⟩, hAF, hhF⟩
  exact hAux (k - j) j (by omega) acc hacc

/-! ### Part 3: Full Verification of `computeRelIdxSym` -/

/-- Full verification of `computeRelIdxSym neg`: evaluates `literalIndex τ m l` into
`[.idxStart, uOne^(literalIndex τ m l), .idxEnd]` at `envEnd + 1` when all variables `vs i` are
bound in `s₀ ++ qs`, or writes `.flagErr` at `envEnd + 1` when some variable is unbound. -/
theorem runs_computeRelIdxSym {A : ℤ → MCAlpha} {wSepPos hdrEndPos pA : ℤ} {τ : RelVocab}
    {m : ℕ} {s₀ qs : List (ℕ × Fin m)} {R : Fin τ.numRels} {vs : Fin (τ.arity R) → ℕ}
    (neg : Bool) (hm : 1 ≤ m)
    (hordV : wSepPos + 1 + ((1 + m + 1 + (encodeVocab τ).length : ℕ) : ℤ) < pA)
    (hordA : pA + 1 + (R.val : ℤ) + ((encodeVarTuple vs).length : ℤ) ≤ hdrEndPos)
    (hDom : A (wSepPos + 1) = .tok .domStart false)
    (hmU : ∀ k : ℕ, k < m → A (wSepPos + 2 + (k : ℤ)) = .tok .uOne false)
    (hVocStart : A (wSepPos + 1 + ((1 + m : ℕ) : ℤ)) = .tok .vocabStart false)
    (hVoc : ∀ k : ℕ, (hk : k < (encodeVocab τ).length) →
      A (wSepPos + 1 + ((1 + m + 1 + k : ℕ) : ℤ)) = .tok ((encodeVocab τ)[k]'hk) false)
    (hEnvStart : A (wSepPos + 1 + ((1 + m + 1 + (encodeVocab τ).length : ℕ) : ℤ)) =
      .tok .envStart false)
    (hpA : A pA = .sym (if neg then .mAtomNeg else .mAtomPos))
    (hRU : ∀ k : ℕ, k < R.val → A (pA + 1 + (k : ℤ)) = .tok .uOne false)
    (hVt : ∀ q : ℕ, (hq : q < (encodeVarTuple vs).length) →
      A (pA + 1 + (R.val : ℤ) + (q : ℤ)) = .tok ((encodeVarTuple vs)[q]'hq) false)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank)
    (hcleanA : ∀ i : ℤ, wSepPos + 1 < i → i ≤ hdrEndPos →
      A i ≠ .tok .domStart false ∧
      (i ≠ wSepPos + 1 + ((1 + m : ℕ) : ℤ) → A i ≠ .tok .vocabStart false) ∧
      (i ≠ pA → A i ≠ .sym (if neg then .mAtomNeg else .mAtomPos)) ∧
      A i ≠ .sym .envEnd ∧ A i ≠ .sym .idxStart ∧ A i ≠ .sym .idxSep ∧ A i ≠ .sym .idxEnd ∧
      A i ≠ .sym .copyMark ∧ A i ≠ .sym .argMark ∧ A i ≠ .sym .vMark ∧ A i ≠ .sym .uMark ∧
      A i ≠ .sym .varMark ∧ A i ≠ .sym .qStart ∧ A i ≠ .sym .qEnd) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let pStart := envEnd + 1
    let P := encLength τ m
    let V := (encodeVocab τ).length + (encodeVarTuple vs).length
    let hi := pStart + 3 * (P : ℤ) + ((encodeVarTuple vs).length : ℤ) + 8
    let D := (envEnd - wSepPos).toNat
    let L := (rtEnvBody s₀ qs).length + 2
    let K := 4 * D + 84 * (L + 2 * P) + 4 * V + 200
    ∃ (AFin : ℤ → MCAlpha) (t : ℕ),
      t ≤ (20 * P + 12 * V + 32) * K ∧
      (computeRelIdxSym neg).Runs (rtEnvTape A hdrEndPos s₀ qs) pA AFin pStart (wSepPos + 1) hi t ∧
      ((∃ args : Fin (τ.arity R) → Fin m,
          (∀ i, envLookup (s₀ ++ qs) (vs i) = some (args i)) ∧
          AFin = tapePatch (rtEnvTape A hdrEndPos s₀ qs) pStart
            ([.sym .idxStart] ++
              List.replicate (literalIndex τ m ⟨R, !neg, args⟩) (.tok .uOne false) ++
              [.sym .idxEnd])) ∨
       ((∃ i, envLookup (s₀ ++ qs) (vs i) = none) ∧
        AFin = Function.update (rtEnvTape A hdrEndPos s₀ qs) pStart (.sym .flagErr))) := by
  dsimp only
  set lo := wSepPos + 1
  set T0 := rtEnvTape A hdrEndPos s₀ qs
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set pStart := envEnd + 1
  let k := τ.arity R
  set blk := m ^ max k 1
  set baseOff := relOffset τ m R + if neg then blk else 0
  set P := encLength τ m
  set V := (encodeVocab τ).length + (encodeVarTuple vs).length
  set hi := pStart + 3 * (P : ℤ) + ((encodeVarTuple vs).length : ℤ) + 8
  set D := (envEnd - wSepPos).toNat
  set L := (rtEnvBody s₀ qs).length + 2
  set K := 4 * D + 84 * (L + 2 * P) + 4 * V + 200
  have hrelLeP : relOffset τ m R + blk * 2 ≤ P := relOffset_add_block_le_encLength τ m R
  have hbaseLeP : baseOff + blk ≤ P := by dsimp only [baseOff]; split_ifs <;> omega
  have hblkLeP : blk ≤ P := by omega
  have hVtLen : varTuplePos vs k + 1 = (encodeVarTuple vs).length := varTuplePos_end vs
  have hAfterR : A (pA + 1 + (R.val : ℤ)) = .tok .tSep false ∨
      A (pA + 1 + (R.val : ℤ)) = .tok .tEnd false := by
    have h0 := hVt 0 (by omega)
    simp only [Nat.cast_zero, add_zero] at h0
    rw [h0]
    by_cases hk0 : τ.arity R = 0
    · right
      have hdrop := encodeVarTuple_drop vs (j := 0) (Nat.zero_le _)
      simp only [varTuplePos_zero, List.drop_zero] at hdrop
      have hfr0 : List.finRange (τ.arity R) = [] := by rw [hk0]; rfl
      rw [hfr0] at hdrop
      simp only [List.map_nil, List.flatten_nil, List.nil_append] at hdrop
      have hhd := congrArg (fun l => l[0]?) hdrop
      rw [List.getElem?_eq_getElem (by omega)] at hhd
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hhd
      exact congrArg (MCAlpha.tok · false) hhd
    · left
      have hpos : 0 < τ.arity R := Nat.pos_of_ne_zero hk0
      have hdrop := encodeVarTuple_drop vs (j := 0) (Nat.zero_le _)
      simp only [varTuplePos_zero, List.drop_zero] at hdrop
      have hfr : List.finRange (τ.arity R) =
          ⟨0, hpos⟩ :: (List.finRange (τ.arity R)).drop 1 := by
        have := List.drop_eq_getElem_cons (l := List.finRange (τ.arity R)) (i := 0) (by simp [hpos])
        simpa using this
      rw [hfr] at hdrop
      simp only [List.map_cons, List.flatten_cons, List.cons_append] at hdrop
      have hhd := congrArg (fun l => l[0]?) hdrop
      rw [List.getElem?_eq_getElem (by omega)] at hhd
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hhd
      exact congrArg (MCAlpha.tok · false) hhd
  -- Step 1: `computeRelOffsetSym neg`.
  obtain ⟨tOff, htOff, hOff⟩ := runs_computeRelOffsetSym (A := A) (wSepPos := wSepPos)
    (hdrEndPos := hdrEndPos) (pA := pA) (τ := τ) (m := m) (s₀ := s₀) (qs := qs) (R := R) neg
    hm hordV (by omega) hDom hmU hVocStart hVoc hEnvStart hpA hRU hAfterR hbl
    (fun i h1 h2 =>
      let hc := hcleanA i h1 h2
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1⟩)
  have h1 := hOff.mono_band (lo' := lo) (hi' := hi) (le_refl _) (by simp [hi]; omega)
  -- Step 2: Horner loop over `encodeVarTuple vs`.
  set pVt := pA + 1 + (R.val : ℤ)
  obtain ⟨AL, hL, tL, htL, hLoop, hResL⟩ := runs_hornerLoop (A := A) (wSepPos := wSepPos)
    (hdrEndPos := hdrEndPos) (pVt := pVt) (m := m) (k := k) (baseOff := baseOff)
    (s₀ := s₀) (qs := qs) (vs := vs) hm (by simp [pVt]; omega) (by simp [pVt]; omega)
    hDom hmU (by rw [show wSepPos + 2 + (m : ℤ) = wSepPos + 1 + ((1 + m : ℕ) : ℤ) by omega,
      hVocStart]; simp) hVt hbl
    (fun i h1' h2' =>
      let hc := hcleanA i h1' h2'
      ⟨hc.1, hc.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2,
        hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1⟩)
    0 (Nat.zero_le k) 0 (by simp) (le_refl _)
  simp only [varTuplePos_zero, Nat.cast_zero, add_zero, Nat.sub_zero, zero_add] at hLoop htL hResL
  have h2 := hLoop.mono_band (lo' := lo) (hi' := hi) (le_refl _)
    (by dsimp only [hi, pStart, blk]; omega)
  -- Step 3: `ite (symEq (.sym .flagErr))` -> `nop` or `scanR .idxSep; absorbIdxSepDrop`.
  have hKoff : 2 * (D + P) + 4 * P + 40 ≤ K := by simp [K]; omega
  have htOff' : tOff ≤ (10 * P + 10 * (encodeVocab τ).length + 20) * K :=
    Nat.le_trans htOff (Nat.mul_le_mul_left _ hKoff)
  have hblk1 : 1 ≤ blk := Nat.one_le_pow _ _ hm
  have hKloop : 4 * D + 84 * L + 88 * baseOff + 92 * blk + 4 * (encodeVarTuple vs).length + 280 ≤
      K := by simp [K, V]; omega
  have hGeo := sum_pow_le_two_mul_pow_add m k hm
  have hArM := arity_mul_le_pow_add m k hm
  have hkLeVt : k ≤ (encodeVarTuple vs).length := by
    have : ∀ j ≤ k, j ≤ varTuplePos vs j := by
      intro j; induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih => intro hj; rw [varTuplePos_succ vs (by omega)]; have := ih (by omega); omega
    have := this k (le_refl k); omega
  have hpowK_le : m ^ k ≤ blk := Nat.pow_le_pow_right hm (le_max_left k 1)
  have htL' : tL ≤ (7 * P + 12 * (encodeVarTuple vs).length + 5) * K := by
    have h1' : varTuplePos vs k + 3 * (∑ q ∈ Finset.range k, m ^ (q + 1)) + k * (m + 7) + 4 ≤
        7 * P + 12 * (encodeVarTuple vs).length + 5 := by
      have : k * (m + 7) = k * m + 7 * k := by ring
      omega
    exact Nat.le_trans htL (Nat.mul_le_mul h1' hKloop)
  rcases hResL with ⟨vals, hvals, hAL, hhL⟩ | ⟨⟨i0, _, hnone⟩, hAL, hhL⟩
  · subst hAL hhL
    let args : Fin k → Fin m := fun i => vals i (Nat.zero_le _)
    have hargs : ∀ i, envLookup (s₀ ++ qs) (vs i) = some (args i) :=
      fun i => hvals i (Nat.zero_le _)
    set accF := hornerFoldAcc 0 vals k (by omega) 0
    have haccEq : accF = ((finPowEquiv m k).symm args).val := by
      rw [← tupleHornerPrefix_eq_finPowEquiv_symm args]
      have hEq : ∀ r (hr : r ≤ k),
          hornerFoldAcc 0 vals r (by omega) 0 = tupleHornerPrefix m args r hr := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ r ih =>
          intro hr
          simp only [hornerFoldAcc, tupleHornerPrefix, args, zero_add]
          rw [ih (by omega)]
      exact hEq k (le_refl k)
    have hlitEq : baseOff + accF = literalIndex τ m ⟨R, !neg, args⟩ := by
      rw [haccEq]
      by_cases hk0 : τ.arity R = 0
      · rw [literalIndex_eq_of_zero τ m ⟨R, !neg, args⟩ hk0]
        have h0 : ((finPowEquiv m (τ.arity R)).symm args).val = 0 := by
          have hlt : ((finPowEquiv m (τ.arity R)).symm args).val < m ^ 0 :=
            hk0 ▸ ((finPowEquiv m (τ.arity R)).symm args).isLt
          rw [pow_zero] at hlt; omega
        cases neg <;> simp [baseOff, blk, k, hk0, h0]
      · rw [literalIndex_eq_of_ne_zero τ m ⟨R, !neg, args⟩ hk0]
        have hmax : max (τ.arity R) 1 = τ.arity R := max_eq_left (by omega)
        cases neg <;> simp [baseOff, blk, k, hmax]
    have haccLt : accF < blk := by
      rw [haccEq]
      exact lt_of_lt_of_le ((finPowEquiv m k).symm args).isLt hpowK_le
    have hcellNotErr : tapePatch T0 pStart (offSufList baseOff accF)
        (pVt + (varTuplePos vs k : ℤ)) ≠ .sym .flagErr := by
      rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd, pVt]; omega)]
      dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by simp [pVt]; omega), hVt _ (by omega)]; simp
    set pSep := pStart + 1 + (baseOff : ℤ)
    set dSep := (pSep - (pVt + (varTuplePos vs k : ℤ))).toNat
    have hdSep : pVt + (varTuplePos vs k : ℤ) + (dSep : ℤ) = pSep := by
      simp [dSep, pSep, pStart, envEnd, pVt]; omega
    have h3a : (SymProg.scanR (symEq (.sym .idxSep))).Runs
        (tapePatch T0 pStart (offSufList baseOff accF)) (pVt + (varTuplePos vs k : ℤ))
        (tapePatch T0 pStart (offSufList baseOff accF)) pSep lo hi (dSep + 1) := by
      have hr' := SymProg.runs_scanR (symEq (.sym .idxSep))
        (tapePatch T0 pStart (offSufList baseOff accF)) (pVt + (varTuplePos vs k : ℤ)) dSep
        (fun q hq => by
          by_cases hlt : pVt + (varTuplePos vs k : ℤ) + (q : ℤ) < pStart
          · rw [tapePatch_apply_of_lt _ _ _ hlt]; dsimp only [T0]
            by_cases hle : pVt + (varTuplePos vs k : ℤ) + (q : ℤ) ≤ hdrEndPos
            · rw [rtEnvTape_lt _ _ _ _ hle]
              exact symEq_of_ne (hcleanA _ (by simp [pVt]; omega) hle).2.2.2.2.2.1
            · by_cases hS : pVt + (varTuplePos vs k : ℤ) + (q : ℤ) = hdrEndPos + 1
              · rw [hS, rtEnvTape_start]; simp
              · by_cases hE : pVt + (varTuplePos vs k : ℤ) + (q : ℤ) = envEnd
                · rw [hE, rtEnvTape_end]; simp
                · set u := (pVt + (varTuplePos vs k : ℤ) + (q : ℤ) - (hdrEndPos + 2)).toNat
                  have hu : u < (rtEnvBody s₀ qs).length := by
                    simp [u, pStart, envEnd] at hlt hE ⊢; omega
                  rw [show pVt + (varTuplePos vs k : ℤ) + (q : ℤ) =
                    hdrEndPos + 2 + (u : ℤ) by omega,
                    rtEnvTape_body A hdrEndPos s₀ qs hu]
                  rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
                    (rw [h]; simp)
          · set u := (pVt + (varTuplePos vs k : ℤ) + (q : ℤ) - pStart).toNat
            rw [show pVt + (varTuplePos vs k : ℤ) + (q : ℤ) = pStart + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _
                (by rw [offSufList_length]; simp [dSep, pSep] at hq ⊢; omega),
              offSufList_getElem]
            have hne : u ≠ baseOff + 1 := by simp [u, dSep, pSep] at hq ⊢; omega
            split_ifs <;> first | omega | simp)
        (by rw [hdSep, show pSep = pStart + ((baseOff + 1 : ℕ) : ℤ) by simp [pSep]; omega,
              tapePatch_apply_of_mem _ _ _ (by rw [offSufList_length]; omega), offSufList_getElem]
            simp)
      rw [hdSep] at hr'
      exact hr'.mono_band (by simp [lo, pVt]; omega) (by simp [hi, pSep]; omega)
    obtain ⟨tDrop, htDrop, hDrop⟩ := runs_absorbIdxSepDrop (T := T0) (pStart := pStart)
      (off := baseOff) (k := accF) (fun i hi' => by
        dsimp only [T0]; rw [rtEnvTape_gt _ _ _ _ (by simp [pStart, envEnd] at hi' ⊢; omega)]
        exact hbl i (by simp [pStart, envEnd] at hi' ⊢; omega))
    have h3b := hDrop.mono_band (lo' := lo) (hi' := hi)
      (by simp [lo, pStart, envEnd]; omega) (by simp [hi]; omega)
    have h3 := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
      (symEq_of_ne hcellNotErr) (h3a.seq h3b)
    have hFinBound : dSep + 1 + tDrop + 1 ≤ 2 * K := by
      have hd1 : dSep ≤ D + P + 2 := by simp [dSep, D, pSep, pStart, envEnd, pVt]; omega
      simp [K]; omega
    have hTot : (10 * P + 10 * (encodeVocab τ).length + 20) * K +
        (7 * P + 12 * (encodeVarTuple vs).length + 5) * K + 2 * K ≤ (20 * P + 12 * V + 32) * K := by
      have h1' : (10 * P + 10 * (encodeVocab τ).length + 20) * K +
          (7 * P + 12 * (encodeVarTuple vs).length + 5) * K + 2 * K =
          (17 * P + 10 * (encodeVocab τ).length + 12 * (encodeVarTuple vs).length + 27) * K := by
        ring
      rw [h1']; exact Nat.mul_le_mul_right K (by simp [V]; omega)
    rw [hlitEq] at h3
    exact ⟨_, _, by linarith only [htOff', htL', hFinBound, hTot],
      h1.seq (h2.seq (h3.mono_band (by simp [lo, pVt]; omega)
        (by simp [hi, pVt, pStart, envEnd]; omega))),
      Or.inl ⟨args, hargs, rfl⟩⟩
  · subst hAL hhL
    have h3 := SymProg.runs_ite_true (symEq (.sym .flagErr)) SymProg.nop
      ((SymProg.scanR (symEq (.sym .idxSep))).seq absorbIdxSepDrop)
      (A := Function.update T0 pStart (.sym .flagErr)) (h := pStart)
      (by rw [Function.update_self]; simp) (SymProg.runs_nop _ _)
    have hTot : (10 * P + 10 * (encodeVocab τ).length + 20) * K +
        (7 * P + 12 * (encodeVarTuple vs).length + 5) * K + 1 ≤ (20 * P + 12 * V + 32) * K := by
      have h1' : (10 * P + 10 * (encodeVocab τ).length + 20) * K +
          (7 * P + 12 * (encodeVarTuple vs).length + 5) * K + K =
          (17 * P + 10 * (encodeVocab τ).length + 12 * (encodeVarTuple vs).length + 26) * K := by
        ring
      have h2' := Nat.mul_le_mul_right K (show 17 * P + 10 * (encodeVocab τ).length +
          12 * (encodeVarTuple vs).length + 26 ≤ 20 * P + 12 * V + 32 by simp [V]; omega)
      have hK1 : 1 ≤ K := by simp [K]
      linarith only [h1', h2', hK1]
    exact ⟨_, _, by linarith only [htOff', htL', hTot],
      h1.seq (h2.seq (h3.mono_band (by simp [lo, pStart, envEnd]; omega) (by simp [hi]; omega))),
      Or.inr ⟨⟨i0, hnone⟩, rfl⟩⟩

end Papers.arxiv_2502_12939
