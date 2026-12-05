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

public import Papers.arxiv_2502_12939.ModelCheckingIdxOps
public import Papers.arxiv_2502_12939.ModelCheckingValStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symbolic Relation-Offset Computation (`ModelCheckingRelPow`)

This module implements and verifies the first half of relational-atom index computation for
Algorithm 1 (`ModelCheckingIdx`):

* `computeArityPowBody`: starting at `.vMark` on relation `S`'s `.relTok` in `encodeVocab τ`,
  computes `m ^ max (τ.arity S) 1` into `[.idxStart, uOne^off, .idxSep, uOne^(m ^ max a 1),
  .idxEnd]` in `O((m ^ max a 1 + a + 1) · (D + off + m ^ max a 1 + 1))` steps and restores
  `.vMark ↦ .relTok`.
* `computeRelOffsetSym neg`: starting at `.mAtomPos`/`.mAtomNeg` for a relational atom on
  `R : Fin τ.numRels`, computes `baseOff = relOffset τ m R + (if neg then m ^ max (τ.arity R) 1
  else 0)` into `[.idxStart, uOne^baseOff, .idxSep, .idxEnd]` right after `.envEnd`, halting at
  the first token of `encodeVarTuple vs` in `O((encLength τ m + |toks|) · (D + encLength τ m))`
  time and `O(encLength τ m)` extra space.
-/

public section

namespace Papers.arxiv_2502_12939

/-! ### Part 1: Program Definitions -/

/-- Compute `m ^ max a 1` into the suffix `[.idxSep, uOne^(m ^ max a 1), .idxEnd]` starting on
`.vMark` at a relation entry in `encodeVocab τ`, restoring `.vMark ↦ .relTok` and halting on
`pRel + 1`. -/
def computeArityPowBody : SymProg MCAlpha :=
  (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
  (SymProg.write (.tok .uOne false) .left).seq <|
  (SymProg.write (.sym .idxEnd) .right).seq <|
  (SymProg.scanL (symEq (.sym .vMark))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.ite (symEq (.tok .uOne false))
    (SymProg.loop (symEq (.tok .uOne false))
      ((SymProg.write (.sym .uMark) .left).seq <|
       (SymProg.scanR (symEq (.sym .idxSep))).seq <|
       mulSuffixByDom.seq <|
       (SymProg.scanL (symEq (.sym .uMark))).seq <|
       SymProg.write (.tok .uOne false) .left))
    ((SymProg.scanR (symEq (.sym .idxSep))).seq mulSuffixByDom)).seq <|
  (SymProg.scanL (symEq (.sym .vMark))).seq <|
  SymProg.write (.tok .relTok false) .left

/-! ### Part 2: Verification of `computeArityPowBody` -/

/-- Unary index prefix `[idxStart, 1^off]` written into the relation-offset scratch zone. -/
@[expose] def idxPrefList (off : ℕ) : List MCAlpha :=
  [.sym .idxStart] ++ List.replicate off (.tok .uOne false)

theorem idxPrefList_length (off : ℕ) : (idxPrefList off).length = off + 1 := by
  simp [idxPrefList]

theorem idxPrefList_getElem {off u : ℕ} (hu : u < (idxPrefList off).length) :
    (idxPrefList off)[u]'hu = if u = 0 then .sym .idxStart else .tok .uOne false := by
  cases u with
  | zero => simp [idxPrefList]
  | succ u' =>
    simp only [idxPrefList, List.cons_append, List.nil_append, List.getElem_cons_succ,
      Nat.add_one_ne_zero, ↓reduceIte, List.getElem_replicate]

/-- Scratch buffer encoding the accumulated relation offset `off` and suffix power `k`. -/
@[expose] def offSufList (off k : ℕ) : List MCAlpha :=
  [.sym .idxStart] ++ List.replicate off (.tok .uOne false) ++
    [.sym .idxSep] ++ List.replicate k (.tok .uOne false) ++ [.sym .idxEnd]

theorem offSufList_eq (off k : ℕ) :
    offSufList off k =
      [.sym .idxStart] ++ List.replicate off (.tok .uOne false) ++
        [.sym .idxSep] ++ List.replicate k (.tok .uOne false) ++ [.sym .idxEnd] := rfl

theorem offSufList_eq_append (off k : ℕ) :
    offSufList off k =
      idxPrefList off ++ ([.sym .idxSep] ++ List.replicate k (.tok .uOne false) ++ [.sym .idxEnd])
        := by
  simp [offSufList, idxPrefList, List.append_assoc]

theorem offSufList_length (off k : ℕ) : (offSufList off k).length = off + k + 3 := by
  simp [offSufList]; omega

theorem offSufList_getElem {off k u : ℕ} (hu : u < (offSufList off k).length) :
    (offSufList off k)[u]'hu =
      if u = 0 then .sym .idxStart
      else if u ≤ off then .tok .uOne false
      else if u = off + 1 then .sym .idxSep
      else if u ≤ off + 1 + k then .tok .uOne false
      else .sym .idxEnd := by
  have hu' : u < off + k + 3 := by rw [offSufList_length] at hu; exact hu
  cases u with
  | zero => simp [offSufList]
  | succ u' =>
    simp only [offSufList, List.cons_append, List.nil_append, List.append_assoc,
      List.getElem_cons_succ, Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h1 : u' < off
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
      simp [show u' + 1 ≤ off by omega]
    · rw [List.getElem_append_right (by simp; omega)]
      have h1' : ¬ (u' + 1 ≤ off) := by omega
      by_cases h2 : u' - off = 0
      · simp [h2, show u' + 1 = off + 1 by omega]
      · obtain ⟨v, hv⟩ : ∃ v, u' - off = v + 1 := ⟨u' - off - 1, by omega⟩
        have hlenR : (List.replicate off (MCAlpha.tok HdrTok.uOne false)).length = off :=
          List.length_replicate
        have hidx : u' - (List.replicate off (MCAlpha.tok HdrTok.uOne false)).length = v + 1 := by
          rw [hlenR]; exact hv
        simp only [hidx, List.getElem_cons_succ]
        have h2' : u' ≠ off := by omega
        by_cases h3 : v < k
        · rw [List.getElem_append_left (by simp [h3]), List.getElem_replicate]
          simp [h1', h2', show u' + 1 ≤ off + 1 + k by omega]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [h1', h2', show ¬ (u' + 1 ≤ off + 1 + k) by omega]

theorem tapePatch_update_lt (B : ℤ → MCAlpha) {pStart pM : ℤ} (hpM : pM < pStart)
    (l : List MCAlpha) (g : MCAlpha) :
    Function.update (tapePatch B pStart l) pM g = tapePatch (Function.update B pM g) pStart l := by
  funext i
  by_cases h1 : i = pM
  · subst i; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ hpM, Function.update_self]
  · rw [Function.update_of_ne h1]
    by_cases hlt : i < pStart
    · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
        Function.update_of_ne h1]
    · by_cases hlt2 : i < pStart + (l.length : ℤ)
      · set u := (i - pStart).toNat
        rw [show i = pStart + (u : ℤ) by omega, tapePatch_apply_of_mem _ _ _ (by omega),
          tapePatch_apply_of_mem _ _ _ (by omega)]
      · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega),
          Function.update_of_ne h1]

theorem runs_computeArityPowBody {T : ℤ → MCAlpha} {wSepPos pRel pStart : ℤ} {m a off : ℕ}
    (hm : 1 ≤ m) (hdomOrd : wSepPos + 1 + (m : ℤ) + 1 < pRel)
    (hrelOrd : pRel + 1 + (a : ℤ) < pStart)
    (hDom : T (wSepPos + 1) = .tok .domStart false)
    (hmU : ∀ k : ℕ, k < m → T (wSepPos + 2 + (k : ℤ)) = .tok .uOne false)
    (hafterM : T (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false)
    (hpRel : T pRel = .tok .relTok false)
    (haU : ∀ k : ℕ, k < a → T (pRel + 1 + (k : ℤ)) = .tok .uOne false)
    (hafterA : T (pRel + 1 + (a : ℤ)) ≠ .tok .uOne false)
    (hbl : ∀ i : ℤ, pStart ≤ i → T i = MCAlpha.blank)
    (hclean : ∀ i : ℤ, wSepPos + 1 < i → i < pStart →
      T i ≠ .tok .domStart false ∧ T i ≠ .sym .idxSep ∧ T i ≠ .sym .idxEnd ∧
      T i ≠ .sym .copyMark ∧ T i ≠ .sym .argMark ∧ T i ≠ .sym .vMark ∧ T i ≠ .sym .uMark) :
    let blk := m ^ max a 1
    let hi := pStart + 1 + (off : ℤ) + 2 * (blk : ℤ) + 2
    let D := (pStart - wSepPos).toNat
    let K := 2 * (D + off) + 4 * blk + 36
    ∃ t ≤ (6 * blk + 7 * a + 6) * K,
      computeArityPowBody.Runs
        (tapePatch (Function.update T pRel (.sym .vMark)) pStart (offSufList off 0)) pRel
        (tapePatch T pStart (offSufList off blk)) (pRel + 1) (wSepPos + 1) hi t := by
  dsimp only
  set lo := wSepPos + 1
  set blk := m ^ max a 1
  set pSep := pStart + 1 + (off : ℤ)
  set hi := pSep + 2 * (blk : ℤ) + 2
  set D := (pStart - wSepPos).toNat
  set K := 2 * (D + off) + 4 * blk + 36
  set TV := Function.update T pRel (.sym .vMark)
  have hblk1 : 1 ≤ blk := Nat.one_le_pow _ _ hm
  have hm_le_blk : m ≤ blk := by
    have : 1 ≤ max a 1 := le_max_right a 1
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ max a 1 := Nat.pow_le_pow_right hm this
  have hTV_eq (i : ℤ) (hi' : i ≠ pRel) : TV i = T i := Function.update_of_ne hi' _ T
  have hTV_bl (i : ℤ) (hi' : pStart ≤ i) : TV i = MCAlpha.blank := by
    rw [hTV_eq i (by omega)]; exact hbl i hi'
  have hpatch_split (B : ℤ → MCAlpha) (k : ℕ) :
      tapePatch B pStart (offSufList off k) =
        tapePatch (tapePatch B pStart (idxPrefList off)) pSep
          ([.sym .idxSep] ++ List.replicate k (.tok .uOne false) ++ [.sym .idxEnd]) := by
    rw [offSufList_eq_append, ← tapePatch_cat, idxPrefList_length]
    congr 1; simp [pSep]; omega
  -- Helper: scan right from `p` (`pRel ≤ p < pStart`) to `pSep` on `tapePatch B pStart (offSufList
  -- off k)`.
  have hScanSep (B : ℤ → MCAlpha) (p : ℤ) (k : ℕ)
      (hp1 : pRel ≤ p) (hp2 : p < pStart) (hk : k ≤ blk)
      (hB : ∀ i : ℤ, p ≤ i → i < pStart → B i ≠ .sym .idxSep) :
      let d := (pSep - p).toNat
      (SymProg.scanR (symEq (.sym .idxSep))).Runs (tapePatch B pStart (offSufList off k)) p
        (tapePatch B pStart (offSufList off k)) pSep lo hi (d + 1) := by
    dsimp only; set d := (pSep - p).toNat
    have hd : p + (d : ℤ) = pSep := by simp [d, pSep]; omega
    have hr := SymProg.runs_scanR (symEq (.sym .idxSep)) (tapePatch B pStart (offSufList off k)) p d
      (fun q hq => by
        by_cases hlt : p + (q : ℤ) < pStart
        · rw [tapePatch_apply_of_lt _ _ _ hlt]
          exact symEq_of_ne (hB _ (by omega) hlt)
        · set u := (p + (q : ℤ) - pStart).toNat
          rw [show p + (q : ℤ) = pStart + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by rw [offSufList_length]; simp [d, pSep] at hq ⊢; omega),
            offSufList_getElem]
          have hne : u ≠ off + 1 := by simp [u, d, pSep] at hq ⊢; omega
          split_ifs <;> first | omega | simp)
      (by rw [hd, show pSep = pStart + ((off + 1 : ℕ) : ℤ) by simp [pSep]; omega,
            tapePatch_apply_of_mem _ _ _ (by rw [offSufList_length]; omega), offSufList_getElem]
          simp)
    rw [hd] at hr; exact hr.mono_band (by simp [lo]; omega) (by simp [hi]; omega)
  -- Phase 1: write initial `1` into suffix (`offSufList off 0 ↦ offSufList off 1`).
  set dE0 := (pSep + 1 - pRel).toNat
  have hdE0 : pRel + (dE0 : ℤ) = pSep + 1 := by simp [dE0, pSep]; omega
  have h1 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs (tapePatch TV pStart (offSufList off 0))
      pRel (tapePatch TV pStart (offSufList off 0)) (pSep + 1) lo hi (dE0 + 1) := by
    have hr := SymProg.runs_scanR (symEq (.sym .idxEnd)) (tapePatch TV pStart (offSufList off 0))
      pRel dE0
      (fun q hq => by
        by_cases hlt : pRel + (q : ℤ) < pStart
        · rw [tapePatch_apply_of_lt _ _ _ hlt]
          by_cases hq0 : q = 0
          · subst hq0; simp [TV]
          · rw [hTV_eq _ (by omega)]; exact symEq_of_ne (hclean _ (by omega) hlt).2.2.1
        · set u := (pRel + (q : ℤ) - pStart).toNat
          rw [show pRel + (q : ℤ) = pStart + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _
              (by rw [offSufList_length]; dsimp only [dE0, pSep] at hq ⊢; omega),
            offSufList_getElem]
          have hle : u ≤ off + 1 := by simp [u, dE0, pSep] at hq ⊢; omega
          split_ifs <;> first | omega | simp)
      (by rw [hdE0, show pSep + 1 = pStart + ((off + 2 : ℕ) : ℤ) by simp [pSep]; omega,
            tapePatch_apply_of_mem _ _ _ (by rw [offSufList_length]; omega), offSufList_getElem]
          simp)
    rw [hdE0] at hr; exact hr.mono_band (by simp [lo]; omega) (by simp [hi]; omega)
  set S1 := Function.update (tapePatch TV pStart (offSufList off 0)) (pSep + 1) (.tok .uOne false)
  have h2 : (SymProg.write (.tok .uOne false) .left).Runs (tapePatch TV pStart (offSufList off 0))
      (pSep + 1) S1 (pSep + 2) lo hi 1 := by
    have hw := SymProg.runs_write (.tok .uOne false) .left
      (tapePatch TV pStart (offSufList off 0)) (pSep + 1)
    simp only [KTMShift.delta_left, show pSep + 1 + 1 = pSep + 2 by omega] at hw
    exact hw.mono_band (by simp [lo, pSep]; omega) (by dsimp only [hi]; omega)
  have hS2eq : Function.update S1 (pSep + 2) (.sym .idxEnd) =
      tapePatch TV pStart (offSufList off 1) := by
    funext i; dsimp only [S1]
    by_cases h1' : i = pSep + 2
    · subst i; rw [Function.update_self,
        show pSep + 2 = pStart + ((off + 3 : ℕ) : ℤ) by simp [pSep]; omega,
        tapePatch_apply_of_mem _ _ _ (by rw [offSufList_length]; omega), offSufList_getElem]; simp
    · rw [Function.update_of_ne h1']
      by_cases h2' : i = pSep + 1
      · subst i; rw [Function.update_self,
          show pSep + 1 = pStart + ((off + 2 : ℕ) : ℤ) by simp [pSep]; omega,
          tapePatch_apply_of_mem _ _ _ (by rw [offSufList_length]; omega), offSufList_getElem]; simp
      · rw [Function.update_of_ne h2']
        by_cases hlt : i < pStart
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        · by_cases hlt2 : i < pSep + 1
          · set u := (i - pStart).toNat
            rw [show i = pStart + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by rw [offSufList_length]; simp [pSep] at hlt2; omega),
              tapePatch_apply_of_mem _ _ _ (by rw [offSufList_length]; simp [pSep] at hlt2; omega),
              offSufList_getElem, offSufList_getElem]
            have hle : u ≤ off + 1 := by simp [u, pSep] at hlt2 ⊢; omega
            split_ifs <;> first | omega | rfl
          · rw [tapePatch_apply_of_ge _ _ _
                (by rw [offSufList_length]; simp [pSep] at h1' h2' hlt2 ⊢; omega),
              tapePatch_apply_of_ge _ _ _
                (by rw [offSufList_length]; simp [pSep] at h1' h2' hlt2 ⊢; omega)]
  have h3 : (SymProg.write (.sym .idxEnd) .right).Runs S1 (pSep + 2)
      (tapePatch TV pStart (offSufList off 1)) (pSep + 1) lo hi 1 := by
    have hw := SymProg.runs_write (.sym .idxEnd) .right S1 (pSep + 2)
    simp only [KTMShift.delta_right, hS2eq, show pSep + 2 + -1 = pSep + 1 by omega] at hw
    exact hw.mono_band (by simp [lo, pSep]; omega) (by dsimp only [hi]; omega)
  have hScanV (hPos : ℤ) (k : ℕ) (hh1 : pRel < hPos) (hh2 : hPos ≤ pSep + 1 + (k : ℤ))
      (hk : k ≤ blk) :
      let d := (hPos - pRel).toNat
      (SymProg.scanL (symEq (.sym .vMark))).Runs (tapePatch TV pStart (offSufList off k)) hPos
        (tapePatch TV pStart (offSufList off k)) pRel lo hi (d + 1) := by
    dsimp only; set d := (hPos - pRel).toNat
    have hd : hPos - (d : ℤ) = pRel := by omega
    have hr := SymProg.runs_scanL (symEq (.sym .vMark)) (tapePatch TV pStart (offSufList off k))
      hPos d
      (fun q hq => by
        by_cases hlt : hPos - (q : ℤ) < pStart
        · rw [tapePatch_apply_of_lt _ _ _ hlt, hTV_eq _ (by omega)]
          exact symEq_of_ne (hclean _ (by omega) hlt).2.2.2.2.2.1
        · set u := (hPos - (q : ℤ) - pStart).toNat
          rw [show hPos - (q : ℤ) = pStart + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by rw [offSufList_length]; simp [pSep] at hh2; omega),
            offSufList_getElem]
          split_ifs <;> simp)
      (by rw [hd, tapePatch_apply_of_lt _ _ _ (by omega)]; simp [TV])
    rw [hd] at hr; exact hr.mono_band (by simp [lo]; omega) (by simp [hi]; omega)
  have h4 := hScanV (pSep + 1) 1 (by simp [pSep]; omega) (by omega) hblk1
  have h5 : (SymProg.move .left).Runs (tapePatch TV pStart (offSufList off 1)) pRel
      (tapePatch TV pStart (offSufList off 1)) (pRel + 1) lo hi 1 := by
    have hm := SymProg.runs_move .left (tapePatch TV pStart (offSufList off 1)) pRel
    simp only [KTMShift.delta_left] at hm
    exact hm.mono_band (by simp [lo]; omega) (by simp [hi]; omega)
  -- Phase 2: multiply by `m` either once (`a = 0`) or `a` times (`a ≥ 1`).
  have hMulPhase : ∃ hMid tM, pRel < hMid ∧ hMid ≤ pSep ∧
      tM ≤ (6 * blk + 7 * a + 3) * K ∧
      (SymProg.ite (symEq (.tok .uOne false))
        (SymProg.loop (symEq (.tok .uOne false))
          ((SymProg.write (.sym .uMark) .left).seq <|
           (SymProg.scanR (symEq (.sym .idxSep))).seq <|
           mulSuffixByDom.seq <|
           (SymProg.scanL (symEq (.sym .uMark))).seq <|
           SymProg.write (.tok .uOne false) .left))
        ((SymProg.scanR (symEq (.sym .idxSep))).seq mulSuffixByDom)).Runs
        (tapePatch TV pStart (offSufList off 1)) (pRel + 1)
        (tapePatch TV pStart (offSufList off blk)) hMid lo hi tM := by
    by_cases ha0 : a = 0
    · subst ha0
      have hblkM : blk = m := by simp [blk]
      have hcellNotU : tapePatch TV pStart (offSufList off 1) (pRel + 1) ≠ .tok .uOne false := by
        rw [tapePatch_apply_of_lt _ _ _ (by omega), hTV_eq _ (by omega)]
        simpa using hafterA
      have hs := hScanSep TV (pRel + 1) 1 (by omega) (by omega) hblk1
        (fun i h1' h2' => by rw [hTV_eq i (by omega)]; exact (hclean i (by omega) h2').2.1)
      set Tpref := tapePatch TV pStart (idxPrefList off)
      have hMul := runs_mulSuffixByDom (T := Tpref) (wSepPos := wSepPos) (pSep := pSep)
        (m := m) (cur := 1) hm (by simp [pSep]; omega)
        (by dsimp only [Tpref]; rw [tapePatch_apply_of_lt _ _ _ (by omega), hTV_eq _ (by omega)]
            exact hDom)
        (fun k hk => by
          dsimp only [Tpref]; rw [tapePatch_apply_of_lt _ _ _ (by omega), hTV_eq _ (by omega)]
          exact hmU k hk)
        (by dsimp only [Tpref]; rw [tapePatch_apply_of_lt _ _ _ (by omega), hTV_eq _ (by omega)]
            exact hafterM)
        (fun i hi' => by
          dsimp only [Tpref]
          rw [tapePatch_apply_of_ge _ _ _
            (by rw [idxPrefList_length]; simp [pSep] at hi'; omega)]
          exact hTV_bl i (by simp [pSep] at hi'; omega))
        (fun i h1' h2' => by
          dsimp only [Tpref]
          by_cases hlt : i < pStart
          · rw [tapePatch_apply_of_lt _ _ _ hlt]
            by_cases hiR : i = pRel
            · subst hiR; simp [TV]
            · rw [hTV_eq i hiR]
              have hc := hclean i h1' hlt; exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
          · set u := (i - pStart).toNat
            rw [show i = pStart + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by rw [idxPrefList_length]; simp [pSep] at h2'; omega),
              idxPrefList_getElem]
            split_ifs <;> simp)
      obtain ⟨tMul, htMul, hrunMul⟩ := hMul
      rw [← hpatch_split TV 1, one_mul, ← hblkM, ← hpatch_split TV blk] at hrunMul
      have hrunMul' := hrunMul.mono_band (lo' := lo) (hi' := hi) (le_refl _)
        (by simp [hi, hblkM]; omega)
      have hI := SymProg.runs_ite_false (symEq (.tok .uOne false))
        (SymProg.loop (symEq (.tok .uOne false))
          ((SymProg.write (.sym .uMark) .left).seq <|
           (SymProg.scanR (symEq (.sym .idxSep))).seq <|
           mulSuffixByDom.seq <|
           (SymProg.scanL (symEq (.sym .uMark))).seq <|
           SymProg.write (.tok .uOne false) .left)) _
        (symEq_of_ne hcellNotU) (hs.seq hrunMul')
      have hK1 : 2 * (pSep - wSepPos).toNat + 2 * (1 * m) + 2 * 1 + 24 ≤ K := by
        simp [K, D, pSep, hblkM]; omega
      have hK2 : (1 * m + 2 * 1 + 3) * (2 * (pSep - wSepPos).toNat + 2 * (1 * m) + 2 * 1 + 24) ≤
          (m + 5) * K := Nat.mul_le_mul (by omega) hK1
      have hK3 : (m + 5) * K + K ≤ (6 * m + 3) * K := by
        have : (m + 6) * K = (m + 5) * K + K := by ring
        rw [← this]; exact Nat.mul_le_mul_right K (by omega)
      have hd_le : (pSep - (pRel + 1)).toNat + 2 ≤ K := by simp [K, D, pSep]; omega
      exact ⟨pSep, _, by simp [pSep]; omega, le_refl _,
        by rw [hblkM]; simp only [mul_zero, add_zero]; omega,
        hI.mono_band (by simp [lo]; omega) (by simp [hi]; omega)⟩
    · have haPos : 1 ≤ a := by omega
      have hblkA : blk = m ^ a := by simp [blk, max_eq_left haPos]
      have hcellU0 : tapePatch TV pStart (offSufList off 1) (pRel + 1) = .tok .uOne false := by
        rw [tapePatch_apply_of_lt _ _ _ (by omega), hTV_eq _ (by omega)]
        simpa using haU 0 haPos
      have hPowLoop : ∀ r : ℕ, r ≤ a →
          let j := a - r
          ∃ tL ≤ (3 * (∑ q ∈ Finset.range r, m ^ (j + q + 1)) + 4 * r + 1) * K,
            (SymProg.loop (symEq (.tok .uOne false))
              ((SymProg.write (.sym .uMark) .left).seq <|
               (SymProg.scanR (symEq (.sym .idxSep))).seq <|
               mulSuffixByDom.seq <|
               (SymProg.scanL (symEq (.sym .uMark))).seq <|
               SymProg.write (.tok .uOne false) .left)).Runs
              (tapePatch TV pStart (offSufList off (m ^ j))) (pRel + 1 + (j : ℤ))
              (tapePatch TV pStart (offSufList off (m ^ a))) (pRel + 1 + (a : ℤ)) lo hi tL := by
        intro r; induction r with
        | zero =>
          intro _; dsimp only; rw [Nat.sub_zero]
          have hcellEnd : tapePatch TV pStart (offSufList off (m ^ a)) (pRel + 1 + (a : ℤ)) ≠
              .tok .uOne false := by
            rw [tapePatch_apply_of_lt _ _ _ (by omega), hTV_eq _ (by omega)]; exact hafterA
          have hs := SymProg.runs_loop_stop (symEq (.tok .uOne false))
            ((SymProg.write (.sym .uMark) .left).seq <|
             (SymProg.scanR (symEq (.sym .idxSep))).seq <|
             mulSuffixByDom.seq <|
             (SymProg.scanL (symEq (.sym .uMark))).seq <|
             SymProg.write (.tok .uOne false) .left)
            (A := tapePatch TV pStart (offSufList off (m ^ a))) (h := pRel + 1 + (a : ℤ))
            (symEq_of_ne hcellEnd)
          have h1K : 1 ≤ (3 * (∑ q ∈ Finset.range 0, m ^ (a - 0 + q + 1)) + 4 * 0 + 1) * K := by
            simp only [Finset.sum_range_zero, mul_zero, zero_add, one_mul]; dsimp only [K]; omega
          exact ⟨1, h1K, hs.mono_band (by simp [lo]; omega) (by dsimp only [hi, pSep]; omega)⟩
        | succ r ih =>
          intro hr; dsimp only; set j := a - (r + 1)
          have hj : j < a := by omega
          have hpow1 : m ^ j ≤ m ^ (j + 1) := Nat.pow_le_pow_right hm (by omega)
          have hpow2 : m ^ (j + 1) ≤ blk := by rw [hblkA]; exact Nat.pow_le_pow_right hm (by omega)
          set pJ := pRel + 1 + (j : ℤ)
          have hcellJ : tapePatch TV pStart (offSufList off (m ^ j)) pJ = .tok .uOne false := by
            rw [tapePatch_apply_of_lt _ _ _ (by simp [pJ]; omega), hTV_eq _ (by simp [pJ]; omega)]
            exact haU j hj
          set TU := Function.update TV pJ (.sym .uMark)
          have hTU_patch (k : ℕ) :
              Function.update (tapePatch TV pStart (offSufList off k)) pJ (.sym .uMark) =
                tapePatch TU pStart (offSufList off k) :=
            tapePatch_update_lt TV (by simp [pJ]; omega) _ _
          have hs1 : (SymProg.write (.sym .uMark) .left).Runs
              (tapePatch TV pStart (offSufList off (m ^ j))) pJ
              (tapePatch TU pStart (offSufList off (m ^ j))) (pJ + 1) lo hi 1 := by
            have hw := SymProg.runs_write (.sym .uMark) .left
              (tapePatch TV pStart (offSufList off (m ^ j))) pJ
            simp only [KTMShift.delta_left, hTU_patch] at hw
            exact hw.mono_band (by simp [lo, pJ]; omega) (by simp [hi, pSep, pJ]; omega)
          have hs2 := hScanSep TU (pJ + 1) (m ^ j) (by simp [pJ]; omega) (by simp [pJ]; omega)
            (by omega) (fun i h1' h2' => by
              dsimp only [TU]; rw [Function.update_of_ne (by omega),
                hTV_eq i (by simp [pJ] at h1'; omega)]
              exact (hclean i (by simp [pJ] at h1'; omega) h2').2.1)
          set Tpref := tapePatch TU pStart (idxPrefList off)
          obtain ⟨tMul, htMul, hrunMul⟩ := runs_mulSuffixByDom (T := Tpref) (wSepPos := wSepPos)
            (pSep := pSep) (m := m) (cur := m ^ j) hm (by simp [pSep]; omega)
            (by dsimp only [Tpref, TU]; rw [tapePatch_apply_of_lt _ _ _ (by omega),
                  Function.update_of_ne (by simp [pJ]; omega), hTV_eq _ (by omega)]; exact hDom)
            (fun k hk => by
              dsimp only [Tpref, TU]; rw [tapePatch_apply_of_lt _ _ _ (by omega),
                Function.update_of_ne (by simp [pJ]; omega), hTV_eq _ (by omega)]; exact hmU k hk)
            (by dsimp only [Tpref, TU]; rw [tapePatch_apply_of_lt _ _ _ (by omega),
                  Function.update_of_ne (by simp [pJ]; omega), hTV_eq _ (by omega)]; exact hafterM)
            (fun i hi' => by
              dsimp only [Tpref, TU]
              rw [tapePatch_apply_of_ge _ _ _
                  (by rw [idxPrefList_length]; simp [pSep] at hi'; omega),
                Function.update_of_ne (by simp [pJ, pSep] at hi' ⊢; omega)]
              exact hTV_bl i (by simp [pSep] at hi'; omega))
            (fun i h1' h2' => by
              dsimp only [Tpref, TU]
              by_cases hlt : i < pStart
              · rw [tapePatch_apply_of_lt _ _ _ hlt]
                by_cases hJ : i = pJ
                · subst hJ; simp
                · rw [Function.update_of_ne hJ]
                  by_cases hR : i = pRel
                  · subst hR; simp [TV]
                  · rw [hTV_eq i hR]
                    have hc := hclean i h1' hlt
                    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
              · set u := (i - pStart).toNat
                rw [show i = pStart + (u : ℤ) by omega,
                  tapePatch_apply_of_mem _ _ _
                    (by rw [idxPrefList_length]; simp [pSep] at h2'; omega),
                  idxPrefList_getElem]
                split_ifs <;> simp)
          rw [← hpatch_split TU (m ^ j), ← pow_succ, ← hpatch_split TU (m ^ (j + 1))] at hrunMul
          have hs3 := hrunMul.mono_band (lo' := lo) (hi' := hi) (le_refl _)
            (by dsimp only [hi]; omega)
          set dBack := (pSep - pJ).toNat
          have hdBack : pSep - (dBack : ℤ) = pJ := by simp [dBack, pSep, pJ]; omega
          have hs4 : (SymProg.scanL (symEq (.sym .uMark))).Runs
              (tapePatch TU pStart (offSufList off (m ^ (j + 1)))) pSep
              (tapePatch TU pStart (offSufList off (m ^ (j + 1)))) pJ lo hi (dBack + 1) := by
            have hr' := SymProg.runs_scanL (symEq (.sym .uMark))
              (tapePatch TU pStart (offSufList off (m ^ (j + 1)))) pSep dBack
              (fun q hq => by
                by_cases hlt : pSep - (q : ℤ) < pStart
                · rw [tapePatch_apply_of_lt _ _ _ hlt]; dsimp only [TU]
                  rw [Function.update_of_ne (by omega), hTV_eq _ (by simp [pJ] at hdBack; omega)]
                  exact symEq_of_ne (hclean _ (by simp [pJ] at hdBack; omega) hlt).2.2.2.2.2.2
                · set u := (pSep - (q : ℤ) - pStart).toNat
                  rw [show pSep - (q : ℤ) = pStart + (u : ℤ) by omega,
                    tapePatch_apply_of_mem _ _ _
                      (by rw [offSufList_length]; simp [pSep] at hlt ⊢; omega),
                    offSufList_getElem]
                  split_ifs <;> simp)
              (by rw [hdBack, tapePatch_apply_of_lt _ _ _ (by simp [pJ]; omega)]; simp [TU])
            rw [hdBack] at hr'
            exact hr'.mono_band (by simp [lo, pJ]; omega) (by simp [hi]; omega)
          have hRestTU : Function.update (tapePatch TU pStart (offSufList off (m ^ (j + 1)))) pJ
              (.tok .uOne false) = tapePatch TV pStart (offSufList off (m ^ (j + 1))) := by
            rw [← hTU_patch (m ^ (j + 1))]
            funext i
            by_cases h1' : i = pJ
            · subst i; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by simp [pJ]; omega),
                hTV_eq _ (by simp [pJ]; omega), haU j hj]
            · rw [Function.update_of_ne h1', Function.update_of_ne h1']
          have hs5 : (SymProg.write (.tok .uOne false) .left).Runs
              (tapePatch TU pStart (offSufList off (m ^ (j + 1)))) pJ
              (tapePatch TV pStart (offSufList off (m ^ (j + 1))))
              (pRel + 1 + ((j + 1 : ℕ) : ℤ)) lo hi 1 := by
            have hw := SymProg.runs_write (.tok .uOne false) .left
              (tapePatch TU pStart (offSufList off (m ^ (j + 1)))) pJ
            simp only [KTMShift.delta_left, hRestTU,
              show pJ + 1 = pRel + 1 + ((j + 1 : ℕ) : ℤ) by simp [pJ]; omega] at hw
            exact hw.mono_band (by simp [lo, pJ]; omega) (by simp [hi, pSep, pJ]; omega)
          obtain ⟨tR, htR, hRest⟩ := ih (by omega)
          rw [show a - r = j + 1 by omega] at hRest
          have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _
            (by rw [hcellJ]; simp) (hs1.seq (hs2.seq (hs3.seq (hs4.seq hs5)))) hRest
          have hsumSplit : (∑ q ∈ Finset.range (r + 1), m ^ (j + q + 1)) =
              m ^ (j + 1) + ∑ q ∈ Finset.range r, m ^ (j + 1 + q + 1) := by
            rw [Finset.sum_range_succ']
            simp only [add_zero]
            rw [add_comm]
            congr 1
            refine Finset.sum_congr rfl fun q _ => ?_
            congr 1; omega
          have hKstep : 2 * (pSep - wSepPos).toNat + 2 * (m ^ j * m) + 2 * m ^ j + 24 ≤ K := by
            rw [← pow_succ]; simp [K, D, pSep]; omega
          have htMul' : tMul ≤ (3 * m ^ (j + 1) + 3) * K := by
            have h1' : m ^ j * m + 2 * m ^ j + 3 ≤ 3 * m ^ (j + 1) + 3 := by
              rw [← pow_succ]; omega
            exact Nat.le_trans htMul (Nat.mul_le_mul h1' hKstep)
          have hdBoth : (pSep - (pJ + 1)).toNat + 1 + (dBack + 1) + 3 ≤ K := by
            simp [dBack, K, D, pSep, pJ]; omega
          have hAlg : (3 * (m ^ (j + 1) + ∑ q ∈ Finset.range r, m ^ (j + 1 + q + 1)) +
                4 * (r + 1) + 1) * K =
              (3 * (∑ q ∈ Finset.range r, m ^ (j + 1 + q + 1)) + 4 * r + 1) * K +
                (3 * m ^ (j + 1) + 3) * K + K := by ring
          rw [hsumSplit]
          rw [show a - r = j + 1 by omega] at htR
          exact ⟨_, by omega,
            hcomb.mono_band (by dsimp only [lo, pJ]; omega) (by dsimp only [hi, pSep, pJ]; omega)⟩
      obtain ⟨tL, htL, hL⟩ := hPowLoop a (le_refl a)
      simp only [Nat.sub_self, pow_zero, Nat.cast_zero, add_zero, zero_add] at hL htL
      rw [← hblkA] at hL
      have hI := SymProg.runs_ite_true (symEq (.tok .uOne false)) _
        ((SymProg.scanR (symEq (.sym .idxSep))).seq mulSuffixByDom)
        (by rw [hcellU0]; simp) hL
      have hgeo := sum_pow_le_two_mul_pow_add m a hm
      have htL' : tL + 1 ≤ (6 * blk + 7 * a + 3) * K := by
        have h1' : 3 * (∑ q ∈ Finset.range a, m ^ (q + 1)) + 4 * a + 2 ≤ 6 * blk + 7 * a + 3 := by
          rw [hblkA]; omega
        have h2' := Nat.mul_le_mul_right K h1'
        have h3' : (3 * (∑ q ∈ Finset.range a, m ^ (q + 1)) + 4 * a + 2) * K =
            (3 * (∑ q ∈ Finset.range a, m ^ (q + 1)) + 4 * a + 1) * K + K := by ring
        have hK1 : 1 ≤ K := by dsimp only [K]; omega
        omega
      exact ⟨pRel + 1 + (a : ℤ), _, by omega, by simp [pSep]; omega, htL',
        hI.mono_band (by dsimp only [lo]; omega) (by dsimp only [hi, pSep]; omega)⟩
  obtain ⟨hMid, tM, hMid1, hMid2, htM, hM⟩ := hMulPhase
  -- Phase 3: scan left to `.vMark` at `pRel` and restore `.relTok`, stepping to `pRel + 1`.
  have h6 := hScanV hMid blk hMid1 (by omega) (le_refl blk)
  have hRestV : Function.update (tapePatch TV pStart (offSufList off blk)) pRel
      (.tok .relTok false) = tapePatch T pStart (offSufList off blk) := by
    funext i
    by_cases h1' : i = pRel
    · subst i; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega), hpRel]
    · rw [Function.update_of_ne h1']
      by_cases hlt : i < pStart
      · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt, hTV_eq i h1']
      · by_cases hlt2 : i < pStart + ((offSufList off blk).length : ℤ)
        · set u := (i - pStart).toNat
          rw [show i = pStart + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
        · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega),
            hTV_eq i h1']
  have h7 : (SymProg.write (.tok .relTok false) .left).Runs
      (tapePatch TV pStart (offSufList off blk)) pRel
      (tapePatch T pStart (offSufList off blk)) (pRel + 1) lo hi 1 := by
    have hw := SymProg.runs_write (.tok .relTok false) .left
      (tapePatch TV pStart (offSufList off blk)) pRel
    simp only [KTMShift.delta_left, hRestV] at hw
    exact hw.mono_band (by simp [lo]; omega) (by simp [hi, pSep]; omega)
  have hdE0_le : dE0 + 1 ≤ D + off + 4 := by simp [dE0, D, pSep]; omega
  have hd4_le : (pSep + 1 - pRel).toNat + 1 ≤ D + off + 4 := by simp [D, pSep]; omega
  have hd6_le : (hMid - pRel).toNat + 1 ≤ D + off + 4 := by simp [D]; omega
  have h3K : 3 * (D + off + 4) + 5 ≤ 3 * K := by simp [K]; omega
  have hTot : (6 * blk + 7 * a + 6) * K = (6 * blk + 7 * a + 3) * K + 3 * K := by ring
  exact ⟨_, by omega, h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (hM.seq (h6.seq h7))))))⟩

/-! ### Part 3: Monotonicity Helpers -/

theorem vocabRelPos_mono (τ : RelVocab) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ τ.numRels) :
    vocabRelPos τ a ≤ vocabRelPos τ b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_refl _
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; exact le_refl _
    · have := ih (by omega) (by omega); rw [vocabRelPos_succ τ (by omega)]; omega

theorem relOffsetSum_mono (τ : RelVocab) (m : ℕ) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ τ.numRels) : relOffsetSum τ m a ≤ relOffsetSum τ m b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_refl _
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; exact le_refl _
    · have := ih (by omega) (by omega); rw [relOffsetSum_succ τ m (by omega)]; omega

end Papers.arxiv_2502_12939
