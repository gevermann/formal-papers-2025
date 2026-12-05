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

public import Papers.arxiv_2502_12939.SymProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Runtime Environment Operations for Algorithm 1 (`ModelCheckingEnv`)

This module defines the pure-symbolic runtime environment layout placed to the right of `hdrEndPos`
during Algorithm 1's DFS evaluation of `FO(O)` formulas, together with four verified `SymProg`
subroutines:

* `copyEnvToWork`: copies the static assignment `encodeEnv s₀` from the header into
  `[.envWorkStart] ++ rtStaticEnv s₀ ++ [.envEnd]` in `O(|toks|²)` time.
* `pushQuantFrame`: appends a constant-width quantifier frame
  `[.bindTok, uOne^x, .valTok, .qRem, uOne^(m-1)]` for a quantifier binding `x ↦ 0`.
* `stepQuantFrame`: advances the rightmost quantifier frame `(x, a)` to `(x, a + 1)` in-place in
  `O(m)` time by swapping `.qRem, uOne → uOne, .qRem` (or leaves head on `.envEnd` at `a + 1 = m`).
* `popQuantFrame`: erases the rightmost quantifier frame back to `.envEnd` in `O(x + m)` time.
-/

public section

namespace Papers.arxiv_2502_12939

/-! ### Part 1: Runtime Environment Layout and List Helpers -/

/-- Static assignment tokens lifted to `MCAlpha` (`cur = false`). -/
@[expose] def rtStaticEnv {m : ℕ} (s₀ : List (ℕ × Fin m)) : List MCAlpha :=
  (encodeEnv s₀).map (MCAlpha.tok · false)

theorem rtStaticEnv_eq {m : ℕ} (s₀ : List (ℕ × Fin m)) :
    rtStaticEnv s₀ = (encodeEnv s₀).map (MCAlpha.tok · false) := rfl

/-- Constant-width (`x + m + 2`) active quantifier frame for variable `x` at value `a : Fin m`:
`bindTok, uOne^x, valTok, uOne^a, qRem, uOne^(m - 1 - a)`. -/
@[expose] def rtQuantFrame {m : ℕ} (x : ℕ) (a : Fin m) : List MCAlpha :=
  [.tok .bindTok false] ++ List.replicate x (.tok .uOne false) ++
  [.tok .valTok false] ++ List.replicate a.val (.tok .uOne false) ++
  [.sym .qRem] ++ List.replicate (m - 1 - a.val) (.tok .uOne false)

theorem rtQuantFrame_eq {m : ℕ} (x : ℕ) (a : Fin m) :
    rtQuantFrame x a =
      [.tok .bindTok false] ++ List.replicate x (.tok .uOne false) ++
      [.tok .valTok false] ++ List.replicate a.val (.tok .uOne false) ++
      [.sym .qRem] ++ List.replicate (m - 1 - a.val) (.tok .uOne false) := rfl

/-- Combined runtime environment body: static bindings followed by active quantifier frames. -/
@[expose] def rtEnvBody {m : ℕ} (s₀ qs : List (ℕ × Fin m)) : List MCAlpha :=
  rtStaticEnv s₀ ++ (qs.map fun p => rtQuantFrame p.1 p.2).flatten

theorem rtEnvBody_eq {m : ℕ} (s₀ qs : List (ℕ × Fin m)) :
    rtEnvBody s₀ qs = rtStaticEnv s₀ ++ (qs.map fun p => rtQuantFrame p.1 p.2).flatten := rfl

/-- Full delimited runtime environment list `[.envWorkStart] ++ rtEnvBody s₀ qs ++ [.envEnd]`. -/
@[expose] def rtEnvList {m : ℕ} (s₀ qs : List (ℕ × Fin m)) : List MCAlpha :=
  [.sym .envWorkStart] ++ rtEnvBody s₀ qs ++ [.sym .envEnd]

theorem rtEnvList_eq {m : ℕ} (s₀ qs : List (ℕ × Fin m)) :
    rtEnvList s₀ qs = [.sym .envWorkStart] ++ rtEnvBody s₀ qs ++ [.sym .envEnd] := rfl

/-- Symbolic tape with `rtEnvList s₀ qs` patched starting at `hdrEndPos + 1`. -/
@[expose] def rtEnvTape (A : ℤ → MCAlpha) (hdrEndPos : ℤ) {m : ℕ}
    (s₀ qs : List (ℕ × Fin m)) : ℤ → MCAlpha :=
  tapePatch A (hdrEndPos + 1) (rtEnvList s₀ qs)

theorem rtEnvTape_eq (A : ℤ → MCAlpha) (hdrEndPos : ℤ) {m : ℕ}
    (s₀ qs : List (ℕ × Fin m)) :
    rtEnvTape A hdrEndPos s₀ qs = tapePatch A (hdrEndPos + 1) (rtEnvList s₀ qs) := rfl

@[simp] theorem rtStaticEnv_length {m : ℕ} (s₀ : List (ℕ × Fin m)) :
    (rtStaticEnv s₀).length = (encodeEnv s₀).length := by
  simp [rtStaticEnv]

theorem rtQuantFrame_length {m : ℕ} (x : ℕ) (a : Fin m) :
    (rtQuantFrame x a).length = x + m + 2 := by
  have ha : a.val < m := a.isLt
  simp only [rtQuantFrame, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

@[simp] theorem rtEnvBody_nil {m : ℕ} (s₀ : List (ℕ × Fin m)) :
    rtEnvBody s₀ [] = rtStaticEnv s₀ := by
  simp [rtEnvBody]

theorem rtEnvBody_snoc {m : ℕ} (s₀ qs : List (ℕ × Fin m)) (x : ℕ) (a : Fin m) :
    rtEnvBody s₀ (qs ++ [(x, a)]) = rtEnvBody s₀ qs ++ rtQuantFrame x a := by
  simp [rtEnvBody, List.append_assoc]

@[simp] theorem rtEnvList_length {m : ℕ} (s₀ qs : List (ℕ × Fin m)) :
    (rtEnvList s₀ qs).length = (rtEnvBody s₀ qs).length + 2 := by
  simp [rtEnvList]

theorem rtEnvBody_length_eq {m : ℕ} (s₀ qs : List (ℕ × Fin m)) :
    (rtEnvBody s₀ qs).length =
      (encodeEnv s₀).length + (qs.map fun p => p.1 + m + 2).sum := by
  simp only [rtEnvBody, List.length_append, rtStaticEnv_length, List.length_flatten, List.map_map]
  congr 1; congr 1
  refine List.map_congr_left fun p _ => rtQuantFrame_length p.1 p.2

theorem rtQuantFrame_getElem {m : ℕ} (x : ℕ) (a : Fin m) (k : ℕ) (hk : k < x + m + 2) :
    (rtQuantFrame x a)[k]'(by rw [rtQuantFrame_length]; exact hk) =
      if k = 0 then .tok .bindTok false
      else if k ≤ x then .tok .uOne false
      else if k = x + 1 then .tok .valTok false
      else if k ≤ x + 1 + a.val then .tok .uOne false
      else if k = x + 2 + a.val then .sym .qRem
      else .tok .uOne false := by
  have ha : a.val < m := a.isLt
  cases k with
  | zero => simp [rtQuantFrame]
  | succ k' =>
    simp only [rtQuantFrame, List.cons_append, List.nil_append, List.append_assoc,
      List.getElem_cons_succ, Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h1 : k' < x
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
      simp [show k' + 1 ≤ x by omega]
    · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
      by_cases h2 : k' = x
      · subst h2; simp
      · obtain ⟨m', hm'⟩ : ∃ m', k' - x = m' + 1 := ⟨k' - x - 1, by omega⟩
        simp only [hm', List.getElem_cons_succ]
        by_cases h3 : m' < a.val
        · rw [List.getElem_append_left (by simp [h3]), List.getElem_replicate]
          simp only [show ¬ (k' + 1 ≤ x) by omega, show k' + 1 ≠ x + 1 by omega,
            show k' + 1 ≤ x + 1 + a.val by omega, ↓reduceIte]
        · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
          by_cases h4 : m' = a.val
          · have hk4 : m' - a.val = 0 := by omega
            simp only [hk4, List.getElem_cons_zero]
            simp only [show ¬ (k' + 1 ≤ x) by omega, show k' + 1 ≠ x + 1 by omega,
              show ¬ (k' + 1 ≤ x + 1 + a.val) by omega, ↓reduceIte]
            simp [show k' + 1 = x + 2 + a.val by omega]
          · obtain ⟨m'', hm''⟩ : ∃ m'', m' - a.val = m'' + 1 := ⟨m' - a.val - 1, by omega⟩
            simp only [hm'', List.getElem_cons_succ, List.getElem_replicate]
            simp only [show ¬ (k' + 1 ≤ x) by omega, show k' + 1 ≠ x + 1 by omega,
              show ¬ (k' + 1 ≤ x + 1 + a.val) by omega, show k' + 1 ≠ x + 2 + a.val by omega,
              ↓reduceIte]

theorem rtStaticEnv_mem {m : ℕ} {s₀ : List (ℕ × Fin m)} {g : MCAlpha}
    (hg : g ∈ rtStaticEnv s₀) :
    g = .tok .bindTok false ∨ g = .tok .valTok false ∨ g = .tok .uOne false := by
  simp only [rtStaticEnv, List.mem_map] at hg
  rcases hg with ⟨t, ht, rfl⟩
  simp only [encodeEnv_eq, List.mem_flatten, List.mem_map] at ht
  rcases ht with ⟨_, ⟨p, _, rfl⟩, ht'⟩
  rcases (by simpa [List.mem_cons, List.mem_append, encodeUnary_eq_replicate] using ht') with
    rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> simp

theorem rtQuantFrame_mem {m : ℕ} {x : ℕ} {a : Fin m} {g : MCAlpha}
    (hg : g ∈ rtQuantFrame x a) :
    g = .tok .bindTok false ∨ g = .tok .valTok false ∨
    g = .tok .uOne false ∨ g = .sym .qRem := by
  simp only [rtQuantFrame, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hg
  rcases hg with (((((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) <;> simp

theorem rtEnvBody_mem {m : ℕ} {s₀ qs : List (ℕ × Fin m)} {g : MCAlpha}
    (hg : g ∈ rtEnvBody s₀ qs) :
    g = .tok .bindTok false ∨ g = .tok .valTok false ∨
    g = .tok .uOne false ∨ g = .sym .qRem := by
  simp only [rtEnvBody, List.mem_append, List.mem_flatten, List.mem_map] at hg
  rcases hg with hs | ⟨_, ⟨p, _, rfl⟩, hq⟩
  · rcases rtStaticEnv_mem hs with rfl | rfl | rfl <;> simp
  · exact rtQuantFrame_mem hq

theorem rtEnvTape_start (A : ℤ → MCAlpha) (hdrEndPos : ℤ) {m : ℕ}
    (s₀ qs : List (ℕ × Fin m)) :
    rtEnvTape A hdrEndPos s₀ qs (hdrEndPos + 1) = .sym .envWorkStart := by
  dsimp only [rtEnvTape]
  have h := tapePatch_apply_of_mem A (hdrEndPos + 1) (rtEnvList s₀ qs) (k := 0) (by simp)
  simpa [rtEnvList] using h

theorem rtEnvTape_end (A : ℤ → MCAlpha) (hdrEndPos : ℤ) {m : ℕ}
    (s₀ qs : List (ℕ × Fin m)) :
    rtEnvTape A hdrEndPos s₀ qs (hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)) =
      .sym .envEnd := by
  dsimp only [rtEnvTape]
  rw [show hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) =
    hdrEndPos + 1 + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by omega,
    tapePatch_apply_of_mem A (hdrEndPos + 1) (rtEnvList s₀ qs) (by simp)]
  simp only [rtEnvList, List.cons_append, List.nil_append, List.getElem_cons_succ]
  simp [List.getElem_append_right (le_refl _)]

theorem rtEnvTape_body (A : ℤ → MCAlpha) (hdrEndPos : ℤ) {m : ℕ}
    (s₀ qs : List (ℕ × Fin m)) {k : ℕ} (hk : k < (rtEnvBody s₀ qs).length) :
    rtEnvTape A hdrEndPos s₀ qs (hdrEndPos + 2 + (k : ℤ)) = (rtEnvBody s₀ qs)[k]'hk := by
  dsimp only [rtEnvTape]
  rw [show hdrEndPos + 2 + (k : ℤ) = hdrEndPos + 1 + ((k + 1 : ℕ) : ℤ) by omega,
    tapePatch_apply_of_mem A (hdrEndPos + 1) (rtEnvList s₀ qs) (by simp; omega)]
  simp only [rtEnvList, List.cons_append, List.nil_append, List.getElem_cons_succ]
  exact List.getElem_append_left hk

theorem rtEnvTape_lt (A : ℤ → MCAlpha) (hdrEndPos : ℤ) {m : ℕ}
    (s₀ qs : List (ℕ × Fin m)) {i : ℤ} (hi : i ≤ hdrEndPos) :
    rtEnvTape A hdrEndPos s₀ qs i = A i :=
  tapePatch_apply_of_lt A (hdrEndPos + 1) (rtEnvList s₀ qs) (by omega)

theorem rtEnvTape_gt (A : ℤ → MCAlpha) (hdrEndPos : ℤ) {m : ℕ}
    (s₀ qs : List (ℕ × Fin m)) {i : ℤ}
    (hi : hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) < i) :
    rtEnvTape A hdrEndPos s₀ qs i = A i :=
  tapePatch_apply_of_ge A (hdrEndPos + 1) (rtEnvList s₀ qs) (by simp; omega)

/-! ### Part 2: Program Definitions -/

/-- Helper predicate matching either active quantifier mark `.mQuantEx` or `.mQuantAll`. -/
@[expose] def isQuantMark (g : MCAlpha) : Bool :=
  symEq (.sym .mQuantEx) g || symEq (.sym .mQuantAll) g

@[simp] theorem isQuantMark_mQuantEx : isQuantMark (.sym .mQuantEx) = true := by simp [isQuantMark]
@[simp] theorem isQuantMark_mQuantAll : isQuantMark (.sym .mQuantAll) = true := by
  simp [isQuantMark]

@[simp] theorem isQuantMark_of_ne {g : MCAlpha}
    (h1 : g ≠ .sym .mQuantEx) (h2 : g ≠ .sym .mQuantAll) : isQuantMark g = false := by
  simp [isQuantMark, h1, h2]

theorem isQuantMark_eq (g : MCAlpha) :
    isQuantMark g = (symEq (.sym .mQuantEx) g || symEq (.sym .mQuantAll) g) := rfl

/-- Copy one unary block `uOne^k` starting at the current head position to immediately before
`.envEnd` (moving `.envEnd` rightward), stopping at the first non-`uOne` cell after `uOne^k`. -/
def copyUnaryToEnvEnd : SymProg MCAlpha :=
  SymProg.loop (symEq (.tok .uOne false))
    ((SymProg.write (.sym .copyMark) .left).seq <|
     (SymProg.scanR (symEq (.sym .envEnd))).seq <|
     (SymProg.write (.tok .uOne false) .left).seq <|
     (SymProg.write (.sym .envEnd) .right).seq <|
     (SymProg.scanL (symEq (.sym .copyMark))).seq <|
     SymProg.write (.tok .uOne false) .left)

/-- Copy the static assignment `encodeEnv s₀` from `[envStart + 1 .. formStart - 1]` to
`[hdrEndPos + 1 ..]` as `[.envWorkStart] ++ rtStaticEnv s₀ ++ [.envEnd]`, starting and ending at
`wSepPos`. -/
def copyEnvToWork : SymProg MCAlpha :=
  (SymProg.scanR (symEq (.sym .hdrEnd))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.write (.sym .envWorkStart) .left).seq <|
  (SymProg.write (.sym .envEnd) .right).seq <|
  (SymProg.scanL (symEq (.tok .envStart false))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.loop (fun g => !symEq (.tok .formStart false) g)
    (SymProg.switch id fun g =>
      (SymProg.write (.sym .copyMark) .left).seq <|
      (SymProg.scanR (symEq (.sym .envEnd))).seq <|
      (SymProg.write g .left).seq <|
      (SymProg.write (.sym .envEnd) .right).seq <|
      (SymProg.scanL (symEq (.sym .copyMark))).seq <|
      SymProg.write g .left)).seq <|
  SymProg.scanL (symEq (.sym .wSep))

private def pushQuantPhaseA : SymProg MCAlpha :=
  (SymProg.scanR (symEq (.sym .envEnd))).seq <|
  (SymProg.write (.tok .bindTok false) .left).seq <|
  (SymProg.write (.sym .envEnd) .right).seq <|
  (SymProg.scanL isQuantMark).seq <|
  (SymProg.move .left).seq <|
  copyUnaryToEnvEnd

private def pushQuantPhaseB : SymProg MCAlpha :=
  (SymProg.scanR (symEq (.sym .envEnd))).seq <|
  (SymProg.write (.tok .valTok false) .left).seq <|
  (SymProg.write (.sym .qRem) .left).seq <|
  (SymProg.write (.sym .envEnd) .right).seq <|
  (SymProg.scanL (symEq (.tok .domStart false))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.move .left).seq <|
  copyUnaryToEnvEnd

private def pushQuantPhaseC : SymProg MCAlpha :=
  (SymProg.scanR (symEq (.sym .envEnd))).seq <|
  (SymProg.scanL isQuantMark).seq <|
  (SymProg.scanR (symEq (.tok .tBody false))).seq <|
  SymProg.move .left

/-- Append a fresh quantifier frame `(x, 0)` to the runtime environment, starting at the rightmost
active quantifier mark `pQ` (`mQuantEx`/`mQuantAll`, followed by `uOne^x, tBody`) and ending at
`pQ + x + 2` (the first token of the quantified subformula). -/
def pushQuantFrame : SymProg MCAlpha :=
  pushQuantPhaseA.seq <| pushQuantPhaseB.seq pushQuantPhaseC

/-- Advance the rightmost active quantifier frame `(x, a)` to `(x, a + 1)` in-place (starting at
`.envEnd`). If `a + 1 < m`, updates the frame and halts on `.qRem`; if `a + 1 = m`, leaves the
tape unchanged and halts on `.envEnd`. -/
def stepQuantFrame : SymProg MCAlpha :=
  (SymProg.scanL (symEq (.sym .qRem))).seq <|
  (SymProg.move .left).seq <|
  SymProg.ite (symEq (.tok .uOne false))
    ((SymProg.move .right).seq <|
     (SymProg.write (.tok .uOne false) .left).seq <|
     SymProg.write (.sym .qRem) .stay)
    SymProg.nop

/-- Erase the rightmost active quantifier frame starting at `.envEnd`, restoring `.envEnd` at the
former `.bindTok` position and leaving blanks to its right. -/
def popQuantFrame : SymProg MCAlpha :=
  (symEraseL (symEq (.tok .bindTok false))).seq <|
  SymProg.write (.sym .envEnd) .stay

/-! ### Part 3: Verification of `copyUnaryToEnvEnd` and `copyEnvToWork` -/

/-- Tape obtained by patching `[.envWorkStart] ++ body ++ [.envEnd]` at `hdrEndPos + 1`. -/
@[expose] def rawEnvTape (A : ℤ → MCAlpha) (hdrEndPos : ℤ) (body : List MCAlpha) : ℤ → MCAlpha :=
  tapePatch A (hdrEndPos + 1) ([.sym .envWorkStart] ++ body ++ [.sym .envEnd])

private theorem rawEnvTape_lt {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {body : List MCAlpha}
    {i : ℤ} (hi : i ≤ hdrEndPos) :
    rawEnvTape A hdrEndPos body i = A i :=
  tapePatch_apply_of_lt _ _ _ (by omega)

private theorem rawEnvTape_start (A : ℤ → MCAlpha) (hdrEndPos : ℤ) (body : List MCAlpha) :
    rawEnvTape A hdrEndPos body (hdrEndPos + 1) = .sym .envWorkStart := by
  dsimp only [rawEnvTape]
  have h := tapePatch_apply_of_mem A (hdrEndPos + 1)
    ([MCAlpha.sym .envWorkStart] ++ body ++ [.sym .envEnd]) (k := 0) (by simp)
  simpa using h

private theorem rawEnvTape_body (A : ℤ → MCAlpha) (hdrEndPos : ℤ) (body : List MCAlpha)
    {k : ℕ} (hk : k < body.length) :
    rawEnvTape A hdrEndPos body (hdrEndPos + 2 + (k : ℤ)) = body[k]'hk := by
  dsimp only [rawEnvTape]
  rw [show hdrEndPos + 2 + (k : ℤ) = hdrEndPos + 1 + ((k + 1 : ℕ) : ℤ) by omega,
    tapePatch_apply_of_mem A (hdrEndPos + 1) _ (by simp; omega)]
  simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
  exact List.getElem_append_left hk

private theorem rawEnvTape_end (A : ℤ → MCAlpha) (hdrEndPos : ℤ) (body : List MCAlpha) :
    rawEnvTape A hdrEndPos body (hdrEndPos + 2 + (body.length : ℤ)) = .sym .envEnd := by
  dsimp only [rawEnvTape]
  rw [show hdrEndPos + 2 + (body.length : ℤ) = hdrEndPos + 1 + ((body.length + 1 : ℕ) : ℤ) by omega,
    tapePatch_apply_of_mem A (hdrEndPos + 1) _ (by simp)]
  simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
  simp [List.getElem_append_right (le_refl _)]

private theorem rawEnvTape_update_lt {A : ℤ → MCAlpha} {hdrEndPos p : ℤ} {body : List MCAlpha}
    {g : MCAlpha} (hp : p ≤ hdrEndPos) :
    Function.update (rawEnvTape A hdrEndPos body) p g =
      rawEnvTape (Function.update A p g) hdrEndPos body := by
  funext i; dsimp only [rawEnvTape]
  by_cases h1 : i = p
  · subst h1; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega),
      Function.update_self]
  · rw [Function.update_of_ne h1]
    by_cases hlt : i < hdrEndPos + 1
    · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
        Function.update_of_ne h1]
    · set l : List MCAlpha := [.sym .envWorkStart] ++ body ++ [.sym .envEnd]
      by_cases hmem : i < hdrEndPos + 1 + (l.length : ℤ)
      · set u := (i - (hdrEndPos + 1)).toNat
        rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
      · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega),
          Function.update_of_ne h1]

private theorem rawEnvTape_append_sym {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {body : List MCAlpha}
    (g : MCAlpha) :
    Function.update
      (Function.update (rawEnvTape A hdrEndPos body) (hdrEndPos + 2 + (body.length : ℤ)) g)
      (hdrEndPos + 3 + (body.length : ℤ)) (.sym .envEnd) =
      rawEnvTape A hdrEndPos (body ++ [g]) := by
  funext i
  by_cases h1 : i = hdrEndPos + 3 + (body.length : ℤ)
  · subst h1; rw [Function.update_self]
    have hE := rawEnvTape_end A hdrEndPos (body ++ [g])
    simp only [List.length_append, List.length_cons, List.length_nil] at hE
    rw [show hdrEndPos + 3 + (body.length : ℤ) = hdrEndPos + 2 + ((body.length + 1 : ℕ) : ℤ) by
      omega, hE]
  · rw [Function.update_of_ne h1]
    by_cases h2 : i = hdrEndPos + 2 + (body.length : ℤ)
    · subst h2; rw [Function.update_self]
      have hB := rawEnvTape_body A hdrEndPos (body ++ [g]) (k := body.length) (by simp)
      rw [hB]; simp [List.getElem_append_right (le_refl _)]
    · rw [Function.update_of_ne h2]
      by_cases hlt1 : i ≤ hdrEndPos
      · rw [rawEnvTape_lt hlt1, rawEnvTape_lt hlt1]
      · by_cases hlt2 : i = hdrEndPos + 1
        · subst hlt2; rw [rawEnvTape_start, rawEnvTape_start]
        · by_cases hlt3 : i < hdrEndPos + 2 + (body.length : ℤ)
          · set u := (i - (hdrEndPos + 2)).toNat
            rw [show i = hdrEndPos + 2 + (u : ℤ) by omega,
              rawEnvTape_body A hdrEndPos body (k := u) (by omega),
              rawEnvTape_body A hdrEndPos (body ++ [g]) (k := u) (by simp; omega),
              List.getElem_append_left (by omega)]
          · dsimp only [rawEnvTape]
            rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
              tapePatch_apply_of_ge _ _ _ (by simp; omega)]

/-- Verification of `copyUnaryToEnvEnd`: appends `uOne^k` to `body` before `.envEnd`, leaving `A`
unchanged on `[lo .. hdrEndPos]` and ending right after the `k` ones. -/
theorem runs_copyUnaryToEnvEnd {A : ℤ → MCAlpha} {lo hdrEndPos p : ℤ} {body : List MCAlpha}
    {k : ℕ} (hlo : lo ≤ p) (hord : p + (k : ℤ) ≤ hdrEndPos)
    (hU : ∀ j : ℕ, j < k → A (p + (j : ℤ)) = .tok .uOne false)
    (hEnd : A (p + (k : ℤ)) ≠ .tok .uOne false)
    (hcleanA : ∀ i : ℤ, p ≤ i → i ≤ hdrEndPos → A i ≠ .sym .envEnd ∧ A i ≠ .sym .copyMark)
    (hcleanB : ∀ g ∈ body, g ≠ .sym .envEnd ∧ g ≠ .sym .copyMark) :
    let hi := hdrEndPos + 2 + ((body.length + k : ℕ) : ℤ)
    let D := (hi - p).toNat
    ∃ t ≤ k * (2 * D + 8) + 1,
      copyUnaryToEnvEnd.Runs (rawEnvTape A hdrEndPos body) p
        (rawEnvTape A hdrEndPos (body ++ List.replicate k (.tok .uOne false)))
        (p + (k : ℤ)) lo hi t := by
  dsimp only
  set hi := hdrEndPos + 2 + ((body.length + k : ℕ) : ℤ)
  set D := (hi - p).toNat
  have hLoop : ∀ (r : ℕ) (hr : r ≤ k),
      let j := k - r
      let bcur := body ++ List.replicate j (.tok .uOne false)
      ∃ tL ≤ r * (2 * D + 8) + 1,
        copyUnaryToEnvEnd.Runs (rawEnvTape A hdrEndPos bcur) (p + (j : ℤ))
          (rawEnvTape A hdrEndPos (body ++ List.replicate k (.tok .uOne false)))
          (p + (k : ℤ)) lo hi tL := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Nat.sub_zero, zero_mul, zero_add]
      have hcell : rawEnvTape A hdrEndPos (body ++ List.replicate k (.tok .uOne false))
          (p + (k : ℤ)) ≠ .tok .uOne false := by
        rw [rawEnvTape_lt hord]; exact hEnd
      exact ⟨1, le_refl 1, (SymProg.runs_loop_stop (symEq (.tok .uOne false)) _ _ _
        (symEq_of_ne hcell)).mono_band (by omega) (by omega)⟩
    | succ r ih =>
      intro hr
      set j := k - (r + 1)
      set bcur := body ++ List.replicate j (.tok .uOne false)
      set pU := p + (j : ℤ)
      have hj : j < k := by omega
      have hcellU : rawEnvTape A hdrEndPos bcur pU = .tok .uOne false := by
        rw [rawEnvTape_lt (by simp [pU]; omega)]; exact hU j hj
      set Am := Function.update A pU (.sym .copyMark)
      have hs1 : (SymProg.write (.sym .copyMark) .left).Runs (rawEnvTape A hdrEndPos bcur) pU
          (rawEnvTape Am hdrEndPos bcur) (pU + 1) lo hi 1 := by
        have hw := SymProg.runs_write (.sym .copyMark) .left (rawEnvTape A hdrEndPos bcur) pU
        simp only [KTMShift.delta_left, rawEnvTape_update_lt (show pU ≤ hdrEndPos by
          simp [pU]; omega)] at hw
        exact hw.mono_band (by omega) (by omega)
      set pE := hdrEndPos + 2 + (bcur.length : ℤ)
      have hpE_le : pE + 1 ≤ hi := by simp [pE, hi, bcur]; omega
      have hpE_ge : pU + 1 ≤ pE := by simp [pE, pU, bcur]; omega
      set dR := (pE - (pU + 1)).toNat
      have hdR : pU + 1 + (dR : ℤ) = pE := by simp [dR]; omega
      have hs2 : (SymProg.scanR (symEq (.sym .envEnd))).Runs (rawEnvTape Am hdrEndPos bcur)
          (pU + 1) (rawEnvTape Am hdrEndPos bcur) pE lo hi (dR + 1) := by
        have hr' := SymProg.runs_scanR (symEq (.sym .envEnd)) (rawEnvTape Am hdrEndPos bcur)
          (pU + 1) dR
          (fun q hq => by
            set i := pU + 1 + (q : ℤ)
            by_cases h1 : i ≤ hdrEndPos
            · rw [rawEnvTape_lt h1]; dsimp only [Am]; rw [Function.update_of_ne (by omega)]
              exact symEq_of_ne (hcleanA i (by omega) h1).1
            · by_cases h2 : i = hdrEndPos + 1
              · rw [h2, rawEnvTape_start]; simp
              · set u := (i - (hdrEndPos + 2)).toNat
                have hu : u < bcur.length := by simp [u, i] at hq ⊢; omega
                rw [show i = hdrEndPos + 2 + (u : ℤ) by omega,
                  rawEnvTape_body Am hdrEndPos bcur hu]
                have hmem : bcur[u]'hu ∈ bcur := List.getElem_mem _
                simp only [bcur, List.mem_append, List.mem_replicate] at hmem
                rcases hmem with hb | ⟨_, hEq⟩
                · exact symEq_of_ne (hcleanB _ hb).1
                · rw [hEq]; simp)
          (by rw [hdR, rawEnvTape_end]; simp)
        rw [hdR] at hr'; exact hr'.mono_band (by omega) (by omega)
      set T1 := Function.update (rawEnvTape Am hdrEndPos bcur) pE (.tok .uOne false)
      have hs3 : (SymProg.write (.tok .uOne false) .left).Runs (rawEnvTape Am hdrEndPos bcur) pE
          T1 (pE + 1) lo hi 1 := by
        have hw := SymProg.runs_write (.tok .uOne false) .left (rawEnvTape Am hdrEndPos bcur) pE
        simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
      have hbNext : bcur ++ [.tok .uOne false] =
          body ++ List.replicate (j + 1) (.tok .uOne false) := by
        simp [bcur, List.replicate_succ', List.append_assoc]
      have hT2eq : Function.update T1 (pE + 1) (.sym .envEnd) =
          rawEnvTape Am hdrEndPos (body ++ List.replicate (j + 1) (.tok .uOne false)) := by
        dsimp only [T1, pE]
        rw [show hdrEndPos + 2 + (bcur.length : ℤ) + 1 = hdrEndPos + 3 + (bcur.length : ℤ) by omega,
          rawEnvTape_append_sym, hbNext]
      set bnext := body ++ List.replicate (j + 1) (.tok .uOne false)
      have hs4 : (SymProg.write (.sym .envEnd) .right).Runs T1 (pE + 1)
          (rawEnvTape Am hdrEndPos bnext) pE lo hi 1 := by
        have hw := SymProg.runs_write (.sym .envEnd) .right T1 (pE + 1)
        simp only [KTMShift.delta_right, hT2eq, show pE + 1 + -1 = pE by omega] at hw
        exact hw.mono_band (by omega) (by omega)
      set dL := (pE - pU).toNat
      have hdL : pE - (dL : ℤ) = pU := by simp [dL]; omega
      have hs5 : (SymProg.scanL (symEq (.sym .copyMark))).Runs (rawEnvTape Am hdrEndPos bnext) pE
          (rawEnvTape Am hdrEndPos bnext) pU lo hi (dL + 1) := by
        have hr' := SymProg.runs_scanL (symEq (.sym .copyMark)) (rawEnvTape Am hdrEndPos bnext)
          pE dL
          (fun q hq => by
            set i := pE - (q : ℤ)
            by_cases h1 : i ≤ hdrEndPos
            · rw [rawEnvTape_lt h1]; dsimp only [Am]; rw [Function.update_of_ne (by omega)]
              exact symEq_of_ne (hcleanA i (by omega) h1).2
            · by_cases h2 : i = hdrEndPos + 1
              · rw [h2, rawEnvTape_start]; simp
              · set u := (i - (hdrEndPos + 2)).toNat
                have hu : u < bnext.length := by
                  have hbl : bnext.length = bcur.length + 1 := by simp [bnext, bcur]; omega
                  have hi_le : i ≤ pE := by omega
                  simp only [u, pE] at *; omega
                rw [show i = hdrEndPos + 2 + (u : ℤ) by omega,
                  rawEnvTape_body Am hdrEndPos bnext hu]
                have hmem : bnext[u]'hu ∈ bnext := List.getElem_mem _
                simp only [bnext, List.mem_append, List.mem_replicate] at hmem
                rcases hmem with hb | ⟨_, hEq⟩
                · exact symEq_of_ne (hcleanB _ hb).2
                · rw [hEq]; simp)
          (by rw [hdL, rawEnvTape_lt (show pU ≤ hdrEndPos by simp [pU]; omega)]; simp [Am])
        rw [hdL] at hr'; exact hr'.mono_band (by omega) (by omega)
      have hRestA : Function.update (rawEnvTape Am hdrEndPos bnext) pU (.tok .uOne false) =
          rawEnvTape A hdrEndPos bnext := by
        rw [rawEnvTape_update_lt (show pU ≤ hdrEndPos by simp [pU]; omega)]
        have : Function.update Am pU (.tok .uOne false) = A := by
          funext i; dsimp only [Am]
          by_cases h1 : i = pU
          · subst h1; rw [Function.update_self, hU j hj]
          · rw [Function.update_of_ne h1, Function.update_of_ne h1]
        rw [this]
      have hs6 : (SymProg.write (.tok .uOne false) .left).Runs (rawEnvTape Am hdrEndPos bnext) pU
          (rawEnvTape A hdrEndPos bnext) (p + ((j + 1 : ℕ) : ℤ)) lo hi 1 := by
        have hw := SymProg.runs_write (.tok .uOne false) .left (rawEnvTape Am hdrEndPos bnext) pU
        simp only [KTMShift.delta_left, hRestA,
          show pU + 1 = p + ((j + 1 : ℕ) : ℤ) by simp [pU]; omega] at hw
        exact hw.mono_band (by omega) (by omega)
      have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hs6))))
      obtain ⟨tR, htR, hRest⟩ := ih (by omega)
      rw [show k - r = j + 1 by omega] at hRest
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _
        (by rw [hcellU]; simp) hbody hRest
      have hdR_le : dR ≤ D := by simp [dR, D]; omega
      have hdL_le : dL ≤ D := by simp [dL, D]; omega
      have hmul : (r + 1) * (2 * D + 8) + 1 = r * (2 * D + 8) + 1 + (2 * D + 8) := by ring
      exact ⟨_, by omega, hcomb.mono_band (by omega) (by omega)⟩
  obtain ⟨tL, htL, hL⟩ := hLoop k (le_refl k)
  simp only [Nat.sub_self, List.replicate_zero, List.append_nil, Nat.cast_zero, add_zero] at hL
  exact ⟨tL, htL, hL⟩

/-- Verification of `copyEnvToWork` on a validated header `encodeHdrBody τ m φ s₀`. -/
theorem runs_copyEnvToWork {A : ℤ → MCAlpha} {wSepPos : ℤ} {τ : RelVocab} {m : ℕ}
    {O : Set RelOp} {φ : FOFormula τ O} {s₀ : List (ℕ × Fin m)}
    (hwSep : A wSepPos = .sym .wSep)
    (htoks : ∀ k : ℕ, (hk : k < (encodeHdrBody τ m φ s₀).length) →
      A (wSepPos + 1 + (k : ℤ)) = .tok ((encodeHdrBody τ m φ s₀)[k]'hk) false)
    (hhdrEnd : A (wSepPos + ((encodeHdrBody τ m φ s₀).length : ℤ) + 1) = .sym .hdrEnd) :
    let toks := encodeHdrBody τ m φ s₀
    let hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    let hi := hdrEndPos + 2 + ((encodeEnv s₀).length : ℤ)
    ∃ t ≤ (encodeEnv s₀).length * (4 * toks.length + 12) + 4 * toks.length + 12,
      copyEnvToWork.Runs A wSepPos (rtEnvTape A hdrEndPos s₀ []) wSepPos wSepPos hi t := by
  dsimp only
  set toks := encodeHdrBody τ m φ s₀
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  set hi := hdrEndPos + 2 + ((encodeEnv s₀).length : ℤ)
  set posE := (1 + m) + (1 + (encodeVocab τ).length)
  set posF := posE + 1 + (encodeEnv s₀).length
  have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++
      (.vocabStart :: encodeVocab τ)).length = posE := by
    simp [posE, encodeUnary_eq_replicate]; omega
  have hposF_lt : posF < toks.length := by
    simp only [toks, encodeHdrBody_eq, List.length_append, List.length_cons, encodeUnary_length,
      posF, posE]
    omega
  have htokPos (k : ℕ) (hk : k < toks.length) :
      A (wSepPos + 1 + (k : ℤ)) = .tok (toks[k]'hk) false := htoks k hk
  have htok_envStart : toks[posE]'(by omega) = .envStart := by
    have ht : toks = ((HdrTok.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ)) ++
        (.envStart :: (encodeEnv s₀ ++ .formStart :: encodeFormula φ)) := by
      simp [toks, encodeHdrBody_eq, List.append_assoc]
    have h1 : (((HdrTok.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ)) ++
        (.envStart :: (encodeEnv s₀ ++ .formStart :: encodeFormula φ)))[posE]'(by
          rw [← ht]; omega) = .envStart := by
      rw [List.getElem_append_right (by rw [hlen1])]
      simp only [hlen1, Nat.sub_self, List.getElem_cons_zero]
    simpa only [← ht] using h1
  have htok_formStart : toks[posF]'hposF_lt = .formStart := by
    have hlenP : ((HdrTok.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
        (.envStart :: encodeEnv s₀)).length = posF := by
      simp [posF, posE, encodeUnary_eq_replicate]; omega
    have ht : toks = ((HdrTok.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
        (.envStart :: encodeEnv s₀)) ++ (.formStart :: encodeFormula φ) := by
      simp [toks, encodeHdrBody_eq, List.append_assoc]
    have h1 : (((HdrTok.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
        (.envStart :: encodeEnv s₀)) ++ (.formStart :: encodeFormula φ))[posF]'(by
          rw [← ht]; exact hposF_lt) = .formStart := by
      rw [List.getElem_append_right (by rw [hlenP])]
      simp only [hlenP, Nat.sub_self, List.getElem_cons_zero]
    simpa only [← ht] using h1
  have htok_env (j : ℕ) (hj : j < (encodeEnv s₀).length) :
      toks[posE + 1 + j]'(by omega) = (encodeEnv s₀)[j]'hj := by
    have hlenP : ((HdrTok.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
        [HdrTok.envStart]).length = posE + 1 := by
      simp [posE, encodeUnary_eq_replicate]; omega
    have ht : toks = ((HdrTok.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
        [HdrTok.envStart]) ++ (encodeEnv s₀ ++ .formStart :: encodeFormula φ) := by
      simp [toks, encodeHdrBody_eq, List.append_assoc]
    simp only [ht]
    rw [List.getElem_append_right (by omega)]
    simp only [hlenP, show posE + 1 + j - (posE + 1) = j by omega]
    exact List.getElem_append_left hj
  have hformNeEnv : ∀ (ψ : FOFormula τ O) (t : HdrTok), t ∈ encodeFormula ψ → t ≠ .envStart := by
    intro ψ
    induction ψ with
    | eqVar _ _ | neqVar _ _ =>
      intro t hf; simp only [encodeFormula_eqVar, encodeFormula_neqVar, encodeUnary_eq_replicate,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hf
      rcases hf with ((rfl | ⟨_, rfl⟩) | (rfl | ⟨_, rfl⟩)) | rfl <;> decide
    | relAtom _ _ | negRelAtom _ _ =>
      intro t hf; simp only [encodeFormula_relAtom, encodeFormula_negRelAtom,
        encodeUnary_eq_replicate, encodeVarTuple_eq, List.mem_append, List.mem_cons,
        List.mem_flatten, List.mem_map, List.mem_finRange, true_and, List.not_mem_nil, or_false,
        List.mem_replicate] at hf
      rcases hf with (rfl | ⟨_, rfl⟩) | (⟨_, ⟨_, rfl⟩, hl⟩ | rfl)
      · decide
      · decide
      · simp only [List.mem_cons, List.mem_replicate] at hl
        rcases hl with rfl | ⟨_, rfl⟩ <;> decide
      · decide
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      intro t hf; simp only [encodeFormula_and, encodeFormula_or, List.mem_cons,
        List.mem_append] at hf
      rcases hf with rfl | h1 | h2
      · decide
      · exact ih1 t h1
      · exact ih2 t h2
    | exists_ _ _ ih | forall_ _ _ ih =>
      intro t hf; simp only [encodeFormula_exists, encodeFormula_forall, encodeUnary_eq_replicate,
        List.mem_append, List.mem_cons, List.mem_replicate] at hf
      rcases hf with (rfl | ⟨_, rfl⟩) | (rfl | h1) <;> first | decide | exact ih t h1
    | cmp op _ _ _ ih1 ih2 =>
      intro t hf; simp only [encodeFormula_cmp, List.mem_cons, List.mem_append] at hf
      rcases hf with rfl | h1 | h2
      · cases op <;> decide
      · exact ih1 t h1
      · exact ih2 t h2
  have hnoEnvStart_after : ∀ k : ℕ, posE < k → (hk : k < toks.length) →
      toks[k]'hk ≠ .envStart := by
    intro k hk1 hk2
    set S := encodeEnv s₀ ++ (.formStart :: encodeFormula φ)
    have hlenP : ((HdrTok.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
        [HdrTok.envStart]).length = posE + 1 := by simp [posE, encodeUnary_eq_replicate]; omega
    have ht : toks = ((HdrTok.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
        [HdrTok.envStart]) ++ S := by simp [toks, encodeHdrBody_eq, S, List.append_assoc]
    have hmem : toks[k]'hk2 ∈ S := by
      have h1 : toks[k]'hk2 = S[k - (posE + 1)]'(by
          have hl := congrArg List.length ht; rw [List.length_append, hlenP] at hl; omega) := by
        simp only [ht]; rw [List.getElem_append_right (by rw [hlenP]; omega)]
        simp only [hlenP]
      rw [h1]; exact List.getElem_mem _
    simp only [S, List.mem_append, List.mem_cons] at hmem
    rcases hmem with he | hEq | hf
    · have h1 := rtStaticEnv_mem (g := .tok (toks[k]'hk2) false)
        (by simp only [rtStaticEnv, List.mem_map]; exact ⟨_, he, rfl⟩)
      rcases h1 with h | h | h <;> (have := (MCAlpha.tok.inj h).1; rw [this]; decide)
    · rw [hEq]; decide
    · exact hformNeEnv φ _ hf
  -- Step 1: Scan right from `wSepPos` to `hdrEndPos`, move `+1`, write `[envWorkStart, envEnd]`.
  have hs1 : (SymProg.scanR (symEq (.sym .hdrEnd))).Runs A wSepPos A hdrEndPos
      wSepPos hi (toks.length + 2) := by
    have hr := SymProg.runs_scanR (symEq (.sym .hdrEnd)) A wSepPos (toks.length + 1)
      (fun q hq => by
        cases q with
        | zero => simp [hwSep]
        | succ q' =>
          rw [show wSepPos + ((q' + 1 : ℕ) : ℤ) = wSepPos + 1 + (q' : ℤ) by omega,
            htokPos q' (by omega)]; simp)
      (by rw [show wSepPos + ((toks.length + 1 : ℕ) : ℤ) = hdrEndPos by simp [hdrEndPos]; omega,
            hhdrEnd]; simp)
    rw [show wSepPos + ((toks.length + 1 : ℕ) : ℤ) = hdrEndPos by simp [hdrEndPos]; omega] at hr
    exact hr.mono_band (by omega) (by omega)
  have hs2 : (SymProg.move .left).Runs A hdrEndPos A (hdrEndPos + 1) wSepPos hi 1 := by
    have hm := SymProg.runs_move .left A hdrEndPos
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  have hs3a : (SymProg.write (.sym .envWorkStart) .left).Runs A (hdrEndPos + 1)
      (Function.update A (hdrEndPos + 1) (.sym .envWorkStart)) (hdrEndPos + 2) wSepPos hi 1 := by
    have hw := SymProg.runs_write (.sym .envWorkStart) .left A (hdrEndPos + 1)
    simp only [KTMShift.delta_left, show hdrEndPos + 1 + 1 = hdrEndPos + 2 by omega] at hw
    exact hw.mono_band (by omega) (by omega)
  have hraw0 : Function.update (Function.update A (hdrEndPos + 1) (.sym .envWorkStart))
      (hdrEndPos + 2) (.sym .envEnd) = rawEnvTape A hdrEndPos [] := by
    funext i; dsimp only [rawEnvTape]
    by_cases h1 : i = hdrEndPos + 2
    · subst h1; rw [Function.update_self]
      have h := tapePatch_apply_of_mem A (hdrEndPos + 1)
        ([MCAlpha.sym .envWorkStart] ++ [] ++ [.sym .envEnd]) (k := 1) (by simp)
      simpa [show hdrEndPos + 1 + (1 : ℤ) = hdrEndPos + 2 by omega] using h.symm
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = hdrEndPos + 1
      · subst h2; rw [Function.update_self]
        have h := tapePatch_apply_of_mem A (hdrEndPos + 1)
          ([MCAlpha.sym .envWorkStart] ++ [] ++ [.sym .envEnd]) (k := 0) (by simp)
        simpa using h.symm
      · rw [Function.update_of_ne h2]
        by_cases hlt : i < hdrEndPos + 1
        · exact (tapePatch_apply_of_lt _ _ _ hlt).symm
        · exact (tapePatch_apply_of_ge _ _ _ (by simp; omega)).symm
  have hs3b : (SymProg.write (.sym .envEnd) .right).Runs
      (Function.update A (hdrEndPos + 1) (.sym .envWorkStart)) (hdrEndPos + 2)
      (rawEnvTape A hdrEndPos []) (hdrEndPos + 1) wSepPos hi 1 := by
    have hw := SymProg.runs_write (.sym .envEnd) .right
      (Function.update A (hdrEndPos + 1) (.sym .envWorkStart)) (hdrEndPos + 2)
    simp only [KTMShift.delta_right, hraw0, show hdrEndPos + 2 + -1 = hdrEndPos + 1 by omega] at hw
    exact hw.mono_band (by omega) (by omega)
  -- Step 2: Scan left from `hdrEndPos + 1` to `wSepPos + 1 + posE` (`.envStart`), move `+1`.
  set dE := (hdrEndPos + 1 - (wSepPos + 1 + (posE : ℤ))).toNat
  have hdE : hdrEndPos + 1 - (dE : ℤ) = wSepPos + 1 + (posE : ℤ) := by simp [hdrEndPos]; omega
  have hs4 : (SymProg.scanL (symEq (.tok .envStart false))).Runs (rawEnvTape A hdrEndPos [])
      (hdrEndPos + 1) (rawEnvTape A hdrEndPos []) (wSepPos + 1 + (posE : ℤ)) wSepPos hi
      (dE + 1) := by
    have hr := SymProg.runs_scanL (symEq (.tok .envStart false)) (rawEnvTape A hdrEndPos [])
      (hdrEndPos + 1) dE
      (fun q hq => by
        cases q with
        | zero => simp only [Nat.cast_zero, sub_zero, rawEnvTape_start]; simp
        | succ q' =>
          cases q' with
          | zero =>
            rw [show hdrEndPos + 1 - ((1 : ℕ) : ℤ) = hdrEndPos by omega,
              rawEnvTape_lt (le_refl _), hhdrEnd]; simp
          | succ q'' =>
            set idx := toks.length - (q'' + 1)
            rw [show hdrEndPos + 1 - ((q'' + 2 : ℕ) : ℤ) = wSepPos + 1 + (idx : ℤ) by
                simp [hdrEndPos, idx]; omega,
              rawEnvTape_lt (by simp [hdrEndPos, idx]; omega), htokPos idx (by simp [idx]; omega)]
            have hne := hnoEnvStart_after idx (by simp [idx, dE, hdrEndPos] at hq ⊢; omega)
              (by simp [idx]; omega)
            simp [hne])
      (by rw [hdE, rawEnvTape_lt (by simp [hdrEndPos]; omega), htokPos posE (by omega),
            htok_envStart]; simp)
    rw [hdE] at hr; exact hr.mono_band (by omega) (by omega)
  have hs5 : (SymProg.move .left).Runs (rawEnvTape A hdrEndPos []) (wSepPos + 1 + (posE : ℤ))
      (rawEnvTape A hdrEndPos []) (wSepPos + 1 + ((posE + 1 : ℕ) : ℤ)) wSepPos hi 1 := by
    have hm := SymProg.runs_move .left (rawEnvTape A hdrEndPos []) (wSepPos + 1 + (posE : ℤ))
    simp only [KTMShift.delta_left,
      show wSepPos + 1 + (posE : ℤ) + 1 = wSepPos + 1 + ((posE + 1 : ℕ) : ℤ) by omega] at hm
    exact hm.mono_band (by omega) (by omega)
  -- Step 3: Loop over the `(encodeEnv s₀).length` tokens in `encodeEnv s₀`.
  set E := (encodeEnv s₀).length
  have hE_le : E ≤ toks.length := by simp [E, posF, posE] at hposF_lt ⊢; omega
  have hLoop : ∀ (r : ℕ) (hr : r ≤ E),
      let j := E - r
      let bcur := (rtStaticEnv s₀).take j
      ∃ tL ≤ r * (4 * toks.length + 12) + 1,
        (SymProg.loop (fun g => !symEq (.tok .formStart false) g)
          (SymProg.switch id fun g =>
            (SymProg.write (.sym .copyMark) .left).seq <|
            (SymProg.scanR (symEq (.sym .envEnd))).seq <|
            (SymProg.write g .left).seq <|
            (SymProg.write (.sym .envEnd) .right).seq <|
            (SymProg.scanL (symEq (.sym .copyMark))).seq <|
            SymProg.write g .left)).Runs
          (rawEnvTape A hdrEndPos bcur) (wSepPos + 1 + ((posE + 1 + j : ℕ) : ℤ))
          (rawEnvTape A hdrEndPos (rtStaticEnv s₀)) (wSepPos + 1 + (posF : ℤ)) wSepPos hi tL := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Nat.sub_zero, zero_mul, zero_add]
      have htake : (rtStaticEnv s₀).take E = rtStaticEnv s₀ :=
        List.take_of_length_le (by simp [E])
      have hpF : posE + 1 + E = posF := by simp [posF, E]
      rw [htake, hpF]
      have hcell : rawEnvTape A hdrEndPos (rtStaticEnv s₀) (wSepPos + 1 + (posF : ℤ)) =
          .tok .formStart false := by
        rw [rawEnvTape_lt (by simp [hdrEndPos]; omega), htokPos posF hposF_lt, htok_formStart]
      exact ⟨1, le_refl 1, (SymProg.runs_loop_stop (fun g => !symEq (.tok .formStart false) g)
        (SymProg.switch id fun g =>
          (SymProg.write (.sym .copyMark) .left).seq <|
          (SymProg.scanR (symEq (.sym .envEnd))).seq <|
          (SymProg.write g .left).seq <|
          (SymProg.write (.sym .envEnd) .right).seq <|
          (SymProg.scanL (symEq (.sym .copyMark))).seq <|
          SymProg.write g .left)
        _ _ (by rw [hcell]; simp)).mono_band (by omega) (by omega)⟩
    | succ r ih =>
      intro hr
      set j := E - (r + 1)
      have hj : j < E := by omega
      set bcur := (rtStaticEnv s₀).take j
      have hbLen : bcur.length = j := by
        simp only [bcur, List.length_take, rtStaticEnv_length]; omega
      set pJ := wSepPos + 1 + ((posE + 1 + j : ℕ) : ℤ)
      set g : MCAlpha := .tok ((encodeEnv s₀)[j]'hj) false
      have hgMem : g ∈ rtStaticEnv s₀ := by
        simp only [rtStaticEnv, List.mem_map]; exact ⟨_, List.getElem_mem hj, rfl⟩
      have hgNeForm : g ≠ .tok .formStart false := by
        rcases rtStaticEnv_mem hgMem with h | h | h <;> (rw [h]; simp)
      have hcellG : rawEnvTape A hdrEndPos bcur pJ = g := by
        rw [rawEnvTape_lt (by simp [pJ, hdrEndPos]; omega),
          htokPos (posE + 1 + j) (by omega), htok_env j hj]
      set Am := Function.update A pJ (.sym .copyMark)
      have h1 : (SymProg.write (.sym .copyMark) .left).Runs (rawEnvTape A hdrEndPos bcur) pJ
          (rawEnvTape Am hdrEndPos bcur) (pJ + 1) wSepPos hi 1 := by
        have hw := SymProg.runs_write (.sym .copyMark) .left (rawEnvTape A hdrEndPos bcur) pJ
        simp only [KTMShift.delta_left,
          rawEnvTape_update_lt (show pJ ≤ hdrEndPos by simp [pJ, hdrEndPos]; omega)] at hw
        exact hw.mono_band (by omega) (by omega)
      set pE := hdrEndPos + 2 + (bcur.length : ℤ)
      have hpE_le : pE + 1 ≤ hi := by simp [pE, hi, hbLen]; omega
      set dR := (pE - (pJ + 1)).toNat
      have hdR : pJ + 1 + (dR : ℤ) = pE := by simp [dR, pE, pJ, hdrEndPos, hbLen]; omega
      have h2 : (SymProg.scanR (symEq (.sym .envEnd))).Runs (rawEnvTape Am hdrEndPos bcur) (pJ + 1)
          (rawEnvTape Am hdrEndPos bcur) pE wSepPos hi (dR + 1) := by
        have hr' := SymProg.runs_scanR (symEq (.sym .envEnd)) (rawEnvTape Am hdrEndPos bcur)
          (pJ + 1) dR
          (fun q hq => by
            set i := pJ + 1 + (q : ℤ)
            by_cases hlt1 : i ≤ hdrEndPos
            · rw [rawEnvTape_lt hlt1]; dsimp only [Am]; rw [Function.update_of_ne (by omega)]
              by_cases hE' : i = hdrEndPos
              · rw [hE', hhdrEnd]; simp
              · set idx := (i - (wSepPos + 1)).toNat
                rw [show i = wSepPos + 1 + (idx : ℤ) by simp [idx, i, pJ] at hlt1 ⊢; omega,
                  htokPos idx (by simp [idx, hdrEndPos] at hE' hlt1 ⊢; omega)]; simp
            · by_cases hlt2 : i = hdrEndPos + 1
              · rw [hlt2, rawEnvTape_start]; simp
              · set u := (i - (hdrEndPos + 2)).toNat
                have hu : u < bcur.length := by simp [u, i] at hq ⊢; omega
                rw [show i = hdrEndPos + 2 + (u : ℤ) by omega,
                  rawEnvTape_body Am hdrEndPos bcur hu]
                have hm : bcur[u]'hu ∈ rtStaticEnv s₀ := List.mem_of_mem_take (List.getElem_mem _)
                rcases rtStaticEnv_mem hm with h | h | h <;> (rw [h]; simp))
          (by rw [hdR, rawEnvTape_end]; simp)
        rw [hdR] at hr'; exact hr'.mono_band (by omega) (by omega)
      set T1 := Function.update (rawEnvTape Am hdrEndPos bcur) pE g
      have h3 : (SymProg.write g .left).Runs (rawEnvTape Am hdrEndPos bcur) pE T1 (pE + 1)
          wSepPos hi 1 := by
        have hw := SymProg.runs_write g .left (rawEnvTape Am hdrEndPos bcur) pE
        simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
      have hbNext : bcur ++ [g] = (rtStaticEnv s₀).take (j + 1) := by
        rw [List.take_succ_eq_append_getElem (by rw [rtStaticEnv_length]; exact hj)]
        simp [bcur, rtStaticEnv, g]
      have hT2eq : Function.update T1 (pE + 1) (.sym .envEnd) =
          rawEnvTape Am hdrEndPos ((rtStaticEnv s₀).take (j + 1)) := by
        dsimp only [T1, pE]
        rw [show hdrEndPos + 2 + (bcur.length : ℤ) + 1 = hdrEndPos + 3 + (bcur.length : ℤ) by omega,
          rawEnvTape_append_sym, hbNext]
      set bnext := (rtStaticEnv s₀).take (j + 1)
      have hbnextLen : bnext.length = j + 1 := by
        simp only [bnext, List.length_take, rtStaticEnv_length]; omega
      have h4 : (SymProg.write (.sym .envEnd) .right).Runs T1 (pE + 1)
          (rawEnvTape Am hdrEndPos bnext) pE wSepPos hi 1 := by
        have hw := SymProg.runs_write (.sym .envEnd) .right T1 (pE + 1)
        simp only [KTMShift.delta_right, hT2eq, show pE + 1 + -1 = pE by omega] at hw
        exact hw.mono_band (by omega) (by omega)
      set dL := (pE - pJ).toNat
      have hdL : pE - (dL : ℤ) = pJ := by simp [dL, pE, pJ, hdrEndPos, hbLen]; omega
      have h5 : (SymProg.scanL (symEq (.sym .copyMark))).Runs (rawEnvTape Am hdrEndPos bnext) pE
          (rawEnvTape Am hdrEndPos bnext) pJ wSepPos hi (dL + 1) := by
        have hr' := SymProg.runs_scanL (symEq (.sym .copyMark)) (rawEnvTape Am hdrEndPos bnext)
          pE dL
          (fun q hq => by
            set i := pE - (q : ℤ)
            by_cases hlt1 : i ≤ hdrEndPos
            · rw [rawEnvTape_lt hlt1]; dsimp only [Am]; rw [Function.update_of_ne (by omega)]
              by_cases hE' : i = hdrEndPos
              · rw [hE', hhdrEnd]; simp
              · set idx := (i - (wSepPos + 1)).toNat
                rw [show i = wSepPos + 1 + (idx : ℤ) by simp [idx, i]; omega,
                  htokPos idx (by simp [idx, hdrEndPos] at hE' hlt1 ⊢; omega)]; simp
            · by_cases hlt2 : i = hdrEndPos + 1
              · rw [hlt2, rawEnvTape_start]; simp
              · set u := (i - (hdrEndPos + 2)).toNat
                have hu : u < bnext.length := by
                  have hi_le : i ≤ pE := by omega
                  simp only [u, pE, hbLen, hbnextLen] at *; omega
                rw [show i = hdrEndPos + 2 + (u : ℤ) by omega,
                  rawEnvTape_body Am hdrEndPos bnext hu]
                have hm : bnext[u]'hu ∈ rtStaticEnv s₀ := List.mem_of_mem_take (List.getElem_mem _)
                rcases rtStaticEnv_mem hm with h | h | h <;> (rw [h]; simp))
          (by rw [hdL, rawEnvTape_lt (by simp [pJ, hdrEndPos]; omega)]; simp [Am])
        rw [hdL] at hr'; exact hr'.mono_band (by omega) (by omega)
      have hRestA : Function.update (rawEnvTape Am hdrEndPos bnext) pJ g =
          rawEnvTape A hdrEndPos bnext := by
        rw [rawEnvTape_update_lt (by simp [pJ, hdrEndPos]; omega)]
        have : Function.update Am pJ g = A := by
          funext i; dsimp only [Am]
          by_cases h1 : i = pJ
          · subst h1; rw [Function.update_self, htokPos (posE + 1 + j) (by omega), htok_env j hj]
          · rw [Function.update_of_ne h1, Function.update_of_ne h1]
        rw [this]
      have h6 : (SymProg.write g .left).Runs (rawEnvTape Am hdrEndPos bnext) pJ
          (rawEnvTape A hdrEndPos bnext) (wSepPos + 1 + ((posE + 1 + (j + 1) : ℕ) : ℤ))
          wSepPos hi 1 := by
        have hw := SymProg.runs_write g .left (rawEnvTape Am hdrEndPos bnext) pJ
        simp only [KTMShift.delta_left, hRestA,
          show pJ + 1 = wSepPos + 1 + ((posE + 1 + (j + 1) : ℕ) : ℤ) by simp [pJ]; omega] at hw
        exact hw.mono_band (by omega) (by omega)
      have hseq := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))
      have hbody := SymProg.runs_switch id
        (fun g' =>
          (SymProg.write (.sym .copyMark) .left).seq <|
          (SymProg.scanR (symEq (.sym .envEnd))).seq <|
          (SymProg.write g' .left).seq <|
          (SymProg.write (.sym .envEnd) .right).seq <|
          (SymProg.scanL (symEq (.sym .copyMark))).seq <|
          SymProg.write g' .left)
        (A := rawEnvTape A hdrEndPos bcur) (h := pJ)
        (by simpa only [id_eq, hcellG] using hseq)
      have hbody' := hbody.mono_band (lo' := wSepPos) (hi' := hi)
        (by simp [pJ]; omega) (by simp [pJ, hi, hdrEndPos]; omega)
      obtain ⟨tR, htR, hRest⟩ := ih (by omega)
      rw [show E - r = j + 1 by omega] at hRest
      have hcomb := SymProg.runs_loop_step (fun g' => !symEq (.tok .formStart false) g') _
        (by rw [hcellG]; simp [hgNeForm]) hbody' hRest
      have hdR_le : dR ≤ 2 * toks.length + 2 := by simp [dR, pE, pJ, hdrEndPos, hbLen]; omega
      have hdL_le : dL ≤ 2 * toks.length + 2 := by simp [dL, pE, pJ, hdrEndPos, hbLen]; omega
      have hmul : (r + 1) * (4 * toks.length + 12) + 1 =
          r * (4 * toks.length + 12) + 1 + (4 * toks.length + 12) := by ring
      exact ⟨_, by omega, hcomb.mono_band (by omega) (by omega)⟩
  obtain ⟨tL, htL, hL⟩ := hLoop E (le_refl E)
  simp only [Nat.sub_self, List.take_zero, add_zero] at hL
  -- Step 4: Scan left from `wSepPos + 1 + posF` to `wSepPos`.
  have hs6 : (SymProg.scanL (symEq (.sym .wSep))).Runs (rawEnvTape A hdrEndPos (rtStaticEnv s₀))
      (wSepPos + 1 + (posF : ℤ)) (rawEnvTape A hdrEndPos (rtStaticEnv s₀)) wSepPos
      wSepPos hi (posF + 2) := by
    have hr := SymProg.runs_scanL (symEq (.sym .wSep)) (rawEnvTape A hdrEndPos (rtStaticEnv s₀))
      (wSepPos + 1 + (posF : ℤ)) (posF + 1)
      (fun q hq => by
        rw [show wSepPos + 1 + (posF : ℤ) - (q : ℤ) = wSepPos + 1 + ((posF - q : ℕ) : ℤ) by omega,
          rawEnvTape_lt (by simp [hdrEndPos]; omega), htokPos (posF - q) (by omega)]; simp)
      (by rw [show wSepPos + 1 + (posF : ℤ) - ((posF + 1 : ℕ) : ℤ) = wSepPos by omega,
            rawEnvTape_lt (by simp [hdrEndPos]; omega), hwSep]; simp)
    rw [show wSepPos + 1 + (posF : ℤ) - ((posF + 1 : ℕ) : ℤ) = wSepPos by omega] at hr
    exact hr.mono_band (by omega) (by omega)
  have hrtEq : rawEnvTape A hdrEndPos (rtStaticEnv s₀) = rtEnvTape A hdrEndPos s₀ [] := by
    simp [rawEnvTape, rtEnvTape, rtEnvList]
  rw [← hrtEq]
  have hdE_le : dE ≤ toks.length + 2 := by simp [dE, hdrEndPos]; omega
  have hE_eq : E = (encodeEnv s₀).length := rfl
  exact ⟨_, by omega, hs1.seq (hs2.seq (hs3a.seq (hs3b.seq (hs4.seq (hs5.seq (hL.seq hs6))))))⟩

/-! ### Part 4: Verification of `pushQuantFrame`, `stepQuantFrame`, and `popQuantFrame` -/

private def isCleanEnvBody (b : List MCAlpha) : Prop :=
  ∀ g ∈ b, g = .tok .bindTok false ∨ g = .tok .valTok false ∨
    g = .tok .uOne false ∨ g = .sym .qRem

private theorem cleanEnvBody_ne {b : List MCAlpha} (hb : isCleanEnvBody b) :
    ∀ g ∈ b, g ≠ .sym .envEnd ∧ g ≠ .sym .copyMark ∧ g ≠ .tok .domStart false ∧
      isQuantMark g = false := by
  intro g hg
  rcases hb g hg with h | h | h | h <;>
    (rw [h]; exact ⟨by simp, by simp, by simp, by simp [isQuantMark]⟩)

private theorem rawEnv_scanEnd {A : ℤ → MCAlpha} {wSepPos hdrEndPos hi h : ℤ} {b : List MCAlpha}
    (hb : isCleanEnvBody b) (h1 : wSepPos + 1 ≤ h) (h2 : h ≤ hdrEndPos)
    (hbLe : hdrEndPos + 2 + (b.length : ℤ) ≤ hi)
    (hcleanA : ∀ i : ℤ, wSepPos < i → i ≤ hdrEndPos → A i ≠ .sym .envEnd) :
    let d := (hdrEndPos + 2 + (b.length : ℤ) - h).toNat
    (SymProg.scanR (symEq (.sym .envEnd))).Runs (rawEnvTape A hdrEndPos b) h
      (rawEnvTape A hdrEndPos b) (hdrEndPos + 2 + (b.length : ℤ)) (wSepPos + 1) hi (d + 1) := by
  dsimp only
  set pE := hdrEndPos + 2 + (b.length : ℤ)
  set d := (pE - h).toNat
  have hd : h + (d : ℤ) = pE := by omega
  have hr := SymProg.runs_scanR (symEq (.sym .envEnd)) (rawEnvTape A hdrEndPos b) h d
    (fun q hq => by
      set i := h + (q : ℤ)
      by_cases hi1 : i ≤ hdrEndPos
      · rw [rawEnvTape_lt hi1]; exact symEq_of_ne (hcleanA i (by omega) hi1)
      · by_cases hi2 : i = hdrEndPos + 1
        · rw [hi2, rawEnvTape_start]; simp
        · set u := (i - (hdrEndPos + 2)).toNat
          have hu : u < b.length := by simp [u, i] at hq ⊢; omega
          rw [show i = hdrEndPos + 2 + (u : ℤ) by omega, rawEnvTape_body A hdrEndPos b hu]
          exact symEq_of_ne (cleanEnvBody_ne hb _ (List.getElem_mem hu)).1)
    (by rw [hd, rawEnvTape_end]; simp)
  rw [hd] at hr; exact hr.mono_band (by omega) (by omega)

private theorem rawEnv_scanQ {A : ℤ → MCAlpha} {wSepPos hdrEndPos pQ hi h : ℤ} {b : List MCAlpha}
    (hb : isCleanEnvBody b) (hpQlo : wSepPos + 1 ≤ pQ) (hpQhi : pQ ≤ hdrEndPos)
    (h1 : pQ < h) (h2 : h ≤ hdrEndPos + 2 + (b.length : ℤ))
    (hbLe : hdrEndPos + 2 + (b.length : ℤ) ≤ hi) (hpQMark : isQuantMark (A pQ) = true)
    (hcleanQ : ∀ i : ℤ, pQ < i → i ≤ hdrEndPos → isQuantMark (A i) = false) :
    let d := (h - pQ).toNat
    (SymProg.scanL isQuantMark).Runs (rawEnvTape A hdrEndPos b) h
      (rawEnvTape A hdrEndPos b) pQ (wSepPos + 1) hi (d + 1) := by
  dsimp only
  set d := (h - pQ).toNat
  have hd : h - (d : ℤ) = pQ := by omega
  have hr := SymProg.runs_scanL isQuantMark (rawEnvTape A hdrEndPos b) h d
    (fun q hq => by
      set i := h - (q : ℤ)
      by_cases hi1 : i ≤ hdrEndPos
      · rw [rawEnvTape_lt hi1]; exact hcleanQ i (by omega) hi1
      · by_cases hi2 : i = hdrEndPos + 1
        · rw [hi2, rawEnvTape_start]; simp [isQuantMark]
        · by_cases hi3 : i < hdrEndPos + 2 + (b.length : ℤ)
          · set u := (i - (hdrEndPos + 2)).toNat
            have hu : u < b.length := by omega
            rw [show i = hdrEndPos + 2 + (u : ℤ) by omega, rawEnvTape_body A hdrEndPos b hu]
            exact (cleanEnvBody_ne hb _ (List.getElem_mem hu)).2.2.2
          · rw [show i = hdrEndPos + 2 + (b.length : ℤ) by omega, rawEnvTape_end]
            simp [isQuantMark])
    (by rw [hd, rawEnvTape_lt hpQhi]; exact hpQMark)
  rw [hd] at hr; exact hr.mono_band (by omega) (by omega)

private theorem runs_pushQuantPhaseA {A : ℤ → MCAlpha} {wSepPos hdrEndPos pQ envEnd' : ℤ} {x : ℕ}
    {b0 : List MCAlpha} (hb0 : isCleanEnvBody b0)
    (hpQlo : wSepPos + 1 ≤ pQ) (hpQOrd : pQ + 1 + (x : ℤ) + 1 < hdrEndPos)
    (hhi : hdrEndPos + 2 + (b0.length : ℤ) + (x : ℤ) + 1 ≤ envEnd')
    (hpQMark : isQuantMark (A pQ) = true)
    (hxU : ∀ k : ℕ, k < x → A (pQ + 1 + (k : ℤ)) = .tok .uOne false)
    (hBodyTok : A (pQ + 1 + (x : ℤ)) = .tok .tBody false)
    (hcleanA : ∀ i : ℤ, wSepPos < i → i ≤ hdrEndPos →
      A i ≠ .sym .envEnd ∧ A i ≠ .sym .copyMark ∧ (pQ < i → isQuantMark (A i) = false)) :
    let D := (envEnd' - wSepPos).toNat
    let b2 := b0 ++ [.tok .bindTok false] ++ List.replicate x (.tok .uOne false)
    ∃ t ≤ 2 * D + x * (2 * D + 8) + 8,
      pushQuantPhaseA.Runs (rawEnvTape A hdrEndPos b0) pQ (rawEnvTape A hdrEndPos b2)
        (pQ + 1 + (x : ℤ)) (wSepPos + 1) envEnd' t := by
  dsimp only
  set lo := wSepPos + 1; set envEnd := hdrEndPos + 2 + (b0.length : ℤ)
  set D := (envEnd' - wSepPos).toNat
  have hs1 := rawEnv_scanEnd (hi := envEnd') hb0 hpQlo (by omega) (by omega)
    (fun i h1 h2 => (hcleanA i h1 h2).1)
  set T1a := Function.update (rawEnvTape A hdrEndPos b0) envEnd (.tok .bindTok false)
  have hs2 : (SymProg.write (.tok .bindTok false) .left).Runs (rawEnvTape A hdrEndPos b0) envEnd
      T1a (envEnd + 1) lo envEnd' 1 := by
    have hw := SymProg.runs_write (.tok .bindTok false) .left (rawEnvTape A hdrEndPos b0) envEnd
    simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
  set b1 := b0 ++ [.tok .bindTok false]
  have hb1 : isCleanEnvBody b1 := by
    intro g hg; simp only [b1, List.mem_append, List.mem_singleton] at hg
    rcases hg with h | rfl
    · exact hb0 g h
    · exact Or.inl rfl
  have hT1b : Function.update T1a (envEnd + 1) (.sym .envEnd) = rawEnvTape A hdrEndPos b1 := by
    dsimp only [T1a, envEnd, b1]
    rw [show hdrEndPos + 2 + (b0.length : ℤ) + 1 = hdrEndPos + 3 + (b0.length : ℤ) by omega,
      rawEnvTape_append_sym]
  have hs3 : (SymProg.write (.sym .envEnd) .right).Runs T1a (envEnd + 1)
      (rawEnvTape A hdrEndPos b1) envEnd lo envEnd' 1 := by
    have hw := SymProg.runs_write (.sym .envEnd) .right T1a (envEnd + 1)
    simp only [KTMShift.delta_right, hT1b, show envEnd + 1 + -1 = envEnd by omega] at hw
    exact hw.mono_band (by omega) (by omega)
  have hs4 := rawEnv_scanQ (hi := envEnd') (h := envEnd) hb1 hpQlo (by omega)
    (by simp [envEnd]; omega) (by simp [envEnd, b1]) (by simp [b1]; omega) hpQMark
    (fun i h1 h2 => (hcleanA i (by omega) h2).2.2 h1)
  have hs5 : (SymProg.move .left).Runs (rawEnvTape A hdrEndPos b1) pQ
      (rawEnvTape A hdrEndPos b1) (pQ + 1) lo envEnd' 1 := by
    have hm := SymProg.runs_move .left (rawEnvTape A hdrEndPos b1) pQ
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  obtain ⟨tc1, htc1, hcopy1⟩ := runs_copyUnaryToEnvEnd (A := A) (lo := lo) (hdrEndPos := hdrEndPos)
    (p := pQ + 1) (body := b1) (k := x) (by omega) (by omega) hxU (by rw [hBodyTok]; simp)
    (fun i _ hi2 => ⟨(hcleanA i (by omega) hi2).1, (hcleanA i (by omega) hi2).2.1⟩)
    (fun g hg => ⟨(cleanEnvBody_ne hb1 g hg).1, (cleanEnvBody_ne hb1 g hg).2.1⟩)
  have hcopy1' := hcopy1.mono_band (lo' := lo) (hi' := envEnd') (le_refl _) (by simp [b1]; omega)
  have hD1 : (hdrEndPos + 2 + ((b1.length + x : ℕ) : ℤ) - (pQ + 1)).toNat ≤ D := by
    simp [D, b1]; omega
  have htc1' : tc1 ≤ x * (2 * D + 8) + 1 :=
    htc1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left x (by omega)) 1)
  exact ⟨_, by simp [D, envEnd] at htc1' ⊢; omega,
    hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hcopy1'))))⟩

private theorem runs_pushQuantPhaseB {A : ℤ → MCAlpha} {wSepPos hdrEndPos pStart envEnd' : ℤ}
    {m : ℕ} {b2 : List MCAlpha} (hm : 0 < m) (hb2 : isCleanEnvBody b2)
    (hdomOrd : wSepPos + 1 + (m : ℤ) + 1 < hdrEndPos)
    (hpLo : wSepPos + 1 ≤ pStart) (hpHi : pStart ≤ hdrEndPos)
    (hhi : hdrEndPos + 2 + (b2.length : ℤ) + (m : ℤ) + 1 ≤ envEnd')
    (hDom : A (wSepPos + 1) = .tok .domStart false)
    (hmU : ∀ k : ℕ, k < m → A (wSepPos + 2 + (k : ℤ)) = .tok .uOne false)
    (hafterM : A (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false)
    (hcleanA : ∀ i : ℤ, wSepPos < i → i ≤ hdrEndPos →
      A i ≠ .sym .envEnd ∧ A i ≠ .sym .copyMark ∧
      (wSepPos + 1 < i → A i ≠ .tok .domStart false)) :
    let D := (envEnd' - wSepPos).toNat
    let bFin := b2 ++ [.tok .valTok false, .sym .qRem] ++ List.replicate (m - 1) (.tok .uOne false)
    ∃ t ≤ 2 * D + (m - 1) * (2 * D + 8) + 10,
      pushQuantPhaseB.Runs (rawEnvTape A hdrEndPos b2) pStart (rawEnvTape A hdrEndPos bFin)
        (wSepPos + 3 + ((m - 1 : ℕ) : ℤ)) (wSepPos + 1) envEnd' t := by
  dsimp only
  set lo := wSepPos + 1; set D := (envEnd' - wSepPos).toNat
  set pE2 := hdrEndPos + 2 + (b2.length : ℤ)
  have hs7 := rawEnv_scanEnd (hi := envEnd') hb2 hpLo hpHi (by omega)
    (fun i h1 h2 => (hcleanA i h1 h2).1)
  set T2a := Function.update (rawEnvTape A hdrEndPos b2) pE2 (.tok .valTok false)
  have hs8 : (SymProg.write (.tok .valTok false) .left).Runs (rawEnvTape A hdrEndPos b2) pE2
      T2a (pE2 + 1) lo envEnd' 1 := by
    have hw := SymProg.runs_write (.tok .valTok false) .left (rawEnvTape A hdrEndPos b2) pE2
    simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
  set b3 := b2 ++ [.tok .valTok false, .sym .qRem]
  have hb3 : isCleanEnvBody b3 := by
    intro g hg; simp only [b3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | rfl | rfl
    · exact hb2 g h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
  set T2b := Function.update T2a (pE2 + 1) (.sym .qRem)
  have hs9 : (SymProg.write (.sym .qRem) .left).Runs T2a (pE2 + 1) T2b (pE2 + 2) lo envEnd' 1 := by
    have hw := SymProg.runs_write (.sym .qRem) .left T2a (pE2 + 1)
    simp only [KTMShift.delta_left, show pE2 + 1 + 1 = pE2 + 2 by omega] at hw
    exact hw.mono_band (by omega) (by omega)
  have hT2c : Function.update T2b (pE2 + 2) (.sym .envEnd) = rawEnvTape A hdrEndPos b3 := by
    have hstep1 : T2b = Function.update (rawEnvTape A hdrEndPos (b2 ++ [MCAlpha.tok .valTok false]))
        (hdrEndPos + 2 + ((b2 ++ [MCAlpha.tok .valTok false]).length : ℤ)) (.sym .qRem) := by
      have h1 := rawEnvTape_append_sym (A := A) (hdrEndPos := hdrEndPos) (body := b2)
        (.tok .valTok false)
      funext i; simp only [List.length_append, List.length_cons, List.length_nil]
      rw [show hdrEndPos + 2 + ((b2.length + 1 : ℕ) : ℤ) = pE2 + 1 by simp [pE2]; omega]
      by_cases hi1 : i = pE2 + 1
      · subst hi1; simp [T2b]
      · dsimp only [T2b]; rw [Function.update_of_ne hi1, Function.update_of_ne hi1, ← h1,
          Function.update_of_ne (by simp [pE2] at hi1; omega)]
    rw [hstep1]
    have h2 := rawEnvTape_append_sym (A := A) (hdrEndPos := hdrEndPos)
      (body := b2 ++ [.tok .valTok false]) (.sym .qRem)
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at h2 ⊢
    rw [show pE2 + 2 = hdrEndPos + 3 + ((b2.length + 1 : ℕ) : ℤ) by simp [pE2]; omega, h2]
    simp [b3, List.append_assoc]
  have hs10 : (SymProg.write (.sym .envEnd) .right).Runs T2b (pE2 + 2)
      (rawEnvTape A hdrEndPos b3) (pE2 + 1) lo envEnd' 1 := by
    have hw := SymProg.runs_write (.sym .envEnd) .right T2b (pE2 + 2)
    simp only [KTMShift.delta_right, hT2c, show pE2 + 2 + -1 = pE2 + 1 by omega] at hw
    exact hw.mono_band (by omega) (by omega)
  set dDom := (pE2 + 1 - lo).toNat
  have hdDom : pE2 + 1 - (dDom : ℤ) = lo := by simp [dDom, pE2, lo]; omega
  have hs11 : (SymProg.scanL (symEq (.tok .domStart false))).Runs (rawEnvTape A hdrEndPos b3)
      (pE2 + 1) (rawEnvTape A hdrEndPos b3) lo lo envEnd' (dDom + 1) := by
    have hr := SymProg.runs_scanL (symEq (.tok .domStart false)) (rawEnvTape A hdrEndPos b3)
      (pE2 + 1) dDom
      (fun q hq => by
        set i := pE2 + 1 - (q : ℤ)
        by_cases hi1 : i ≤ hdrEndPos
        · rw [rawEnvTape_lt hi1]; exact symEq_of_ne ((hcleanA i (by omega) hi1).2.2 (by omega))
        · by_cases hi2 : i = hdrEndPos + 1
          · rw [hi2, rawEnvTape_start]; simp
          · set u := (i - (hdrEndPos + 2)).toNat
            have hu : u < b3.length := by simp only [u, i, pE2, b3] at *; simp at *; omega
            rw [show i = hdrEndPos + 2 + (u : ℤ) by omega, rawEnvTape_body A hdrEndPos b3 hu]
            exact symEq_of_ne (cleanEnvBody_ne hb3 _ (List.getElem_mem hu)).2.2.1)
      (by rw [hdDom, rawEnvTape_lt (by simp [lo]; omega), hDom]; simp)
    rw [hdDom] at hr; exact hr.mono_band (by omega) (by omega)
  have hs12 : (SymProg.move .left).Runs (rawEnvTape A hdrEndPos b3) lo (rawEnvTape A hdrEndPos b3)
      (wSepPos + 2) lo envEnd' 1 := by
    have hm' := SymProg.runs_move .left (rawEnvTape A hdrEndPos b3) lo
    simp only [KTMShift.delta_left, show lo + 1 = wSepPos + 2 by simp [lo]; omega] at hm'
    exact hm'.mono_band (by omega) (by omega)
  have hs13 : (SymProg.move .left).Runs (rawEnvTape A hdrEndPos b3) (wSepPos + 2)
      (rawEnvTape A hdrEndPos b3) (wSepPos + 3) lo envEnd' 1 := by
    have hm' := SymProg.runs_move .left (rawEnvTape A hdrEndPos b3) (wSepPos + 2)
    simp only [KTMShift.delta_left, show wSepPos + 2 + 1 = wSepPos + 3 by omega] at hm'
    exact hm'.mono_band (by omega) (by omega)
  obtain ⟨tc2, htc2, hcopy2⟩ := runs_copyUnaryToEnvEnd (A := A) (lo := lo) (hdrEndPos := hdrEndPos)
    (p := wSepPos + 3) (body := b3) (k := m - 1) (by simp [lo]) (by omega)
    (fun j hj => by
      rw [show wSepPos + 3 + (j : ℤ) = wSepPos + 2 + ((j + 1 : ℕ) : ℤ) by omega]
      exact hmU (j + 1) (by omega))
    (by rw [show wSepPos + 3 + ((m - 1 : ℕ) : ℤ) = wSepPos + 2 + (m : ℤ) by omega]; exact hafterM)
    (fun i _ hi2 => ⟨(hcleanA i (by omega) hi2).1, (hcleanA i (by omega) hi2).2.1⟩)
    (fun g hg => ⟨(cleanEnvBody_ne hb3 g hg).1, (cleanEnvBody_ne hb3 g hg).2.1⟩)
  have hcopy2' := hcopy2.mono_band (lo' := lo) (hi' := envEnd') (le_refl _) (by simp [b3]; omega)
  have hD2 : (hdrEndPos + 2 + ((b3.length + (m - 1) : ℕ) : ℤ) - (wSepPos + 3)).toNat ≤ D := by
    simp [D, b3]; omega
  have htc2' : tc2 ≤ (m - 1) * (2 * D + 8) + 1 :=
    htc2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (m - 1) (by omega)) 1)
  have hd7 : (hdrEndPos + 2 + (b2.length : ℤ) - pStart).toNat ≤ D := by simp [D]; omega
  have hdDom_le : dDom ≤ D := by simp [dDom, D, pE2, lo]; omega
  exact ⟨_, by omega,
    hs7.seq (hs8.seq (hs9.seq (hs10.seq (hs11.seq (hs12.seq (hs13.seq hcopy2'))))))⟩

/-- Verification of `pushQuantFrame`: appends quantifier frame `(x, ⟨0, hm⟩)` and lands on the
first token of the quantified subformula (`pQ + x + 2`). -/
theorem runs_pushQuantFrame {A : ℤ → MCAlpha} {wSepPos hdrEndPos pQ : ℤ} {m x : ℕ}
    {s₀ qs : List (ℕ × Fin m)} (hm : 0 < m)
    (hdomOrd : wSepPos + 1 + (m : ℤ) + 1 < pQ)
    (hpQOrd : pQ + 1 + (x : ℤ) + 1 < hdrEndPos)
    (hDom : A (wSepPos + 1) = .tok .domStart false)
    (hmU : ∀ k : ℕ, k < m → A (wSepPos + 2 + (k : ℤ)) = .tok .uOne false)
    (hafterM : A (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false)
    (hpQMark : isQuantMark (A pQ) = true)
    (hxU : ∀ k : ℕ, k < x → A (pQ + 1 + (k : ℤ)) = .tok .uOne false)
    (hBodyTok : A (pQ + 1 + (x : ℤ)) = .tok .tBody false)
    (hcleanA : ∀ i : ℤ, wSepPos < i → i ≤ hdrEndPos →
      A i ≠ .sym .envEnd ∧ A i ≠ .sym .copyMark ∧
      (wSepPos + 1 < i → A i ≠ .tok .domStart false) ∧
      (pQ < i → isQuantMark (A i) = false)) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let envEnd' := envEnd + (x : ℤ) + (m : ℤ) + 2
    let D := (envEnd' - wSepPos).toNat
    ∃ t ≤ (x + m + 6) * (2 * D + 10),
      pushQuantFrame.Runs (rtEnvTape A hdrEndPos s₀ qs) pQ
        (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, ⟨0, hm⟩)]))
        (pQ + 1 + (x : ℤ) + 1) (wSepPos + 1) envEnd' t := by
  dsimp only
  set b0 := rtEnvBody s₀ qs; set envEnd := hdrEndPos + 2 + (b0.length : ℤ)
  set envEnd' := envEnd + (x : ℤ) + (m : ℤ) + 2; set D := (envEnd' - wSepPos).toNat
  set lo := wSepPos + 1
  have hraw0 : rtEnvTape A hdrEndPos s₀ qs = rawEnvTape A hdrEndPos b0 := by
    simp [rtEnvTape, rtEnvList, rawEnvTape, b0]
  have hb0 : isCleanEnvBody b0 := fun _ hg => rtEnvBody_mem hg
  obtain ⟨tA, htA, hA⟩ := runs_pushQuantPhaseA (envEnd' := envEnd') hb0 (by omega) hpQOrd
    (by simp [envEnd', envEnd]; omega) hpQMark hxU hBodyTok
    (fun i h1 h2 => ⟨(hcleanA i h1 h2).1, (hcleanA i h1 h2).2.1, (hcleanA i h1 h2).2.2.2⟩)
  set b2 := b0 ++ [.tok .bindTok false] ++ List.replicate x (.tok .uOne false)
  have hb2 : isCleanEnvBody b2 := by
    intro g hg; simp only [b2, List.mem_append, List.mem_singleton, List.mem_replicate] at hg
    rcases hg with (h | rfl) | ⟨_, rfl⟩
    · exact hb0 g h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  obtain ⟨tB, htB, hB⟩ := runs_pushQuantPhaseB (pStart := pQ + 1 + (x : ℤ)) (envEnd' := envEnd')
    hm hb2 (by omega) (by omega) (by omega) (by simp [envEnd', envEnd, b2]; omega) hDom hmU hafterM
    (fun i h1 h2 => ⟨(hcleanA i h1 h2).1, (hcleanA i h1 h2).2.1, (hcleanA i h1 h2).2.2.1⟩)
  set bFin := b2 ++ [.tok .valTok false, .sym .qRem] ++ List.replicate (m - 1) (.tok .uOne false)
  have hbFin_eq : bFin = rtEnvBody s₀ (qs ++ [(x, ⟨0, hm⟩)]) := by
    rw [rtEnvBody_snoc]; simp [bFin, b2, b0, rtQuantFrame, List.append_assoc]
  have hbFin : isCleanEnvBody bFin := by rw [hbFin_eq]; exact fun _ hg => rtEnvBody_mem hg
  have hs15 := rawEnv_scanEnd (hi := envEnd') (h := wSepPos + 3 + ((m - 1 : ℕ) : ℤ)) hbFin
    (by omega) (by omega) (by simp [envEnd', envEnd, bFin, b2]; omega)
    (fun i h1 h2 => (hcleanA i h1 h2).1)
  have hs16 := rawEnv_scanQ (wSepPos := wSepPos) (hi := envEnd')
    (h := hdrEndPos + 2 + (bFin.length : ℤ)) hbFin (by omega) (by omega)
    (by simp [bFin, b2]; omega) (le_refl _) (by simp [envEnd', envEnd, bFin, b2]; omega) hpQMark
    (fun i h1 h2 => (hcleanA i (by omega) h2).2.2.2 h1)
  have hs17 : (SymProg.scanR (symEq (.tok .tBody false))).Runs (rawEnvTape A hdrEndPos bFin) pQ
      (rawEnvTape A hdrEndPos bFin) (pQ + 1 + (x : ℤ)) lo envEnd' (x + 2) := by
    have hr := SymProg.runs_scanR (symEq (.tok .tBody false)) (rawEnvTape A hdrEndPos bFin) pQ
      (x + 1)
      (fun q hq => by
        cases q with
        | zero =>
          simp only [Nat.cast_zero, add_zero]
          rw [rawEnvTape_lt (show pQ ≤ hdrEndPos by omega)]
          cases hAq : A pQ with
          | sym s => simp
          | tok t c => rw [hAq] at hpQMark; simp [isQuantMark] at hpQMark
          | mBin b o => simp
        | succ q' =>
          rw [show pQ + ((q' + 1 : ℕ) : ℤ) = pQ + 1 + (q' : ℤ) by omega,
            rawEnvTape_lt (by omega), hxU q' (by omega)]; simp)
      (by rw [show pQ + ((x + 1 : ℕ) : ℤ) = pQ + 1 + (x : ℤ) by omega,
            rawEnvTape_lt (by omega), hBodyTok]; simp)
    rw [show pQ + ((x + 1 : ℕ) : ℤ) = pQ + 1 + (x : ℤ) by omega] at hr
    exact hr.mono_band (by omega) (by omega)
  have hs18 : (SymProg.move .left).Runs (rawEnvTape A hdrEndPos bFin) (pQ + 1 + (x : ℤ))
      (rawEnvTape A hdrEndPos bFin) (pQ + 1 + (x : ℤ) + 1) lo envEnd' 1 := by
    have hm' := SymProg.runs_move .left (rawEnvTape A hdrEndPos bFin) (pQ + 1 + (x : ℤ))
    simp only [KTMShift.delta_left] at hm'; exact hm'.mono_band (by omega) (by omega)
  have hrawFin : rawEnvTape A hdrEndPos bFin = rtEnvTape A hdrEndPos s₀ (qs ++ [(x, ⟨0, hm⟩)]) := by
    rw [hbFin_eq]; simp [rtEnvTape, rtEnvList, rawEnvTape]
  rw [hraw0, ← hrawFin]
  have hC : pushQuantPhaseC.Runs (rawEnvTape A hdrEndPos bFin)
      (wSepPos + 3 + ((m - 1 : ℕ) : ℤ)) (rawEnvTape A hdrEndPos bFin)
      (pQ + 1 + (x : ℤ) + 1) lo envEnd' _ := hs15.seq (hs16.seq (hs17.seq hs18))
  refine ⟨_, ?_, hA.seq (hB.seq hC)⟩
  have hmul1 : (x + m + 6) * (2 * D + 10) =
      x * (2 * D + 10) + m * (2 * D + 10) + 6 * (2 * D + 10) := by ring
  have hmul2 : x * (2 * D + 8) ≤ x * (2 * D + 10) := Nat.mul_le_mul_left x (by omega)
  have hmul3 : (m - 1) * (2 * D + 8) ≤ m * (2 * D + 10) := Nat.mul_le_mul (by omega) (by omega)
  have hd5 : (hdrEndPos + 2 + (bFin.length : ℤ) - (wSepPos + 3 + ((m - 1 : ℕ) : ℤ))).toNat ≤ D := by
    simp [D, envEnd', envEnd, bFin, b2]; omega
  have hd6 : (hdrEndPos + 2 + (bFin.length : ℤ) - pQ).toNat ≤ D := by
    simp [D, envEnd', envEnd, bFin, b2]; omega
  have hxD : x ≤ D := by simp [D, envEnd', envEnd]; omega
  simp [D] at hmul1 hmul2 hmul3 hd5 hd6 hxD ⊢; omega

theorem runs_stepQuantFrame {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {m x : ℕ} {a : Fin m}
    {s₀ qs : List (ℕ × Fin m)} :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ (qs ++ [(x, a)])).length : ℤ)
    let lo := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    if hlt : a.val + 1 < m then
      ∃ t ≤ m + 6,
        stepQuantFrame.Runs (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) envEnd
          (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, ⟨a.val + 1, hlt⟩)]))
          (lo + 1 + (x : ℤ) + 1 + ((a.val + 1 : ℕ) : ℤ)) lo envEnd t
    else
      ∃ t ≤ m + 6,
        stepQuantFrame.Runs (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) envEnd
          (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) envEnd lo envEnd t := by
  dsimp only
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ (qs ++ [(x, a)])).length : ℤ)
  set lo := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ); set base := (rtEnvBody s₀ qs).length
  have haLt : a.val < m := a.isLt
  have hlenTot : (rtEnvBody s₀ (qs ++ [(x, a)])).length = base + (x + m + 2) := by
    rw [rtEnvBody_snoc, List.length_append, rtQuantFrame_length]
  set qOff := 1 + x + 1 + a.val; set r := m - 1 - a.val
  have hgetF (k : ℕ) (hk : k < x + m + 2) (a' : Fin m) :
      rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a')]) (lo + (k : ℤ)) =
        (rtQuantFrame x a')[k]'(by rw [rtQuantFrame_length]; exact hk) := by
    have hlt' : base + k < (rtEnvBody s₀ (qs ++ [(x, a')])).length := by
      rw [rtEnvBody_snoc, List.length_append, rtQuantFrame_length]; omega
    rw [show lo + (k : ℤ) = hdrEndPos + 2 + ((base + k : ℕ) : ℤ) by simp [lo, base]; omega,
      rtEnvTape_body A hdrEndPos s₀ (qs ++ [(x, a')]) hlt']
    simp only [rtEnvBody_snoc]; rw [List.getElem_append_right (by omega)]; simp [base]
  have hqRem_at (a' : Fin m) :
      (rtQuantFrame x a')[1 + x + 1 + a'.val]'(
          by rw [rtQuantFrame_length]; have := a'.isLt; omega) = .sym .qRem := by
    rw [rtQuantFrame_getElem x a' (1 + x + 1 + a'.val) (by have := a'.isLt; omega)]
    simp only [show 1 + x + 1 + a'.val ≠ 0 by omega, show ¬ (1 + x + 1 + a'.val ≤ x) by omega,
      show 1 + x + 1 + a'.val ≠ x + 1 by omega,
      show ¬ (1 + x + 1 + a'.val ≤ x + 1 + a'.val) by omega, ↓reduceIte]
    simp [show 1 + x + 1 + a'.val = x + 2 + a'.val by omega]
  have htail_at (a' : Fin m) (j : ℕ) (hj : j < m - 1 - a'.val) :
      (rtQuantFrame x a')[1 + x + 1 + a'.val + 1 + j]'(by
          rw [rtQuantFrame_length]; have := a'.isLt; omega) = .tok .uOne false := by
    rw [rtQuantFrame_getElem x a' (1 + x + 1 + a'.val + 1 + j) (by have := a'.isLt; omega)]
    simp [show ¬ (1 + x + 1 + a'.val + 1 + j ≤ x) by omega,
      show 1 + x + 1 + a'.val + 1 + j ≠ x + 1 by omega,
      show ¬ (1 + x + 1 + a'.val + 1 + j ≤ x + 1 + a'.val) by omega,
      show 1 + x + 1 + a'.val + 1 + j ≠ x + 2 + a'.val by omega]
  set pQ := lo + (qOff : ℤ)
  have hpQ_le : pQ + 1 ≤ envEnd := by simp [pQ, qOff, envEnd, hlenTot, lo, base]; omega
  have hpQ_ge : lo ≤ pQ := by simp [pQ]
  have hdQ : envEnd - ((r + 1 : ℕ) : ℤ) = pQ := by
    simp [envEnd, hlenTot, lo, base, pQ, qOff, r]; omega
  have hs1 : (SymProg.scanL (symEq (.sym .qRem))).Runs (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)]))
      envEnd (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) pQ lo envEnd (r + 2) := by
    have hr := SymProg.runs_scanL (symEq (.sym .qRem)) (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)]))
      envEnd (r + 1)
      (fun q hq => by
        cases q with
        | zero => simp only [Nat.cast_zero, sub_zero, envEnd, rtEnvTape_end]; simp
        | succ q' =>
          set j := r - 1 - q'
          rw [show envEnd - ((q' + 1 : ℕ) : ℤ) = lo + ((qOff + 1 + j : ℕ) : ℤ) by
              simp [envEnd, hlenTot, lo, base, qOff, r, j]; omega,
            hgetF (qOff + 1 + j) (by simp [qOff, r, j]; omega) a, htail_at a j (by simp [j]; omega)]
          simp)
      (by rw [hdQ, hgetF qOff (by simp [qOff]; omega) a, hqRem_at a]; simp)
    rw [hdQ] at hr; exact hr.mono_band (by omega) (by omega)
  have hs2 : (SymProg.move .left).Runs (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) pQ
      (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) (pQ + 1) lo envEnd 1 := by
    have hm := SymProg.runs_move .left (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) pQ
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  split_ifs with hlt
  · have hcellU : rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)]) (pQ + 1) = .tok .uOne false := by
      rw [show pQ + 1 = lo + ((qOff + 1 + 0 : ℕ) : ℤ) by simp [pQ]; omega,
        hgetF (qOff + 1 + 0) (by simp [qOff]; omega) a, htail_at a 0 (by omega)]
    have ha1 : (SymProg.move .right).Runs (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) (pQ + 1)
        (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) pQ lo envEnd 1 := by
      have hm := SymProg.runs_move .right (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) (pQ + 1)
      simp only [KTMShift.delta_right, show pQ + 1 + -1 = pQ by omega] at hm
      exact hm.mono_band (by omega) (by omega)
    set T1 := Function.update (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) pQ (.tok .uOne false)
    have ha2 : (SymProg.write (.tok .uOne false) .left).Runs
        (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) pQ T1 (pQ + 1) lo envEnd 1 := by
      have hw := SymProg.runs_write (.tok .uOne false) .left
        (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) pQ
      simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
    have hT2eq : Function.update T1 (pQ + 1) (.sym .qRem) =
        rtEnvTape A hdrEndPos s₀ (qs ++ [(x, ⟨a.val + 1, hlt⟩)]) := by
      funext i; dsimp only [T1]
      by_cases h1 : i = pQ + 1
      · subst h1; rw [Function.update_self,
          show pQ + 1 = lo + ((1 + x + 1 + (a.val + 1) : ℕ) : ℤ) by simp [pQ, qOff]; omega,
          hgetF (1 + x + 1 + (a.val + 1)) (by omega) ⟨a.val + 1, hlt⟩,
          hqRem_at ⟨a.val + 1, hlt⟩]
      · rw [Function.update_of_ne h1]
        by_cases h2 : i = pQ
        · subst h2; rw [Function.update_self, hgetF qOff (by simp [qOff]; omega) ⟨a.val + 1, hlt⟩,
            rtQuantFrame_getElem x ⟨a.val + 1, hlt⟩ qOff (by simp [qOff]; omega)]
          simp [qOff, show ¬ (1 + x + 1 + a.val ≤ x) by omega,
            show 1 + x + 1 + a.val ≠ x + 1 by omega,
            show 1 + x + 1 + a.val ≤ x + 1 + (a.val + 1) by omega]
        · rw [Function.update_of_ne h2]
          by_cases hlo : i < lo
          · by_cases hltH : i ≤ hdrEndPos
            · rw [rtEnvTape_lt _ _ _ _ hltH, rtEnvTape_lt _ _ _ _ hltH]
            · by_cases hS : i = hdrEndPos + 1
              · subst hS; rw [rtEnvTape_start, rtEnvTape_start]
              · set u := (i - (hdrEndPos + 2)).toNat
                have hu : u < base := by simp [lo] at hlo; omega
                rw [show i = hdrEndPos + 2 + (u : ℤ) by omega,
                  rtEnvTape_body _ _ _ _ (by rw [hlenTot]; omega),
                  rtEnvTape_body _ _ _ _ (by
                    rw [rtEnvBody_snoc, List.length_append, rtQuantFrame_length]; omega)]
                simp only [rtEnvBody_snoc, List.getElem_append_left hu]
          · by_cases hltE : i < envEnd
            · set u := (i - lo).toNat
              have hu : u < x + m + 2 := by simp [envEnd, hlenTot, base] at hltE; omega
              have hne1 : u ≠ 1 + x + 1 + a.val := by intro hc; apply h2; simp [pQ, qOff]; omega
              have hne2 : u ≠ 1 + x + 1 + (a.val + 1) := by
                intro hc; apply h1; simp [pQ, qOff]; omega
              rw [show i = lo + (u : ℤ) by omega, hgetF u hu a, hgetF u hu ⟨a.val + 1, hlt⟩,
                rtQuantFrame_getElem x a u hu, rtQuantFrame_getElem x ⟨a.val + 1, hlt⟩ u hu]
              dsimp only; split_ifs <;> first | rfl | omega
            · have hlen2 : (rtEnvBody s₀ (qs ++ [(x, ⟨a.val + 1, hlt⟩)])).length =
                  (rtEnvBody s₀ (qs ++ [(x, a)])).length := by
                simp [rtEnvBody_snoc, rtQuantFrame_length]
              by_cases hEqE : i = envEnd
              · subst hEqE
                have hE2 := rtEnvTape_end A hdrEndPos s₀ (qs ++ [(x, ⟨a.val + 1, hlt⟩)])
                rw [hlen2] at hE2; rw [rtEnvTape_end A hdrEndPos s₀ (qs ++ [(x, a)]), hE2]
              · have hgtE : hdrEndPos + 2 + ((rtEnvBody s₀ (qs ++ [(x, a)])).length : ℤ) < i := by
                  simp [envEnd] at hltE hEqE; omega
                rw [rtEnvTape_gt _ _ _ _ hgtE, rtEnvTape_gt _ _ _ _ (by rw [hlen2]; exact hgtE)]
    have ha3 : (SymProg.write (.sym .qRem) .stay).Runs T1 (pQ + 1)
        (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, ⟨a.val + 1, hlt⟩)])) (pQ + 1) lo envEnd 1 := by
      have hw := SymProg.runs_write (.sym .qRem) .stay T1 (pQ + 1)
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hT2eq] at hw
      exact hw.mono_band (by omega) (by omega)
    have hI := SymProg.runs_ite_true (symEq (.tok .uOne false)) _ SymProg.nop
      (by rw [hcellU]; simp) (ha1.seq (ha2.seq ha3))
    rw [show lo + 1 + (x : ℤ) + 1 + ((a.val + 1 : ℕ) : ℤ) = pQ + 1 by simp [pQ, qOff]; omega]
    exact ⟨_, by simp [r]; omega, hs1.seq (hs2.seq (hI.mono_band (by omega) (by omega)))⟩
  · have hpQ1 : pQ + 1 = envEnd := by simp [pQ, qOff, envEnd, hlenTot, lo, base]; omega
    have hcellE : rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)]) (pQ + 1) = .sym .envEnd := by
      rw [hpQ1]; exact rtEnvTape_end A hdrEndPos s₀ (qs ++ [(x, a)])
    have hI := SymProg.runs_ite_false (symEq (.tok .uOne false))
      ((SymProg.move .right).seq <|
       (SymProg.write (.tok .uOne false) .left).seq <|
       SymProg.write (.sym .qRem) .stay)
      SymProg.nop (by rw [hcellE]; simp)
      (SymProg.runs_nop (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) (pQ + 1))
    rw [hpQ1] at hs2 hI
    exact ⟨_, by simp [r]; omega, hs1.seq (hs2.seq (hI.mono_band (by omega) (by omega)))⟩

/-- Verification of `popQuantFrame`: erases the rightmost quantifier frame `(x, a)` and restores
`rtEnvTape A hdrEndPos s₀ qs` with head at the new `.envEnd`. -/
theorem runs_popQuantFrame {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {m x : ℕ} {a : Fin m}
    {s₀ qs : List (ℕ × Fin m)}
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ (qs ++ [(x, a)])).length : ℤ)
    let envEnd' := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    ∃ t ≤ 2 * (x + m + 3) + 2,
      popQuantFrame.Runs (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) envEnd
        (rtEnvTape A hdrEndPos s₀ qs) envEnd' envEnd' envEnd t := by
  dsimp only
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ (qs ++ [(x, a)])).length : ℤ)
  set envEnd' := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set base := (rtEnvBody s₀ qs).length
  have haLt : a.val < m := a.isLt
  have hlenTot : (rtEnvBody s₀ (qs ++ [(x, a)])).length = base + (x + m + 2) := by
    rw [rtEnvBody_snoc, List.length_append, rtQuantFrame_length]
  have hgetF (k : ℕ) (hk : k < x + m + 2) :
      rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)]) (envEnd' + (k : ℤ)) =
        (rtQuantFrame x a)[k]'(by rw [rtQuantFrame_length]; exact hk) := by
    have hlt' : base + k < (rtEnvBody s₀ (qs ++ [(x, a)])).length := by rw [hlenTot]; omega
    rw [show envEnd' + (k : ℤ) = hdrEndPos + 2 + ((base + k : ℕ) : ℤ) by
          simp [envEnd', base]; omega, rtEnvTape_body A hdrEndPos s₀ (qs ++ [(x, a)]) hlt']
    simp only [rtEnvBody_snoc]; rw [List.getElem_append_right (by omega)]; simp [base]
  have hframeNoBind (k : ℕ) (hk0 : 0 < k) (hk : k < x + m + 2) :
      (rtQuantFrame x a)[k]'(by rw [rtQuantFrame_length]; exact hk) ≠ .tok .bindTok false := by
    rw [rtQuantFrame_getElem x a k hk]; simp only [show k ≠ 0 by omega, ↓reduceIte]
    split_ifs <;> simp
  have hdE : envEnd - ((x + m + 2 : ℕ) : ℤ) = envEnd' := by
    simp [envEnd, hlenTot, envEnd', base]; omega
  have hErase := runs_symEraseL (symEq (.tok .bindTok false))
    (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) envEnd (x + m + 2)
    (fun q hq => by
      cases q with
      | zero => simp only [Nat.cast_zero, sub_zero, envEnd, rtEnvTape_end]; simp
      | succ q' =>
        set k := x + m + 2 - (q' + 1)
        rw [show envEnd - ((q' + 1 : ℕ) : ℤ) = envEnd' + (k : ℤ) by
              simp [envEnd, hlenTot, envEnd', base, k]; omega,
          hgetF k (by simp [k]; omega)]
        exact symEq_of_ne (hframeNoBind k (by simp [k]; omega) (by simp [k]; omega)))
    (by
      rw [hdE, show envEnd' = envEnd' + ((0 : ℕ) : ℤ) by omega, hgetF 0 (by omega)]
      simp [rtQuantFrame])
  rw [hdE] at hErase
  set T1 := tapePatch (rtEnvTape A hdrEndPos s₀ (qs ++ [(x, a)])) (envEnd' + 1)
    (List.replicate (x + m + 2) MCAlpha.blank)
  have hT1eq : Function.update T1 envEnd' (.sym .envEnd) = rtEnvTape A hdrEndPos s₀ qs := by
    funext i; dsimp only [T1]
    by_cases h1 : i = envEnd'
    · subst h1; rw [Function.update_self, rtEnvTape_end]
    · rw [Function.update_of_ne h1]
      by_cases hlt1 : i < envEnd'
      · rw [tapePatch_apply_of_lt _ _ _ (by omega)]
        by_cases hH : i ≤ hdrEndPos
        · rw [rtEnvTape_lt _ _ _ _ hH, rtEnvTape_lt _ _ _ _ hH]
        · by_cases hS : i = hdrEndPos + 1
          · subst hS; rw [rtEnvTape_start, rtEnvTape_start]
          · set u := (i - (hdrEndPos + 2)).toNat
            have hu : u < base := by simp [envEnd'] at hlt1; omega
            rw [show i = hdrEndPos + 2 + (u : ℤ) by omega,
              rtEnvTape_body _ _ _ _ (by rw [hlenTot]; omega), rtEnvTape_body _ _ _ _ hu]
            simp only [rtEnvBody_snoc, List.getElem_append_left hu]
      · by_cases hle2 : i ≤ envEnd
        · rw [show i = envEnd' + 1 + ((i - (envEnd' + 1)).toNat : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp [envEnd, hlenTot, base] at hle2 ⊢; omega),
            List.getElem_replicate, rtEnvTape_gt _ _ _ _ (by simp [envEnd'] at hlt1 h1 ⊢; omega),
            hbl _ (by simp [envEnd'] at hlt1 ⊢; omega)]
        · rw [tapePatch_apply_of_ge _ _ _ (by simp [envEnd, hlenTot, base] at hle2 ⊢; omega),
            rtEnvTape_gt _ _ _ _ (by simp [envEnd] at hle2; omega),
            rtEnvTape_gt _ _ _ _ (by simp [envEnd, hlenTot, base] at hle2 ⊢; omega)]
  have hw := SymProg.runs_write (.sym .envEnd) .stay T1 envEnd'
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hT1eq] at hw
  exact ⟨_, by omega, hErase.seq (hw.mono_band (le_refl _) (by omega))⟩

end Papers.arxiv_2502_12939

