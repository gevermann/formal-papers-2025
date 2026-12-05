module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.OracleCatalyticFreeSliceDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal `PSPACE`-in-Freed-Catalytic-Slice Stage Compiler (Correctness)

Proves `pspaceInFreeSlice_stageTM`: compiles any polynomial-space `MultiTapeTM` into an
oracle-free `CatalyticTM` stage simulating `tm` inside `[pFree.eval |x|, catLen)` in compressed
mode (`u = true :: _`) and copying `u.tail` untouched in bypass mode (`u = false :: uRest`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

section FreeSliceMachine

section Correctness

/-- Uniform size bound on `encFreeSliceSt s` when all registers are bounded by `B`. -/
private theorem length_encFreeSliceSt_le (s : FreeSliceSt) {k B : ℕ}
    (hph : s.1.1 ≤ 11) (hx : s.1.2.1 ≤ B) (hq : s.1.2.2.1 ≤ B) (hin : s.1.2.2.2 ≤ B)
    (hwLen : s.2.1.1.length ≤ k) (hwEl : ∀ v ∈ s.2.1.1, v ≤ B)
    (hi : s.2.1.2.1 ≤ B) (hr : s.2.1.2.2.1 ≤ B) (hp : s.2.1.2.2.2 ≤ B) :
    (encFreeSliceSt s).length ≤ (120 + 24 * k) * (Nat.log2 B + 1) + 200 := by
  have hnb : ∀ v, v ≤ B → (encNat v).length ≤ Nat.log2 B + 1 := fun v hv => by
    rw [encNat_apply, Nat.size_eq_bits_len]
    refine Nat.size_le.mpr ?_
    have hlt : B < 2 ^ (Nat.log2 B + 1) := by
      by_cases h0 : B = 0
      · simp [h0]
      · exact Nat.lt_log2_self
    omega
  have hlist : (encList encNat s.2.1.1).length ≤ k * (2 * (Nat.log2 B + 1) + 1) + 1 := by
    rw [length_encList]
    have hsum : ∀ l : List ℕ, (∀ v ∈ l, v ≤ B) →
        (l.map fun v => 2 * (encNat v).length + 1).sum ≤
          l.length * (2 * (Nat.log2 B + 1) + 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha := hnb a (hl a (by simp))
        have ht := ih (fun v hv => hl v (by simp [hv]))
        rw [Nat.add_mul, one_mul]; omega
    exact ((hsum s.2.1.1 hwEl).trans (Nat.mul_le_mul_right _ hwLen)).trans (Nat.le_succ _)
  have hph_l : (encNat s.1.1).length ≤ 4 := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr (by omega)
  have hx_l := hnb _ hx
  have hq_l := hnb _ hq
  have hin_l := hnb _ hin
  have hi_l := hnb _ hi
  have hr_l := hnb _ hr
  have hp_l := hnb _ hp
  have hopt_l : (encOption encBool s.2.2.2).length ≤ 2 := by cases s.2.2.2 <;> simp [encOption]
  rw [encFreeSliceSt_apply]
  simp only [length_encPair, encBool_apply, List.length_singleton]
  nlinarith

/-- Projection-free wrapper around `length_encFreeSliceSt_le`. -/
private theorem length_encFreeSliceSt_mk {k B : ℕ}
    {ph x q inP i r p : ℕ} {w : List ℕ} {cb : Bool} {isym : Option Bool}
    (hph : ph ≤ 11) (hx : x ≤ B) (hq : q ≤ B) (hin : inP ≤ B)
    (hwLen : w.length ≤ k) (hwEl : ∀ v ∈ w, v ≤ B)
    (hi : i ≤ B) (hr : r ≤ B) (hp : p ≤ B) :
    (encFreeSliceSt ((ph, x, q, inP), (w, i, r, p), (cb, isym))).length ≤
      (120 + 24 * k) * (Nat.log2 B + 1) + 200 :=
  length_encFreeSliceSt_le _ hph hx hq hin hwLen hwEl hi hr hp

/-- Polynomial register-value upper bound for `freeSliceMachine`. -/
private noncomputable def fsPReg (k nQ : ℕ) (pFree pS : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C (nQ + 3 ^ k + 2 * k + 12) + Polynomial.X +
    Polynomial.C (4 * k + 4) * (pS + Polynomial.C 1) + pFree

private theorem fsPReg_eval (k nQ : ℕ) (pFree pS : Polynomial ℕ) (m : ℕ) :
    (fsPReg k nQ pFree pS).eval m =
      nQ + 3 ^ k + 2 * k + 12 + m + (4 * k + 4) * (pS.eval m + 1) + pFree.eval m := by
  simp [fsPReg]

private theorem fsPReg_ge (k nQ : ℕ) (pFree pS : Polynomial ℕ) (m : ℕ) :
    nQ ≤ (fsPReg k nQ pFree pS).eval m ∧
    3 ^ k ≤ (fsPReg k nQ pFree pS).eval m ∧
    2 * k + 12 ≤ (fsPReg k nQ pFree pS).eval m ∧
    m ≤ (fsPReg k nQ pFree pS).eval m ∧
    (4 * k + 4) * (pS.eval m + 1) ≤ (fsPReg k nQ pFree pS).eval m ∧
    pFree.eval m ≤ (fsPReg k nQ pFree pS).eval m := by
  rw [fsPReg_eval]
  set t0 := nQ + 3 ^ k + 2 * k + 12 + m + (4 * k + 4) * (pS.eval m + 1)
  have ht0 : t0 ≤ t0 + pFree.eval m := Nat.le_add_right _ _
  have h5 : (4 * k + 4) * (pS.eval m + 1) ≤ t0 := Nat.le_add_left _ _
  set t1 := nQ + 3 ^ k + 2 * k + 12 + m
  have ht1 : t1 ≤ t0 := Nat.le_add_right _ _
  have h4 : m ≤ t1 := Nat.le_add_left _ _
  set t2 := nQ + 3 ^ k + 2 * k + 12
  have ht2 : t2 ≤ t1 := Nat.le_add_right _ _
  have h3 : 2 * k + 12 ≤ t2 := by dsimp [t2]; rw [Nat.add_assoc]; exact Nat.le_add_left _ _
  have h2 : 3 ^ k ≤ t2 :=
    (Nat.le_add_left _ nQ).trans ((Nat.le_add_right _ (2 * k)).trans (Nat.le_add_right _ 12))
  have h1 : nQ ≤ t2 :=
    (Nat.le_add_right _ (3 ^ k)).trans ((Nat.le_add_right _ (2 * k)).trans (Nat.le_add_right _ 12))
  exact ⟨h1.trans (ht2.trans (ht1.trans ht0)), h2.trans (ht2.trans (ht1.trans ht0)),
    h3.trans (ht2.trans (ht1.trans ht0)), h4.trans (ht1.trans ht0),
    h5.trans ht0, Nat.le_add_left _ _⟩

private theorem eval_poly_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add ihp ihq
  | monomial d c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab d)

private theorem exists_log2_poly_le (p : Polynomial ℕ) :
    ∃ d : ℕ, ∀ m : ℕ, Nat.log2 (p.eval m) + 1 ≤ d * (Nat.log2 m + 1) := by
  obtain ⟨cP, dP, hP⟩ : ∃ c d : ℕ, ∀ m, p.eval m ≤ c * (m + 1) ^ d := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      obtain ⟨c1, d1, h1⟩ := ihp; obtain ⟨c2, d2, h2⟩ := ihq
      refine ⟨c1 + c2, max d1 d2, fun m => ?_⟩
      simp only [Polynomial.eval_add]
      have h1' : p.eval m ≤ c1 * (m + 1) ^ max d1 d2 :=
        (h1 m).trans (Nat.mul_le_mul_left c1
          (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left _ _)))
      have h2' : q.eval m ≤ c2 * (m + 1) ^ max d1 d2 :=
        (h2 m).trans (Nat.mul_le_mul_left c2
          (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_right _ _)))
      rw [Nat.add_mul]; omega
    | monomial d c =>
      refine ⟨c, d, fun m => ?_⟩
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_succ m) d)
  refine ⟨Nat.log2 (cP + 1) + 2 * dP + 4, fun m => ?_⟩
  have hm_pow : m + 1 ≤ 2 ^ (Nat.log2 m + 1) := by
    by_cases hm : m = 0
    · simp [hm]
    · exact Nat.lt_log2_self
  have hc_pow : cP ≤ 2 ^ (Nat.log2 (cP + 1) + 1) := by
    have : cP + 1 < 2 ^ (Nat.log2 (cP + 1) + 1) := Nat.lt_log2_self
    omega
  have hlt : p.eval m < 2 ^ ((Nat.log2 (cP + 1) + 2 * dP + 3) * (Nat.log2 m + 1)) := by
    calc p.eval m ≤ cP * (m + 1) ^ dP := hP m
      _ ≤ 2 ^ (Nat.log2 (cP + 1) + 1) * (2 ^ (Nat.log2 m + 1)) ^ dP :=
          Nat.mul_le_mul hc_pow (Nat.pow_le_pow_left hm_pow dP)
      _ = 2 ^ (Nat.log2 (cP + 1) + 1 + (Nat.log2 m + 1) * dP) := by rw [← pow_mul, ← pow_add]
      _ < 2 ^ ((Nat.log2 (cP + 1) + 2 * dP + 3) * (Nat.log2 m + 1)) :=
          Nat.pow_lt_pow_right (by decide) (by nlinarith)
  have hlog_le : Nat.log2 (p.eval m) <
      (Nat.log2 (cP + 1) + 2 * dP + 3) * (Nat.log2 m + 1) := by
    by_cases hz : p.eval m = 0
    · simp [hz]
    · exact (Nat.log2_lt hz).mpr hlt
  nlinarith

/-- Arithmetic helper: each 2-bit work-tape cell `(i, p)` fits inside `[freeStart, catLen)`. -/
private lemma fs_addr_lt {k W freeStart catLen i p : ℕ}
    (hslice : freeStart + 2 * k * W ≤ catLen) (hi : i < k) (hp : p < W) :
    freeStart + 2 * (i * W + p) + 1 < catLen := by
  have h1 : (i + 1) * W ≤ k * W := Nat.mul_le_mul_right W hi
  have h2 : i * W + p < k * W := by nlinarith
  have h3 : 2 * (i * W + p) + 1 < 2 * k * W := by nlinarith
  omega

/-- Injectivity of row-major cell indexing `i * W + p` for `p, q < W`. -/
private lemma fs_pair_inj {W i m p q : ℕ} (hp : p < W) (hq : q < W)
    (h : i * W + p = m * W + q) : i = m ∧ p = q := by
  have hi : i = m := by
    rcases lt_trichotomy i m with hlt | heq | hgt
    · have : (i + 1) * W ≤ m * W := Nat.mul_le_mul_right W hlt
      nlinarith
    · exact heq
    · have : (m + 1) * W ≤ i * W := Nat.mul_le_mul_right W hgt
      nlinarith
  exact ⟨hi, by rw [hi] at h; omega⟩

/-- Tape-matching invariant between `MultiTapeTM` configuration `cfg` and catalytic tape `τ` on
the contiguous slice `[freeStart, freeStart + 2 * k * W)`. -/
private def FsTapeMatch {k : ℕ} {Q : Type*} {inp : List Bool} {catLen : ℕ}
    (freeStart S : ℕ) (hslice : freeStart + 2 * k * (2 * S + 1) ≤ catLen)
    (cfg : Turing.Cfg k Bool Q inp) (τ : Fin catLen → Bool) : Prop :=
  let W := 2 * S + 1
  ∀ (i : Fin k) (p : Fin W),
    let pos0 := freeStart + 2 * (i.val * W + p.val)
    have h1 : pos0 + 1 < catLen := fs_addr_lt hslice i.isLt p.isLt
    have h0 : pos0 < catLen := by omega
    let b0 := τ ⟨pos0, h0⟩
    let b1 := τ ⟨pos0 + 1, h1⟩
    cfg.workTapes i ((p.val : ℤ) - (S : ℤ)) = if b0 then some b1 else none

/-- Phase 0 scan: advances across `frame x` in `x.length` steps. -/
private theorem fs_phase0 {k nQ : ℕ} (hnQ : 0 < nQ) (qInit : ℕ) (tbl : FsTable k nQ)
    (pFree pS : Polynomial ℕ) (x u : List Bool) {catLen : ℕ} (τ : Fin catLen → Bool)
    (r : ℕ) (hr : r ≤ x.length) :
    (freeSliceMachine hnQ qInit tbl pFree pS).run ∅ (encPair encBits encBits (x, u)) τ r =
      ⟨((0, r, qInit, 0), ([], 0, 0, 1), (false, none)), τ, [], []⟩ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [CatalyticOracleQueryMachine.run_succ, ih (by omega)]
    dsimp only [CatalyticOracleQueryMachine.step_eq]
    simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
      Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, execCatOpSem_eq,
      encPair_apply, encBits_apply]
    have hlt : 2 * r < (frame x ++ u).length := by simp [length_frame]; omega
    rw [List.getElem?_eq_getElem hlt, frame_append_getElem_even x u r (by omega)]
    simp

/-- End of Phase 0: reads the terminator `false` at `2 * x.length` and enters Phase 1. -/
private theorem fs_phase0_end {k nQ : ℕ} (hnQ : 0 < nQ) (qInit : ℕ) (tbl : FsTable k nQ)
    (pFree pS : Polynomial ℕ) (x u : List Bool) {catLen : ℕ} (τ : Fin catLen → Bool) :
    (freeSliceMachine hnQ qInit tbl pFree pS).run ∅ (encPair encBits encBits (x, u)) τ
        (x.length + 1) =
      ⟨((1, x.length, qInit, 0), ([], 0, 0, 1), (false, none)), τ, [], []⟩ := by
  rw [CatalyticOracleQueryMachine.run_succ, fs_phase0 hnQ qInit tbl pFree pS x u τ x.length le_rfl]
  dsimp only [CatalyticOracleQueryMachine.step_eq]
  simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
    Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, execCatOpSem_eq,
    encPair_apply, encBits_apply]
  have hlt : 2 * x.length < (frame x ++ u).length := by simp [length_frame]; omega
  rw [List.getElem?_eq_getElem hlt, frame_append_getElem_end x u]
  simp

/-- Complete bypass-mode trace (`u = false :: uRest`) of `freeSliceMachine`. -/
private theorem fs_bypass_trace {k nQ : ℕ} (hnQ : 0 < nQ) (qInit : ℕ) (hqInit : qInit ≤ nQ)
    (tbl : FsTable k nQ) (pFree pS : Polynomial ℕ) (dReg : ℕ)
    (hdReg : ∀ m, Nat.log2 ((fsPReg k nQ pFree pS).eval m) + 1 ≤ dReg * (Nat.log2 m + 1))
    (x uRest : List Bool) {catLen : ℕ} (τ : Fin catLen → Bool) :
    let QM := freeSliceMachine hnQ qInit tbl pFree pS
    let inp := encPair encBits encBits (x, false :: uRest)
    let T := x.length + 2 + 2 * uRest.length + 1
    let cS_qm := (120 + 24 * k) * dReg + 200
    QM.halted (QM.run ∅ inp τ T).state = true ∧
    (∀ r < T, QM.halted (QM.run ∅ inp τ r).state = false) ∧
    (QM.run ∅ inp τ T).output = uRest ∧
    (QM.run ∅ inp τ T).catTape = τ ∧
    (∀ r ≤ T, (encFreeSliceSt (QM.run ∅ inp τ r).state).length ≤
      cS_qm * (Nat.log2 inp.length + 1)) := by
  intro QM inp T cS_qm
  set B := (fsPReg k nQ pFree pS).eval inp.length
  obtain ⟨hB_nQ, _, hB_2k12, hB_inp, _, _⟩ := fsPReg_ge k nQ pFree pS inp.length
  have hlen_inp : inp.length = 2 * x.length + 1 + (uRest.length + 1) := by
    simp [inp, length_frame]
  have hB_x : x.length ≤ B := by omega
  have hB_u : uRest.length ≤ B := by omega
  have hB_q : qInit ≤ B := hqInit.trans hB_nQ
  have hB_1 : 1 ≤ B := by omega
  have hdl := hdReg inp.length
  have hmk : ∀ ph vx vq vi vp cb isym,
      ph ≤ 11 → vx ≤ B → vq ≤ B → vi ≤ B → vp ≤ B →
      (encFreeSliceSt ((ph, vx, vq, 0), ([], vi, 0, vp), (cb, isym))).length ≤
        cS_qm * (Nat.log2 inp.length + 1) := by
    intro ph vx vq vi vp cb isym hph hvx hvq hvi hvp
    have hle := length_encFreeSliceSt_mk (k := k) (B := B) (w := []) (cb := cb) (isym := isym)
      hph hvx hvq (Nat.zero_le B) (by simp) (by simp) hvi (Nat.zero_le B) hvp
    dsimp only [cS_qm]; nlinarith
  have h1 : QM.run ∅ inp τ (x.length + 2) =
      ⟨((9, x.length, qInit, 0), ([], 0, 0, 1), (false, none)), τ, [], []⟩ := by
    rw [show x.length + 2 = (x.length + 1) + 1 by omega, QM.run_succ,
      fs_phase0_end hnQ qInit tbl pFree pS]
    unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
    simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
      Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, execCatOpSem_eq, inp,
      encPair_apply, encBits_apply]
    have heq : (frame x ++ false :: uRest)[2 * x.length + 1]? = some false := by simp
    rw [heq]; simp
  have hcopy : ∀ j ≤ uRest.length,
      QM.run ∅ inp τ (x.length + 2 + 2 * j) =
        ⟨((9, x.length, qInit, 0), ([], j, 0, 1), (false, none)), τ, [], uRest.take j⟩ ∧
      (∀ r < 2 * j,
        QM.halted (QM.run ∅ inp τ (x.length + 2 + r)).state = false ∧
        (encFreeSliceSt (QM.run ∅ inp τ (x.length + 2 + r)).state).length ≤
          cS_qm * (Nat.log2 inp.length + 1)) := by
    intro j hj
    induction j with
    | zero => exact ⟨by simpa using h1, fun r hr => by omega⟩
    | succ j ih =>
      obtain ⟨hcur, hpre⟩ := ih (by omega)
      have hstepA : QM.run ∅ inp τ (x.length + 2 + 2 * j + 1) =
          ⟨((11, x.length, qInit, 0), ([], j, 0, 1), (uRest[j]'(by omega), none)),
            τ, [], uRest.take j⟩ := by
        rw [QM.run_succ, hcur]
        unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
        simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
          Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, execCatOpSem_eq,
          inp, encPair_apply, encBits_apply]
        have heq : (frame x ++ false :: uRest)[2 * x.length + 2 + j]? =
            some (uRest[j]'(by omega)) := by
          have := frame_append_getElem_after x (false :: uRest) (j + 1)
          simpa [show 2 * x.length + 1 + (j + 1) = 2 * x.length + 2 + j by omega,
            List.getElem?_eq_getElem (by omega : j < uRest.length)] using this
        rw [heq]
      have hstepB : QM.run ∅ inp τ (x.length + 2 + 2 * (j + 1)) =
          ⟨((9, x.length, qInit, 0), ([], j + 1, 0, 1), (false, none)),
            τ, [], uRest.take (j + 1)⟩ := by
        rw [show x.length + 2 + 2 * (j + 1) = (x.length + 2 + 2 * j + 1) + 1 by omega,
          QM.run_succ, hstepA]
        unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
        simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
          Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, execCatOpSem_eq]
        rw [← List.take_succ_eq_append_getElem (by omega : j < uRest.length)]
      refine ⟨hstepB, fun r hr => ?_⟩
      by_cases hr2 : r < 2 * j
      · exact hpre r hr2
      · rcases (show r = 2 * j ∨ r = 2 * j + 1 by omega) with rfl | rfl
        · rw [hcur]
          exact ⟨rfl, hmk 9 x.length qInit j 1 false none (by decide) hB_x hB_q (by omega) hB_1⟩
        · rw [show x.length + 2 + (2 * j + 1) = x.length + 2 + 2 * j + 1 by omega, hstepA]
          exact ⟨rfl, hmk 11 x.length qInit j 1 (uRest[j]'(by omega)) none (by decide) hB_x hB_q
            (by omega) hB_1⟩
  have hfin : QM.run ∅ inp τ T =
      ⟨((10, x.length, qInit, 0), ([], uRest.length, 0, 1), (false, none)), τ, [], uRest⟩ := by
    rw [show T = (x.length + 2 + 2 * uRest.length) + 1 by rfl, QM.run_succ,
      (hcopy uRest.length le_rfl).1]
    unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
    simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
      Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, execCatOpSem_eq, inp,
      encPair_apply, encBits_apply]
    have heq : (frame x ++ false :: uRest)[2 * x.length + 2 + uRest.length]? = none :=
      List.getElem?_eq_none (by simp [length_frame]; omega)
    rw [heq]; simp
  refine ⟨by rw [hfin]; rfl, ?_, by rw [hfin], by rw [hfin], ?_⟩
  · intro r hr
    by_cases h0 : r ≤ x.length
    · rw [fs_phase0 hnQ qInit tbl pFree pS x (false :: uRest) τ r h0]; rfl
    · by_cases h1r : r = x.length + 1
      · rw [h1r, fs_phase0_end hnQ qInit tbl pFree pS]; rfl
      · by_cases h2r : r < x.length + 2 + 2 * uRest.length
        · have h1r' := ((hcopy uRest.length le_rfl).2 (r - (x.length + 2)) (by omega)).1
          rwa [show x.length + 2 + (r - (x.length + 2)) = r by omega] at h1r'
        · have : r = x.length + 2 + 2 * uRest.length := by omega
          rw [this, (hcopy uRest.length le_rfl).1]; rfl
  · intro r hr
    by_cases h0 : r ≤ x.length
    · rw [fs_phase0 hnQ qInit tbl pFree pS x (false :: uRest) τ r h0]
      exact hmk 0 r qInit 0 1 false none (by decide) (by omega) hB_q (Nat.zero_le B) hB_1
    · by_cases h1r : r = x.length + 1
      · rw [h1r, fs_phase0_end hnQ qInit tbl pFree pS]
        exact hmk 1 x.length qInit 0 1 false none (by decide) hB_x hB_q (Nat.zero_le B) hB_1
      · by_cases h2r : r < x.length + 2 + 2 * uRest.length
        · have h2r' := ((hcopy uRest.length le_rfl).2 (r - (x.length + 2)) (by omega)).2
          rwa [show x.length + 2 + (r - (x.length + 2)) = r by omega] at h2r'
        · by_cases h3r : r = x.length + 2 + 2 * uRest.length
          · rw [h3r, (hcopy uRest.length le_rfl).1]
            exact hmk 9 x.length qInit uRest.length 1 false none (by decide) hB_x hB_q hB_u hB_1
          · have : r = T := by omega
            rw [this, hfin]
            exact hmk 10 x.length qInit uRest.length 1 false none (by decide) hB_x hB_q hB_u hB_1

/-- Phase 2 clearing loop: zeroes `[freeStart, freeStart + 2 * k * W)` while preserving every
bit `< freeStart`, entering Phase 3 with `inPos = 1`. -/
private theorem fs_clear_loop {k nQ : ℕ} (hnQ : 0 < nQ) (qInit : ℕ) (hqInit : qInit ≤ nQ)
    (tbl : FsTable k nQ) (pFree pS : Polynomial ℕ) (dReg : ℕ)
    (hdReg : ∀ m, Nat.log2 ((fsPReg k nQ pFree pS).eval m) + 1 ≤ dReg * (Nat.log2 m + 1))
    (x uRest : List Bool) {catLen : ℕ} (τ : Fin catLen → Bool)
    (hslice : pFree.eval x.length + 2 * k * (2 * pS.eval x.length + 1) ≤ catLen) :
    let QM := freeSliceMachine hnQ qInit tbl pFree pS
    let inp := encPair encBits encBits (x, true :: uRest)
    let freeStart := pFree.eval x.length
    let S := pS.eval x.length
    let W := 2 * S + 1
    let cS_qm := (120 + 24 * k) * dReg + 200
    ∃ τInit : Fin catLen → Bool,
      QM.run ∅ inp τ (x.length + 2 + 2 * k * W + 1) =
        ⟨((3, x.length, qInit, 1), (List.replicate k S, 0, 0, 1), (false, none)), τInit, [], []⟩ ∧
      (∀ i : Fin catLen, i.val < freeStart → τInit i = τ i) ∧
      (∀ (r : ℕ) (hr : r < 2 * k * W),
        τInit ⟨freeStart + r, by dsimp only [freeStart, S, W] at hr ⊢; omega⟩ = false) ∧
      (∀ r < x.length + 2 + 2 * k * W + 1,
        QM.halted (QM.run ∅ inp τ r).state = false ∧
        (encFreeSliceSt (QM.run ∅ inp τ r).state).length ≤ cS_qm * (Nat.log2 inp.length + 1)) := by
  intro QM inp freeStart S W cS_qm
  have hslice' : freeStart + 2 * k * W ≤ catLen := hslice
  set B := (fsPReg k nQ pFree pS).eval inp.length
  have hx_le_inp : x.length ≤ inp.length := by simp [inp, length_frame]; omega
  have hB_ge : (fsPReg k nQ pFree pS).eval x.length ≤ B := eval_poly_mono _ hx_le_inp
  obtain ⟨hx_nQ, _, hx_2k12, hx_m, hx_4kS, _⟩ := fsPReg_ge k nQ pFree pS x.length
  have h2kW_le : 2 * k * W ≤ (4 * k + 4) * (S + 1) := by dsimp only [W]; nlinarith
  have hS_le : S ≤ (4 * k + 4) * (S + 1) := by nlinarith
  have hB_x : x.length ≤ B := hx_m.trans hB_ge
  have hB_q : qInit ≤ B := hqInit.trans (hx_nQ.trans hB_ge)
  have hB_S : S ≤ B := hS_le.trans (hx_4kS.trans hB_ge)
  have hB_2kW : 2 * k * W ≤ B := h2kW_le.trans (hx_4kS.trans hB_ge)
  have hB_1 : 1 ≤ B := (by omega : 1 ≤ 2 * k + 12).trans (hx_2k12.trans hB_ge)
  have hdl := hdReg inp.length
  have h1 : QM.run ∅ inp τ (x.length + 2) =
      ⟨((2, x.length, qInit, 0), (List.replicate k S, 0, 0, 1), (false, none)), τ, [], []⟩ := by
    rw [show x.length + 2 = (x.length + 1) + 1 by omega, QM.run_succ,
      fs_phase0_end hnQ qInit tbl pFree pS]
    unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
    simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
      Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, execCatOpSem_eq, inp,
      encPair_apply, encBits_apply]
    have heq : (frame x ++ true :: uRest)[2 * x.length + 1]? = some true := by simp
    rw [heq]; simp [S]
  have hclear : ∀ m (hm : m ≤ 2 * k * W),
      ∃ τ' : Fin catLen → Bool,
        QM.run ∅ inp τ (x.length + 2 + m) =
          ⟨((2, x.length, qInit, 0), (List.replicate k S, m, 0, 1), (false, none)), τ', [], []⟩ ∧
        (∀ i : Fin catLen, i.val < freeStart → τ' i = τ i) ∧
        (∀ (r : ℕ) (hr : r < m), τ' ⟨freeStart + r, by omega⟩ = false) ∧
        (∀ r < m,
          QM.halted (QM.run ∅ inp τ (x.length + 2 + r)).state = false ∧
          (encFreeSliceSt (QM.run ∅ inp τ (x.length + 2 + r)).state).length ≤
            cS_qm * (Nat.log2 inp.length + 1)) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨τ, by simpa using h1, fun _ _ => rfl, fun r hr => by omega, fun r hr => by omega⟩
    | succ m ih =>
      obtain ⟨τm, hcm, hpref, hzero, hpre⟩ := ih (by omega)
      have hfm : freeStart + m < catLen := by omega
      set posm : Fin catLen := ⟨freeStart + m, hfm⟩
      refine ⟨Function.update τm posm false, ?_, ?_, ?_, ?_⟩
      · rw [show x.length + 2 + (m + 1) = (x.length + 2 + m) + 1 by omega, QM.run_succ, hcm]
        unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
        simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
          Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte,
          show m < 2 * k * W by omega, execCatOpSem_eq, show pFree.eval x.length +
            m < catLen from hfm,
          ↓reduceDIte, S, W]
        rfl
      · intro i hi
        rw [Function.update_of_ne
          (by intro hE; have := congrArg Fin.val hE; dsimp [posm] at this; omega)]
        exact hpref i hi
      · intro r hr
        by_cases hrm : r = m
        · subst hrm; exact Function.update_self posm false τm
        · rw [Function.update_of_ne
            (by intro hE; have := congrArg Fin.val hE; dsimp [posm] at this; omega)]
          exact hzero r (by omega)
      · intro r hr
        by_cases hrm : r < m
        · exact hpre r hrm
        · have : r = m := by omega
          subst this; rw [hcm]
          have hle := length_encFreeSliceSt_mk (k := k) (B := B) (ph := 2) (x := x.length)
            (q := qInit) (inP := 0) (w := List.replicate k S) (i := r) (r := 0) (p := 1)
            (cb := false) (isym := none) (by decide) hB_x hB_q (Nat.zero_le B) (by simp)
            (fun v hv => by rcases List.mem_replicate.mp hv with ⟨_, rfl⟩; exact hB_S)
            (by omega) (Nat.zero_le B) hB_1
          exact ⟨rfl, by dsimp only [cS_qm]; nlinarith⟩
  obtain ⟨τInit, hτInit_cfg, hτInit_pref, hτInit_zero, hτInit_pre⟩ := hclear (2 * k * W) le_rfl
  have htInit_cfg : QM.run ∅ inp τ (x.length + 2 + 2 * k * W + 1) =
      ⟨((3, x.length, qInit, 1), (List.replicate k S, 0, 0, 1), (false, none)), τInit, [], []⟩ := by
    rw [QM.run_succ, hτInit_cfg]
    unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
    simp [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next, execCatOpSem_eq,
      S,
      W]
  refine ⟨τInit, htInit_cfg, hτInit_pref, hτInit_zero, fun r hr => ?_⟩
  by_cases h0 : r ≤ x.length
  · rw [fs_phase0 hnQ qInit tbl pFree pS x (true :: uRest) τ r h0]
    have hle := length_encFreeSliceSt_mk (k := k) (B := B) (ph := 0) (x := r) (q := qInit)
      (inP := 0) (w := []) (i := 0) (r := 0) (p := 1) (cb := false) (isym := none)
      (by decide) (by omega) hB_q (Nat.zero_le B) (by simp) (by simp) (Nat.zero_le B)
      (Nat.zero_le B) hB_1
    exact ⟨rfl, by dsimp only [cS_qm]; nlinarith⟩
  · by_cases h1r : r = x.length + 1
    · rw [h1r, fs_phase0_end hnQ qInit tbl pFree pS]
      have hle := length_encFreeSliceSt_mk (k := k) (B := B) (ph := 1) (x := x.length) (q := qInit)
        (inP := 0) (w := []) (i := 0) (r := 0) (p := 1) (cb := false) (isym := none)
        (by decide) hB_x hB_q (Nat.zero_le B) (by simp) (by simp) (Nat.zero_le B)
        (Nat.zero_le B) hB_1
      exact ⟨rfl, by dsimp only [cS_qm]; nlinarith⟩
    · by_cases h2r : r < x.length + 2 + 2 * k * W
      · have hsub := hτInit_pre (r - (x.length + 2)) (by omega)
        rwa [show x.length + 2 + (r - (x.length + 2)) = r by omega] at hsub
      · have : r = x.length + 2 + 2 * k * W := by omega
        rw [this, hτInit_cfg]
        have hle := length_encFreeSliceSt_mk (k := k) (B := B) (ph := 2) (x := x.length)
          (q := qInit) (inP := 0) (w := List.replicate k S) (i := 2 * k * W) (r := 0) (p := 1)
          (cb := false) (isym := none) (by decide) hB_x hB_q (Nat.zero_le B) (by simp)
          (fun v hv => by rcases List.mem_replicate.mp hv with ⟨_, rfl⟩; exact hB_S)
          hB_2kW (Nat.zero_le B) hB_1
        exact ⟨rfl, by dsimp only [cS_qm]; nlinarith⟩

private theorem fsPReg_eval_bounds (k nQ : ℕ) (pFree pS : Polynomial ℕ) (x uRest : List Bool) :
    let inp := encPair encBits encBits (x, true :: uRest)
    let B := (fsPReg k nQ pFree pS).eval inp.length
    let W := 2 * pS.eval x.length + 1
    x.length ≤ B ∧ nQ ≤ B ∧ 3 ^ k ≤ B ∧ k ≤ B ∧ W ≤ B ∧ 1 ≤ B ∧ x.length + 1 ≤ B := by
  intro inp B W
  have hx_le_inp : x.length ≤ inp.length := by simp [inp, length_frame]; omega
  have hB_ge : (fsPReg k nQ pFree pS).eval x.length ≤ B := eval_poly_mono _ hx_le_inp
  obtain ⟨hx_nQ, hx_3k, hx_2k12, hx_m, hx_4kS, _⟩ := fsPReg_ge k nQ pFree pS x.length
  have hW_le_mul : W ≤ (4 * k + 4) * (pS.eval x.length + 1) := by dsimp only [W]; nlinarith
  have hB_x1 : x.length + 1 ≤ B := by
    have h1 : x.length + 1 ≤ inp.length := by simp [inp, length_frame]; omega
    exact h1.trans (fsPReg_ge k nQ pFree pS inp.length).2.2.2.1
  exact ⟨hx_m.trans hB_ge, hx_nQ.trans hB_ge, hx_3k.trans hB_ge,
    (by omega : k ≤ 2 * k + 12).trans (hx_2k12.trans hB_ge),
    hW_le_mul.trans (hx_4kS.trans hB_ge),
    (by omega : 1 ≤ 2 * k + 12).trans (hx_2k12.trans hB_ge), hB_x1⟩

/-- Phases 6 & 7 work-tape write loop for one simulated step `cfgU ↦ tm.step cfgU`. -/
private theorem fs_write_loop {k nQ : ℕ} {Q : Type} (eQ : Q ≃ Fin nQ) (hnQ : 0 < nQ)
    (tm : MultiTapeTM k Bool Q) (qInit : ℕ) (pFree pS : Polynomial ℕ) (dReg : ℕ)
    (hdReg : ∀ m, Nat.log2 ((fsPReg k nQ pFree pS).eval m) + 1 ≤ dReg * (Nat.log2 m + 1))
    (x uRest : List Bool) {catLen : ℕ} (τ : Fin catLen → Bool)
    (hslice : pFree.eval x.length + 2 * k * (2 * pS.eval x.length + 1) ≤ catLen)
    (cfgU : Turing.Cfg k Bool Q x) (qU : Q) (hqU : cfgU.state = some qU)
    (habsU : ∀ i : Fin k, (cfgU.workTapePos i).natAbs ≤ pS.eval x.length)
    (habsNext : ∀ i : Fin k, ((tm.step cfgU).workTapePos i).natAbs ≤ pS.eval x.length)
    (tW0 : ℕ) (τU : Fin catLen → Bool)
    (hstart6 : (freeSliceMachine hnQ qInit (fsTableOf tm eQ) pFree pS).run ∅
        (encPair encBits encBits (x, true :: uRest)) τ tW0 =
      ⟨((6, x.length, (eQ qU).val, cfgU.inputPos.val),
        ((List.finRange k).map fun i =>
            ((cfgU.workTapePos i) + ((pS.eval x.length : ℕ) : ℤ)).toNat,
          0, fsEncodeSyms cfgU.workTapeSymbols, 1),
        (false, cfgU.inputSymbol)), τU, [], cfgU.output⟩)
    (hprefU : ∀ i : Fin catLen, i.val < pFree.eval x.length → τU i = τ i)
    (hmatchU : FsTapeMatch (pFree.eval x.length) (pS.eval x.length) hslice cfgU τU) :
    let QM := freeSliceMachine hnQ qInit (fsTableOf tm eQ) pFree pS
    let inp := encPair encBits encBits (x, true :: uRest)
    let cfgNext := tm.step cfgU
    let S := pS.eval x.length
    let cS_qm := (120 + 24 * k) * dReg + 200
    ∃ (tW : ℕ) (τW : Fin catLen → Bool),
      QM.run ∅ inp τ (tW0 + tW) =
        ⟨((6, x.length, (eQ qU).val, cfgU.inputPos.val),
          ((List.finRange k).map fun i => ((cfgNext.workTapePos i) + (S : ℤ)).toNat,
            k, fsEncodeSyms cfgU.workTapeSymbols, 1),
          (false, cfgU.inputSymbol)), τW, [], cfgU.output⟩ ∧
      (∀ i : Fin catLen, i.val < pFree.eval x.length → τW i = τ i) ∧
      FsTapeMatch (pFree.eval x.length) S hslice cfgNext τW ∧
      (∀ r < tW,
        QM.halted (QM.run ∅ inp τ (tW0 + r)).state = false ∧
        (encFreeSliceSt (QM.run ∅ inp τ (tW0 + r)).state).length ≤
          cS_qm * (Nat.log2 inp.length + 1)) := by
  intro QM inp cfgNext S cS_qm
  set tbl := fsTableOf tm eQ
  set freeStart := pFree.eval x.length
  set W := 2 * S + 1
  set rCodeFull := fsEncodeSyms cfgU.workTapeSymbols
  set B := (fsPReg k nQ pFree pS).eval inp.length
  obtain ⟨hB_x, hB_nQ, hB_3k, hB_k, hB_W, hB_1, hB_x1⟩ := fsPReg_eval_bounds k nQ pFree pS x uRest
  have hBeq : (fsPReg k nQ pFree pS).eval
      ((encPair encBits encBits) (x, true :: uRest)).length = B := rfl
  rw [hBeq] at hB_x hB_nQ hB_3k hB_k hB_W hB_1 hB_x1
  change 2 * S + 1 ≤ B at hB_W
  have hqU_B : (eQ qU).val ≤ B := (eQ qU).isLt.le.trans hB_nQ
  have hinU_B : cfgU.inputPos.val ≤ B := by have := cfgU.inputPos.isLt; omega
  have hrFull_B : rCodeFull ≤ B := (fsEncodeSyms_lt _).le.trans hB_3k
  have hdl := hdReg inp.length
  set actU := tm.tr qU cfgU.inputSymbol cfgU.workTapeSymbols
  have hqF_eq : (⟨(eQ qU).val % nQ, Nat.mod_lt _ hnQ⟩ : Fin nQ) = eQ qU := by
    ext; exact Nat.mod_eq_of_lt (eQ qU).isLt
  have htr_eq : tm.tr (eQ.symm ⟨(eQ qU).val % nQ, Nat.mod_lt _ hnQ⟩) cfgU.inputSymbol
      (fsDecodeSyms k (rCodeFull % 3 ^ k)) = actU := by
    rw [hqF_eq, eQ.symm_apply_apply, Nat.mod_eq_of_lt (fsEncodeSyms_lt _), fsDecodeSyms_encodeSyms]
  have hcfgNext_eq : cfgNext = actU.apply cfgU := by
    dsimp only [cfgNext, actU]; exact MultiTapeTM.step_of_state hqU
  have hwrite : ∀ m ≤ k,
      ∃ (tW : ℕ) (τW : Fin catLen → Bool),
        let wPosM := (List.finRange k).map fun i =>
          if i.val < m then ((cfgNext.workTapePos i) + (S : ℤ)).toNat
          else ((cfgU.workTapePos i) + (S : ℤ)).toNat
        QM.run ∅ inp τ (tW0 + tW) =
          ⟨((6, x.length, (eQ qU).val, cfgU.inputPos.val), (wPosM, m, rCodeFull, 1),
            (false, cfgU.inputSymbol)), τW, [], cfgU.output⟩ ∧
        (∀ i : Fin catLen, i.val < freeStart → τW i = τ i) ∧
        (∀ (i : Fin k) (p : Fin W),
          let pos0 := freeStart + 2 * (i.val * W + p.val)
          have h1 : pos0 + 1 < catLen := fs_addr_lt hslice i.isLt p.isLt
          have h0 : pos0 < catLen := by omega
          (if i.val < m then cfgNext.workTapes i else cfgU.workTapes i)
            ((p.val : ℤ) - (S : ℤ)) =
            if τW ⟨pos0, h0⟩ then some (τW ⟨pos0 + 1, h1⟩) else none) ∧
        (∀ r < tW,
          QM.halted (QM.run ∅ inp τ (tW0 + r)).state = false ∧
          (encFreeSliceSt (QM.run ∅ inp τ (tW0 + r)).state).length ≤
            cS_qm * (Nat.log2 inp.length + 1)) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨0, τU, ?_, hprefU, fun i p => by simpa using hmatchU i p, fun r hr => by omega⟩
      rw [Nat.add_zero]
      exact hstart6
    | succ m ihm =>
      obtain ⟨tW, τW, hcW, hprefW, hmatchW, hpreW⟩ := ihm (by omega)
      have hm_lt : m < k := by omega
      let im : Fin k := ⟨m, hm_lt⟩
      set wPosM := (List.finRange k).map fun i =>
        if i.val < m then ((cfgNext.workTapePos i) + (S : ℤ)).toNat
        else ((cfgU.workTapePos i) + (S : ℤ)).toNat
      have hwPosM_get : wPosM.getD m 0 = ((cfgU.workTapePos im) + (S : ℤ)).toNat := by
        simp [wPosM, List.getD_eq_getElem?_getD, hm_lt, im]
      have hwPosM_lt : wPosM.getD m 0 < W := by
        rw [hwPosM_get]; have := habsU im; dsimp only [W]; omega
      have hwPosM_mem : ∀ v ∈ wPosM, v ≤ B := fun v hv => by
        simp only [wPosM, List.mem_map, List.mem_finRange, true_and] at hv
        obtain ⟨i, rfl⟩ := hv
        split_ifs
        · have h1 := habsNext i
          change (cfgNext.workTapePos i).natAbs ≤ S at h1
          omega
        · have h1 := habsU i; omega
      have hstepHead_eq : fsStepHead (wPosM.getD m 0)
          (tbl.dir (⟨(eQ qU).val % nQ, Nat.mod_lt _ hnQ⟩, cfgU.inputSymbol,
            ⟨rCodeFull % 3 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩, im)) =
          ((cfgNext.workTapePos im) + (S : ℤ)).toNat := by
        have hdir : tbl.dir (⟨(eQ qU).val % nQ, Nat.mod_lt _ hnQ⟩, cfgU.inputSymbol,
            ⟨rCodeFull % 3 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩, im) =
            match (actU.workTapes im).2 with | .neg => 0 | .zero => 1 | .pos => 2 := by
          simp only [tbl, fsTableOf_dir, htr_eq]; rfl
        rw [hdir, hwPosM_get, hcfgNext_eq]
        have habs0 : (cfgU.workTapePos im).natAbs ≤ S := habsU im
        have habs1 : ((actU.apply cfgU).workTapePos im).natAbs ≤ S := by
          simpa only [← hcfgNext_eq] using habsNext im
        simp only [Action.apply] at habs1 ⊢
        have hneg : ((SignType.neg : SignType) : ℤ) = -1 := rfl
        have hzero : ((SignType.zero : SignType) : ℤ) = 0 := rfl
        have hpos : ((SignType.pos : SignType) : ℤ) = 1 := rfl
        cases (actU.workTapes im).2 <;>
          simp only [fsStepHead_eq, hneg, hzero, hpos, Nat.reduceEqDiff, ↓reduceIte] at habs1 ⊢ <;>
          omega
      have hset_eq : wPosM.set m ((cfgNext.workTapePos im) + (S : ℤ)).toNat =
          (List.finRange k).map fun i =>
            if i.val < m + 1 then ((cfgNext.workTapePos i) + (S : ℤ)).toNat
            else ((cfgU.workTapePos i) + (S : ℤ)).toNat := by
        refine List.ext_getElem (by simp [wPosM]) fun j h1 h2 => ?_
        simp only [List.getElem_set, List.getElem_map, List.getElem_finRange, wPosM]
        by_cases hjm : m = j
        · subst hjm; simp [im]
        · have hlt_iff : (j < m + 1) ↔ (j < m) := by omega
          simp [hjm, hlt_iff]
      have htag_eq : tbl.writeTag (⟨(eQ qU).val % nQ, Nat.mod_lt _ hnQ⟩, cfgU.inputSymbol,
          ⟨rCodeFull % 3 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩, im) =
          match (actU.workTapes im).1 with
          | none => 0 | some none => 1 | some (some false) => 2 | some (some true) => 3 := by
        simp only [tbl, fsTableOf_writeTag, htr_eq]; rfl
      have hposM_bd : (encFreeSliceSt ((6, x.length, (eQ qU).val, cfgU.inputPos.val),
          (wPosM, m, rCodeFull, 1), (false, cfgU.inputSymbol))).length ≤
          cS_qm * (Nat.log2 inp.length + 1) := by
        have hle := length_encFreeSliceSt_mk (k := k) (B := B) (ph := 6) (x := x.length)
          (q := (eQ qU).val) (inP := cfgU.inputPos.val) (w := wPosM) (i := m) (r := rCodeFull)
          (p := 1) (cb := false) (isym := cfgU.inputSymbol)
          (by decide) hB_x hqU_B hinU_B (by simp [wPosM]) hwPosM_mem (by omega) hrFull_B hB_1
        dsimp only [cS_qm]; nlinarith only [hle, hdl]
      cases hwAct : (actU.workTapes im).1 with
      | none =>
        refine ⟨tW + 1, τW, ?_, hprefW, ?_, ?_⟩
        · rw [show tW0 + (tW + 1) = (tW0 + tW) + 1 by omega, QM.run_succ, hcW]
          unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
          simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
            Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, hm_lt,
            ↓reduceDIte]
          have ht0 : tbl.writeTag (⟨(eQ qU).val % nQ, Nat.mod_lt _ hnQ⟩, cfgU.inputSymbol,
              ⟨rCodeFull % 3 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩, im) = 0 := by
            rw [htag_eq, hwAct]
          change _ = _
          simp only [im] at ht0 hstepHead_eq
          dsimp only [tbl] at ht0 hstepHead_eq
          rw [ht0]
          simp only [↓reduceIte, execCatOpSem_eq]
          rw [hstepHead_eq, hset_eq]
        · intro i p
          by_cases him : i.val = m
          · have hieq : i = im := Fin.ext him
            subst hieq
            have hsame : cfgNext.workTapes im = cfgU.workTapes im := by
              rw [hcfgNext_eq]; simp [Action.apply, hwAct]
            have hmW := hmatchW im p
            simp only [im, Nat.lt_irrefl, ↓reduceIte] at hmW
            simpa [im, hsame] using hmW
          · have hlt_iff : (i.val < m + 1) ↔ (i.val < m) := by omega
            simpa [hlt_iff] using hmatchW i p
        · intro r hr
          by_cases hrt : r < tW
          · exact hpreW r hrt
          · have : r = tW := by omega
            subst this; rw [hcW]; exact ⟨rfl, hposM_bd⟩
      | some newSym =>
        set pF : Fin W := ⟨wPosM.getD m 0, hwPosM_lt⟩
        set addr0 := freeStart + 2 * (m * W + pF.val)
        have haddr1 : addr0 + 1 < catLen := fs_addr_lt hslice hm_lt pF.isLt
        have haddr0 : addr0 < catLen := by omega
        let tagVal : ℕ := match newSym with | none => 1 | some false => 2 | some true => 3
        have htagV : tbl.writeTag (⟨(eQ qU).val % nQ, Nat.mod_lt _ hnQ⟩, cfgU.inputSymbol,
            ⟨rCodeFull % 3 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩, im) = tagVal := by
          rw [htag_eq, hwAct]; cases newSym with | none => rfl | some b => cases b <;> rfl
        have htag_ne0 : tagVal ≠ 0 := by
          cases newSym with | none => simp [tagVal] | some b => cases b <;> simp [tagVal]
        set τW1 := Function.update τW ⟨addr0, haddr0⟩ (decide (2 ≤ tagVal))
        set τW2 := Function.update τW1 ⟨addr0 + 1, haddr1⟩ (decide (tagVal = 3))
        have hstep6 : QM.run ∅ inp τ (tW0 + tW + 1) =
            ⟨((7, x.length, (eQ qU).val, cfgU.inputPos.val), (wPosM, m, rCodeFull, 1),
              (false, cfgU.inputSymbol)), τW1, [], cfgU.output⟩ := by
          rw [QM.run_succ, hcW]
          unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
          simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
            Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, hm_lt,
            ↓reduceDIte]
          simp only [im] at htagV
          dsimp only [tbl] at htagV
          rw [htagV]
          simp only [htag_ne0, ↓reduceIte, execCatOpSem_eq, show pFree.eval x.length +
            2 * (m * (2 * pS.eval x.length + 1) + wPosM.getD m 0) < catLen from haddr0,
            ↓reduceDIte]
          rfl
        have hstep7 : QM.run ∅ inp τ (tW0 + (tW + 2)) =
            ⟨((6, x.length, (eQ qU).val, cfgU.inputPos.val),
              ((List.finRange k).map fun i =>
                if i.val < m + 1 then ((cfgNext.workTapePos i) + (S : ℤ)).toNat
                else ((cfgU.workTapePos i) + (S : ℤ)).toNat,
              m + 1, rCodeFull, 1), (false, cfgU.inputSymbol)), τW2, [], cfgU.output⟩ := by
          rw [show tW0 + (tW + 2) = (tW0 + tW + 1) + 1 by omega, QM.run_succ, hstep6]
          unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
          simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
            Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, hm_lt,
            ↓reduceDIte]
          simp only [im] at htagV hstepHead_eq
          dsimp only [tbl] at htagV hstepHead_eq
          rw [htagV]
          simp only [execCatOpSem_eq, show pFree.eval x.length +
            2 * (m * (2 * pS.eval x.length + 1) + wPosM.getD m 0) + 1 < catLen from haddr1,
            ↓reduceDIte]
          rw [hstepHead_eq, hset_eq]
        refine ⟨tW + 2, τW2, hstep7, ?_, ?_, ?_⟩
        · intro i hi
          have hne1 : i ≠ ⟨addr0 + 1, haddr1⟩ := by
            intro hE; have := congrArg Fin.val hE; dsimp [addr0] at this; omega
          have hne0 : i ≠ ⟨addr0, haddr0⟩ := by
            intro hE; have := congrArg Fin.val hE; dsimp [addr0] at this; omega
          rw [show τW2 i = τW1 i from Function.update_of_ne hne1 _ _,
            show τW1 i = τW i from Function.update_of_ne hne0 _ _]
          exact hprefW i hi
        · intro i p
          by_cases hsameCell : i.val = m ∧ p.val = pF.val
          · obtain ⟨him, hpmv⟩ := hsameCell
            have hieq : i = im := Fin.ext him
            subst hieq
            have hpos_eq : (p.val : ℤ) - (S : ℤ) = cfgU.workTapePos im := by
              have := habsU im; dsimp only [pF] at hpmv; rw [hwPosM_get] at hpmv; omega
            have hupd : cfgNext.workTapes im ((p.val : ℤ) - (S : ℤ)) = newSym := by
              rw [hcfgNext_eq, hpos_eq]; simp [Action.apply, hwAct]
            have hpi1 : freeStart + 2 * (im.val * W + p.val) + 1 < catLen :=
              fs_addr_lt hslice im.isLt p.isLt
            have hpi0 : freeStart + 2 * (im.val * W + p.val) < catLen := by omega
            have heq0 : (⟨freeStart + 2 * (im.val * W + p.val), hpi0⟩ : Fin catLen) =
                ⟨addr0, haddr0⟩ := by ext; simp [addr0, im, hpmv]
            have heq1 : (⟨freeStart + 2 * (im.val * W + p.val) + 1, hpi1⟩ : Fin catLen) =
                ⟨addr0 + 1, haddr1⟩ := by ext; simp [addr0, im, hpmv]
            dsimp only
            simp only [im, Nat.lt_succ_self, ↓reduceIte]
            rw [hupd, heq0, heq1]
            have h01 : (⟨addr0, haddr0⟩ : Fin catLen) ≠ ⟨addr0 + 1, haddr1⟩ := by
              intro hE; have := congrArg Fin.val hE; dsimp at this; omega
            dsimp only [τW2, τW1]
            simp only [Function.update_of_ne h01, Function.update_self]
            cases newSym with
            | none => simp [tagVal]
            | some b => cases b <;> simp [tagVal]
          · have hpi1 : freeStart + 2 * (i.val * W + p.val) + 1 < catLen :=
              fs_addr_lt hslice i.isLt p.isLt
            have hpi0 : freeStart + 2 * (i.val * W + p.val) < catLen := by omega
            have hne0 : (⟨freeStart + 2 * (i.val * W + p.val), hpi0⟩ : Fin catLen) ≠
                ⟨addr0, haddr0⟩ := by
              intro hE; have hv := congrArg Fin.val hE; dsimp [addr0] at hv
              exact hsameCell (fs_pair_inj p.isLt pF.isLt (by omega))
            have hne1 : (⟨freeStart + 2 * (i.val * W + p.val) + 1, hpi1⟩ : Fin catLen) ≠
                ⟨addr0 + 1, haddr1⟩ := by
              intro hE; apply hne0; ext; have := congrArg Fin.val hE; dsimp at this ⊢; omega
            have hne01 : (⟨freeStart + 2 * (i.val * W + p.val), hpi0⟩ : Fin catLen) ≠
                ⟨addr0 + 1, haddr1⟩ := by
              intro hE; have := congrArg Fin.val hE; dsimp [addr0] at this; omega
            have hne10 : (⟨freeStart + 2 * (i.val * W + p.val) + 1, hpi1⟩ : Fin catLen) ≠
                ⟨addr0, haddr0⟩ := by
              intro hE; have := congrArg Fin.val hE; dsimp [addr0] at this; omega
            have hval0 : τW2 ⟨freeStart + 2 * (i.val * W + p.val), hpi0⟩ =
                τW ⟨freeStart + 2 * (i.val * W + p.val), hpi0⟩ := by
              dsimp only [τW2, τW1]
              rw [Function.update_of_ne hne01, Function.update_of_ne hne0]
            have hval1 : τW2 ⟨freeStart + 2 * (i.val * W + p.val) + 1, hpi1⟩ =
                τW ⟨freeStart + 2 * (i.val * W + p.val) + 1, hpi1⟩ := by
              dsimp only [τW2, τW1]
              rw [Function.update_of_ne hne1, Function.update_of_ne hne10]
            dsimp only
            rw [hval0, hval1]
            by_cases him : i.val = m
            · have hieq : i = im := Fin.ext him
              subst hieq
              have hpm_ne : p.val ≠ pF.val := fun h => hsameCell ⟨rfl, h⟩
              have hpos_ne : (p.val : ℤ) - (S : ℤ) ≠ cfgU.workTapePos im := by
                intro hE; have := habsU im
                apply hpm_ne; dsimp only [pF]; rw [hwPosM_get]; omega
              have hsame : cfgNext.workTapes im ((p.val : ℤ) - (S : ℤ)) =
                  cfgU.workTapes im ((p.val : ℤ) - (S : ℤ)) := by
                rw [hcfgNext_eq]; simp [Action.apply, hwAct, Function.update_of_ne hpos_ne]
              have hmW := hmatchW im p
              simp only [im, Nat.lt_irrefl, ↓reduceIte] at hmW
              simpa [im, hsame] using hmW
            · have hlt_iff : (i.val < m + 1) ↔ (i.val < m) := by omega
              simpa [hlt_iff] using hmatchW i p
        · intro r hr
          by_cases hrt : r < tW
          · exact hpreW r hrt
          · rcases (show r = tW ∨ r = tW + 1 by omega) with rfl | rfl
            · rw [hcW]; exact ⟨rfl, hposM_bd⟩
            · rw [show tW0 + (tW + 1) = tW0 + tW + 1 by omega, hstep6]
              have hle := length_encFreeSliceSt_mk (k := k) (B := B) (ph := 7) (x := x.length)
                (q := (eQ qU).val) (inP := cfgU.inputPos.val) (w := wPosM) (i := m) (r := rCodeFull)
                (p := 1) (cb := false) (isym := cfgU.inputSymbol)
                (by decide) hB_x hqU_B hinU_B (by simp [wPosM]) hwPosM_mem (by omega) hrFull_B hB_1
              exact ⟨rfl, by dsimp only [cS_qm]; nlinarith only [hle, hdl]⟩
  obtain ⟨tW, τW, hcW, hprefW, hmatchW, hpreW⟩ := hwrite k le_rfl
  have hwPosM_eq : ((List.finRange k).map fun i =>
      if i.val < k then ((cfgNext.workTapePos i) + (S : ℤ)).toNat
      else ((cfgU.workTapePos i) + (S : ℤ)).toNat) =
      (List.finRange k).map fun i => ((cfgNext.workTapePos i) + (S : ℤ)).toNat :=
    List.map_congr_left fun i _ => by simp [i.isLt]
  rw [hwPosM_eq] at hcW
  exact ⟨tW, τW, hcW, hprefW, fun i p => by simpa [i.isLt] using hmatchW i p, hpreW⟩

/-- One simulated `MultiTapeTM` transition step (`cfgU ↦ cfgNext = tm.step cfgU`) inside the
catalytic slice `[pFree.eval x.length, catLen)`. -/
private theorem fs_sim_one_step {k nQ : ℕ} {Q : Type} (eQ : Q ≃ Fin nQ) (hnQ : 0 < nQ)
    (tm : MultiTapeTM k Bool Q) (qInit : ℕ) (pFree pS : Polynomial ℕ) (dReg : ℕ)
    (hdReg : ∀ m, Nat.log2 ((fsPReg k nQ pFree pS).eval m) + 1 ≤ dReg * (Nat.log2 m + 1))
    (x uRest : List Bool) {catLen : ℕ} (τ : Fin catLen → Bool)
    (hslice : pFree.eval x.length + 2 * k * (2 * pS.eval x.length + 1) ≤ catLen)
    (cfgU : Turing.Cfg k Bool Q x) (qU : Q) (hqU : cfgU.state = some qU)
    (habsU : ∀ i : Fin k, (cfgU.workTapePos i).natAbs ≤ pS.eval x.length)
    (habsNext : ∀ i : Fin k, ((tm.step cfgU).workTapePos i).natAbs ≤ pS.eval x.length)
    (tStart : ℕ) (τU : Fin catLen → Bool)
    (hstart : (freeSliceMachine hnQ qInit (fsTableOf tm eQ) pFree pS).run ∅
        (encPair encBits encBits (x, true :: uRest)) τ tStart =
      ⟨((3, x.length, (eQ qU).val, cfgU.inputPos.val),
        ((List.finRange k).map fun i =>
            ((cfgU.workTapePos i) + ((pS.eval x.length : ℕ) : ℤ)).toNat,
          0, 0, 1), (false, none)), τU, [], cfgU.output⟩)
    (hprefU : ∀ i : Fin catLen, i.val < pFree.eval x.length → τU i = τ i)
    (hmatchU : FsTapeMatch (pFree.eval x.length) (pS.eval x.length) hslice cfgU τU) :
    let QM := freeSliceMachine hnQ qInit (fsTableOf tm eQ) pFree pS
    let inp := encPair encBits encBits (x, true :: uRest)
    let cfgNext := tm.step cfgU
    let S := pS.eval x.length
    let cS_qm := (120 + 24 * k) * dReg + 200
    ∃ (tStep : ℕ) (τNext : Fin catLen → Bool),
      QM.run ∅ inp τ (tStart + tStep) =
        ⟨((if cfgNext.state.isSome then 3 else 10, x.length,
            match cfgNext.state with | some q => (eQ q).val | none => (eQ qU).val,
            cfgNext.inputPos.val),
          ((List.finRange k).map fun i => ((cfgNext.workTapePos i) + (S : ℤ)).toNat, 0, 0, 1),
          (false, none)), τNext, [], cfgNext.output⟩ ∧
      (∀ i : Fin catLen, i.val < pFree.eval x.length → τNext i = τ i) ∧
      FsTapeMatch (pFree.eval x.length) S hslice cfgNext τNext ∧
      (∀ r < tStep,
        QM.halted (QM.run ∅ inp τ (tStart + r)).state = false ∧
        (encFreeSliceSt (QM.run ∅ inp τ (tStart + r)).state).length ≤
          cS_qm * (Nat.log2 inp.length + 1)) := by
  intro QM inp cfgNext S cS_qm
  set tbl := fsTableOf tm eQ
  set freeStart := pFree.eval x.length
  set W := 2 * S + 1
  set wPosU := (List.finRange k).map fun i => ((cfgU.workTapePos i) + (S : ℤ)).toNat
  set B := (fsPReg k nQ pFree pS).eval inp.length
  obtain ⟨hB_x, hB_nQ, hB_3k, hB_k, hB_W, hB_1, hB_x1⟩ := fsPReg_eval_bounds k nQ pFree pS x uRest
  have hBeq : (fsPReg k nQ pFree pS).eval
      ((encPair encBits encBits) (x, true :: uRest)).length = B := rfl
  rw [hBeq] at hB_x hB_nQ hB_3k hB_k hB_W hB_1 hB_x1
  change 2 * S + 1 ≤ B at hB_W
  have hdl := hdReg inp.length
  have hmk : ∀ ph vx vq vin w vi vr vp cb isym,
      ph ≤ 11 → vx ≤ B → vq ≤ B → vin ≤ B → w.length ≤ k → (∀ v ∈ w, v ≤ B) →
      vi ≤ B → vr ≤ B → vp ≤ B →
      (encFreeSliceSt ((ph, vx, vq, vin), (w, vi, vr, vp), (cb, isym))).length ≤
        cS_qm * (Nat.log2 inp.length + 1) := by
    intro ph vx vq vin w vi vr vp cb isym h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hle := length_encFreeSliceSt_mk (k := k) (B := B) (cb := cb) (isym := isym)
      h1 h2 h3 h4 h5 h6 h7 h8 h9
    dsimp only [cS_qm]; nlinarith
  have hwPosU_len : wPosU.length = k := by simp [wPosU]
  have hwPosU_lt : ∀ i : Fin k, wPosU.getD i.val 0 < W ∧
      wPosU.getD i.val 0 = ((cfgU.workTapePos i) + (S : ℤ)).toNat := fun i => by
    have hget : wPosU.getD i.val 0 = ((cfgU.workTapePos i) + (S : ℤ)).toNat := by
      simp [wPosU, List.getD_eq_getElem?_getD, i.isLt]
    have habs := habsU i
    exact ⟨by rw [hget]; dsimp only [W]; omega, hget⟩
  have hwPosU_mem : ∀ v ∈ wPosU, v ≤ B := fun v hv => by
    simp only [wPosU, List.mem_map, List.mem_finRange, true_and] at hv
    obtain ⟨i, rfl⟩ := hv
    have := habsU i; omega
  have hqU_B : (eQ qU).val ≤ B := (eQ qU).isLt.le.trans hB_nQ
  have hinU_B : cfgU.inputPos.val ≤ B := by have := cfgU.inputPos.isLt; omega
  -- Phase 3 -> 4: read `cfgU.inputSymbol`.
  have hinSym_eq : (if 0 < cfgU.inputPos.val ∧ cfgU.inputPos.val ≤ x.length then
      inp[2 * (cfgU.inputPos.val - 1) + 1]? else none) = cfgU.inputSymbol := by
    unfold Cfg.inputSymbol
    by_cases h0 : cfgU.inputPos = 0
    · simp [h0]
    · by_cases h1 : cfgU.inputPos.val = x.length + 1
      · simp [h0, h1]
      · have h0v : cfgU.inputPos.val ≠ 0 := fun hv => h0 (Fin.ext hv)
        have hlt : cfgU.inputPos.val - 1 < x.length := by have := cfgU.inputPos.isLt; omega
        have hcond : 0 < cfgU.inputPos.val ∧ cfgU.inputPos.val ≤ x.length := by omega
        simp only [hcond, and_self, ↓reduceIte, h0, h1, ↓reduceDIte, inp, encPair_apply,
          encBits_apply]
        rw [List.getElem?_eq_getElem (by simp [length_frame]; omega),
          frame_append_getElem_odd x (true :: uRest) (cfgU.inputPos.val - 1) hlt]
  have hstep3 : QM.run ∅ inp τ (tStart + 1) =
      ⟨((4, x.length, (eQ qU).val, cfgU.inputPos.val), (wPosU, 0, 0, 1),
        (false, cfgU.inputSymbol)), τU, [], cfgU.output⟩ := by
    rw [QM.run_succ, hstart]
    unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
    simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
      Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hcond : 0 < cfgU.inputPos.val ∧ cfgU.inputPos.val ≤ x.length
    · simp only [hcond, and_self, ↓reduceIte, execCatOpSem_eq]
      rw [← hinSym_eq, ite_eq_left hcond]
    · simp only [hcond, ↓reduceIte, execCatOpSem_eq]
      rw [← hinSym_eq, ite_eq_right hcond]
  -- Phases 4 & 5: read all `k` work-tape symbols into `rCodeFull`.
  have hread : ∀ m (hm : m ≤ k),
      let rCodeM := ∑ j : Fin m,
        fsEncodeSym (cfgU.workTapeSymbols ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) * 3 ^ j.val
      QM.run ∅ inp τ (tStart + 1 + 2 * m) =
        ⟨((4, x.length, (eQ qU).val, cfgU.inputPos.val), (wPosU, m, rCodeM, 3 ^ m),
          (false, cfgU.inputSymbol)), τU, [], cfgU.output⟩ ∧
      (∀ r < 2 * m,
        QM.halted (QM.run ∅ inp τ (tStart + 1 + r)).state = false ∧
        (encFreeSliceSt (QM.run ∅ inp τ (tStart + 1 + r)).state).length ≤
          cS_qm * (Nat.log2 inp.length + 1)) := by
    intro m hm
    induction m with
    | zero => exact ⟨by simpa using hstep3, fun r hr => by omega⟩
    | succ m ihm =>
      obtain ⟨hcm, hprem⟩ := ihm (by omega)
      set rCodeM := ∑ j : Fin m,
        fsEncodeSym (cfgU.workTapeSymbols ⟨j.val, by omega⟩) * 3 ^ j.val
      have hm_lt : m < k := by omega
      have hpm := hwPosU_lt ⟨m, hm_lt⟩
      set pF : Fin W := ⟨wPosU.getD m 0, hpm.1⟩
      set addr0 := freeStart + 2 * (m * W + pF.val)
      have haddr1 : addr0 + 1 < catLen := fs_addr_lt hslice hm_lt pF.isLt
      have haddr0 : addr0 < catLen := by omega
      have hstep4 : QM.run ∅ inp τ (tStart + 1 + 2 * m + 1) =
          ⟨((5, x.length, (eQ qU).val, cfgU.inputPos.val), (wPosU, m, rCodeM, 3 ^ m),
            (τU ⟨addr0, haddr0⟩, cfgU.inputSymbol)), τU, [], cfgU.output⟩ := by
        rw [QM.run_succ, hcm]
        unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
        simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
          Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, hm_lt,
          execCatOpSem_eq, freeStart, S, W, pF, addr0, haddr0, ↓reduceDIte, Option.getD_some]
      have hsymM : cfgU.workTapeSymbols ⟨m, hm_lt⟩ =
          if τU ⟨addr0, haddr0⟩ then some (τU ⟨addr0 + 1, haddr1⟩) else none := by
        have hmt := hmatchU ⟨m, hm_lt⟩ pF
        have hpos_eq : ((pF.val : ℤ) - (S : ℤ)) = cfgU.workTapePos ⟨m, hm_lt⟩ := by
          have habs : (cfgU.workTapePos ⟨m, hm_lt⟩).natAbs ≤ S := habsU ⟨m, hm_lt⟩
          have hpv : pF.val = ((cfgU.workTapePos ⟨m, hm_lt⟩) + (S : ℤ)).toNat := hpm.2
          rw [hpv]; omega
        unfold Cfg.workTapeSymbols; rw [← hpos_eq]; exact hmt
      have hstep5 : QM.run ∅ inp τ (tStart + 1 + 2 * (m + 1)) =
          ⟨((4, x.length, (eQ qU).val, cfgU.inputPos.val),
            (wPosU, m + 1,
              ∑ j : Fin (m + 1),
                fsEncodeSym (cfgU.workTapeSymbols ⟨j.val, by omega⟩) * 3 ^ j.val,
              3 ^ (m + 1)),
            (false, cfgU.inputSymbol)), τU, [], cfgU.output⟩ := by
        rw [show tStart + 1 + 2 * (m + 1) = (tStart + 1 + 2 * m + 1) + 1 by omega,
          QM.run_succ, hstep4]
        unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
        simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
          Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, execCatOpSem_eq,
          freeStart, S, W, pF, addr0, haddr1, ↓reduceDIte, Option.getD_some]
        simp only [CatalyticOracleQueryMachine.Cfg.mk.injEq, Prod.mk.injEq, true_and, and_true]
        constructor
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, rCodeM]
          rw [hsymM]
          cases τU ⟨addr0, haddr0⟩ <;> cases τU ⟨addr0 +
            1, haddr1⟩ <;> simp [fsEncodeSym_none, fsEncodeSym_some_false, fsEncodeSym_some_true]
        · rw [pow_succ, mul_comm]
      have hrM_le : rCodeM ≤ B := by
        have h1 : rCodeM =
            fsEncodeSyms (fun j : Fin m => cfgU.workTapeSymbols ⟨j.val, by omega⟩) := rfl
        rw [h1]
        exact ((fsEncodeSyms_lt _).le.trans
          (Nat.pow_le_pow_right (by decide) (by omega))).trans hB_3k
      have hpow_le : 3 ^ m ≤ B := (Nat.pow_le_pow_right (by decide) (by omega)).trans hB_3k
      refine ⟨hstep5, fun r hr => ?_⟩
      by_cases hr2 : r < 2 * m
      · exact hprem r hr2
      · rcases (show r = 2 * m ∨ r = 2 * m + 1 by omega) with rfl | rfl
        · rw [hcm]
          exact ⟨rfl, hmk 4 x.length (eQ qU).val cfgU.inputPos.val wPosU m rCodeM (3 ^ m)
            false cfgU.inputSymbol (by decide) hB_x hqU_B hinU_B hwPosU_len.le hwPosU_mem
            (by omega) hrM_le hpow_le⟩
        · rw [show tStart + 1 + (2 * m + 1) = tStart + 1 + 2 * m + 1 by omega, hstep4]
          exact ⟨rfl, hmk 5 x.length (eQ qU).val cfgU.inputPos.val wPosU m rCodeM (3 ^ m)
            (τU ⟨addr0, haddr0⟩) cfgU.inputSymbol (by decide) hB_x hqU_B hinU_B
            hwPosU_len.le hwPosU_mem (by omega) hrM_le hpow_le⟩
  set rCodeFull := fsEncodeSyms cfgU.workTapeSymbols
  have hrFull_B : rCodeFull ≤ B := (fsEncodeSyms_lt _).le.trans hB_3k
  have hread_end : QM.run ∅ inp τ (tStart + 1 + 2 * k + 1) =
      ⟨((6, x.length, (eQ qU).val, cfgU.inputPos.val), (wPosU, 0, rCodeFull, 1),
        (false, cfgU.inputSymbol)), τU, [], cfgU.output⟩ := by
    rw [QM.run_succ, (hread k le_rfl).1]
    unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
    simp [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next, execCatOpSem_eq,
      rCodeFull, fsEncodeSyms_eq]
  -- Phases 6 & 7: delegate work-tape writes to `fs_write_loop`.
  obtain ⟨tW, τW, hcW, hprefW, hmatchW, hpreW⟩ :=
    fs_write_loop eQ hnQ tm qInit pFree pS dReg hdReg x uRest τ hslice cfgU qU hqU
      habsU habsNext (tStart + 1 + 2 * k + 1) τU hread_end hprefU hmatchU
  set wPosNext := (List.finRange k).map fun i => ((cfgNext.workTapePos i) + (S : ℤ)).toNat
  set actU := tm.tr qU cfgU.inputSymbol cfgU.workTapeSymbols
  have hqF_eq : (⟨(eQ qU).val % nQ, Nat.mod_lt _ hnQ⟩ : Fin nQ) = eQ qU := by
    ext; exact Nat.mod_eq_of_lt (eQ qU).isLt
  have htr_eq : tm.tr (eQ.symm ⟨(eQ qU).val % nQ, Nat.mod_lt _ hnQ⟩) cfgU.inputSymbol
      (fsDecodeSyms k (rCodeFull % 3 ^ k)) = actU := by
    rw [hqF_eq, eQ.symm_apply_apply, Nat.mod_eq_of_lt (fsEncodeSyms_lt _), fsDecodeSyms_encodeSyms]
  have hcfgNext_eq : cfgNext = actU.apply cfgU := by
    dsimp only [cfgNext, actU]; exact MultiTapeTM.step_of_state hqU
  have hstep6_exit : QM.run ∅ inp τ (tStart + 1 + 2 * k + 1 + tW + 1) =
      ⟨((8, x.length, (eQ qU).val, cfgU.inputPos.val), (wPosNext, 0, rCodeFull, 1),
        (false, cfgU.inputSymbol)), τW, [], cfgU.output⟩ := by
    rw [QM.run_succ, hcW]
    unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
    simp [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next, execCatOpSem_eq,
      rCodeFull]
  have hstep8 : QM.run ∅ inp τ (tStart + (1 + 2 * k + 1 + tW + 2)) =
      ⟨((if cfgNext.state.isSome then 3 else 10, x.length,
          match cfgNext.state with | some q => (eQ q).val | none => (eQ qU).val,
          cfgNext.inputPos.val), (wPosNext, 0, 0, 1), (false, none)),
        τW, [], cfgNext.output⟩ := by
    rw [show tStart + (1 + 2 * k + 1 + tW + 2) =
        (tStart + 1 + 2 * k + 1 + tW + 1) + 1 by omega, QM.run_succ, hstep6_exit]
    unfold QM; dsimp only [CatalyticOracleQueryMachine.step_eq]
    simp only [freeSliceMachine_halted, freeSliceMachine_action, freeSliceMachine_next,
      Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hout_eq : tbl.out (⟨(eQ qU).val % nQ, Nat.mod_lt _ hnQ⟩, cfgU.inputSymbol,
        ⟨rCodeFull % 3 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩) = actU.output := by
      simp only [tbl, fsTableOf_out, htr_eq]
    have hinD_eq : tbl.inDir (⟨(eQ qU).val % nQ, Nat.mod_lt _ hnQ⟩, cfgU.inputSymbol,
        ⟨rCodeFull % 3 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩) =
        match actU.inputTape with | .neg => 0 | .zero => 1 | .pos => 2 := by
      simp only [tbl, fsTableOf_inDir, htr_eq]; rfl
    have hnextQ_eq : tbl.nextQ (⟨(eQ qU).val % nQ, Nat.mod_lt _ hnQ⟩, cfgU.inputSymbol,
        ⟨rCodeFull % 3 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩) =
        actU.state.map fun q' => (eQ q').val := by
      simp only [tbl, fsTableOf_nextQ, htr_eq]
    have hinPos_eq :
        (if (match actU.inputTape with | .neg => 0 | .zero => 1 | .pos => 2) = 0 then
          cfgU.inputPos.val - 1
        else if (match actU.inputTape with | .neg => 0 | .zero => 1 | .pos => 2) = 2 then
          if cfgU.inputPos.val < x.length + 1 then cfgU.inputPos.val + 1 else cfgU.inputPos.val
        else cfgU.inputPos.val) = cfgNext.inputPos.val := by
      rw [hcfgNext_eq]; simp only [Action.apply]
      have hmv := fsMoveInPos_eq x cfgU.inputPos actU.inputTape
      cases hdir : actU.inputTape
      · simp only [hdir] at hmv ⊢; exact hmv
      · simp only [hdir] at hmv ⊢; exact hmv
      · simp only [hdir, fsMoveInPos_pos] at hmv ⊢; simpa [Nat.lt_succ_iff] using hmv
    dsimp only [tbl] at hout_eq hinD_eq hnextQ_eq
    rw [hout_eq, hinD_eq, hnextQ_eq, hinPos_eq]
    have hst_eq : cfgNext.state = actU.state := by rw [hcfgNext_eq]; rfl
    have houtN_eq : cfgNext.output = cfgU.output ++ actU.output.toList := by
      rw [hcfgNext_eq]; rfl
    cases ho : actU.output <;> cases hst : actU.state <;>
      simp [execCatOpSem_eq, hst_eq, houtN_eq, ho, hst]
  have hwPosNext_mem : ∀ v ∈ wPosNext, v ≤ B := fun v hv => by
    simp only [wPosNext, List.mem_map, List.mem_finRange, true_and] at hv
    obtain ⟨i, rfl⟩ := hv
    have h1 := habsNext i
    change (cfgNext.workTapePos i).natAbs ≤ S at h1
    omega
  refine ⟨1 + 2 * k + 1 + tW + 2, τW, hstep8, hprefW, hmatchW, fun r hr => ?_⟩
  by_cases hr0 : r = 0
  · subst hr0; rw [Nat.add_zero, hstart]
    exact ⟨rfl, hmk 3 x.length (eQ qU).val cfgU.inputPos.val wPosU 0 0 1 false none
      (by decide) hB_x hqU_B hinU_B hwPosU_len.le hwPosU_mem (Nat.zero_le B)
      (Nat.zero_le B) hB_1⟩
  · by_cases hr1 : r < 1 + 2 * k
    · have hsub := (hread k le_rfl).2 (r - 1) (by omega)
      rwa [show tStart + 1 + (r - 1) = tStart + r by omega] at hsub
    · by_cases hr2 : r = 1 + 2 * k
      · subst hr2
        rw [show tStart + (1 + 2 * k) = tStart + 1 + 2 * k by omega, (hread k le_rfl).1]
        exact ⟨rfl, hmk 4 x.length (eQ qU).val cfgU.inputPos.val wPosU k rCodeFull (3 ^ k)
          false cfgU.inputSymbol (by decide) hB_x hqU_B hinU_B hwPosU_len.le hwPosU_mem
          hB_k hrFull_B hB_3k⟩
      · by_cases hr3 : r < 1 + 2 * k + 1 + tW
        · have hsub := hpreW (r - (1 + 2 * k + 1)) (by omega)
          rwa [show tStart + 1 + 2 * k + 1 + (r - (1 + 2 * k + 1)) = tStart + r by omega] at hsub
        · by_cases hr4 : r = 1 + 2 * k + 1 + tW
          · subst hr4
            rw [show tStart + (1 + 2 * k + 1 + tW) = tStart + 1 + 2 * k + 1 + tW by omega, hcW]
            exact ⟨rfl, hmk 6 x.length (eQ qU).val cfgU.inputPos.val wPosNext k rCodeFull 1
              false cfgU.inputSymbol (by decide) hB_x hqU_B hinU_B (by simp [wPosNext])
              hwPosNext_mem hB_k hrFull_B hB_1⟩
          · have : r = 1 + 2 * k + 1 + tW + 1 := by omega
            subst this
            rw [show tStart + (1 + 2 * k + 1 + tW + 1) =
                tStart + 1 + 2 * k + 1 + tW + 1 by omega, hstep6_exit]
            exact ⟨rfl, hmk 8 x.length (eQ qU).val cfgU.inputPos.val wPosNext 0 rCodeFull 1
              false cfgU.inputSymbol (by decide) hB_x hqU_B hinU_B (by simp [wPosNext])
              hwPosNext_mem (Nat.zero_le B) hrFull_B hB_1⟩

/-- Complete compressed-mode trace (`u = true :: uRest`) of `freeSliceMachine` simulating `tm`. -/
private theorem fs_compressed_trace {k nQ : ℕ} {Q : Type} (eQ : Q ≃ Fin nQ) (hnQ : 0 < nQ)
    (tm : MultiTapeTM k Bool Q) (pFree pS : Polynomial ℕ) (dReg : ℕ)
    (hdReg : ∀ m, Nat.log2 ((fsPReg k nQ pFree pS).eval m) + 1 ≤ dReg * (Nat.log2 m + 1))
    (x uRest out : List Bool) {tTM catLen : ℕ} (τ : Fin catLen → Bool)
    (hcompTM : tm.ComputesInTimeAndSpace x out tTM (pS.eval x.length))
    (hslice : pFree.eval x.length + 2 * k * (2 * pS.eval x.length + 1) ≤ catLen) :
    let qInit := (eQ tm.q₀).val
    let QM := freeSliceMachine hnQ qInit (fsTableOf tm eQ) pFree pS
    let inp := encPair encBits encBits (x, true :: uRest)
    let cS_qm := (120 + 24 * k) * dReg + 200
    ∃ T : ℕ,
      QM.halted (QM.run ∅ inp τ T).state = true ∧
      (∀ r < T, QM.halted (QM.run ∅ inp τ r).state = false) ∧
      (QM.run ∅ inp τ T).output = out ∧
      (∀ i : Fin catLen, i.val < pFree.eval x.length → (QM.run ∅ inp τ T).catTape i = τ i) ∧
      (∀ r ≤ T, (encFreeSliceSt (QM.run ∅ inp τ r).state).length ≤
        cS_qm * (Nat.log2 inp.length + 1)) := by
  intro qInit QM inp cS_qm
  set freeStart := pFree.eval x.length
  set S := pS.eval x.length
  set W := 2 * S + 1
  obtain ⟨path, hhead, hhaltP, houtP, _, hspaceP⟩ :=
    MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mp hcompTM
  have hrunP : tm.runFrom (tm.initCfg x) path.length = path.last := by
    rw [← hhead, MultiTapeTM.runPath_last_eq_runFrom]
  have hpath_eq : path = MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg x) path.length := by
    have h := path.eq_ofDeterministic
    rw [hhead] at h
    exact h
  have hsp_det :
      (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg x) path.length).space ≤ S := by
    rwa [← hpath_eq]
  have hexH : ∃ u, (tm.runFrom (tm.initCfg x) u).state = none :=
    ⟨path.length, by rw [hrunP]; exact hhaltP⟩
  let t0 := Nat.find hexH
  have ht0_le : t0 ≤ path.length := Nat.find_min' hexH (by rw [hrunP]; exact hhaltP)
  have ht0_halt : (tm.runFrom (tm.initCfg x) t0).state = none := Nat.find_spec hexH
  have ht0_pre : ∀ u < t0, (tm.runFrom (tm.initCfg x) u).state ≠ none :=
    fun u hu => Nat.find_min hexH hu
  have ht0_out : (tm.runFrom (tm.initCfg x) t0).output = out := by
    have heq := MultiTapeTM.runFrom_eq_of_halt tm (tm.initCfg x) ht0_le ht0_halt
    rw [← heq, hrunP]; exact houtP
  have hqInit_le : qInit ≤ nQ := (eQ tm.q₀).isLt.le
  obtain ⟨τInit, htInit_cfg, htInit_pref, htInit_zero, htInit_pre⟩ :=
    fs_clear_loop hnQ qInit hqInit_le (fsTableOf tm eQ) pFree pS dReg hdReg x uRest τ hslice
  set tInit := x.length + 2 + 2 * k * W + 1
  have htInit_match : FsTapeMatch freeStart S hslice (tm.runFrom (tm.initCfg x) 0) τInit := by
    intro i p
    dsimp only
    have hidx_lt : 2 * (i.val * W + p.val) < 2 * k * W := by
      have h1 : (i.val + 1) * W ≤ k * W := Nat.mul_le_mul_right W i.isLt
      have hp : p.val < W := p.isLt
      have h2 : i.val * W + p.val < k * W := by nlinarith
      nlinarith
    rw [htInit_zero (2 * (i.val * W + p.val)) hidx_lt]
    rfl
  have hsim : ∀ u ≤ t0,
      ∃ (tU qCur : ℕ) (τU : Fin catLen → Bool),
        let cfgU := tm.runFrom (tm.initCfg x) u
        let wPosU := (List.finRange k).map fun i => ((cfgU.workTapePos i) + (S : ℤ)).toNat
        qCur ≤ nQ ∧
        (∀ q, cfgU.state = some q → qCur = (eQ q).val) ∧
        QM.run ∅ inp τ (tInit + tU) =
          ⟨((if cfgU.state.isSome then 3 else 10, x.length, qCur, cfgU.inputPos.val),
            (wPosU, 0, 0, 1), (false, none)), τU, [], cfgU.output⟩ ∧
        (∀ i : Fin catLen, i.val < freeStart → τU i = τ i) ∧
        FsTapeMatch freeStart S hslice cfgU τU ∧
        (∀ r < tU,
          QM.halted (QM.run ∅ inp τ (tInit + r)).state = false ∧
          (encFreeSliceSt (QM.run ∅ inp τ (tInit + r)).state).length ≤
            cS_qm * (Nat.log2 inp.length + 1)) := by
    intro u hu
    induction u with
    | zero =>
      refine ⟨0, qInit, τInit, hqInit_le, fun q hq => by
          have : q = tm.q₀ := Option.some.inj hq.symm; rw [this],
        ?_, htInit_pref, htInit_match, fun r hr => by omega⟩
      have hwInit : (List.finRange k).map (fun _ : Fin k => ((0 : ℤ) + (S : ℤ)).toNat) =
          List.replicate k S :=
        List.ext_getElem (by simp) fun j h1 h2 => by simp
      have hin1 : ((tm.initCfg x).inputPos : Fin (x.length + 2)).val = 1 :=
        Nat.mod_eq_of_lt (Nat.one_lt_succ_succ x.length)
      rw [Nat.add_zero]
      change QM.run ∅ inp τ tInit =
        ⟨((3, x.length, qInit, ((tm.initCfg x).inputPos : Fin (x.length + 2)).val),
          ((List.finRange k).map fun _ => ((0 : ℤ) + (S : ℤ)).toNat, 0, 0, 1), (false, none)),
          τInit, [], []⟩
      rw [hin1, hwInit]
      exact htInit_cfg
    | succ u ih =>
      obtain ⟨tU, qCur, τU, _, hqCur_eq, hcU, hprefU, hmatchU, hpreU⟩ := ih (by omega)
      obtain ⟨qU, hqU⟩ := Option.ne_none_iff_exists'.mp (ht0_pre u (by omega))
      set cfgU := tm.runFrom (tm.initCfg x) u
      have hqCur_val : qCur = (eQ qU).val := hqCur_eq qU hqU
      have hcU' : QM.run ∅ inp τ (tInit + tU) =
          ⟨((3, x.length, (eQ qU).val, cfgU.inputPos.val),
            ((List.finRange k).map fun i => ((cfgU.workTapePos i) + (S : ℤ)).toNat, 0, 0, 1),
            (false, none)), τU, [], cfgU.output⟩ := by
        have h1 : cfgU.state.isSome = true := by rw [hqU]; rfl
        rw [hcU, h1, hqCur_val]; simp
      have habsU : ∀ i : Fin k, (cfgU.workTapePos i).natAbs ≤ S :=
        tm_workTapePos_abs_le tm x path.length S hsp_det u (by omega)
      have habsN : ∀ i : Fin k, ((tm.step cfgU).workTapePos i).natAbs ≤ S := by
        simpa only [cfgU, ← MultiTapeTM.runFrom_succ] using
          tm_workTapePos_abs_le tm x path.length S hsp_det (u + 1) (by omega)
      obtain ⟨tStep, τNext, hstep, hprefN, hmatchN, hpreN⟩ :=
        fs_sim_one_step eQ hnQ tm qInit pFree pS dReg hdReg x uRest τ hslice cfgU qU hqU
          habsU habsN (tInit + tU) τU hcU' hprefU hmatchU
      let qN : ℕ := match (tm.step cfgU).state with | some q => (eQ q).val | none => (eQ qU).val
      have hqN_le : qN ≤ nQ := by
        dsimp only [qN]; cases (tm.step cfgU).state with
        | none => exact (eQ qU).isLt.le
        | some q' => exact (eQ q').isLt.le
      refine ⟨tU + tStep, qN, τNext, hqN_le, fun q hq => ?_, ?_, hprefN, ?_, fun r hr => ?_⟩
      · have hq' : (tm.step cfgU).state = some q := by
          simpa only [cfgU, ← MultiTapeTM.runFrom_succ] using hq
        simp [qN, hq']
      · simpa only [cfgU, ← MultiTapeTM.runFrom_succ, Nat.add_assoc, qN] using hstep
      · simpa only [cfgU, ← MultiTapeTM.runFrom_succ] using hmatchN
      · by_cases hrt : r < tU
        · exact hpreU r hrt
        · have hsub := hpreN (r - tU) (by omega)
          rwa [show tInit + tU + (r - tU) = tInit + r by omega] at hsub
  obtain ⟨tEnd, qEnd, τEnd, hqEnd_le, _, hcEnd, hprefEnd, _, hpreEnd⟩ := hsim t0 le_rfl
  set T := tInit + tEnd
  have hcEnd' : QM.run ∅ inp τ T =
      ⟨((10, x.length, qEnd, (tm.runFrom (tm.initCfg x) t0).inputPos.val),
        ((List.finRange k).map fun i =>
          (((tm.runFrom (tm.initCfg x) t0).workTapePos i) + (S : ℤ)).toNat, 0, 0, 1),
        (false, none)), τEnd, [], out⟩ := by
    have h1 : (tm.runFrom (tm.initCfg x) t0).state.isSome = false := by rw [ht0_halt]; rfl
    rw [show T = tInit + tEnd from rfl, hcEnd, h1, ht0_out]; simp
  set B := (fsPReg k nQ pFree pS).eval inp.length
  have hx_le_inp : x.length ≤ inp.length := by simp [inp, length_frame]; omega
  have hB_ge : (fsPReg k nQ pFree pS).eval x.length ≤ B := eval_poly_mono _ hx_le_inp
  obtain ⟨hB_x, hB_nQ, _, _, hB_W, hB_1, hB_x1⟩ := fsPReg_eval_bounds k nQ pFree pS x uRest
  have hBeq : (fsPReg k nQ pFree pS).eval
      ((encPair encBits encBits) (x, true :: uRest)).length = B := rfl
  rw [hBeq] at hB_x hB_nQ hB_W hB_1 hB_x1
  change 2 * S + 1 ≤ B at hB_W
  have hdl := hdReg inp.length
  refine ⟨T, by rw [hcEnd']; rfl, ?_, by rw [hcEnd'],
    fun i hi => by rw [hcEnd']; exact hprefEnd i hi, ?_⟩
  · intro r hr
    by_cases hlt : r < tInit
    · exact (htInit_pre r hlt).1
    · have hsub := (hpreEnd (r - tInit) (by omega)).1
      rwa [show tInit + (r - tInit) = r by omega] at hsub
  · intro r hr
    by_cases hlt : r < tInit
    · exact (htInit_pre r hlt).2
    · by_cases hltT : r < T
      · have hsub := (hpreEnd (r - tInit) (by omega)).2
        rwa [show tInit + (r - tInit) = r by omega] at hsub
      · have : r = T := by omega
        rw [this, hcEnd']
        have hle := length_encFreeSliceSt_mk (k := k) (B := B) (ph := 10) (x := x.length)
          (q := qEnd) (inP := (tm.runFrom (tm.initCfg x) t0).inputPos.val)
          (w := (List.finRange k).map fun i =>
            (((tm.runFrom (tm.initCfg x) t0).workTapePos i) + (S : ℤ)).toNat)
          (i := 0) (r := 0) (p := 1) (cb := false) (isym := none)
          (by decide) hB_x (hqEnd_le.trans hB_nQ)
          (by have := (tm.runFrom (tm.initCfg x) t0).inputPos.isLt; omega) (by simp)
          (fun v hv => by
            simp only [List.mem_map, List.mem_finRange, true_and] at hv
            obtain ⟨i, rfl⟩ := hv
            have := tm_workTapePos_abs_le tm x path.length S hsp_det t0 ht0_le i
            omega)
          (Nat.zero_le B) (Nat.zero_le B) hB_1
        dsimp only [cS_qm]; nlinarith

/-- **Universal `PSPACE`-in-Freed-Catalytic-Slice Stage Theorem**:
Given any polynomial-space `MultiTapeTM` computation `g : List Bool → List Bool` with space bound
`pS` and any polynomial slice offset `pFree`, produces an oracle-free `CatalyticTM K State`
(with `Finite State`) and constant `cS` such that on `inp = encPair encBits encBits (x, u)` and any
catalytic tape `τ : Fin catLen → Bool`:
1. In **bypass mode** (`u = false :: uRest`): halts with output `uRest`, leaves ALL of `τ`
   untouched, and uses `O(log |inp|)` work space.
2. In **compressed mode** (`u = true :: _`), whenever
   `pFree.eval |x| + 2 * k * (2 * pS.eval |x| + 1) ≤ catLen`
   and `tm` computes `out` from `x` in space `≤ pS.eval |x|`: halts with output `out`, preserves
   EVERY catalytic bit `< pFree.eval |x|`, and uses `O(log |inp|)` work space. -/
theorem pspaceInFreeSlice_stageTM {k : ℕ} {Q : Type} [Finite Q]
    (tm : MultiTapeTM k Bool Q) (pFree pS : Polynomial ℕ) :
    ∃ (K : ℕ) (State : Type) (_ : Finite State) (M : CatalyticTM K State) (cS : ℕ),
      (∀ (x uRest : List Bool) (catLen : ℕ) (τ : Fin catLen → Bool),
        ∃ t : ℕ,
          (M.run (encPair encBits encBits (x, false :: uRest)) τ t).tapes.state = none ∧
          (M.run (encPair encBits encBits (x, false :: uRest)) τ t).tapes.output = uRest ∧
          (M.run (encPair encBits encBits (x, false :: uRest)) τ t).catTape = τ ∧
          M.workSpace (M.initCfg (encPair encBits encBits (x, false :: uRest)) τ) t ≤
            cS * (Nat.log2 (encPair encBits encBits (x, false :: uRest)).length + 1)) ∧
      (∀ (x uRest out : List Bool) (tTM catLen : ℕ) (τ : Fin catLen → Bool),
        tm.ComputesInTimeAndSpace x out tTM (pS.eval x.length) →
        pFree.eval x.length + 2 * k * (2 * pS.eval x.length + 1) ≤ catLen →
        ∃ t : ℕ,
          (M.run (encPair encBits encBits (x, true :: uRest)) τ t).tapes.state = none ∧
          (M.run (encPair encBits encBits (x, true :: uRest)) τ t).tapes.output = out ∧
          (∀ i : Fin catLen, i.val < pFree.eval x.length →
            (M.run (encPair encBits encBits (x, true :: uRest)) τ t).catTape i = τ i) ∧
          M.workSpace (M.initCfg (encPair encBits encBits (x, true :: uRest)) τ) t ≤
            cS * (Nat.log2 (encPair encBits encBits (x, true :: uRest)).length + 1)) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let nQ := Fintype.card Q
  let eQ : Q ≃ Fin nQ := Fintype.equivFin Q
  have hnQ : 0 < nQ := Fintype.card_pos_iff.mpr ⟨tm.q₀⟩
  let tbl := fsTableOf tm eQ
  let qInit := (eQ tm.q₀).val
  let QM := freeSliceMachine hnQ qInit tbl pFree pS
  obtain ⟨K, State, hFin, TM, C, D, hfree_fn, hcomp⟩ :=
    QM.compile_core false
      (freeSliceMachine_action_inSpace hnQ qInit tbl pFree pS)
      (freeSliceMachine_next_inSpace hnQ qInit tbl pFree pS)
      (freeSliceMachine_halted_inSpace hnQ qInit tbl pFree pS)
  have hfree : TM.IsOracleFree := hfree_fn rfl
  obtain ⟨dReg, hdReg⟩ := exists_log2_poly_le (fsPReg k nQ pFree pS)
  let cS_qm : ℕ := (120 + 24 * k) * dReg + 200
  let cS_tot : ℕ := C * (cS_qm + 1)
  refine ⟨K, State, hFin, TM.toCatalyticTM, cS_tot, ?_, ?_⟩
  · intro x uRest catLen τ
    set inp := encPair encBits encBits (x, false :: uRest)
    set T := x.length + 2 + 2 * uRest.length + 1
    obtain ⟨hhalt, hpreT, hout, hcat, hSmax⟩ :=
      fs_bypass_trace hnQ qInit (eQ tm.q₀).isLt.le tbl pFree pS dReg hdReg x uRest τ
    let posMax := (Finset.range T).sup fun j => (QM.action (QM.run ∅ inp τ j).state).scanPos
    obtain ⟨steps, _, hs_h, hs_o, hs_c, hs_w⟩ := hcomp ∅ inp catLen τ T
      (cS_qm * (Nat.log2 inp.length + 1)) posMax
      (Or.inr fun j _ => freeSliceMachine_isOracleFree hnQ qInit tbl pFree pS _)
      hhalt hpreT hSmax
      (fun j hj => Finset.le_sup (f := fun j => (QM.action (QM.run ∅ inp τ j).state).scanPos)
        (Finset.mem_range.mpr hj))
    have htr : TM.toCatalyticTM.run inp τ steps = (TM.run ∅ inp τ steps).base :=
      TM.runFrom_toCatalyticTM ∅ hfree (TM.initCfg inp τ) steps
    have hws : TM.toCatalyticTM.workSpace (TM.toCatalyticTM.initCfg inp τ) steps =
        TM.workSpace ∅ (TM.initCfg inp τ) steps :=
      TM.workSpace_toCatalyticTM ∅ hfree (TM.initCfg inp τ) steps
    refine ⟨steps, htr ▸ hs_h, (htr ▸ hs_o).trans hout, (htr ▸ hs_c).trans hcat, ?_⟩
    rw [hws]
    exact hs_w.trans (by dsimp only [cS_tot]; nlinarith)
  · intro x uRest out tTM catLen τ hcompTM hslice
    set inp := encPair encBits encBits (x, true :: uRest)
    obtain ⟨T, hhalt, hpreT, hout, hpref, hSmax⟩ :=
      fs_compressed_trace eQ hnQ tm pFree pS dReg hdReg x uRest out τ hcompTM hslice
    let posMax := (Finset.range T).sup fun j => (QM.action (QM.run ∅ inp τ j).state).scanPos
    obtain ⟨steps, _, hs_h, hs_o, hs_c, hs_w⟩ := hcomp ∅ inp catLen τ T
      (cS_qm * (Nat.log2 inp.length + 1)) posMax
      (Or.inr fun j _ => freeSliceMachine_isOracleFree hnQ qInit tbl pFree pS _)
      hhalt hpreT hSmax
      (fun j hj => Finset.le_sup (f := fun j => (QM.action (QM.run ∅ inp τ j).state).scanPos)
        (Finset.mem_range.mpr hj))
    have htr : TM.toCatalyticTM.run inp τ steps = (TM.run ∅ inp τ steps).base :=
      TM.runFrom_toCatalyticTM ∅ hfree (TM.initCfg inp τ) steps
    have hws : TM.toCatalyticTM.workSpace (TM.toCatalyticTM.initCfg inp τ) steps =
        TM.workSpace ∅ (TM.initCfg inp τ) steps :=
      TM.workSpace_toCatalyticTM ∅ hfree (TM.initCfg inp τ) steps
    refine ⟨steps, htr ▸ hs_h, (htr ▸ hs_o).trans hout, fun i hi => ?_, ?_⟩
    · rw [htr, hs_c]; exact hpref i hi
    · rw [hws]
      exact hs_w.trans (by dsimp only [cS_tot]; nlinarith)

end Correctness

end FreeSliceMachine

end Papers.arxiv_2512_09374
