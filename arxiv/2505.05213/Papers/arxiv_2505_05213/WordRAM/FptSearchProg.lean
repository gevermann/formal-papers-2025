module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05213.WordRAM.Layout
public import Papers.arxiv_2505_05213.FPTCombinatorics
public import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Word-RAM FPT Odometer Search Programs (`arXiv:2505.05213`, Section 4 / Theorem 2)

This module defines the Stage-2 bounded-search Word-RAM routines operating on the quotient tables
(`cisSide`, `cisWeight`, `qAdj`) at base `fb = cisTop n twoM`, together with their `Basis.exact`
realization certificates, `ValidHistory` proofs, and generic base-`B` odometer arithmetic:

* `incBaseStep`, `incBaseProg`, `baseBAt`, `incBaseProg_baseBAt`: generic base-`B` odometer.
* `evalCandidateProg`: builds `inBiq[q × 2k]` from `(col, splitNodes, guess)`, checks every CIS is
  covered, and evaluates split + edge edit cost clamped at `k + 1`.
* `buildSplitNodesProg`: validates `col` (checking BEOVS one-sided restriction and color-`0` total
  weight `≤ k`) and populates `splitNodes[0..s-1]`.
* `innerSearchProg`, `outerSearchProg`: nested base-`(s·2k+1)` and base-`(2k+1)` odometer searches
  realized via `boundedWhile` and `whileSafe_of_measure`.
-/

public section

namespace Papers.arxiv_2505_05213

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### Stage-2 Fit Predicate and Generic Base-`B` Odometer -/

/-- Word-width fit invariant for Stage-2 FPT search at table base `fb` with `q` CISs and budget
`k`: accommodates the entire Stage-2 table block and clamped intermediate cost arithmetic. -/
@[expose] def SearchFit (w fb q k : ℕ) : Prop :=
  Fits w (fb + fptStage2Scratch q k) ∧ Fits w (3 * (k + 1) * (k + 1)) ∧ 1 ≤ fb ∧ 1 ≤ q ∧ 1 ≤ k

/-- Single-digit carry step of a base-`B` odometer at `base .. base + len - 1`. -/
@[expose] def incBaseStep : ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((base, B), (j, carry)) => do
    let dj ← Memory.read (base + j)
    if carry = 1 then
      if 1 < B ∧ dj < B - 1 then
        Memory.write (base + j) (dj + 1)
        pure (j + 1, 0)
      else
        Memory.write (base + j) 0
        pure (j + 1, 1)
    else
      pure (j + 1, 0)

/-- Increment a `len`-digit base-`B` odometer stored at `base`, returning overflow carry `0`/`1`. -/
@[expose] def incBaseProg : ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | ((base, B), len) => do
    let _ ← Memory.read 0
    let res ← iterate incBaseStep (base, B) len (0, 1)
    pure res.2

/-- Clamped base-`B` numeric value of the `len` digits stored at `base .. base + len - 1`. -/
@[expose] def baseBAt (B : ℕ) (mem : ℕ → ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => baseBAt B mem base j + min (mem (base + j)) (B - 1) * B ^ j

/-- Step recurrence for `baseBAt`. -/
theorem baseBAt_succ (B : ℕ) (mem : ℕ → ℕ) (base j : ℕ) :
    baseBAt B mem base (j + 1) = baseBAt B mem base j + min (mem (base + j)) (B - 1) * B ^ j := rfl

/-- Upper bound `baseBAt B mem base L < B ^ L` for `1 ≤ B`. -/
theorem baseBAt_lt {B : ℕ} (hB : 1 ≤ B) (mem : ℕ → ℕ) (base : ℕ) :
    ∀ L, baseBAt B mem base L < B ^ L
  | 0 => by simp [baseBAt]
  | j + 1 => by
    have ih := baseBAt_lt hB mem base j
    have hmul := Nat.mul_le_mul_right (B ^ j) (Nat.min_le_right (mem (base + j)) (B - 1))
    have hpow : B ^ (j + 1) = (B - 1) * B ^ j + B ^ j := by
      rw [pow_succ, Nat.mul_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hB]
    simp only [baseBAt]
    omega

/-- Congruence for `baseBAt` under pointwise agreement on `base .. base + L - 1`. -/
theorem baseBAt_congr {B : ℕ} {m₁ m₂ : ℕ → ℕ} {base : ℕ} :
    ∀ {L}, (∀ i < L, m₁ (base + i) = m₂ (base + i)) →
      baseBAt B m₁ base L = baseBAt B m₂ base L
  | 0, _ => rfl
  | j + 1, h => by
    unfold baseBAt
    rw [baseBAt_congr fun i hi => h i (Nat.lt_succ_of_lt hi), h j (Nat.lt_succ_self j)]

/-- `baseBAt` is `0` when all digits are `0`. -/
theorem baseBAt_zero {B : ℕ} {mem : ℕ → ℕ} {base : ℕ} :
    ∀ {L}, (∀ i < L, mem (base + i) = 0) → baseBAt B mem base L = 0
  | 0, _ => rfl
  | j + 1, h => by
    simp [baseBAt, baseBAt_zero fun i hi => h i (Nat.lt_succ_of_lt hi), h j (Nat.lt_succ_self j)]

private theorem incBaseStep_realizes :
    Realizes .exact incBaseStep
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((base, B), (j, _)) := d
        Fits w (base + j + 1) ∧ Fits w B)
      (fun _ _ => 0) := by
  unfold incBaseStep
  realize
  all_goals
    dsimp -failIfUnchanged only at *
    first | omega | (apply h.1.of_le; omega) | (apply h.2.of_le; omega)

/-- First component of `incBaseStep` always advances by `1`. -/
theorem clientResult_incBaseStep_fst (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (incBaseStep d)).1 = d.2.1 + 1 := by
  rcases d with ⟨⟨base, B⟩, ⟨j, carry⟩⟩
  unfold incBaseStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs <;> simp only [clientResult_bind_write, clientResult_pure]

/-- Realization certificate for `incBaseProg`. -/
theorem incBaseProg_realizes :
    Realizes .exact incBaseProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let ((base, B), len) := d
        Fits w (base + len) ∧ Fits w B ∧ 1 ≤ B)
      (fun _ _ => 0) := by
  unfold incBaseProg
  realize [incBaseStep_realizes]
  all_goals
    try
      rcases d with ⟨⟨base, B⟩, len⟩
      dsimp -failIfUnchanged only at *
      first | omega | (apply h.1.of_le; omega) | (apply h.2.1.of_le; omega)
  rcases d with ⟨⟨base, B⟩, len⟩
  dsimp only at *
  refine iterationSafe_of_stepInv _ _ _ _
    (fun rem (p : ℕ × ℕ) _ => p.1 + rem = len) ?_ ?_
  · intro rem ⟨j, carry⟩ t hsum
    dsimp only at *
    refine ⟨⟨h.1.of_le (by omega), h.2.1⟩, ?_⟩
    rw [clientResult_incBaseStep_fst]; dsimp only; omega
  · exact Nat.zero_add _

/-- Arithmetic, frame, and cost specification for `incBaseProg`. -/
theorem incBaseProg_spec {B : ℕ} (hB : 1 ≤ B) (base len : ℕ) (s : Memory.State) :
    let done' := (Memory.spec 0).clientResult s (incBaseProg ((base, B), len))
    let s' := (Memory.spec 0).clientState s (incBaseProg ((base, B), len))
    memoryCost (incBaseProg ((base, B), len)) s ≤ 1 + 2 * len ∧
    done' ≤ 1 ∧
    baseBAt B s'.mem base len + done' * B ^ len = baseBAt B s.mem base len + 1 ∧
    (∀ a, (a < base ∨ base + len ≤ a) → s'.mem a = s.mem a) ∧
    ((∀ i < len, s.mem (base + i) < B) → ∀ i < len, s'.mem (base + i) < B) := by
  intro done' s'
  have hc_step : ∀ (p : ℕ × ℕ) (t : Memory.State),
      memoryCost (incBaseStep ((base, B), p)) t ≤ 2 := fun _ _ => by
    unfold incBaseStep; dsimp only
    rw [memoryCost_bind', memoryCost_read]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · simp [memoryCost_pure]
  have hcost : memoryCost (incBaseProg ((base, B), len)) s ≤ 1 + 2 * len := by
    unfold incBaseProg; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind', memoryCost_pure]
    have hit := memoryCost_iterate_le_of incBaseStep 2 (base, B) hc_step len (0, 1) s
    omega
  have hinv := iterate_invariant_of incBaseStep (base, B)
    (fun rem (jc : ℕ × ℕ) t =>
      jc.1 + rem = len ∧ jc.2 ≤ 1 ∧
      (∀ a, (a < base ∨ base + jc.1 ≤ a) → t.mem a = s.mem a) ∧
      baseBAt B t.mem base jc.1 + jc.2 * B ^ jc.1 = baseBAt B s.mem base jc.1 + 1 ∧
      ((∀ i < len, s.mem (base + i) < B) → ∀ i < jc.1, t.mem (base + i) < B))
    (fun rem ⟨j, carry⟩ t ⟨hsum, hcarry, hout, hval, hdig⟩ => by
      dsimp only at hsum hcarry hout hval hdig
      have hdj : t.mem (base + j) = s.mem (base + j) := hout (base + j) (Or.inr le_rfl)
      have hpre (v : ℕ) : baseBAt B (Function.update t.mem (base + j) v) base j =
          baseBAt B t.mem base j :=
        baseBAt_congr fun i hi => Function.update_of_ne (by omega) _ _
      have hout' (v : ℕ) : ∀ a, (a < base ∨ base + (j + 1) ≤ a) →
          Function.update t.mem (base + j) v a = s.mem a := fun a ha =>
        (Function.update_of_ne (by omega) _ _).trans (hout a (by omega))
      unfold incBaseStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read]
      by_cases hc1 : carry = 1
      · rw [ite_eq_left hc1]
        by_cases hlt : 1 < B ∧ t.mem (base + j) < B - 1
        · rw [ite_eq_left hlt, clientResult_bind_write, clientState_bind_write,
            clientResult_pure, clientState_pure]
          dsimp only
          refine ⟨by omega, Nat.zero_le _, hout' _, ?_, fun hall i hi => ?_⟩
          · rw [hc1, one_mul] at hval
            have hmin1 : min (t.mem (base + j) + 1) (B - 1) = t.mem (base + j) + 1 :=
              Nat.min_eq_left (by omega)
            have hmin0 : min (s.mem (base + j)) (B - 1) = t.mem (base + j) := by
              rw [← hdj]; exact Nat.min_eq_left (by omega)
            simp only [baseBAt, hpre, Function.update_self, zero_mul, add_zero, hmin1, hmin0,
              Nat.succ_mul]
            omega
          · by_cases hij : i = j
            · subst hij; rw [Function.update_self]; omega
            · rw [Function.update_of_ne (by omega)]; exact hdig hall i (by omega)
        · rw [ite_eq_right hlt, clientResult_bind_write, clientState_bind_write,
            clientResult_pure, clientState_pure]
          dsimp only
          refine ⟨by omega, le_rfl, hout' _, ?_, fun hall i hi => ?_⟩
          · rw [hc1, one_mul] at hval
            have hge : B - 1 ≤ s.mem (base + j) := by rw [← hdj]; omega
            have hmin0 : min (s.mem (base + j)) (B - 1) = B - 1 := Nat.min_eq_right hge
            have hpow : B ^ (j + 1) = (B - 1) * B ^ j + B ^ j := by
              rw [pow_succ, Nat.mul_comm, ← Nat.succ_mul, Nat.succ_eq_add_one,
                Nat.sub_add_cancel hB]
            simp only [baseBAt, hpre, Function.update_self, Nat.zero_min, zero_mul, add_zero,
              one_mul, hmin0, hpow]
            omega
          · by_cases hij : i = j
            · subst hij; rw [Function.update_self]; omega
            · rw [Function.update_of_ne (by omega)]; exact hdig hall i (by omega)
      · rw [ite_eq_right hc1, clientResult_pure, clientState_pure]
        dsimp only
        have hc0 : carry = 0 := by omega
        refine ⟨by omega, Nat.zero_le _, fun a ha => hout a (by omega), ?_, fun hall i hi => ?_⟩
        · rw [hc0, zero_mul, add_zero] at hval
          simp only [baseBAt, hdj, zero_mul, add_zero]
          omega
        · by_cases hij : i = j
          · subst hij; rw [hdj]; exact hall i (by omega)
          · exact hdig hall i (by omega))
    (n := len) (a := (0, 1)) (s := s)
    ⟨Nat.zero_add _, le_rfl, fun _ _ => rfl, by simp [baseBAt],
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨hsum, hcarry, hout, hval, hdig⟩ := hinv
  have hfst : ((Memory.spec 0).clientResult s (iterate incBaseStep (base, B) len (0, 1))).1 =
    len := by
    omega
  rw [hfst] at hout hval hdig
  have hres_eq : done' =
      ((Memory.spec 0).clientResult s (iterate incBaseStep (base, B) len (0, 1))).2 := by
    dsimp only [done', incBaseProg]
    rw [clientResult_bind_read, clientResult_bind, clientResult_pure]
  have hs'_eq : s' = (Memory.spec 0).clientState s (iterate incBaseStep (base, B) len (0, 1)) := by
    dsimp only [s', incBaseProg]
    rw [clientState_bind_read, clientState_bind, clientState_pure]
  rw [hres_eq, hs'_eq]
  exact ⟨hcost, hcarry, hval, hout, hdig⟩

/-! ### Candidate Evaluation Subroutines (`evalCandidateProg`) -/

/-- Populate unsplit CIS membership (`col[i] = j + 1 → inBiq[i, j] = 1`). -/
@[expose] def fillUnsplitStep : (((ℕ × ℕ) × ℕ) × ℕ) → Memory.Prog ℕ
  | (((fb, q), k), i) => do
    let ci ← Memory.read (colBase fb q + i)
    if 0 < ci ∧ ci ≤ 2 * k then
      Memory.write (inBiqBase fb q k + (i * (2 * k) + (ci - 1))) 1
      pure (i + 1)
    else
      pure (i + 1)

/-- Populate split CIS membership (`guess[t] = 1 + r * 2k + j → inBiq[splitNodes[r], j] = 1`). -/
@[expose] def fillSplitStep : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) → Memory.Prog ℕ
  | ((((fb, q), k), s), t) => do
    let g ← Memory.read (guessBase fb q + t)
    if 0 < g ∧ 0 < k then
      let g1 := g - 1
      let r := g1 / (2 * k)
      let j := g1 % (2 * k)
      if r < s ∧ s ≤ q ∧ j < 2 * k then
        let i ← Memory.read (splitNodesBase fb q + r)
        if i < q then
          Memory.write (inBiqBase fb q k + (i * (2 * k) + j)) 1
          pure (t + 1)
        else
          pure (t + 1)
      else
        pure (t + 1)
    else
      pure (t + 1)

/-- Count bicliques containing CIS `i`: sum `inBiq[i * 2k + j]` for `j = 0 .. 2k - 1`. -/
@[expose] def countRowStep : ((((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((((fb, q), k), i), (j, cnt)) => do
    let b ← Memory.read (inBiqBase fb q k + (i * (2 * k) + j))
    if b = 1 ∧ cnt < 2 * k then
      pure (j + 1, cnt + 1)
    else
      pure (j + 1, cnt)

/-- Check coverage (`rowCnt ≥ 1`) and accumulate split edit cost `w_i * (rowCnt - 1)` clamped at
`k + 1`. -/
@[expose] def splitCostStep : (((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (((fb, q), k), (i, (ok, cost))) => do
    let wi ← Memory.read (cisWeightBase fb q + i)
    let (_, cnt) ← iterate countRowStep (((fb, q), k), i) (2 * k) (0, 0)
    if cnt = 0 then
      pure (i + 1, (0, cost))
    else if wi ≤ k + 1 ∧ cnt ≤ 2 * k ∧ cost ≤ k + 1 then
      let add := wi * (cnt - 1)
      if cost + add ≤ k then
        pure (i + 1, (ok, cost + add))
      else
        pure (i + 1, (ok, k + 1))
    else
      pure (i + 1, (0, k + 1))

/-- Check whether CIS `i` and CIS `p` share at least one biclique `j < 2k`. -/
@[expose] def shareBiqStep :
    (((((ℕ × ℕ) × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((((fb, q), k), (i, p))), (j, sh)) => do
    let bi ← Memory.read (inBiqBase fb q k + (i * (2 * k) + j))
    let bp ← Memory.read (inBiqBase fb q k + (p * (2 * k) + j))
    if bi = 1 ∧ bp = 1 then
      pure (j + 1, 1)
    else
      pure (j + 1, sh)

/-- Inner edge-cost accumulation loop over right CIS `p` for fixed left CIS `i`. -/
@[expose] def edgeCostInnerStep : ((((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((((fb, q), k), i), (p, cost)) => do
    let sp ← Memory.read (cisSideBase fb + p)
    if sp = 0 then
      let adj ← Memory.read (qAdjBase fb q k + (i * q + p))
      let (_, sh) ← iterate shareBiqStep (((fb, q), k), (i, p)) (2 * k) (0, 0)
      if adj ≠ sh then
        let wi ← Memory.read (cisWeightBase fb q + i)
        let wp ← Memory.read (cisWeightBase fb q + p)
        if wi ≤ k + 1 ∧ wp ≤ k + 1 ∧ cost ≤ k + 1 then
          if cost + wi * wp ≤ k then
            pure (p + 1, cost + wi * wp)
          else
            pure (p + 1, k + 1)
        else
          pure (p + 1, k + 1)
      else
        pure (p + 1, cost)
    else
      pure (p + 1, cost)

/-- Outer edge-cost accumulation loop over left CIS `i`. -/
@[expose] def edgeCostOuterStep : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((fb, q), k), (i, cost)) => do
    let si ← Memory.read (cisSideBase fb + i)
    if si = 1 then
      let (_, cost') ← iterate edgeCostInnerStep (((fb, q), k), i) q (0, cost)
      pure (i + 1, cost')
    else
      pure (i + 1, cost)

/-- Evaluate one candidate `(col, splitNodes[0..s-1], guess[0..2k-1])`, returning `1` iff every CIS
is covered and total split + edge edit cost is `≤ k`. -/
@[expose] def evalCandidateProg : (((ℕ × ℕ) × ℕ) × ℕ) → Memory.Prog ℕ
  | (((fb, q), k), s) => do
    fillRange ((inBiqBase fb q k, 0), q * (2 * k))
    let _ ← iterate fillUnsplitStep ((fb, q), k) q 0
    let _ ← iterate fillSplitStep (((fb, q), k), s) (2 * k) 0
    let (_, (ok, cost1)) ← iterate splitCostStep ((fb, q), k) q (0, (1, 0))
    if ok = 1 ∧ cost1 ≤ k then
      let (_, cost2) ← iterate edgeCostOuterStep ((fb, q), k) q (0, cost1)
      if cost2 ≤ k then pure 1 else pure 0
    else
      pure 0

/-! ### Realization Certificates -/

private theorem fillUnsplitStep_realizes :
    Realizes .exact fillUnsplitStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let (((fb, q), k), i) := d
        SearchFit w fb q k ∧ i < q)
      (fun _ _ => 0) := by
  unfold fillUnsplitStep
  realize
  all_goals
    rcases d with ⟨⟨⟨fb, q⟩, k⟩, i⟩
    obtain ⟨⟨h1, _, _, _, _⟩, hi⟩ := h
    simp only [colBase_offset, inBiqBase_offset, fptStage2Scratch_offset] at *
    first | omega | (apply h1.of_le; nlinarith) |
      (apply h1.of_le; have : s.mem (fb + 2 * q + i) - 1 < 2 * k := by omega
       nlinarith)

/-- `fillUnsplitStep` advances its index by `1`. -/
theorem clientResult_fillUnsplitStep (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (fillUnsplitStep d) = d.2 + 1 := by
  rcases d with ⟨⟨⟨fb, q⟩, k⟩, i⟩
  unfold fillUnsplitStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs <;> simp only [clientResult_bind_write, clientResult_pure]

private theorem fillSplitStep_realizes :
    Realizes .exact fillSplitStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let ((((fb, q), k), s), t) := d
        SearchFit w fb q k ∧ s ≤ q ∧ t < 2 * k)
      (fun _ _ => 0) := by
  unfold fillSplitStep
  realize
  all_goals
    obtain ⟨⟨h1, _, _, _, _⟩, hs, ht⟩ := h
    simp only [guessBase_offset, splitNodesBase_offset, inBiqBase_offset,
      fptStage2Scratch_offset] at *
    first | omega | (apply h1.of_le; nlinarith)

/-- `fillSplitStep` advances its index by `1`. -/
theorem clientResult_fillSplitStep (d : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (fillSplitStep d) = d.2 + 1 := by
  rcases d with ⟨⟨⟨⟨fb, q⟩, k⟩, sLen⟩, t⟩
  unfold fillSplitStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_read]
    split_ifs <;> simp only [clientResult_bind_write, clientResult_pure]
  · rw [clientResult_pure]
  · rw [clientResult_pure]

private theorem countRowStep_realizes :
    Realizes .exact countRowStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((((fb, q), k), i), (j, cnt)) := d
        SearchFit w fb q k ∧ i < q ∧ j < 2 * k ∧ cnt ≤ 2 * k)
      (fun _ _ => 0) := by
  unfold countRowStep
  realize
  all_goals
    obtain ⟨⟨h1, _, _, _, _⟩, hi, hj, hcnt⟩ := h
    simp only [inBiqBase_offset, fptStage2Scratch_offset] at *
    first | omega | (apply h1.of_le; nlinarith)

/-- First-component step and count bound for `countRowStep`. -/
theorem clientResult_countRowStep (d : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    let ((((_, _), k), _), (j, cnt)) := d
    let r := (Memory.spec 0).clientResult s (countRowStep d)
    r.1 = j + 1 ∧ (cnt ≤ 2 * k → r.2 ≤ 2 * k) := by
  rcases d with ⟨⟨⟨⟨fb, q⟩, k⟩, i⟩, ⟨j, cnt⟩⟩
  unfold countRowStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs <;> simp only [clientResult_pure]
  · exact ⟨trivial, fun _ => by omega⟩
  · exact ⟨trivial, fun h => h⟩

private theorem splitCostStep_realizes :
    Realizes .exact splitCostStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        let (((fb, q), k), (i, (_, cost))) := d
        SearchFit w fb q k ∧ i < q ∧ cost ≤ k + 1)
      (fun _ _ => 0) := by
  unfold splitCostStep
  realize [countRowStep_realizes]
  all_goals
    try
      rcases d with ⟨⟨⟨fb, q⟩, k⟩, ⟨i, ⟨ok, cost⟩⟩⟩
      obtain ⟨⟨h1, h2, _, _, _⟩, hi, hcost⟩ := h
      simp only [cisWeightBase_offset] at *
      first
      | omega
      | (apply h1.of_le; omega)
      | (apply h2.of_le
         have : ((Memory.spec 0).clientResult s
           (iterate countRowStep (((fb, q), k), i) (2 * k) (0, 0))).2 - 1 ≤ 2 * k := by omega
         nlinarith)
  rcases d with ⟨⟨⟨fb, q⟩, k⟩, ⟨i, ⟨ok, cost⟩⟩⟩
  dsimp only at *
  refine iterationSafe_of_stepInv _ _ _ _
    (fun rem (p : ℕ × ℕ) _ => p.1 + rem = 2 * k ∧ p.2 ≤ 2 * k) ?_ ?_
  · intro rem ⟨j, cnt⟩ t ⟨hsum, hcnt⟩
    dsimp only at *
    refine ⟨⟨h.1, h.2.1, by omega, hcnt⟩, ?_, ?_⟩
    · rw [(clientResult_countRowStep _ t).1]; dsimp only; omega
    · exact (clientResult_countRowStep _ t).2 hcnt
  · exact ⟨Nat.zero_add _, Nat.zero_le _⟩

/-- First-component step and clamped cost bound for `splitCostStep`. -/
theorem clientResult_splitCostStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    let (((_, _), k), (i, (_, cost))) := d
    let r := (Memory.spec 0).clientResult s (splitCostStep d)
    r.1 = i + 1 ∧ (cost ≤ k + 1 → r.2.2 ≤ k + 1) := by
  rcases d with ⟨⟨⟨fb, q⟩, k⟩, ⟨i, ⟨ok, cost⟩⟩⟩
  unfold splitCostStep; dsimp only
  rw [clientResult_bind_read, clientResult_bind]
  split_ifs <;> simp only [clientResult_pure]
  · exact ⟨trivial, fun h => h⟩
  · exact ⟨trivial, fun _ => by omega⟩
  · exact ⟨trivial, fun _ => le_rfl⟩
  · exact ⟨trivial, fun _ => le_rfl⟩

private theorem clientResult_splitCostLoop (fb q k : ℕ) :
    ∀ m (st : ℕ × (ℕ × ℕ)) (s : Memory.State), st.2.2 ≤ k + 1 →
      ((Memory.spec 0).clientResult s
        (iterate splitCostStep ((fb, q), k) m st)).2.2 ≤ k + 1
  | 0, _, _, h => h
  | m + 1, st, s, h => by
    dsimp only [iterate]; rw [clientResult_bind]
    exact clientResult_splitCostLoop fb q k m _ _
      ((clientResult_splitCostStep (((fb, q), k), st) s).2 h)

private theorem shareBiqStep_realizes :
    Realizes .exact shareBiqStep
      (WordEncoding.encode (α := ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let (((((fb, q), k), (i, p))), (j, _)) := d
        SearchFit w fb q k ∧ i < q ∧ p < q ∧ j < 2 * k)
      (fun _ _ => 0) := by
  unfold shareBiqStep
  realize
  all_goals
    obtain ⟨⟨h1, _, _, _, _⟩, hi, hp, hj⟩ := h
    simp only [inBiqBase_offset, fptStage2Scratch_offset] at *
    first | omega | (apply h1.of_le; nlinarith)

/-- First component of `shareBiqStep` always advances by `1`. -/
theorem clientResult_shareBiqStep_fst
    (d : ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (shareBiqStep d)).1 = d.2.1 + 1 := by
  rcases d with ⟨⟨⟨⟨fb, q⟩, k⟩, ⟨i, p⟩⟩, ⟨j, sh⟩⟩
  unfold shareBiqStep; dsimp only
  rw [clientResult_bind_read, clientResult_bind_read]
  split_ifs <;> simp only [clientResult_pure]

private theorem edgeCostInnerStep_realizes :
    Realizes .exact edgeCostInnerStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((((fb, q), k), i), (p, cost)) := d
        SearchFit w fb q k ∧ i < q ∧ p < q ∧ cost ≤ k + 1)
      (fun _ _ => 0) := by
  unfold edgeCostInnerStep
  realize [shareBiqStep_realizes]
  all_goals
    try
      obtain ⟨⟨h1, h2, _, _, _⟩, hi, hp, hcost⟩ := h
      rw [cisSideBase_offset] at *
      simp only [cisWeightBase_offset] at *
      first | omega | (apply h1.of_le; nlinarith) | (apply h2.of_le; nlinarith)
  refine iterationSafe_of_stepInv _ _ _ _
    (fun rem (st : ℕ × ℕ) _ => st.1 + rem = 2 * d.1.1.2) ?_ ?_
  · intro rem ⟨j, sh⟩ t hsum
    dsimp only at *
    refine ⟨⟨h.1, h.2.1, h.2.2.1, by omega⟩, ?_⟩
    rw [clientResult_shareBiqStep_fst]; dsimp only; omega
  · exact Nat.zero_add _

/-- First-component step and clamped cost bound for `edgeCostInnerStep`. -/
theorem clientResult_edgeCostInnerStep
    (d : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    let ((((_, _), k), _), (p, cost)) := d
    let r := (Memory.spec 0).clientResult s (edgeCostInnerStep d)
    r.1 = p + 1 ∧ (cost ≤ k + 1 → r.2 ≤ k + 1) := by
  rcases d with ⟨⟨⟨⟨fb, q⟩, k⟩, i⟩, ⟨p, cost⟩⟩
  unfold edgeCostInnerStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_read, clientResult_bind]
    split_ifs
    · rw [clientResult_bind_read, clientResult_bind_read]
      split_ifs <;> simp only [clientResult_pure]
      · exact ⟨trivial, fun _ => by omega⟩
      · exact ⟨trivial, fun _ => le_rfl⟩
      · exact ⟨trivial, fun _ => le_rfl⟩
    · rw [clientResult_pure]; exact ⟨rfl, fun h => h⟩
  · rw [clientResult_pure]; exact ⟨rfl, fun h => h⟩

private theorem clientResult_edgeCostInnerLoop (fb q k i : ℕ) :
    ∀ m (st : ℕ × ℕ) (s : Memory.State), st.2 ≤ k + 1 →
      ((Memory.spec 0).clientResult s
        (iterate edgeCostInnerStep (((fb, q), k), i) m st)).2 ≤ k + 1
  | 0, _, _, h => h
  | m + 1, st, s, h => by
    dsimp only [iterate]; rw [clientResult_bind]
    exact clientResult_edgeCostInnerLoop fb q k i m _ _
      ((clientResult_edgeCostInnerStep ((((fb, q), k), i), st) s).2 h)

private theorem edgeCostOuterStep_realizes :
    Realizes .exact edgeCostOuterStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let (((fb, q), k), (i, cost)) := d
        SearchFit w fb q k ∧ i < q ∧ cost ≤ k + 1)
      (fun _ _ => 0) := by
  unfold edgeCostOuterStep
  realize [edgeCostInnerStep_realizes]
  all_goals
    try
      obtain ⟨⟨h1, _, _, _, _⟩, hi, hcost⟩ := h
      try rw [cisSideBase_offset] at *
      simp only [fptStage2Scratch_offset] at *
      first | omega | (apply h1.of_le; omega)
  refine iterationSafe_of_stepInv _ _ _ _
    (fun rem (st : ℕ × ℕ) _ => st.1 + rem = d.1.1.2 ∧ st.2 ≤ d.1.2 + 1) ?_ ?_
  · intro rem ⟨p, cost⟩ t ⟨hsum, hcost⟩
    dsimp only at *
    refine ⟨⟨h.1, h.2.1, by omega, hcost⟩, ?_, ?_⟩
    · rw [(clientResult_edgeCostInnerStep _ t).1]; dsimp only; omega
    · exact (clientResult_edgeCostInnerStep _ t).2 hcost
  · exact ⟨Nat.zero_add _, h.2.2⟩

/-- First-component step and clamped cost bound for `edgeCostOuterStep`. -/
theorem clientResult_edgeCostOuterStep
    (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    let (((_, _), k), (i, cost)) := d
    let r := (Memory.spec 0).clientResult s (edgeCostOuterStep d)
    r.1 = i + 1 ∧ (cost ≤ k + 1 → r.2 ≤ k + 1) := by
  rcases d with ⟨⟨⟨fb, q⟩, k⟩, ⟨i, cost⟩⟩
  unfold edgeCostOuterStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind, clientResult_pure]
    exact ⟨rfl, fun h => clientResult_edgeCostInnerLoop fb q k i q (0, cost) s h⟩
  · rw [clientResult_pure]; exact ⟨rfl, fun h => h⟩

/-- Realization certificate for `evalCandidateProg`. -/
theorem evalCandidateProg_realizes :
    Realizes .exact evalCandidateProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let (((fb, q), k), s) := d
        SearchFit w fb q k ∧ s ≤ q)
      (fun _ _ => 0) := by
  unfold evalCandidateProg
  realize [fillRange_realizes, fillUnsplitStep_realizes, fillSplitStep_realizes,
    splitCostStep_realizes, edgeCostOuterStep_realizes]
  all_goals
    try
      obtain ⟨⟨h1, _, _, _, _⟩, hs⟩ := h
      simp only [inBiqBase_offset, fptStage2Scratch_offset] at *
      first | omega | (apply h1.of_le; nlinarith)
  · refine iterationSafe_of_stepInv _ _ _ _
      (fun rem (i : ℕ) _ => i + rem = d.1.1.2) ?_ ?_
    · intro rem i t hsum
      dsimp only at *
      refine ⟨⟨h.1, by omega⟩, ?_⟩
      rw [clientResult_fillUnsplitStep]; dsimp only; omega
    · exact Nat.zero_add _
  · refine iterationSafe_of_stepInv _ _ _ _
      (fun rem (idx : ℕ) _ => idx + rem = 2 * d.1.2) ?_ ?_
    · intro rem idx t hsum
      dsimp only at *
      refine ⟨⟨h.1, h.2, by omega⟩, ?_⟩
      rw [clientResult_fillSplitStep]; dsimp only; omega
    · exact Nat.zero_add _
  · refine iterationSafe_of_stepInv _ _ _ _
      (fun rem (st : ℕ × (ℕ × ℕ)) _ => st.1 + rem = d.1.1.2 ∧ st.2.2 ≤ d.1.2 + 1) ?_ ?_
    · intro rem ⟨i, ⟨ok, cost⟩⟩ t ⟨hsum, hcost⟩
      dsimp only at *
      refine ⟨⟨h.1, by omega, hcost⟩, ?_, ?_⟩
      · rw [(clientResult_splitCostStep _ t).1]; dsimp only; omega
      · exact (clientResult_splitCostStep _ t).2 hcost
    · exact ⟨Nat.zero_add _, Nat.zero_le _⟩
  · refine iterationSafe_of_stepInv _ _ _ _
      (fun rem (st : ℕ × ℕ) _ => st.1 + rem = d.1.1.2 ∧ st.2 ≤ d.1.2 + 1) ?_ ?_
    · intro rem ⟨i, cost⟩ t ⟨hsum, hcost⟩
      dsimp only at *
      refine ⟨⟨h.1, by omega, hcost⟩, ?_, ?_⟩
      · rw [(clientResult_edgeCostOuterStep _ t).1]; dsimp only; omega
      · exact (clientResult_edgeCostOuterStep _ t).2 hcost
    · exact ⟨Nat.zero_add _, clientResult_splitCostLoop _ _ _ _ _ _ (Nat.zero_le _)⟩

/-- Frame lemma: `evalCandidateProg` only modifies addresses `≥ inBiqBase fb q k`. -/
theorem evalCandidateProg_preserves_below_inBiq {fb q k sLen : ℕ}
    (s : Memory.State) (a : ℕ) (ha : a < inBiqBase fb q k) :
    ((Memory.spec 0).clientState s (evalCandidateProg (((fb, q), k), sLen))).mem a = s.mem a := by
  have hp_unsplit : ∀ m j u,
      ((Memory.spec 0).clientState u (iterate fillUnsplitStep ((fb, q), k) m j)).mem a =
        u.mem a := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro j u; dsimp only [iterate]; rw [clientState_bind, ih]
      unfold fillUnsplitStep; dsimp only; rw [clientState_bind_read]
      split_ifs
      · rw [clientState_bind_write, clientState_pure]; dsimp only
        exact Function.update_of_ne (by omega) _ _
      · rw [clientState_pure]
  have hp_split : ∀ m j u,
      ((Memory.spec 0).clientState u
        (iterate fillSplitStep (((fb, q), k), sLen) m j)).mem a = u.mem a := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro j u; dsimp only [iterate]; rw [clientState_bind, ih]
      unfold fillSplitStep; dsimp only; rw [clientState_bind_read]
      split_ifs
      · rw [clientState_bind_read]
        split_ifs
        · rw [clientState_bind_write, clientState_pure]; dsimp only
          exact Function.update_of_ne (by omega) _ _
        · rw [clientState_pure]
      · rw [clientState_pure]
      · rw [clientState_pure]
  have hp_cnt : ∀ idx m p u,
      (Memory.spec 0).clientState u (iterate countRowStep (((fb, q), k), idx) m p) = u := by
    intro idx m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro ⟨j, c⟩ u; dsimp only [iterate]; rw [clientState_bind, ih]
      unfold countRowStep; dsimp only; rw [clientState_bind_read]
      split_ifs <;> rw [clientState_pure]
  have hp_sc : ∀ m p u,
      (Memory.spec 0).clientState u (iterate splitCostStep ((fb, q), k) m p) = u := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro ⟨idx, ⟨ok, c⟩⟩ u; dsimp only [iterate]; rw [clientState_bind, ih]
      unfold splitCostStep; dsimp only; rw [clientState_bind_read, clientState_bind, hp_cnt]
      split_ifs <;> rw [clientState_pure]
  have hp_sh : ∀ ip m p u,
      (Memory.spec 0).clientState u (iterate shareBiqStep (((fb, q), k), ip) m p) = u := by
    intro ip m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro ⟨j, sh⟩ u; dsimp only [iterate]; rw [clientState_bind, ih]
      unfold shareBiqStep; dsimp only; rw [clientState_bind_read, clientState_bind_read]
      split_ifs <;> rw [clientState_pure]
  have hp_ei : ∀ idx m p u,
      (Memory.spec 0).clientState u
        (iterate edgeCostInnerStep (((fb, q), k), idx) m p) = u := by
    intro idx m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro ⟨p, c⟩ u; dsimp only [iterate]; rw [clientState_bind, ih]
      unfold edgeCostInnerStep; dsimp only; rw [clientState_bind_read]
      split_ifs
      · rw [clientState_bind_read, clientState_bind, hp_sh]
        split_ifs
        · rw [clientState_bind_read, clientState_bind_read]; split_ifs <;> rw [clientState_pure]
        · rw [clientState_pure]
      · rw [clientState_pure]
  have hp_eo : ∀ m p u,
      (Memory.spec 0).clientState u (iterate edgeCostOuterStep ((fb, q), k) m p) = u := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro ⟨idx, c⟩ u; dsimp only [iterate]; rw [clientState_bind, ih]
      unfold edgeCostOuterStep; dsimp only; rw [clientState_bind_read]
      split_ifs
      · rw [clientState_bind, hp_ei, clientState_pure]
      · rw [clientState_pure]
  unfold evalCandidateProg; dsimp only
  rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, hp_sc]
  split_ifs
  · rw [clientState_bind, hp_eo]
    split_ifs <;>
      rw [clientState_pure, hp_split, hp_unsplit, (fillRange_spec _ _ _ s).2 a (Or.inl ha)]
  · rw [clientState_pure, hp_split, hp_unsplit, (fillRange_spec _ _ _ s).2 a (Or.inl ha)]

/-! ### `ValidHistory` Certificates for Odometer and Candidate Evaluation -/

private theorem validHistory_incBaseStep {w fr base B j carry : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hj : base + j < fr) (hB : Fits w B) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (incBaseStep ((base, B), (j, carry)))) := by
  unfold incBaseStep; dsimp only
  have ha : base + j < s.frontier := by have := hs.2; omega
  refine validHistory_read_bind ha ?_
  split_ifs with hc hlt
  · exact validHistory_write_bind ha (hB.of_le (by omega)) (validHistory_pure _ _ _)
  · exact validHistory_write_bind ha (fits_zero w) (validHistory_pure _ _ _)
  · exact validHistory_pure _ _ _

/-- `ValidHistory` certificate for `incBaseProg`. -/
theorem validHistory_incBaseProg {w fr base B len : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfr : 1 ≤ fr) (hend : base + len ≤ fr) (hB : Fits w B) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (incBaseProg ((base, B), len))) := by
  unfold incBaseProg; dsimp only
  refine validHistory_read_bind (by have := hs.2; omega) ?_
  refine validHistory_bind_step
    (validHistory_iterate_fst (Inv := MemReady w fr) (body := incBaseStep) (d := (base, B))
      len 0 1
      (fun j hj carry t ht =>
        ⟨validHistory_incBaseStep ht (by omega) hB, clientResult_incBaseStep_fst _ t⟩) hs)
    (validHistory_pure _ _ _)

private theorem validHistory_fillUnsplitStep {w fr fb q k i : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfit : SearchFit w fb q k)
    (hfr : fb + fptStage2Scratch q k ≤ fr) (hi : i < q) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillUnsplitStep (((fb, q), k), i))) := by
  unfold fillUnsplitStep; dsimp only
  have ha1 : colBase fb q + i < s.frontier := by
    have := hs.2; simp only [colBase_offset, fptStage2Scratch_offset] at *; omega
  refine validHistory_read_bind ha1 ?_
  split_ifs with hc
  · have ha2 : inBiqBase fb q k + (i * (2 * k) + (s.mem (colBase fb q + i) - 1)) < s.frontier := by
      have := hs.2; simp only [inBiqBase_offset, fptStage2Scratch_offset] at *
      have hsub : s.mem (colBase fb q + i) - 1 < 2 * k := by omega
      nlinarith
    exact validHistory_write_bind ha2 (hfit.1.of_le (by have := hfit.2.2.1; omega))
      (validHistory_pure _ _ _)
  · exact validHistory_pure _ _ _

private theorem validHistory_fillSplitStep {w fr fb q k sLen t : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfit : SearchFit w fb q k)
    (hfr : fb + fptStage2Scratch q k ≤ fr) (ht : t < 2 * k) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillSplitStep ((((fb, q), k), sLen), t))) := by
  unfold fillSplitStep; dsimp only
  have ha1 : guessBase fb q + t < s.frontier := by
    have := hs.2; simp only [guessBase_offset, fptStage2Scratch_offset] at *; omega
  refine validHistory_read_bind ha1 ?_
  split_ifs with h1c h2c
  · have ha2 : splitNodesBase fb q + (s.mem (guessBase fb q + t) - 1) / (2 * k) < s.frontier := by
      have := hs.2; simp only [splitNodesBase_offset, fptStage2Scratch_offset] at *; omega
    refine validHistory_read_bind ha2 ?_
    split_ifs with h3c
    · have ha3 : inBiqBase fb q k +
          (s.mem (splitNodesBase fb q + (s.mem (guessBase fb q + t) - 1) / (2 * k)) * (2 * k) +
            (s.mem (guessBase fb q + t) - 1) % (2 * k)) < s.frontier := by
        have := hs.2; simp only [inBiqBase_offset, fptStage2Scratch_offset] at *; nlinarith
      exact validHistory_write_bind ha3 (hfit.1.of_le (by have := hfit.2.2.1; omega))
        (validHistory_pure _ _ _)
    · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

private theorem validHistory_countRowStep {w fr fb q k i j cnt : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfr : fb + fptStage2Scratch q k ≤ fr) (hi : i < q) (hj : j < 2 * k) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (countRowStep ((((fb, q), k), i), (j, cnt)))) := by
  unfold countRowStep; dsimp only
  have ha : inBiqBase fb q k + (i * (2 * k) + j) < s.frontier := by
    have := hs.2; simp only [inBiqBase_offset, fptStage2Scratch_offset] at *; nlinarith
  exact validHistory_read_bind ha (by split_ifs <;> exact validHistory_pure _ _ _)

private theorem validHistory_splitCostStep {w fr fb q k i ok cost : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfr : fb + fptStage2Scratch q k ≤ fr) (hi : i < q) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (splitCostStep (((fb, q), k), (i, (ok, cost))))) := by
  unfold splitCostStep; dsimp only
  have ha : cisWeightBase fb q + i < s.frontier := by
    have := hs.2; simp only [cisWeightBase_offset] at *; omega
  refine validHistory_read_bind ha ?_
  refine validHistory_bind_step
    (validHistory_iterate_fst (Inv := MemReady w fr) (body := countRowStep)
      (d := (((fb, q), k), i)) (2 * k) 0 0
      (fun j hj c t ht =>
        ⟨validHistory_countRowStep ht hfr hi (by omega), (clientResult_countRowStep _ t).1⟩) hs)
    (by split_ifs <;> exact validHistory_pure _ _ _)

private theorem validHistory_shareBiqStep {w fr fb q k i p j sh : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfr : fb + fptStage2Scratch q k ≤ fr)
    (hi : i < q) (hp : p < q) (hj : j < 2 * k) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (shareBiqStep (((((fb, q), k), (i, p))), (j, sh)))) := by
  unfold shareBiqStep; dsimp only
  have hai : inBiqBase fb q k + (i * (2 * k) + j) < s.frontier := by
    have := hs.2; simp only [inBiqBase_offset, fptStage2Scratch_offset] at *; nlinarith
  have hap : inBiqBase fb q k + (p * (2 * k) + j) < s.frontier := by
    have := hs.2; simp only [inBiqBase_offset, fptStage2Scratch_offset] at *; nlinarith
  exact validHistory_read_bind hai
    (validHistory_read_bind hap (by split_ifs <;> exact validHistory_pure _ _ _))

private theorem validHistory_edgeCostInnerStep {w fr fb q k i p cost : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfr : fb + fptStage2Scratch q k ≤ fr) (hi : i < q) (hp : p < q) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (edgeCostInnerStep ((((fb, q), k), i), (p, cost)))) := by
  unfold edgeCostInnerStep; dsimp only
  have hasp : cisSideBase fb + p < s.frontier := by
    have := hs.2; rw [cisSideBase_offset]; simp only [fptStage2Scratch_offset] at hfr; omega
  refine validHistory_read_bind hasp ?_
  split_ifs
  · have haadj : qAdjBase fb q k + (i * q + p) < s.frontier := by
      have := hs.2; simp only [qAdjBase_offset, fptStage2Scratch_offset] at *; nlinarith
    refine validHistory_read_bind haadj ?_
    have hsh := validHistory_iterate_fst (Inv := MemReady w fr) (body := shareBiqStep)
      (d := (((fb, q), k), (i, p))) (2 * k) 0 0
      (fun j hj sh t ht =>
        ⟨validHistory_shareBiqStep ht hfr hi hp (by omega), clientResult_shareBiqStep_fst _ t⟩) hs
    refine validHistory_bind_step hsh ?_
    have hs' := MonotoneMemInv.pres hs hsh
    set s' := (Memory.spec 0).clientState s
      (iterate shareBiqStep (((fb, q), k), (i, p)) (2 * k) (0, 0))
    split_ifs
    · have hawi : cisWeightBase fb q + i < s'.frontier := by
        have := hs'.2; simp only [cisWeightBase_offset] at *; omega
      have hawp : cisWeightBase fb q + p < s'.frontier := by
        have := hs'.2; simp only [cisWeightBase_offset] at *; omega
      exact validHistory_read_bind hawi
        (validHistory_read_bind hawp (by split_ifs <;> exact validHistory_pure _ _ _))
    · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

private theorem validHistory_edgeCostOuterStep {w fr fb q k i cost : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfr : fb + fptStage2Scratch q k ≤ fr) (hi : i < q) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (edgeCostOuterStep (((fb, q), k), (i, cost)))) := by
  unfold edgeCostOuterStep; dsimp only
  have hasi : cisSideBase fb + i < s.frontier := by
    have := hs.2; rw [cisSideBase_offset]; simp only [fptStage2Scratch_offset] at hfr; omega
  refine validHistory_read_bind hasi ?_
  split_ifs
  · refine validHistory_bind_step
      (validHistory_iterate_fst (Inv := MemReady w fr) (body := edgeCostInnerStep)
        (d := (((fb, q), k), i)) q 0 cost
        (fun p hp c t ht =>
          ⟨validHistory_edgeCostInnerStep ht hfr hi (by omega),
            (clientResult_edgeCostInnerStep _ t).1⟩) hs)
      (validHistory_pure _ _ _)
  · exact validHistory_pure _ _ _

/-- `ValidHistory` certificate for `evalCandidateProg`. -/
theorem validHistory_evalCandidateProg {w fr fb q k sLen : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfit : SearchFit w fb q k)
    (hfr : fb + fptStage2Scratch q k ≤ fr) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (evalCandidateProg (((fb, q), k), sLen))) := by
  unfold evalCandidateProg; dsimp only
  have h0 := validHistory_fillRange hs (d := ((inBiqBase fb q k, 0), q * (2 * k)))
    (by simp only [inBiqBase_offset, fptStage2Scratch_offset] at hfr ⊢; omega) (fits_zero w)
  refine validHistory_bind_step h0 ?_
  have hs0 := MonotoneMemInv.pres hs h0
  have h1 := validHistory_iterate_nat (Inv := MemReady w fr) (body := fillUnsplitStep)
    (d := ((fb, q), k)) q 0
    (fun i hi t ht => ⟨validHistory_fillUnsplitStep ht hfit hfr (by omega),
      clientResult_fillUnsplitStep _ t⟩) hs0
  refine validHistory_bind_step h1 ?_
  have hs1 := MonotoneMemInv.pres hs0 h1
  have h2 := validHistory_iterate_nat (Inv := MemReady w fr) (body := fillSplitStep)
    (d := (((fb, q), k), sLen)) (2 * k) 0
    (fun idx hidx t ht => ⟨validHistory_fillSplitStep ht hfit hfr (by omega),
      clientResult_fillSplitStep _ t⟩) hs1
  refine validHistory_bind_step h2 ?_
  have hs2 := MonotoneMemInv.pres hs1 h2
  have h3 := validHistory_iterate_fst (Inv := MemReady w fr) (body := splitCostStep)
    (d := ((fb, q), k)) q 0 (1, 0)
    (fun i hi st t ht => ⟨validHistory_splitCostStep ht hfr (by omega),
      (clientResult_splitCostStep _ t).1⟩) hs2
  refine validHistory_bind_step h3 ?_
  have hs3 := MonotoneMemInv.pres hs2 h3
  split_ifs
  · refine validHistory_bind_step
      (validHistory_iterate_fst (Inv := MemReady w fr) (body := edgeCostOuterStep)
        (d := ((fb, q), k)) q 0 _
        (fun i hi c t ht => ⟨validHistory_edgeCostOuterStep ht hfr (by omega),
          (clientResult_edgeCostOuterStep _ t).1⟩) hs3)
      (by split_ifs <;> exact validHistory_pure _ _ _)
  · exact validHistory_pure _ _ _

/-! ### Semantic Evaluation and Cost API for Candidate Evaluation -/

/-- Every `fillUnsplitStep` executes at most `2` memory operations. -/
theorem memoryCost_fillUnsplitStep_le (fb q k i : ℕ) (s : Memory.State) :
    memoryCost (fillUnsplitStep (((fb, q), k), i)) s ≤ 2 := by
  unfold fillUnsplitStep; dsimp only; rw [memoryCost_bind', memoryCost_read]
  split_ifs
  · exact le_rfl
  · simp [memoryCost_pure]

/-- Evaluation of `fillUnsplitStep` when `0 < ci ≤ 2 * k`. -/
theorem fillUnsplitStep_eval_pos {fb q k i ci : ℕ} {s : Memory.State}
    (hci : s.mem (colBase fb q + i) = ci) (hpos : 0 < ci ∧ ci ≤ 2 * k) :
    (Memory.spec 0).clientResult s (fillUnsplitStep (((fb, q), k), i)) = i + 1 ∧
    (Memory.spec 0).clientState s (fillUnsplitStep (((fb, q), k), i)) =
      ⟨Function.update s.mem (inBiqBase fb q k + (i * (2 * k) + (ci - 1))) 1, s.frontier⟩ := by
  unfold fillUnsplitStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hci, ite_eq_left hpos,
    clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation of `fillUnsplitStep` when `¬(0 < ci ∧ ci ≤ 2 * k)`. -/
theorem fillUnsplitStep_eval_zero {fb q k i ci : ℕ} {s : Memory.State}
    (hci : s.mem (colBase fb q + i) = ci) (hnot : ¬(0 < ci ∧ ci ≤ 2 * k)) :
    (Memory.spec 0).clientResult s (fillUnsplitStep (((fb, q), k), i)) = i + 1 ∧
    (Memory.spec 0).clientState s (fillUnsplitStep (((fb, q), k), i)) = s := by
  unfold fillUnsplitStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hci, ite_eq_right hnot,
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Every `fillSplitStep` executes at most `3` memory operations. -/
theorem memoryCost_fillSplitStep_le (fb q k sLen t : ℕ) (s : Memory.State) :
    memoryCost (fillSplitStep ((((fb, q), k), sLen), t)) s ≤ 3 := by
  unfold fillSplitStep; dsimp only; rw [memoryCost_bind', memoryCost_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_read]
    split_ifs
    · exact le_rfl
    · simp [memoryCost_pure]
  · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

/-- Evaluation of `fillSplitStep` when a valid split-node assignment is written. -/
theorem fillSplitStep_eval_write {fb q k sLen t g i0 : ℕ} {s : Memory.State}
    (hg : s.mem (guessBase fb q + t) = g) (hgpos : 0 < g ∧ 0 < k)
    (hbd : (g - 1) / (2 * k) < sLen ∧ sLen ≤ q ∧ (g - 1) % (2 * k) < 2 * k)
    (hsn : s.mem (splitNodesBase fb q + (g - 1) / (2 * k)) = i0) (hi0 : i0 < q) :
    (Memory.spec 0).clientResult s (fillSplitStep ((((fb, q), k), sLen), t)) = t + 1 ∧
    (Memory.spec 0).clientState s (fillSplitStep ((((fb, q), k), sLen), t)) =
      ⟨Function.update s.mem (inBiqBase fb q k + (i0 * (2 * k) + (g - 1) % (2 * k))) 1,
        s.frontier⟩ := by
  unfold fillSplitStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hg, ite_eq_left hgpos, ite_eq_left hbd,
    clientResult_bind_read, clientState_bind_read, hsn, ite_eq_left hi0,
    clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation of `fillSplitStep` when `g = 0`. -/
theorem fillSplitStep_eval_zero {fb q k sLen t : ℕ} {s : Memory.State}
    (hg : s.mem (guessBase fb q + t) = 0) :
    (Memory.spec 0).clientResult s (fillSplitStep ((((fb, q), k), sLen), t)) = t + 1 ∧
    (Memory.spec 0).clientState s (fillSplitStep ((((fb, q), k), sLen), t)) = s := by
  unfold fillSplitStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hg,
    ite_eq_right (fun h => Nat.lt_irrefl 0 h.1), clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Every `countRowStep` executes at most `1` memory operation. -/
theorem memoryCost_countRowStep_le (fb q k i : ℕ) (p : ℕ × ℕ) (s : Memory.State) :
    memoryCost (countRowStep ((((fb, q), k), i), p)) s ≤ 1 := by
  rcases p with ⟨j, cnt⟩
  unfold countRowStep; dsimp only; rw [memoryCost_bind', memoryCost_read]
  split_ifs <;> simp [memoryCost_pure]

/-- Evaluation of `countRowStep` when `inBiq[i, j] = 1` and `cnt < 2 * k`. -/
theorem countRowStep_eval_one {fb q k i j cnt : ℕ} {s : Memory.State}
    (hb : s.mem (inBiqBase fb q k + (i * (2 * k) + j)) = 1) (hcnt : cnt < 2 * k) :
    (Memory.spec 0).clientResult s (countRowStep ((((fb, q), k), i), (j, cnt))) =
      (j + 1, cnt + 1) ∧
    (Memory.spec 0).clientState s (countRowStep ((((fb, q), k), i), (j, cnt))) = s := by
  unfold countRowStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left ⟨hb, hcnt⟩,
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation of `countRowStep` when `inBiq[i, j] ≠ 1`. -/
theorem countRowStep_eval_zero {fb q k i j cnt : ℕ} {s : Memory.State}
    (hb : s.mem (inBiqBase fb q k + (i * (2 * k) + j)) ≠ 1) :
    (Memory.spec 0).clientResult s (countRowStep ((((fb, q), k), i), (j, cnt))) = (j + 1, cnt) ∧
    (Memory.spec 0).clientState s (countRowStep ((((fb, q), k), i), (j, cnt))) = s := by
  unfold countRowStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_right (fun h => hb h.1),
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Every `splitCostStep` executes at most `2 * k + 1` memory operations. -/
theorem memoryCost_splitCostStep_le (fb q k : ℕ) (p : ℕ × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (splitCostStep (((fb, q), k), p)) s ≤ 2 * k + 1 := by
  rcases p with ⟨i, ⟨ok, cost⟩⟩
  unfold splitCostStep; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, memoryCost_bind']
  have hc := memoryCost_iterate_le_of countRowStep 1 (((fb, q), k), i)
    (memoryCost_countRowStep_le fb q k i) (2 * k) (0, 0) s
  split_ifs <;> (simp only [memoryCost_pure]; omega)

/-- Evaluation of `splitCostStep` when the row count is `0`. -/
theorem splitCostStep_eval_zero {fb q k i ok cost : ℕ} {s : Memory.State}
    (hcs : (Memory.spec 0).clientState s
      (iterate countRowStep (((fb, q), k), i) (2 * k) (0, 0)) = s)
    (hcnt : ((Memory.spec 0).clientResult s
      (iterate countRowStep (((fb, q), k), i) (2 * k) (0, 0))).2 = 0) :
    (Memory.spec 0).clientResult s (splitCostStep (((fb, q), k), (i, (ok, cost)))) =
      (i + 1, (0, cost)) ∧
    (Memory.spec 0).clientState s (splitCostStep (((fb, q), k), (i, (ok, cost)))) = s := by
  unfold splitCostStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, clientResult_bind, clientState_bind,
    hcs, hcnt, ite_eq_left rfl, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation of `splitCostStep` when the row count is positive and inputs are within bounds. -/
theorem splitCostStep_eval_pos {fb q k i ok cost wi cnt : ℕ} {s : Memory.State}
    (hwi : s.mem (cisWeightBase fb q + i) = wi)
    (hcs : (Memory.spec 0).clientState s
      (iterate countRowStep (((fb, q), k), i) (2 * k) (0, 0)) = s)
    (hcnt : ((Memory.spec 0).clientResult s
      (iterate countRowStep (((fb, q), k), i) (2 * k) (0, 0))).2 = cnt)
    (hcnt0 : cnt ≠ 0) (hbd : wi ≤ k + 1 ∧ cnt ≤ 2 * k ∧ cost ≤ k + 1) :
    (Memory.spec 0).clientResult s (splitCostStep (((fb, q), k), (i, (ok, cost)))) =
      (i + 1, (ok, if cost + wi * (cnt - 1) ≤ k then cost + wi * (cnt - 1) else k + 1)) ∧
    (Memory.spec 0).clientState s (splitCostStep (((fb, q), k), (i, (ok, cost)))) = s := by
  unfold splitCostStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hwi, clientResult_bind, clientState_bind,
    hcs, hcnt, ite_eq_right hcnt0, ite_eq_left hbd]
  by_cases hle : cost + wi * (cnt - 1) ≤ k
  · rw [ite_eq_left hle, ite_eq_left hle, clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hle, ite_eq_right hle, clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

/-- Every `shareBiqStep` executes at most `2` memory operations. -/
theorem memoryCost_shareBiqStep_le (fb q k : ℕ) (ip p : ℕ × ℕ) (s : Memory.State) :
    memoryCost (shareBiqStep ((((fb, q), k), ip), p)) s ≤ 2 := by
  unfold shareBiqStep; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read]
  split_ifs <;> simp [memoryCost_pure]

/-- Evaluation of `shareBiqStep` when both CISs belong to biclique `j`. -/
theorem shareBiqStep_eval_both {fb q k i p j sh : ℕ} {s : Memory.State}
    (hbi : s.mem (inBiqBase fb q k + (i * (2 * k) + j)) = 1)
    (hbp : s.mem (inBiqBase fb q k + (p * (2 * k) + j)) = 1) :
    (Memory.spec 0).clientResult s (shareBiqStep (((((fb, q), k), (i, p))), (j, sh))) =
      (j + 1, 1) ∧
    (Memory.spec 0).clientState s (shareBiqStep (((((fb, q), k), (i, p))), (j, sh))) = s := by
  unfold shareBiqStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hbi,
    clientResult_bind_read, clientState_bind_read, hbp, ite_eq_left ⟨rfl, rfl⟩,
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation of `shareBiqStep` when not both CISs belong to biclique `j`. -/
theorem shareBiqStep_eval_other {fb q k i p j sh : ℕ} {s : Memory.State}
    (hnot : ¬(s.mem (inBiqBase fb q k + (i * (2 * k) + j)) = 1 ∧
      s.mem (inBiqBase fb q k + (p * (2 * k) + j)) = 1)) :
    (Memory.spec 0).clientResult s (shareBiqStep (((((fb, q), k), (i, p))), (j, sh))) =
      (j + 1, sh) ∧
    (Memory.spec 0).clientState s (shareBiqStep (((((fb, q), k), (i, p))), (j, sh))) = s := by
  unfold shareBiqStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read, ite_eq_right hnot,
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Every `edgeCostInnerStep` executes at most `4 + 4 * k` memory operations. -/
theorem memoryCost_edgeCostInnerStep_le (fb q k i : ℕ) (p : ℕ × ℕ) (s : Memory.State) :
    memoryCost (edgeCostInnerStep ((((fb, q), k), i), p)) s ≤ 4 + 4 * k := by
  rcases p with ⟨p, cost⟩
  unfold edgeCostInnerStep; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, memoryCost_bind']
    have hsh := memoryCost_iterate_le_of shareBiqStep 2 (((fb, q), k), (i, p))
      (memoryCost_shareBiqStep_le fb q k (i, p)) (2 * k) (0, 0) s
    split_ifs
    · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_read]
      split_ifs <;> (simp only [memoryCost_pure]; omega)
    · simp only [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

/-- Evaluation of `edgeCostInnerStep` when `cisSide[p] ≠ 0`. -/
theorem edgeCostInnerStep_eval_skip {fb q k i p cost : ℕ} {s : Memory.State}
    (hsp : s.mem (cisSideBase fb + p) ≠ 0) :
    (Memory.spec 0).clientResult s (edgeCostInnerStep ((((fb, q), k), i), (p, cost))) =
      (p + 1, cost) ∧
    (Memory.spec 0).clientState s (edgeCostInnerStep ((((fb, q), k), i), (p, cost))) = s := by
  unfold edgeCostInnerStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_right hsp,
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation of `edgeCostInnerStep` when `cisSide[p] = 0` and adjacency matches `sh`. -/
theorem edgeCostInnerStep_eval_eq {fb q k i p cost adj : ℕ} {s : Memory.State}
    (hsp : s.mem (cisSideBase fb + p) = 0)
    (hadj : s.mem (qAdjBase fb q k + (i * q + p)) = adj)
    (hsh_st : (Memory.spec 0).clientState s
      (iterate shareBiqStep (((fb, q), k), (i, p)) (2 * k) (0, 0)) = s)
    (hsh_eq : ((Memory.spec 0).clientResult s
      (iterate shareBiqStep (((fb, q), k), (i, p)) (2 * k) (0, 0))).2 = adj) :
    (Memory.spec 0).clientResult s (edgeCostInnerStep ((((fb, q), k), i), (p, cost))) =
      (p + 1, cost) ∧
    (Memory.spec 0).clientState s (edgeCostInnerStep ((((fb, q), k), i), (p, cost))) = s := by
  unfold edgeCostInnerStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hsp, ite_eq_left rfl,
    clientResult_bind_read, clientState_bind_read, hadj, clientResult_bind, clientState_bind,
    hsh_st, hsh_eq, ite_eq_right (not_not.mpr rfl), clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation of `edgeCostInnerStep` when `cisSide[p] = 0`, adjacency differs from `sh`, and
weights/cost are bounded by `k + 1`. -/
theorem edgeCostInnerStep_eval_diff {fb q k i p cost adj sh wi wp : ℕ} {s : Memory.State}
    (hsp : s.mem (cisSideBase fb + p) = 0)
    (hadj : s.mem (qAdjBase fb q k + (i * q + p)) = adj)
    (hsh_st : (Memory.spec 0).clientState s
      (iterate shareBiqStep (((fb, q), k), (i, p)) (2 * k) (0, 0)) = s)
    (hsh_res : ((Memory.spec 0).clientResult s
      (iterate shareBiqStep (((fb, q), k), (i, p)) (2 * k) (0, 0))).2 = sh)
    (hne : adj ≠ sh)
    (hwi : s.mem (cisWeightBase fb q + i) = wi) (hwp : s.mem (cisWeightBase fb q + p) = wp)
    (hbd : wi ≤ k + 1 ∧ wp ≤ k + 1 ∧ cost ≤ k + 1) :
    (Memory.spec 0).clientResult s (edgeCostInnerStep ((((fb, q), k), i), (p, cost))) =
      (p + 1, if cost + wi * wp ≤ k then cost + wi * wp else k + 1) ∧
    (Memory.spec 0).clientState s (edgeCostInnerStep ((((fb, q), k), i), (p, cost))) = s := by
  unfold edgeCostInnerStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hsp, ite_eq_left rfl,
    clientResult_bind_read, clientState_bind_read, hadj, clientResult_bind, clientState_bind,
    hsh_st, hsh_res, ite_eq_left hne, clientResult_bind_read, clientState_bind_read, hwi,
    clientResult_bind_read, clientState_bind_read, hwp, ite_eq_left hbd]
  by_cases hle : cost + wi * wp ≤ k
  · rw [ite_eq_left hle, ite_eq_left hle, clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hle, ite_eq_right hle, clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

/-- Every `edgeCostOuterStep` executes at most `1 + q * (4 + 4 * k)` memory operations. -/
theorem memoryCost_edgeCostOuterStep_le (fb q k : ℕ) (p : ℕ × ℕ) (s : Memory.State) :
    memoryCost (edgeCostOuterStep (((fb, q), k), p)) s ≤ 1 + q * (4 + 4 * k) := by
  rcases p with ⟨i, cost⟩
  unfold edgeCostOuterStep; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_pure]
    have hei := memoryCost_iterate_le_of edgeCostInnerStep (4 + 4 * k) (((fb, q), k), i)
      (memoryCost_edgeCostInnerStep_le fb q k i) q (0, cost) s
    rw [Nat.mul_comm] at hei
    omega
  · rw [memoryCost_pure]; omega

/-- Evaluation of `edgeCostOuterStep` when `cisSide[i] = 1`. -/
theorem edgeCostOuterStep_eval_left {fb q k i cost : ℕ} {s : Memory.State}
    (hsi : s.mem (cisSideBase fb + i) = 1) :
    (Memory.spec 0).clientResult s (edgeCostOuterStep (((fb, q), k), (i, cost))) =
      (i + 1, ((Memory.spec 0).clientResult s
        (iterate edgeCostInnerStep (((fb, q), k), i) q (0, cost))).2) ∧
    (Memory.spec 0).clientState s (edgeCostOuterStep (((fb, q), k), (i, cost))) =
      (Memory.spec 0).clientState s (iterate edgeCostInnerStep (((fb, q), k), i) q (0, cost)) := by
  unfold edgeCostOuterStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hsi, ite_eq_left rfl,
    clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation of `edgeCostOuterStep` when `cisSide[i] ≠ 1`. -/
theorem edgeCostOuterStep_eval_right {fb q k i cost : ℕ} {s : Memory.State}
    (hsi : s.mem (cisSideBase fb + i) ≠ 1) :
    (Memory.spec 0).clientResult s (edgeCostOuterStep (((fb, q), k), (i, cost))) = (i + 1, cost) ∧
    (Memory.spec 0).clientState s (edgeCostOuterStep (((fb, q), k), (i, cost))) = s := by
  unfold edgeCostOuterStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_right hsi,
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation and memory cost decomposition for `evalCandidateProg`. -/
theorem evalCandidateProg_eval {fb q k sLen : ℕ} {s : Memory.State}
    (s1 s2 s3 : Memory.State)
    (hs1 : s1 = (Memory.spec 0).clientState s (fillRange ((inBiqBase fb q k, 0), q * (2 * k))))
    (hs2 : s2 = (Memory.spec 0).clientState s1 (iterate fillUnsplitStep ((fb, q), k) q 0))
    (hs3 : s3 = (Memory.spec 0).clientState s2 (iterate fillSplitStep (((fb, q), k), sLen)
      (2 * k) 0))
    (hsc_st : (Memory.spec 0).clientState s3
      (iterate splitCostStep ((fb, q), k) q (0, (1, 0))) = s3) :
    let scRes := (Memory.spec 0).clientResult s3 (iterate splitCostStep ((fb, q), k) q (0, (1, 0)))
    let c2 := ((Memory.spec 0).clientResult s3
      (iterate edgeCostOuterStep ((fb, q), k) q (0, scRes.2.2))).2
    (Memory.spec 0).clientResult s (evalCandidateProg (((fb, q), k), sLen)) =
      (if scRes.2.1 = 1 ∧ scRes.2.2 ≤ k then (if c2 ≤ k then 1 else 0) else 0) ∧
    memoryCost (evalCandidateProg (((fb, q), k), sLen)) s =
      memoryCost (fillRange ((inBiqBase fb q k, 0), q * (2 * k))) s +
      memoryCost (iterate fillUnsplitStep ((fb, q), k) q 0) s1 +
      memoryCost (iterate fillSplitStep (((fb, q), k), sLen) (2 * k) 0) s2 +
      memoryCost (iterate splitCostStep ((fb, q), k) q (0, (1, 0))) s3 +
      (if scRes.2.1 = 1 ∧ scRes.2.2 ≤ k then
        memoryCost (iterate edgeCostOuterStep ((fb, q), k) q (0, scRes.2.2)) s3
      else 0) := by
  subst hs1 hs2 hs3
  intro scRes c2
  unfold evalCandidateProg; dsimp only [scRes, c2]
  refine ⟨?_, ?_⟩
  · rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind, hsc_st]
    by_cases hcond : scRes.2.1 = 1 ∧ scRes.2.2 ≤ k
    · dsimp only [scRes] at hcond
      rw [ite_eq_left hcond, ite_eq_left hcond, clientResult_bind]
      by_cases hc2 : c2 ≤ k
      · dsimp only [c2] at hc2
        rw [ite_eq_left hc2, ite_eq_left hc2, clientResult_pure]
      · dsimp only [c2] at hc2
        rw [ite_eq_right hc2, ite_eq_right hc2, clientResult_pure]
    · dsimp only [scRes] at hcond
      rw [ite_eq_right hcond, ite_eq_right hcond, clientResult_pure]
  · rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind', hsc_st]
    by_cases hcond : scRes.2.1 = 1 ∧ scRes.2.2 ≤ k
    · dsimp only [scRes] at hcond
      rw [ite_eq_left hcond, ite_eq_left hcond, memoryCost_bind']
      split_ifs <;> simp only [memoryCost_pure, Nat.add_zero, Nat.add_assoc]
    · dsimp only [scRes] at hcond
      rw [ite_eq_right hcond, ite_eq_right hcond, memoryCost_pure]
      simp only [Nat.add_zero, Nat.add_assoc]

end Papers.arxiv_2505_05213
