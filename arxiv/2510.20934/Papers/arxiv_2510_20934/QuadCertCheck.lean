module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20934.SmallIntegrals

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Tactic.LinearCombination

/-!
# Certified Quadrature Node Structures and Vectorized Summation Soundness

This module defines the compact `LightNode` certificate representation, batch node-verification
combinators, vectorized 2D row accumulators, and finite 2D/3D `sexticF` checkers used by
`QuadCert` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_20934.LightNode`, `Papers.arxiv_2510_20934.NodeWit`,
  `Papers.arxiv_2510_20934.LightNodeValid`, `Papers.arxiv_2510_20934.AllLightNodesValid`,
  `Papers.arxiv_2510_20934.checkNodesBatch`, `Papers.arxiv_2510_20934.checkNodesBatch_sound`.
- `Papers.arxiv_2510_20934.sumLowerZeroNodes`, `Papers.arxiv_2510_20934.sumUpperNodes`,
  `Papers.arxiv_2510_20934.besselSexticDiag_zero_gt_of_cert`,
  `Papers.arxiv_2510_20934.sum_range_sexticNodeTerm_le`.
- `Papers.arxiv_2510_20934.checkPairRowsBatch`,
  `Papers.arxiv_2510_20934.checkPairRowsBatch_sound`,
  `Papers.arxiv_2510_20934.checkTriples102Batch`,
  `Papers.arxiv_2510_20934.checkTriples102Batch_sound`,
  `Papers.arxiv_2510_20934.sexticF_2d_upTo35_of_check`,
  `Papers.arxiv_2510_20934.sexticF_3d_upTo35_of_check`.

## Source correspondence

Supports the certified Grozev–Rahman quadrature verification for `\label{BoundsforF}` of
`SFE.tex` (`arXiv:2510.20934v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_20934

open scoped Nat Real

/-! ### 1. Certified node structures and batch soundness -/

/-- Compact certified upper/lower nodal bounds at positive zero `j_{1, r}` (`r ≥ 1`). -/
structure LightNode where
  /-- Lower bound on `10 ^ 7 / J_0(j_{1, r})^2`. -/
  wLo : ℕ
  /-- Upper bound on `10 ^ 7 / J_0(j_{1, r})^2`. -/
  wHi : ℕ
  /-- Lower bound on `10 ^ 9 * J_0(j_{1, r} / 3)^2`. -/
  q0Lo : ℕ
  /-- Upper bounds on `10 ^ 9 * J_p(j_{1, r} / 3)^2` for `p = 0, 1, ...`. -/
  qHis : List ℕ
deriving DecidableEq

/-- Witness bundle at `certScale = 10 ^ 20` used once during node certification. -/
structure NodeWit where
  /-- Lower endpoint `jaLo` enclosing `j_{1, r} ∈ (jaLo / S, (jaLo + 3000) / S)`. -/
  jaLo : ℕ
  /-- Square-root prefactor witness at `jaLo`. -/
  sJ : ℕ
  /-- Square-root prefactor witness at `jaLo / 3`. -/
  sT : ℕ
  /-- Per-order `(recMode, curr)` witnesses for `p = 0, 1, ...`. -/
  cells : List (Bool × (ℤ × ℤ))

/-- Semantic validity of `nd : LightNode` at index `r ≥ 1`. -/
def LightNodeValid (r : ℕ) (nd : LightNode) : Prop :=
  (nd.wLo : ℝ) / 10 ^ 7 ≤ 1 / Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2 ∧
  1 / Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2 ≤ (nd.wHi : ℝ) / 10 ^ 7 ∧
  (nd.q0Lo : ℝ) / 10 ^ 9 ≤ Real.besselJ 0 (Real.besselJNatZero 1 r / 3) ^ 2 ∧
  ∀ p : ℕ, Real.besselJ (p : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 ≤
    (nd.qHis.getD p (10 ^ 9) : ℝ) / 10 ^ 9

/-- Consecutive validity of a list of `LightNode`s starting at index `r₀`. -/
def AllLightNodesValid : ℕ → List LightNode → Prop
  | _, [] => True
  | r, nd :: rest => LightNodeValid r nd ∧ AllLightNodesValid (r + 1) rest

/-- Concatenation of consecutively valid `LightNode` lists. -/
theorem AllLightNodesValid.append {r₀ : ℕ} {L₁ L₂ : List LightNode}
    (h₁ : AllLightNodesValid r₀ L₁) (h₂ : AllLightNodesValid (r₀ + L₁.length) L₂) :
    AllLightNodesValid r₀ (L₁ ++ L₂) := by
  induction L₁ generalizing r₀ with
  | nil => simpa using h₂
  | cons nd rest ih =>
    refine ⟨h₁.1, ?_⟩
    have h2' : AllLightNodesValid ((r₀ + 1) + rest.length) L₂ := by
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using h₂
    exact ih h₁.2 h2'

/-- Tail-recursive cell checker verifying `evalAndCheckCell` and `qHi` bounds across `p`. -/
def checkCellsLoop (jaLo sT p : ℕ) (prev0Ok prev1Ok : Bool) (prev0 prev1 : ℤ × ℤ) :
    List (Bool × (ℤ × ℤ)) → List ℕ → Bool
  | [], [] => true
  | (recMode, curr) :: cs, qHi :: qs =>
    let modeOk : Bool := decide (p ≤ 1) || !recMode || (prev0Ok && prev1Ok)
    let res := evalAndCheckCell jaLo sT p recMode curr prev0 prev1
    let currOk : Bool := decide (p ≤ 1) || recMode
    modeOk && res.1 && decide (res.2.2 ≤ qHi) &&
      checkCellsLoop jaLo sT (p + 1) prev1Ok currOk prev1 curr cs qs
  | _, _ => false

/-- Full single-node boolean checker. -/
def checkSingleNode (r : ℕ) (wit : NodeWit) (nd : LightNode) : Bool :=
  checkZeroNode r wit.jaLo wit.sJ nd.wLo nd.wHi &&
  match wit.cells with
  | [] => false
  | (rm0, c0) :: _ =>
    let res0 := evalAndCheckCell wit.jaLo wit.sT 0 rm0 c0 (0, 0) (0, 0)
    res0.1 && decide (nd.q0Lo ≤ res0.2.1) &&
      checkCellsLoop wit.jaLo wit.sT 0 false false (0, 0) (0, 0) wit.cells nd.qHis

/-- Batch checker over parallel lists of `NodeWit` and `LightNode`. -/
def checkNodesBatch : ℕ → List NodeWit → List LightNode → Bool
  | _, [], [] => true
  | r, w :: ws, nd :: ns => checkSingleNode r w nd && checkNodesBatch (r + 1) ws ns
  | _, _, _ => false

private lemma besselJ_natCast_sq_le_one (p : ℕ) (x : ℝ) :
    Real.besselJ (p : ℝ) x ^ 2 ≤ 1 := by
  have h : |Real.besselJ ((p : ℤ) : ℝ) x| ≤ 1 := Real.abs_besselJ_int_le_one p x
  rw [Int.cast_natCast] at h
  nlinarith [abs_le.mp h]

private lemma bool_and_eq_true {a b : Bool} : (a && b) = true → a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private lemma bool_or_eq_true {a b : Bool} : (a || b) = true → a = true ∨ b = true := by
  cases a <;> cases b <;> decide

private lemma checkCellsLoop_sound {jaLo sT : ℕ} {j : ℝ}
    (hj : (jaLo : ℝ) / (certScale : ℝ) < j ∧ j < ((jaLo + 3000 : ℕ) : ℝ) / (certScale : ℝ))
    (cells : List (Bool × (ℤ × ℤ))) :
    ∀ (qHis : List ℕ) (p : ℕ) (prev0Ok prev1Ok : Bool) (prev0 prev1 : ℤ × ℤ),
      (prev0Ok = true → 2 ≤ p →
        (prev0.1 : ℝ) / certScale ≤ Real.besselJ (((p - 2 : ℕ) : ℝ)) (j / 3) ∧
        Real.besselJ (((p - 2 : ℕ) : ℝ)) (j / 3) ≤ (prev0.2 : ℝ) / certScale) →
      (prev1Ok = true → 1 ≤ p →
        (prev1.1 : ℝ) / certScale ≤ Real.besselJ (((p - 1 : ℕ) : ℝ)) (j / 3) ∧
        Real.besselJ (((p - 1 : ℕ) : ℝ)) (j / 3) ≤ (prev1.2 : ℝ) / certScale) →
      checkCellsLoop jaLo sT p prev0Ok prev1Ok prev0 prev1 cells qHis = true →
      ∀ idx : ℕ, Real.besselJ (((p + idx : ℕ) : ℝ)) (j / 3) ^ 2 ≤
        (qHis.getD idx (10 ^ 9) : ℝ) / 10 ^ 9 := by
  induction cells with
  | nil =>
    intro qHis
    cases qHis with
    | nil =>
      intro p _ _ _ _ _ _ _ idx
      rw [List.getD_nil, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
      exact besselJ_natCast_sq_le_one (p + idx) (j / 3)
    | cons _ _ =>
      intro _ _ _ _ _ _ _ h _
      cases h
  | cons hd cs ih =>
    rcases hd with ⟨recMode, curr⟩
    intro qHis
    cases qHis with
    | nil =>
      intro _ _ _ _ _ _ _ h _
      cases h
    | cons qHi qs =>
      intro p prev0Ok prev1Ok prev0 prev1 hp0 hp1 h idx
      have hp_sub : (p + 1) - 2 = p - 1 := Nat.succ_sub_succ_eq_sub p 1
      change (((decide (p ≤ 1) || !recMode || (prev0Ok && prev1Ok)) &&
          (evalAndCheckCell jaLo sT p recMode curr prev0 prev1).1 &&
          decide ((evalAndCheckCell jaLo sT p recMode curr prev0 prev1).2.2 ≤ qHi)) &&
        checkCellsLoop jaLo sT (p + 1) prev1Ok (decide (p ≤ 1) || recMode) prev1 curr cs qs) =
          true at h
      rcases bool_and_eq_true h with ⟨h123, hrest⟩
      rcases bool_and_eq_true h123 with ⟨h12, hqle_b⟩
      rcases bool_and_eq_true h12 with ⟨hmode, hres1⟩
      have hp0' : 2 ≤ p → recMode = true →
          (prev0.1 : ℝ) / certScale ≤ Real.besselJ (((p - 2 : ℕ) : ℝ)) (j / 3) ∧
          Real.besselJ (((p - 2 : ℕ) : ℝ)) (j / 3) ≤ (prev0.2 : ℝ) / certScale := by
        intro hp2 hrm
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmode
        rcases hmode with (hp1_le | hrm_f) | ⟨hok0, _⟩
        · exact absurd (hp2.trans hp1_le) (by decide)
        · simp [hrm] at hrm_f
        · exact hp0 hok0 hp2
      have hp1' : 2 ≤ p → recMode = true →
          (prev1.1 : ℝ) / certScale ≤ Real.besselJ (((p - 1 : ℕ) : ℝ)) (j / 3) ∧
          Real.besselJ (((p - 1 : ℕ) : ℝ)) (j / 3) ≤ (prev1.2 : ℝ) / certScale := by
        intro hp2 hrm
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmode
        rcases hmode with (hp1_le | hrm_f) | ⟨_, hok1⟩
        · exact absurd (hp2.trans hp1_le) (by decide)
        · simp [hrm] at hrm_f
        · exact hp1 hok1 (Nat.le_of_succ_le hp2)
      have hcell := evalAndCheckCell_sound hj hp0' hp1' hres1
      cases idx with
      | zero =>
        rw [Nat.add_zero, List.getD_cons_zero]
        exact hcell.2.2.trans
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (of_decide_eq_true hqle_b)) (by positivity))
      | succ k =>
        have hp_add : p + (k + 1) = (p + 1) + k :=
          (Nat.add_assoc p k 1).symm.trans (Nat.add_right_comm p k 1)
        rw [List.getD_cons_succ, hp_add]
        refine ih qs (p + 1) prev1Ok (decide (p ≤ 1) || recMode) prev1 curr ?_ ?_ hrest k
        · intro hok hp2
          rw [hp_sub]
          exact hp1 hok (Nat.le_of_succ_le_succ hp2)
        · intro hok _
          simp only [Nat.add_sub_cancel]
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
          exact hcell.1 hok

/-- Soundness of `checkNodesBatch`. -/
theorem checkNodesBatch_sound (r₀ : ℕ) (wits : List NodeWit) (lights : List LightNode) :
    checkNodesBatch r₀ wits lights = true → AllLightNodesValid r₀ lights := by
  induction wits generalizing r₀ lights with
  | nil =>
    cases lights with
    | nil => intro _; trivial
    | cons _ _ => intro h; cases h
  | cons w ws ih =>
    cases lights with
    | nil => intro h; cases h
    | cons nd ns =>
      intro h
      change (checkSingleNode r₀ w nd && checkNodesBatch (r₀ + 1) ws ns) = true at h
      rcases bool_and_eq_true h with ⟨h1, h2⟩
      refine ⟨?_, ih (r₀ + 1) ns h2⟩
      rcases w with ⟨jaLo, sJ, sT, cells⟩
      cases cells with
      | nil =>
        rcases bool_and_eq_true h1 with ⟨_, h1'⟩
        cases h1'
      | cons c0 cs =>
        rcases c0 with ⟨rm0, curr0⟩
        rcases bool_and_eq_true h1 with ⟨hz, h1'⟩
        change ((evalAndCheckCell jaLo sT 0 rm0 curr0 (0, 0) (0, 0)).1 &&
            decide (nd.q0Lo ≤ (evalAndCheckCell jaLo sT 0 rm0 curr0 (0, 0) (0, 0)).2.1) &&
            checkCellsLoop jaLo sT 0 false false (0, 0) (0, 0) ((rm0, curr0) :: cs) nd.qHis) =
          true at h1'
        rcases bool_and_eq_true h1' with ⟨hmid, hloop⟩
        rcases bool_and_eq_true hmid with ⟨hres0, hq0_b⟩
        obtain ⟨hj, hw_lo, hw_hi⟩ := checkZeroNode_sound hz
        have hcell0 := evalAndCheckCell_sound (p := 0) hj
          (fun hp2 _ ↦ nomatch hp2) (fun hp2 _ ↦ nomatch hp2) hres0
        have hq0 : (nd.q0Lo : ℝ) / 10 ^ 9 ≤
            Real.besselJ 0 (Real.besselJNatZero 1 r₀ / 3) ^ 2 := by
          have hc := hcell0.2.1
          rw [Nat.cast_zero] at hc
          exact (div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (of_decide_eq_true hq0_b)) (by positivity)).trans hc
        have hqs := checkCellsLoop_sound hj ((rm0, curr0) :: cs) nd.qHis 0 false false (0, 0) (0, 0)
          (fun h _ ↦ by cases h) (fun h _ ↦ by cases h) hloop
        exact ⟨hw_lo, hw_hi, hq0, fun p ↦ by simpa only [Nat.zero_add] using hqs p⟩

/-! ### 2. Lower and upper quadrature sum accumulators -/

/-- Exact `10 ^ 12`-scaled `r = 0` nodal contribution `sexticNodeTerm k m n 0 * 10 ^ 12`. -/
def r0Term1e12 (k m n : ℕ) : ℕ :=
  if k == 0 && m == 0 && n == 0 then 10 ^ 12 else 0

private lemma bool_if_true {α : Type*} {b : Bool} {t e : α} (hb : b = true) :
    (if b then t else e) = t := by
  subst hb; rfl

private lemma bool_if_false {α : Type*} {b : Bool} {t e : α} (hb : b = false) :
    (if b then t else e) = e := by
  subst hb; rfl

private lemma prop_if_pos {α : Type*} {P : Prop} [inst : Decidable P] {t e : α} (h : P) :
    (if P then t else e) = t := by
  cases inst with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

private lemma prop_if_neg {α : Type*} {P : Prop} [inst : Decidable P] {t e : α} (h : ¬ P) :
    (if P then t else e) = e := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

private lemma lt_of_pos_mul_lt {a b c : ℝ} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  by_contra! hge
  exact (h.trans_le (mul_le_mul_of_nonneg_left hge hc.le)).false

private lemma besselJ_natCast_zero_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    Real.besselJ (n : ℝ) 0 = 0 := by
  rw [Real.besselJ_eq_re, Complex.ofReal_zero, Complex.besselJ_zero]
  simp [hn]

private lemma nat_div_pow10_le (A k : ℕ) :
    ((A / 10 ^ k : ℕ) : ℝ) * (10 : ℝ) ^ k ≤ (A : ℝ) := by
  have h := Nat.cast_le (α := ℝ).mpr (Nat.div_mul_le_self A (10 ^ k))
  rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h

private lemma le_nat_ceilDiv_pow10 (A k : ℕ) :
    (A : ℝ) ≤ ((((10 ^ k - 1) + A) / 10 ^ k : ℕ) : ℝ) * (10 : ℝ) ^ k := by
  have hpos : 0 < 10 ^ k := pow_pos (by decide : 0 < 10) k
  have heq : (10 ^ k - 1) + A = A + 10 ^ k - 1 :=
    (Nat.add_comm _ _).trans (Nat.add_sub_assoc hpos A).symm
  have hnat : A ≤ ((10 ^ k - 1) + A) / 10 ^ k * 10 ^ k := by
    rw [heq]
    exact le_ceilDiv_mul A hpos
  have h := Nat.cast_le (α := ℝ).mpr hnat
  rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h

private lemma sexticNodeTerm_zero_eq (k m n : ℕ) :
    sexticNodeTerm k m n 0 = (r0Term1e12 k m n : ℝ) / 10 ^ 12 := by
  rw [sexticNodeTerm_def]
  dsimp only [r0Term1e12]
  rw [Real.besselJNatZero_zero, zero_div, Real.besselJ_zero_zero, one_pow, div_one]
  by_cases hk : k = 0
  · subst hk
    by_cases hm : m = 0
    · subst hm
      by_cases hn : n = 0
      · subst hn
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Nat.cast_zero,
          Real.besselJ_zero_zero, one_pow, mul_one]
        rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
      · have hcond : ((0 : ℕ) == 0 && (0 : ℕ) == 0 && n == 0) = false := by simp [hn]
        rw [bool_if_false hcond, Nat.cast_zero, zero_div, besselJ_natCast_zero_of_ne_zero hn]
        ring
    · have hcond : ((0 : ℕ) == 0 && m == 0 && n == 0) = false := by simp [hm]
      rw [bool_if_false hcond, Nat.cast_zero, zero_div, besselJ_natCast_zero_of_ne_zero hm]
      ring
  · have hcond : (k == 0 && m == 0 && n == 0) = false := by simp [hk]
    rw [bool_if_false hcond, Nat.cast_zero, zero_div, besselJ_natCast_zero_of_ne_zero hk]
    ring

/-- Lower-bound accumulator for `(0, 0, 0)` at scale `10 ^ 12`. -/
def sumLowerZeroNodes : List LightNode → ℕ → ℕ
  | [], acc => acc
  | nd :: rest, acc =>
    let term := (nd.q0Lo * nd.q0Lo * nd.q0Lo * nd.wLo) / 10 ^ 22
    sumLowerZeroNodes rest (acc + term)

/-- Append identity for `sumLowerZeroNodes`. -/
theorem sumLowerZeroNodes_append (L₁ L₂ : List LightNode) (acc : ℕ) :
    sumLowerZeroNodes (L₁ ++ L₂) acc = sumLowerZeroNodes L₂ (sumLowerZeroNodes L₁ acc) := by
  induction L₁ generalizing acc with
  | nil => rfl
  | cons nd rest ih => exact ih _

private lemma sumLowerZeroNodes_sound (L : List LightNode) :
    ∀ (r₀ acc : ℕ),
      AllLightNodesValid r₀ L →
      (sumLowerZeroNodes L acc : ℝ) / 10 ^ 12 ≤
        (acc : ℝ) / 10 ^ 12 + ∑ i ∈ Finset.range L.length, sexticNodeTerm 0 0 0 (r₀ + i) := by
  induction L with
  | nil =>
    intro _ acc _
    dsimp only [sumLowerZeroNodes, List.length_nil, Finset.range_zero]
    rw [Finset.sum_empty, add_zero]
  | cons nd rest ih =>
    intro r acc ⟨hnd, hrest⟩
    dsimp only [sumLowerZeroNodes, List.length_cons]
    rw [Finset.sum_range_succ']
    have hrec := ih (r + 1) (acc + (nd.q0Lo * nd.q0Lo * nd.q0Lo * nd.wLo) / 10 ^ 22) hrest
    have hshift : (∑ k ∈ Finset.range rest.length, sexticNodeTerm 0 0 0 (r + (k + 1))) =
        ∑ k ∈ Finset.range rest.length, sexticNodeTerm 0 0 0 ((r + 1) + k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show r + (k + 1) = (r + 1) + k by omega]
    rw [Nat.add_zero, hshift]
    set term : ℕ := (nd.q0Lo * nd.q0Lo * nd.q0Lo * nd.wLo) / 10 ^ 22
    have hterm : (term : ℝ) / 10 ^ 12 ≤ sexticNodeTerm 0 0 0 r := by
      have h1 : (term : ℝ) * 10 ^ 22 ≤ (nd.q0Lo : ℝ) * nd.q0Lo * nd.q0Lo * nd.wLo := by
        have hd := nat_div_pow10_le (nd.q0Lo * nd.q0Lo * nd.q0Lo * nd.wLo) 22
        simpa only [Nat.cast_mul] using hd
      have hm : (term : ℝ) / 10 ^ 12 ≤ ((nd.q0Lo : ℝ) / 10 ^ 9) ^ 3 * ((nd.wLo : ℝ) / 10 ^ 7) := by
        linear_combination (1 / (10 : ℝ) ^ 34) * h1
      have hprod : ((nd.q0Lo : ℝ) / 10 ^ 9) ^ 3 * ((nd.wLo : ℝ) / 10 ^ 7) ≤
          sexticNodeTerm 0 0 0 r := by
        rw [sexticNodeTerm_def, Nat.cast_zero]
        have hb_nn : 0 ≤ Real.besselJ 0 (Real.besselJNatZero 1 r / 3) ^ 2 := sq_nonneg _
        have hw_nn : 0 ≤ (nd.wLo : ℝ) / 10 ^ 7 := by positivity
        calc ((nd.q0Lo : ℝ) / 10 ^ 9) ^ 3 * ((nd.wLo : ℝ) / 10 ^ 7)
            ≤ (Real.besselJ 0 (Real.besselJNatZero 1 r / 3) ^ 2) ^ 3 *
                (1 / Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hnd.2.2.1 3) hnd.1
                hw_nn (pow_nonneg hb_nn 3)
          _ = _ := by ring
      exact hm.trans hprod
    have hcast : ((acc + term : ℕ) : ℝ) / 10 ^ 12 = (acc : ℝ) / 10 ^ 12 + (term : ℝ) / 10 ^ 12 := by
      rw [Nat.cast_add]; ring
    exact hrec.trans (by linarith)

/-- Soundness of the 576-node `(0, 0, 0)` lower bound check given a lower bound `sLo` on
`sumLowerZeroNodes L (10 ^ 12)`. -/
theorem besselSexticDiag_zero_gt_of_cert {L : List LightNode} (hval : AllLightNodesValid 1 L)
    (hlen : L.length = 575) {sLo : ℕ} (hs : sLo ≤ sumLowerZeroNodes L (10 ^ 12))
    (hok : 33682 * 9 * 10 ^ 7 < 2 * sLo + 9 * 118 * 10 ^ 6) :
    (33682 / 100000 : ℝ) < Real.besselSexticDiag 0 0 0 := by
  have hsum_ge := sumLowerZeroNodes_sound L 1 (10 ^ 12) hval
  rw [hlen] at hsum_ge
  have hrange : (∑ r ∈ Finset.range 576, sexticNodeTerm 0 0 0 r) =
      ((10 ^ 12 : ℕ) : ℝ) / 10 ^ 12 + ∑ i ∈ Finset.range 575, sexticNodeTerm 0 0 0 (1 + i) := by
    rw [show (576 : ℕ) = 575 + 1 from rfl, Finset.sum_range_succ', add_comm,
      sexticNodeTerm_zero_eq]
    dsimp only [r0Term1e12]
    have hc : ((0 : ℕ) == 0 && (0 : ℕ) == 0 && (0 : ℕ) == 0) = true := rfl
    rw [bool_if_true hc]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm])
  rw [← hrange] at hsum_ge
  have htail := besselSexticDiag_zero_ge_sum576_add
  have hs_div : (sLo : ℝ) / 10 ^ 12 ≤ ∑ r ∈ Finset.range 576, sexticNodeTerm 0 0 0 r :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans hsum_ge
  have hokR := Nat.cast_lt (α := ℝ).mpr hok
  push_cast at hokR
  have hlt : (33682 / 100000 : ℝ) < (2 / 9 : ℝ) * ((sLo : ℝ) / 10 ^ 12) + 118 / 1000000 := by
    refine lt_of_pos_mul_lt (by positivity : (0 : ℝ) < 9 * (10 : ℝ) ^ 12) ?_
    exact lt_of_eq_of_lt (by ring) (hokR.trans_eq (by ring))
  exact hlt.trans_le ((add_le_add_left (mul_le_mul_of_nonneg_left hs_div (by positivity)) _).trans
    (by linarith))

/-- Scalar upper-bound accumulator for `(k, m, n)` at scale `10 ^ 12`. -/
def sumUpperNodes (k m n : ℕ) : List LightNode → ℕ → ℕ
  | [], acc => acc
  | nd :: rest, acc =>
    let qk := nd.qHis.getD k (10 ^ 9)
    let qm := if m == k then qk else nd.qHis.getD m (10 ^ 9)
    let qn := if n == k then qk else if n == m then qm else nd.qHis.getD n (10 ^ 9)
    let term := ((10 ^ 22 - 1) + qk * qm * qn * nd.wHi) / 10 ^ 22
    sumUpperNodes k m n rest (acc + term)

/-- Append identity for `sumUpperNodes`. -/
theorem sumUpperNodes_append (k m n : ℕ) (L₁ L₂ : List LightNode) (acc : ℕ) :
    sumUpperNodes k m n (L₁ ++ L₂) acc = sumUpperNodes k m n L₂ (sumUpperNodes k m n L₁ acc) := by
  induction L₁ generalizing acc with
  | nil => rfl
  | cons nd rest ih => exact ih _

private lemma sumUpperNodes_sound (k m n : ℕ) (L : List LightNode) :
    ∀ (r₀ acc : ℕ),
      AllLightNodesValid r₀ L →
      (acc : ℝ) / 10 ^ 12 + (∑ i ∈ Finset.range L.length, sexticNodeTerm k m n (r₀ + i)) ≤
        (sumUpperNodes k m n L acc : ℝ) / 10 ^ 12 := by
  induction L with
  | nil =>
    intro _ acc _
    dsimp only [sumUpperNodes, List.length_nil, Finset.range_zero]
    rw [Finset.sum_empty, add_zero]
  | cons nd rest ih =>
    intro r acc ⟨hnd, hrest⟩
    dsimp only [sumUpperNodes, List.length_cons]
    rw [Finset.sum_range_succ']
    set qk := nd.qHis.getD k (10 ^ 9)
    set qm := if m == k then qk else nd.qHis.getD m (10 ^ 9)
    set qn := if n == k then qk else if n == m then qm else nd.qHis.getD n (10 ^ 9)
    have hqk : qk = nd.qHis.getD k (10 ^ 9) := rfl
    have hqm : qm = nd.qHis.getD m (10 ^ 9) := by
      dsimp only [qm, qk]
      by_cases hmk : m = k
      · subst hmk; exact bool_if_true (beq_self_eq_true _)
      · exact bool_if_false (beq_eq_false_iff_ne.mpr hmk)
    have hqn : qn = nd.qHis.getD n (10 ^ 9) := by
      dsimp only [qn]
      by_cases hnk : n = k
      · subst hnk; rw [bool_if_true (beq_self_eq_true _), hqk]
      · rw [bool_if_false (beq_eq_false_iff_ne.mpr hnk)]
        by_cases hnm : n = m
        · subst hnm; rw [bool_if_true (beq_self_eq_true _), hqm]
        · exact bool_if_false (beq_eq_false_iff_ne.mpr hnm)
    set term := ((10 ^ 22 - 1) + qk * qm * qn * nd.wHi) / 10 ^ 22
    have hrec := ih (r + 1) (acc + term) hrest
    have hshift : (∑ i ∈ Finset.range rest.length, sexticNodeTerm k m n (r + (i + 1))) =
        ∑ i ∈ Finset.range rest.length, sexticNodeTerm k m n ((r + 1) + i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [show r + (i + 1) = (r + 1) + i by omega]
    rw [Nat.add_zero, hshift]
    have hterm : sexticNodeTerm k m n r ≤ (term : ℝ) / 10 ^ 12 := by
      have hp1 := hqk ▸ hnd.2.2.2 k
      have hp2 := hqm ▸ hnd.2.2.2 m
      have hp3 := hqn ▸ hnd.2.2.2 n
      have hprod : sexticNodeTerm k m n r ≤
          ((qk : ℝ) / 10 ^ 9) * ((qm : ℝ) / 10 ^ 9) * ((qn : ℝ) / 10 ^ 9) *
            ((nd.wHi : ℝ) / 10 ^ 7) := by
        rw [sexticNodeTerm_def, div_eq_mul_one_div]
        exact mul_le_mul (mul_le_mul (mul_le_mul hp1 hp2 (sq_nonneg _) (by positivity))
          hp3 (sq_nonneg _) (by positivity)) hnd.2.1 (by positivity) (by positivity)
      have hceil : (qk : ℝ) * qm * qn * nd.wHi ≤ (term : ℝ) * 10 ^ 22 := by
        have hc := le_nat_ceilDiv_pow10 (qk * qm * qn * nd.wHi) 22
        simpa only [Nat.cast_mul] using hc
      refine hprod.trans ?_
      linear_combination (1 / (10 : ℝ) ^ 34) * hceil
    have hcast : ((acc + term : ℕ) : ℝ) / 10 ^ 12 = (acc : ℝ) / 10 ^ 12 + (term : ℝ) / 10 ^ 12 := by
      rw [Nat.cast_add]; ring
    exact (by linarith : (acc : ℝ) / 10 ^ 12 +
      ((∑ i ∈ Finset.range rest.length, sexticNodeTerm k m n ((r + 1) + i)) +
        sexticNodeTerm k m n r) ≤
      ((acc + term : ℕ) : ℝ) / 10 ^ 12 +
        ∑ i ∈ Finset.range rest.length, sexticNodeTerm k m n ((r + 1) + i)).trans hrec

/-- Sum bound over `Finset.range (L.length + 1)` from `sumUpperNodes`. -/
theorem sum_range_sexticNodeTerm_le (k m n : ℕ) {L : List LightNode}
    (hval : AllLightNodesValid 1 L) :
    (∑ r ∈ Finset.range (L.length + 1), sexticNodeTerm k m n r) ≤
      (sumUpperNodes k m n L (r0Term1e12 k m n) : ℝ) / 10 ^ 12 := by
  rw [Finset.sum_range_succ', add_comm, sexticNodeTerm_zero_eq]
  have h := sumUpperNodes_sound k m n L 1 (r0Term1e12 k m n) hval
  have hshift : (∑ i ∈ Finset.range L.length, sexticNodeTerm k m n (i + 1)) =
      ∑ i ∈ Finset.range L.length, sexticNodeTerm k m n (1 + i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]
  rwa [hshift]

/-! ### 3. Vectorized 2D row accumulator and `10 ^ 6`-scaled `R = 102` upper bounds -/

/-- Adds one node's `(a, a, b)` contributions across `b = 0..accs.length - 1`. -/
def addRowTerms (pref : ℕ) : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | [], acc :: rest =>
    (acc + ((10 ^ 22 - 1) + pref * 10 ^ 9) / 10 ^ 22) :: addRowTerms pref [] rest
  | q :: qs, acc :: rest =>
    (acc + ((10 ^ 22 - 1) + pref * q) / 10 ^ 22) :: addRowTerms pref qs rest

/-- Accumulates `(a, a, b)` sums over `L` for all `b < accs.length` in a single pass. -/
def sumPairRow (a : ℕ) : List LightNode → List ℕ → List ℕ
  | [], accs => accs
  | nd :: rest, accs =>
    let qa := nd.qHis.getD a (10 ^ 9)
    sumPairRow a rest (addRowTerms (qa * qa * nd.wHi) nd.qHis accs)

private lemma length_addRowTerms (pref : ℕ) :
    ∀ (qs accs : List ℕ), (addRowTerms pref qs accs).length = accs.length
  | _, [] => rfl
  | [], _ :: rest => congrArg Nat.succ (length_addRowTerms pref [] rest)
  | _ :: qs, _ :: rest => congrArg Nat.succ (length_addRowTerms pref qs rest)

private lemma getD_addRowTerms (pref : ℕ) (accs : List ℕ) :
    ∀ (qs : List ℕ) {b : ℕ}, b < accs.length →
      (addRowTerms pref qs accs).getD b 0 =
        accs.getD b 0 + ((10 ^ 22 - 1) + pref * qs.getD b (10 ^ 9)) / 10 ^ 22 := by
  induction accs with
  | nil => intro _ _ hb; exact absurd hb (Nat.not_lt_zero _)
  | cons acc rest ih =>
    intro qs b hb
    cases qs with
    | nil =>
      cases b with
      | zero =>
        dsimp only [addRowTerms]
        rw [List.getD_cons_zero, List.getD_cons_zero, List.getD_nil]
      | succ k =>
        dsimp only [addRowTerms]
        rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_nil]
        have hrec := ih [] (Nat.lt_of_succ_lt_succ hb)
        rwa [List.getD_nil] at hrec
    | cons q qs' =>
      cases b with
      | zero =>
        dsimp only [addRowTerms]
        rw [List.getD_cons_zero, List.getD_cons_zero, List.getD_cons_zero]
      | succ k =>
        dsimp only [addRowTerms]
        rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
        exact ih qs' (Nat.lt_of_succ_lt_succ hb)

private lemma getD_sumPairRow_eq_sumUpperNodes (a : ℕ) (L : List LightNode) :
    ∀ (accs : List ℕ) {b : ℕ}, b < accs.length →
      (sumPairRow a L accs).getD b 0 = sumUpperNodes a a b L (accs.getD b 0) := by
  induction L with
  | nil => intro _ _ _; rfl
  | cons nd rest ih =>
    intro accs b hb
    dsimp only [sumPairRow, sumUpperNodes]
    have haa : (if a == a then nd.qHis.getD a (10 ^ 9) else nd.qHis.getD a (10 ^ 9)) =
        nd.qHis.getD a (10 ^ 9) := bool_if_true (beq_self_eq_true a)
    rw [haa]
    have hlen : b < (addRowTerms (nd.qHis.getD a (10 ^ 9) * nd.qHis.getD a (10 ^ 9) * nd.wHi)
        nd.qHis accs).length := by rw [length_addRowTerms]; exact hb
    rw [ih _ hlen, getD_addRowTerms _ _ _ hb]
    have hqb : (if b == a then nd.qHis.getD a (10 ^ 9) else if b == a then nd.qHis.getD a (10 ^ 9)
        else nd.qHis.getD b (10 ^ 9)) = nd.qHis.getD b (10 ^ 9) := by
      by_cases hba : b = a
      · subst hba; exact bool_if_true (beq_self_eq_true _)
      · rw [bool_if_false (beq_eq_false_iff_ne.mpr hba),
          bool_if_false (beq_eq_false_iff_ne.mpr hba)]
    rw [hqb]
    have hmul : nd.qHis.getD a (10 ^ 9) * nd.qHis.getD a (10 ^ 9) * nd.wHi *
        nd.qHis.getD b (10 ^ 9) =
        nd.qHis.getD a (10 ^ 9) * nd.qHis.getD a (10 ^ 9) *
          nd.qHis.getD b (10 ^ 9) * nd.wHi := by ring
    rw [hmul]

/-- Converts a 102-node integer sum `s` into a `10 ^ 6`-scaled upper bound check `u`. -/
def checkSum102Le1e6 (k m n s u : ℕ) : Bool :=
  let tNum : ℕ := if max k (max m n) ≤ 35 then 30 else 49
  decide (202 * s + 9 * 10 ^ 10 * tNum ≤ 909 * 10 ^ 6 * u)

/-- Soundness of `checkSum102Le1e6` over a 101-node valid `LightNode` list. -/
theorem besselSexticDiag_le_1e6_of_sum102 {k m n u : ℕ} (hk : k ≤ 64) (hm : m ≤ 64) (hn : n ≤ 64)
    {L : List LightNode} (hval : AllLightNodesValid 1 L) (hlen : L.length = 101)
    (hok : checkSum102Le1e6 k m n (sumUpperNodes k m n L (r0Term1e12 k m n)) u = true) :
    Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) ≤ (u : ℝ) / 10 ^ 6 := by
  have hsum := sum_range_sexticNodeTerm_le k m n hval
  rw [hlen] at hsum
  have hcoarse := besselSexticDiag_le_sum102_add_coarse hk hm hn
  unfold checkSum102Le1e6 at hok
  have hok_le := of_decide_eq_true hok
  set s := sumUpperNodes k m n L (r0Term1e12 k m n)
  by_cases hM : max k (max m n) ≤ 35
  · rw [prop_if_pos hM] at hcoarse
    rw [prop_if_pos hM] at hok_le
    have hokR := Nat.cast_le (α := ℝ).mpr hok_le
    push_cast at hokR
    linear_combination hcoarse + (2 / 9 : ℝ) * hsum + (1 / (909 * (10 : ℝ) ^ 12)) * hokR
  · rw [prop_if_neg hM] at hcoarse
    rw [prop_if_neg hM] at hok_le
    have hokR := Nat.cast_le (α := ℝ).mpr hok_le
    push_cast at hokR
    linear_combination hcoarse + (2 / 9 : ℝ) * hsum + (1 / (909 * (10 : ℝ) ^ 12)) * hokR

/-- Initial `r = 0` row of length `36` for `sumPairRow a`. -/
def initRow36 (a : ℕ) : List ℕ :=
  (if a == 0 then 10 ^ 12 else 0) :: List.replicate 35 0

private lemma length_initRow36 (a : ℕ) : (initRow36 a).length = 36 := by
  dsimp only [initRow36]
  rw [List.length_cons, List.length_replicate]

private lemma getD_replicate_zero : ∀ (n k : ℕ), (List.replicate n 0).getD k 0 = 0
  | 0, _ => List.getD_nil
  | _ + 1, 0 => List.getD_cons_zero
  | n + 1, k + 1 => by
    dsimp only [List.replicate]
    rw [List.getD_cons_succ]
    exact getD_replicate_zero n k

private lemma getD_initRow36 (a : ℕ) {b : ℕ} (_hb : b < 36) :
    (initRow36 a).getD b 0 = r0Term1e12 a a b := by
  cases b with
  | zero =>
    dsimp only [initRow36, r0Term1e12]
    rw [List.getD_cons_zero]
    cases ha : (a == 0) <;> rfl
  | succ k =>
    dsimp only [initRow36, r0Term1e12]
    rw [List.getD_cons_succ, getD_replicate_zero]
    have hcond : (a == 0 && a == 0 && (k + 1 == 0)) = false := by
      have hkn : (k + 1 == 0) = false := rfl
      rw [hkn, Bool.and_false]
    rw [bool_if_false hcond]

/-- Checks a batch of 2D rows `(a, rowUbs)` (`rowUbs.length = 36`) against `L101`. -/
def checkPairRowsBatch (L : List LightNode) : List (ℕ × List ℕ) → Bool
  | [] => true
  | (a, ubs) :: rest =>
    let sums := sumPairRow a L (initRow36 a)
    decide (a ≤ 35 ∧ ubs.length = 36) &&
      (List.range 36).all (fun b ↦ checkSum102Le1e6 a a b (sums.getD b 0) (ubs.getD b 0)) &&
      checkPairRowsBatch L rest

/-- Soundness of `checkPairRowsBatch`. -/
theorem checkPairRowsBatch_sound {L : List LightNode} (hval : AllLightNodesValid 1 L)
    (hlen : L.length = 101) (rows : List (ℕ × List ℕ)) :
    checkPairRowsBatch L rows = true →
    ∀ p ∈ rows, ∀ (b : ℕ), b < 36 →
      Real.besselSexticDiag (p.1 : ℤ) (p.1 : ℤ) (b : ℤ) ≤ (p.2.getD b 0 : ℝ) / 10 ^ 6 := by
  induction rows with
  | nil => intro _ _ hp; cases hp
  | cons hd rest ih =>
    rcases hd with ⟨a, ubs⟩
    intro h p hp
    rcases bool_and_eq_true h with ⟨h12, hrest⟩
    rcases bool_and_eq_true h12 with ⟨ha_b, hall_b⟩
    have ha := (of_decide_eq_true ha_b).1
    have hall := List.all_eq_true.mp hall_b
    rcases List.mem_cons.mp hp with rfl | hmem
    · intro b hb
      have hb_ok := hall b (List.mem_range.mpr hb)
      rw [getD_sumPairRow_eq_sumUpperNodes a L (initRow36 a) (by rw [length_initRow36]; exact hb),
        getD_initRow36 a hb] at hb_ok
      exact besselSexticDiag_le_1e6_of_sum102 (by omega) (by omega) (by omega) hval hlen hb_ok
    · exact ih hrest p hmem

/-- Checks a list of individual `10 ^ 6`-scaled 102-node triples `((k, m, n), u)`. -/
def checkTriples102Batch (L : List LightNode) : List ((ℕ × ℕ × ℕ) × ℕ) → Bool
  | [] => true
  | ((k, m, n), u) :: rest =>
    decide (k ≤ 64 ∧ m ≤ 64 ∧ n ≤ 64) &&
      checkSum102Le1e6 k m n (sumUpperNodes k m n L (r0Term1e12 k m n)) u &&
      checkTriples102Batch L rest

/-- Soundness of `checkTriples102Batch`. -/
theorem checkTriples102Batch_sound {L : List LightNode} (hval : AllLightNodesValid 1 L)
    (hlen : L.length = 101) (ts : List ((ℕ × ℕ × ℕ) × ℕ)) :
    checkTriples102Batch L ts = true →
    ∀ e ∈ ts,
      Real.besselSexticDiag (e.1.1 : ℤ) (e.1.2.1 : ℤ) (e.1.2.2 : ℤ) ≤ (e.2 : ℝ) / 10 ^ 6 := by
  induction ts with
  | nil => intro _ _ he; cases he
  | cons hd rest ih =>
    rcases hd with ⟨⟨k, m, n⟩, u⟩
    intro h e he
    rcases bool_and_eq_true h with ⟨h12, hrest⟩
    rcases bool_and_eq_true h12 with ⟨hbd_b, hok⟩
    rcases of_decide_eq_true hbd_b with ⟨hk, hm, hn⟩
    rcases List.mem_cons.mp he with rfl | hmem
    · exact besselSexticDiag_le_1e6_of_sum102 hk hm hn hval hlen hok
    · exact ih hrest e hmem

/-! ### 4. Finite `≤ 35` 2D and 3D `sexticF` table checkers -/

/-- Looks up `(a, b)` in a `36 × 36` `10 ^ 6` upper-bound table `ubPair`. -/
def lookupPair (ubPair : List (List ℕ)) (a b : ℕ) : ℕ :=
  (ubPair.getD a []).getD b (10 ^ 6)

/-- Looks up a triple `(n, m, k)` in a direct list of `((n, m, k), u)` bounds. -/
def lookupDirect3D : List ((ℕ × ℕ × ℕ) × ℕ) → ℕ → ℕ → ℕ → Option ℕ
  | [], _, _, _ => none
  | ((a, b, c), u) :: rest, n, m, k =>
    if a == n && b == m && c == k then some u else lookupDirect3D rest n m k

/-- Checks all 2D `1 ≤ n, m ≤ 35` general (`> 10`) and lacunary (`> 13.2`) bounds from `ubPair`. -/
def checkAll2DUpTo35 (ubPair : List (List ℕ)) : Bool :=
  (List.range 36).all fun n ↦
    (List.range 36).all fun m ↦
      if n == 0 || m == 0 || n == m then true
      else
        let u := lookupPair ubPair n m
        let genOk : Bool :=
          if (n == 1 && m == 2) || (n == 2 && m == 1) || (n == 2 && m == 3) then true
          else decide (10 * u < 336820)
        let lacOk : Bool :=
          if (3 * m < n || 3 * n < m) && !(n == 4 && m == 1) then
            decide (132 * u < 3368200)
          else true
        genOk && lacOk

/-- Checks all 3D `0 ≤ k < m < n ≤ 35` general (`> 18`) and lacunary (`> 21`) bounds using
Cauchy–Schwarz on `ubPair` plus `direct3D`. -/
def checkAll3DUpTo35 (ubPair : List (List ℕ)) (direct3D : List ((ℕ × ℕ × ℕ) × ℕ)) : Bool :=
  (List.range 36).all fun n ↦
    (List.range n).all fun m ↦
      (List.range m).all fun k ↦
        if (n == 3 && m == 2 && k == 0) || (n == 4 && m == 2 && k == 0) ||
           (n == 4 && m == 3 && k == 1) then true
        else
          let cs1 := lookupPair ubPair n k * lookupPair ubPair m k
          let cs2 := lookupPair ubPair n m * lookupPair ubPair k m
          let cs3 := lookupPair ubPair m n * lookupPair ubPair k n
          let csMin := min cs1 (min cs2 cs3)
          let genOk : Bool :=
            decide (324 * csMin < 336820 ^ 2) ||
            match lookupDirect3D direct3D n m k with
            | some u => decide (18 * u < 336820)
            | none => false
          let lacOk : Bool :=
            if 3 * m < n && (k == 0 || 3 * k < m) then
              decide (441 * csMin < 336820 ^ 2) ||
              match lookupDirect3D direct3D n m k with
              | some u => decide (21 * u < 336820)
              | none => false
            else true
          genOk && lacOk

private lemma lookupDirect3D_sound {direct3D : List ((ℕ × ℕ × ℕ) × ℕ)}
    (hd : ∀ e ∈ direct3D,
      Real.besselSexticDiag (e.1.1 : ℤ) (e.1.2.1 : ℤ) (e.1.2.2 : ℤ) ≤ (e.2 : ℝ) / 10 ^ 6)
    {n m k u : ℕ} (h : lookupDirect3D direct3D n m k = some u) :
    Real.besselSexticDiag (n : ℤ) (m : ℤ) (k : ℤ) ≤ (u : ℝ) / 10 ^ 6 := by
  induction direct3D with
  | nil => simp [lookupDirect3D] at h
  | cons hd_e rest ih =>
    rcases hd_e with ⟨⟨a, b, c⟩, v⟩
    unfold lookupDirect3D at h
    by_cases heq : (a == n && b == m && c == k) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      subst h
      exact hd _ List.mem_cons_self
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (fun e he ↦ hd e (List.mem_cons_of_mem _ he)) h

/-- Soundness of `checkAll2DUpTo35`. -/
theorem sexticF_2d_upTo35_of_check {ubPair : List (List ℕ)}
    (hI0 : (33682 / 100000 : ℝ) < Real.besselSexticDiag 0 0 0)
    (hpair : ∀ (a : ℕ), a < 36 → ∀ (b : ℕ), b < 36 →
      Real.besselSexticDiag (a : ℤ) (a : ℤ) (b : ℤ) ≤ (lookupPair ubPair a b : ℝ) / 10 ^ 6)
    (hchk : checkAll2DUpTo35 ubPair = true) :
    (∀ n m : ℕ, 1 ≤ n → n ≤ 35 → 1 ≤ m → m ≤ 35 → n ≠ m →
      (n, m) ≠ (1, 2) → (n, m) ≠ (2, 1) → (n, m) ≠ (2, 3) →
      (10 : ℝ) < sexticF n n m) ∧
    (∀ n m : ℕ, 1 ≤ n → n ≤ 35 → 1 ≤ m → m ≤ 35 →
      (3 * m < n ∨ 3 * n < m) → (n, m) ≠ (4, 1) →
      (132 / 10 : ℝ) < sexticF n n m) := by
  unfold checkAll2DUpTo35 at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  constructor
  · intro n m hn1 hn35 hm1 hm35 hne h12 h21 h23
    have hrow := hchk n (by omega) m (by omega)
    have hcond : (n == 0 || m == 0 || n == m) = false := by
      simp [show n ≠ 0 by omega, show m ≠ 0 by omega, hne]
    rw [bool_if_false hcond] at hrow
    rcases bool_and_eq_true hrow with ⟨hgen, _⟩
    have hex : ((n == 1 && m == 2) || (n == 2 && m == 1) || (n == 2 && m == 3)) = false := by
      by_contra h
      rw [Bool.not_eq_false] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · exact h12 rfl
      · exact h21 rfl
      · exact h23 rfl
    rw [bool_if_false hex] at hgen
    rw [lt_sexticF_iff_diag_lt (by positivity)]
    have hu := hpair n (by omega) m (by omega)
    have hlt := Nat.cast_lt (α := ℝ).mpr (of_decide_eq_true hgen)
    push_cast at hlt
    have hstep : (lookupPair ubPair n m : ℝ) / 10 ^ 6 < Real.besselSexticDiag 0 0 0 / 10 := by
      have h1 : (lookupPair ubPair n m : ℝ) / 10 ^ 6 < (33682 / 100000 : ℝ) / 10 := by
        refine lt_of_pos_mul_lt (by positivity : (0 : ℝ) < 10 * (10 : ℝ) ^ 6) ?_
        exact lt_of_eq_of_lt (by ring) (hlt.trans_eq (by ring))
      exact h1.trans (div_lt_div_of_pos_right hI0 (by positivity))
    exact hu.trans_lt hstep
  · intro n m hn1 hn35 hm1 hm35 hlac h41
    have hrow := hchk n (by omega) m (by omega)
    have hne : n ≠ m := by omega
    have hcond : (n == 0 || m == 0 || n == m) = false := by
      simp [show n ≠ 0 by omega, show m ≠ 0 by omega, hne]
    rw [bool_if_false hcond] at hrow
    rcases bool_and_eq_true hrow with ⟨_, hlac_ok⟩
    have hnot41 : (!(n == 4 && m == 1)) = true := by
      by_contra h
      have h' : (n == 4 && m == 1) = true := by
        cases hb : (n == 4 && m == 1)
        · rw [hb] at h; exact absurd rfl h
        · rfl
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      exact h41 (Prod.ext h'.1 h'.2)
    have hlacB : ((decide (3 * m < n) || decide (3 * n < m)) && !(n == 4 && m == 1)) = true := by
      rw [hnot41, Bool.and_true]
      rcases hlac with hmn | hnm
      · rw [decide_eq_true hmn, Bool.true_or]
      · rw [decide_eq_true hnm, Bool.or_true]
    rw [bool_if_true hlacB] at hlac_ok
    rw [lt_sexticF_iff_diag_lt (by positivity)]
    have hu := hpair n (by omega) m (by omega)
    have hlt := Nat.cast_lt (α := ℝ).mpr (of_decide_eq_true hlac_ok)
    push_cast at hlt
    have hstep : (lookupPair ubPair n m : ℝ) / 10 ^ 6 <
        Real.besselSexticDiag 0 0 0 / (132 / 10) := by
      have h1 : (lookupPair ubPair n m : ℝ) / 10 ^ 6 < (33682 / 100000 : ℝ) / (132 / 10) := by
        refine lt_of_pos_mul_lt (by positivity : (0 : ℝ) < 132 * (10 : ℝ) ^ 6) ?_
        exact lt_of_eq_of_lt (by ring) (hlt.trans_eq (by ring))
      exact h1.trans (div_lt_div_of_pos_right hI0 (by positivity))
    exact hu.trans_lt hstep

/-- Soundness of `checkAll3DUpTo35`. -/
theorem sexticF_3d_upTo35_of_check {ubPair : List (List ℕ)}
    {direct3D : List ((ℕ × ℕ × ℕ) × ℕ)}
    (hI0 : (33682 / 100000 : ℝ) < Real.besselSexticDiag 0 0 0)
    (hpair : ∀ (a : ℕ), a < 36 → ∀ (b : ℕ), b < 36 →
      Real.besselSexticDiag (a : ℤ) (a : ℤ) (b : ℤ) ≤ (lookupPair ubPair a b : ℝ) / 10 ^ 6)
    (hdir : ∀ e ∈ direct3D,
      Real.besselSexticDiag (e.1.1 : ℤ) (e.1.2.1 : ℤ) (e.1.2.2 : ℤ) ≤ (e.2 : ℝ) / 10 ^ 6)
    (h420 : (18 : ℝ) < sexticF 4 2 0) (h431 : (18 : ℝ) < sexticF 4 3 1)
    (hchk : checkAll3DUpTo35 ubPair direct3D = true) :
    (∀ n m k : ℕ, k < m → m < n → n ≤ 35 → (n, m, k) ≠ (3, 2, 0) →
      (18 : ℝ) < sexticF n m k) ∧
    (∀ n m k : ℕ, k < m → 3 * m < n → n ≤ 35 → (k = 0 ∨ 3 * k < m) →
      (21 : ℝ) < sexticF n m k) := by
  unfold checkAll3DUpTo35 at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  have hcs_sq (n m k : ℕ) (hk : k < m) (hm : m < n) (hn : n ≤ 35) :
      Real.besselSexticDiag (n : ℤ) (m : ℤ) (k : ℤ) ^ 2 ≤
        ((min (lookupPair ubPair n k * lookupPair ubPair m k)
          (min (lookupPair ubPair n m * lookupPair ubPair k m)
            (lookupPair ubPair m n * lookupPair ubPair k n)) : ℕ) : ℝ) / 10 ^ 12 := by
    have b1 : Real.besselSexticDiag (n : ℤ) (m : ℤ) (k : ℤ) ^ 2 ≤
        ((lookupPair ubPair n k * lookupPair ubPair m k : ℕ) : ℝ) / 10 ^ 12 := by
      refine (Real.besselSexticDiag_sq_le n m k).trans ?_
      exact (mul_le_mul (hpair n (by omega) k (by omega)) (hpair m (by omega) k (by omega))
        (Real.besselSexticDiag_nonneg _ _ _) (by positivity)).trans_eq
        (by rw [Nat.cast_mul]; ring)
    have b2 : Real.besselSexticDiag (n : ℤ) (m : ℤ) (k : ℤ) ^ 2 ≤
        ((lookupPair ubPair n m * lookupPair ubPair k m : ℕ) : ℝ) / 10 ^ 12 := by
      rw [Real.besselSexticDiag_comm_mid_right]
      refine (Real.besselSexticDiag_sq_le n k m).trans ?_
      exact (mul_le_mul (hpair n (by omega) m (by omega)) (hpair k (by omega) m (by omega))
        (Real.besselSexticDiag_nonneg _ _ _) (by positivity)).trans_eq
        (by rw [Nat.cast_mul]; ring)
    have b3 : Real.besselSexticDiag (n : ℤ) (m : ℤ) (k : ℤ) ^ 2 ≤
        ((lookupPair ubPair m n * lookupPair ubPair k n : ℕ) : ℝ) / 10 ^ 12 := by
      rw [Real.besselSexticDiag_comm_left_right]
      refine (Real.besselSexticDiag_sq_le k m n).trans ?_
      rw [mul_comm]
      exact (mul_le_mul (hpair m (by omega) n (by omega)) (hpair k (by omega) n (by omega))
        (Real.besselSexticDiag_nonneg _ _ _) (by positivity)).trans_eq
        (by rw [Nat.cast_mul]; ring)
    rcases min_choice (lookupPair ubPair n k * lookupPair ubPair m k)
        (min (lookupPair ubPair n m * lookupPair ubPair k m)
          (lookupPair ubPair m n * lookupPair ubPair k n)) with h | h
    · rw [h]; exact b1
    · rw [h]
      rcases min_choice (lookupPair ubPair n m * lookupPair ubPair k m)
          (lookupPair ubPair m n * lookupPair ubPair k n) with h' | h' <;> rw [h']
      · exact b2
      · exact b3
  constructor
  · intro n m k hk hm hn hne
    by_cases h1 : (n, m, k) = (4, 2, 0)
    · rcases Prod.mk.inj h1 with ⟨rfl, hmk⟩; rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩; exact h420
    · by_cases h2 : (n, m, k) = (4, 3, 1)
      · rcases Prod.mk.inj h2 with ⟨rfl, hmk⟩; rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩; exact h431
      · have hrow := hchk n (by omega) m hm k hk
        have hskip : ((n == 3 && m == 2 && k == 0) || (n == 4 && m == 2 && k == 0) ||
            (n == 4 && m == 3 && k == 1)) = false := by
          by_contra h
          rw [Bool.not_eq_false] at h
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩
          · exact hne rfl
          · exact h1 rfl
          · exact h2 rfl
        rw [bool_if_false hskip] at hrow
        rcases bool_and_eq_true hrow with ⟨hgen, _⟩
        rw [lt_sexticF_iff_diag_lt (by positivity)]
        rcases bool_or_eq_true hgen with hcs_b | hdir_ok
        · set csMin : ℕ := min (lookupPair ubPair n k * lookupPair ubPair m k)
            (min (lookupPair ubPair n m * lookupPair ubPair k m)
              (lookupPair ubPair m n * lookupPair ubPair k n))
          have hcs_ok : 324 * csMin < 336820 ^ 2 := of_decide_eq_true hcs_b
          have hsq : Real.besselSexticDiag (n : ℤ) (m : ℤ) (k : ℤ) ^ 2 ≤
              (csMin : ℝ) / 10 ^ 12 := hcs_sq n m k hk hm hn
          have hltR := Nat.cast_lt (α := ℝ).mpr hcs_ok
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at hltR
          have hIsq : Real.besselSexticDiag (n : ℤ) (m : ℤ) (k : ℤ) ^ 2 <
              (Real.besselSexticDiag 0 0 0 / 18) ^ 2 := by
            have h1 : (csMin : ℝ) / 10 ^ 12 < ((33682 / 100000 : ℝ) / 18) ^ 2 := by
              refine lt_of_pos_mul_lt (by positivity : (0 : ℝ) < 324 * (10 : ℝ) ^ 12) ?_
              exact lt_of_eq_of_lt (by ring) (hltR.trans_eq (by ring))
            have hdiv_gt : (33682 / 100000 : ℝ) / 18 < Real.besselSexticDiag 0 0 0 / 18 :=
              div_lt_div_of_pos_right hI0 (by positivity)
            exact (hsq.trans_lt h1).trans (pow_lt_pow_left₀ hdiv_gt (by positivity) (by decide))
          by_contra! hge
          exact (hIsq.trans_le (pow_le_pow_left₀ (by positivity) hge 2)).false
        · cases hopt : lookupDirect3D direct3D n m k with
          | none => rw [hopt] at hdir_ok; cases hdir_ok
          | some u =>
            rw [hopt] at hdir_ok
            have hu := lookupDirect3D_sound hdir hopt
            have hltR := Nat.cast_lt (α := ℝ).mpr (of_decide_eq_true hdir_ok)
            push_cast at hltR
            have hstep : (u : ℝ) / 10 ^ 6 < Real.besselSexticDiag 0 0 0 / 18 := by
              have h1 : (u : ℝ) / 10 ^ 6 < (33682 / 100000 : ℝ) / 18 := by
                refine lt_of_pos_mul_lt (by positivity : (0 : ℝ) < 18 * (10 : ℝ) ^ 6) ?_
                exact lt_of_eq_of_lt (by ring) (hltR.trans_eq (by ring))
              exact h1.trans (div_lt_div_of_pos_right hI0 (by positivity))
            exact hu.trans_lt hstep
  · intro n m k hk hm3 hn hkm
    have hm : m < n := by omega
    have hrow := hchk n (by omega) m hm k hk
    have hskip : ((n == 3 && m == 2 && k == 0) || (n == 4 && m == 2 && k == 0) ||
        (n == 4 && m == 3 && k == 1)) = false := by
      by_contra h
      rw [Bool.not_eq_false] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      omega
    rw [bool_if_false hskip] at hrow
    have hlacB : (decide (3 * m < n) && (k == 0 || decide (3 * k < m))) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨hm3, hkm⟩
    rcases bool_and_eq_true hrow with ⟨_, h2⟩
    rw [bool_if_true hlacB] at h2
    rw [lt_sexticF_iff_diag_lt (by positivity)]
    rcases bool_or_eq_true h2 with hcs_b | hdir_ok
    · set csMin : ℕ := min (lookupPair ubPair n k * lookupPair ubPair m k)
        (min (lookupPair ubPair n m * lookupPair ubPair k m)
          (lookupPair ubPair m n * lookupPair ubPair k n))
      have hcs_ok : 441 * csMin < 336820 ^ 2 := of_decide_eq_true hcs_b
      have hsq : Real.besselSexticDiag (n : ℤ) (m : ℤ) (k : ℤ) ^ 2 ≤
          (csMin : ℝ) / 10 ^ 12 := hcs_sq n m k hk hm hn
      have hltR := Nat.cast_lt (α := ℝ).mpr hcs_ok
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at hltR
      have hIsq : Real.besselSexticDiag (n : ℤ) (m : ℤ) (k : ℤ) ^ 2 <
          (Real.besselSexticDiag 0 0 0 / 21) ^ 2 := by
        have h1 : (csMin : ℝ) / 10 ^ 12 < ((33682 / 100000 : ℝ) / 21) ^ 2 := by
          refine lt_of_pos_mul_lt (by positivity : (0 : ℝ) < 441 * (10 : ℝ) ^ 12) ?_
          exact lt_of_eq_of_lt (by ring) (hltR.trans_eq (by ring))
        have hdiv_gt : (33682 / 100000 : ℝ) / 21 < Real.besselSexticDiag 0 0 0 / 21 :=
          div_lt_div_of_pos_right hI0 (by positivity)
        exact (hsq.trans_lt h1).trans (pow_lt_pow_left₀ hdiv_gt (by positivity) (by decide))
      by_contra! hge
      exact (hIsq.trans_le (pow_le_pow_left₀ (by positivity) hge 2)).false
    · cases hopt : lookupDirect3D direct3D n m k with
      | none => rw [hopt] at hdir_ok; cases hdir_ok
      | some u =>
        rw [hopt] at hdir_ok
        have hu := lookupDirect3D_sound hdir hopt
        have hltR := Nat.cast_lt (α := ℝ).mpr (of_decide_eq_true hdir_ok)
        push_cast at hltR
        have hstep : (u : ℝ) / 10 ^ 6 < Real.besselSexticDiag 0 0 0 / 21 := by
          have h1 : (u : ℝ) / 10 ^ 6 < (33682 / 100000 : ℝ) / 21 := by
            refine lt_of_pos_mul_lt (by positivity : (0 : ℝ) < 21 * (10 : ℝ) ^ 6) ?_
            exact lt_of_eq_of_lt (by ring) (hltR.trans_eq (by ring))
          exact h1.trans (div_lt_div_of_pos_right hI0 (by positivity))
        exact hu.trans_lt hstep

end Papers.arxiv_2510_20934
