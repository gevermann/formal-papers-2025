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

public import Papers.arxiv_2502_12939.BSSFlow
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gap Normal Form (`prop:gap`) and Comparisons (`remark:comparisons`)

This module formalizes Proposition `prop:gap` (`main.tex:400-403`, Figs. 1–2 `main.tex:1326-1482`)
and Remark `remark:comparisons` (`main.tex:428-430`) uniformly for all nontrivial semirings `K` and
both unordered and ordered branching modes `bo : BranchOrder K`:

* `gapNormalForm xs : Tape K`: the tape `(..., 0 . x_1, 1, x_2, 1, ..., x_n, 1, 0, ...)`.
* `initFlow` & `runsTo_initFlow`: quadratic-time, linear-space `BSSFlow` converting `inputMap xs`
  into `gapNormalForm xs` for every `xs : List K` (including `xs = []`).
* `initInvFlow` & `runsTo_initInvFlow`: quadratic-time, linear-space `BSSFlow` converting
  `gapNormalForm xs` back into `inputMap xs` for every `xs : List K` (including `xs = []`).
* `prop_gap_forward` & `prop_gap_reverse`: full `BSSMachine` statements of Proposition `prop:gap`.
* `gapBranchEq`, `gapBranchEqConst`, `runsTo_gapBranchEq`, `runsTo_gapBranchEqConst`: constant-time
  simulation of arbitrary `x_i = x_j` and `x_i = c` branching on gap-normal-form tapes
  (Remark `remark:comparisons`).
-/

public section

namespace Papers.arxiv_2502_12939

universe u

open BSSFlow

/-! ### Definition of Gap Normal Form -/

/-- The gap normal form tape `(..., 0 . x_1, 1, x_2, 1, ..., x_n, 1, 0, ...)` (`main.tex:385`),
placing `xs[k]` at odd coordinate `2 * k + 1` and `1` at even coordinate `2 * k + 2` for
`0 ≤ k < xs.length`, and `0` everywhere else. -/
noncomputable def gapNormalForm {K : Type u} [Semiring K] (xs : List K) : Tape K :=
  tapeOfBounded 1 (2 * (xs.length : ℤ))
    (fun i =>
      if h : 1 ≤ i ∧ i ≤ 2 * (xs.length : ℤ) then
        if i % 2 = 1 then xs[((i - 1) / 2).toNat]'(by omega) else 1
      else 0)
    (fun i hi => by
      have hnot : ¬ (1 ≤ i ∧ i ≤ 2 * (xs.length : ℤ)) := by omega
      simp [hnot])

@[simp]
theorem gapNormalForm_nil {K : Type u} [Semiring K] :
    gapNormalForm ([] : List K) = 0 := by
  ext i
  simp only [gapNormalForm, tapeOfBounded_apply, List.length_nil, Nat.cast_zero, mul_zero,
    Finsupp.coe_zero, Pi.zero_apply]
  have h : ¬ (1 ≤ i ∧ i ≤ 0) := by omega
  simp [h]

theorem gapNormalForm_apply_odd {K : Type u} [Semiring K] (xs : List K) {k : ℕ}
    (hk : k < xs.length) :
    gapNormalForm xs (2 * (k : ℤ) + 1) = xs[k]'hk := by
  have h1 : 1 ≤ 2 * (k : ℤ) + 1 ∧ 2 * (k : ℤ) + 1 ≤ 2 * (xs.length : ℤ) := by omega
  have hmod : (2 * (k : ℤ) + 1) % 2 = 1 := by omega
  simp [gapNormalForm, h1, hmod]

theorem gapNormalForm_apply_even {K : Type u} [Semiring K] (xs : List K) {k : ℕ}
    (hk : k < xs.length) :
    gapNormalForm xs (2 * (k : ℤ) + 2) = 1 := by
  have h1 : 1 ≤ 2 * (k : ℤ) + 2 ∧ 2 * (k : ℤ) + 2 ≤ 2 * (xs.length : ℤ) := by omega
  simp [gapNormalForm, h1]

theorem gapNormalForm_apply_le_zero {K : Type u} [Semiring K] (xs : List K) {i : ℤ}
    (hi : i ≤ 0) : gapNormalForm xs i = 0 := by
  have hnot : ¬ (1 ≤ i ∧ i ≤ 2 * (xs.length : ℤ)) := by omega
  simp [gapNormalForm, hnot]

theorem gapNormalForm_apply_gt {K : Type u} [Semiring K] (xs : List K) {i : ℤ}
    (hi : 2 * (xs.length : ℤ) < i) : gapNormalForm xs i = 0 := by
  have hnot : ¬ (1 ≤ i ∧ i ≤ 2 * (xs.length : ℤ)) := by omega
  simp [gapNormalForm, hnot]

/-! ### Zero-Scratch Equality Tests & While Loops for Known-Zero Adjacent Cell -/

section ZeroScratchCombinators

variable {K : Type u} [Semiring K] {bo : BranchOrder K}
variable {S S₁ S₂ : Type}

/-- State type for `iteEqZeroAt1`. -/
abbrev IteEqZeroAt1State (S₁ S₂ : Type) : Type :=
  Unit ⊕
    ((((Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ ((Unit ⊕ S₁) ⊕ (((Unit ⊕ Unit) ⊕ Unit) ⊕ S₂)))))) ⊕ S₂)

/-- Branch on `x 1 = 0` assuming `x 2 = 0`, uniformly in both unordered and ordered modes, leaving
the entire tape `x` unchanged on entry to both branches. -/
def iteEqZeroAt1 (Ftrue : BSSFlow K bo S₁) (Ffalse : BSSFlow K bo S₂) :
    BSSFlow K bo (IteEqZeroAt1State S₁ S₂) :=
  iteBranch
    ((copy (K := K) (bo := bo) 2 1).seq ((compute (.const 1 0)).seq
      (iteBranch ((compute (.const 2 0)).seq Ftrue)
                 (((copy (K := K) (bo := bo) 1 2).seq (compute (.const 2 0))).seq Ffalse))))
    Ffalse

theorem runsTo_iteEqZeroAt1 (Ftrue : BSSFlow K bo S₁) (Ffalse : BSSFlow K bo S₂)
    {x x' : Tape K} {pos pos' lo hi : ℤ} {t : ℕ}
    (hx2 : x 2 = 0) (h12 : lo ≤ pos + 1 ∧ pos + 2 ≤ hi)
    (htrue : x 1 = 0 → Ftrue.RunsTo x x' pos pos' lo hi t)
    (hfalse : x 1 ≠ 0 → Ffalse.RunsTo x x' pos pos' lo hi t) :
    ∃ t' ≤ t + 8, (iteEqZeroAt1 Ftrue Ffalse).RunsTo x x' pos pos' lo hi t' := by
  by_cases hc1 : bo.branchCond (x 1) (x 2)
  · have hc1' : bo.branchCond (x 1) 0 := hx2 ▸ hc1
    have hcp := runsTo_copy (K := K) (bo := bo) (by decide : (2 : ℤ) ≠ 1) x pos lo hi
      (by omega) (by omega)
    have hz1 : (compute (bo := bo) (.const 1 (0 : K))).RunsTo (tapeSet x 2 (x 1))
        (tapeSet (tapeSet x 2 (x 1)) 1 0) pos pos lo hi 1 := by
      simpa only [BSSCompOp.apply_const] using
        runsTo_compute (K := K) (bo := bo) (.const 1 (0 : K)) (tapeSet x 2 (x 1)) pos lo hi
          (fun j hj => by simp only [BSSCompOp.coords_const,
            Finset.mem_singleton] at hj; subst hj; omega)
    set y := tapeSet (tapeSet x 2 (x 1)) 1 0
    have hy1 : y 1 = 0 := by simp [y]
    have hy2 : y 2 = x 1 := by simp [y, tapeSet_apply]
    by_cases hc2 : bo.branchCond (0 : K) (x 1)
    · have hxeq : x 1 = 0 := (bo.eq_iff_branchCond_and (x 1) 0).mpr ⟨hc1', hc2⟩
      have hrest : tapeSet y 2 0 = x := by
        ext i; simp only [y, tapeSet_apply]; split_ifs with h2 h1
        · subst h2; exact hx2.symm
        · subst h1; exact hxeq.symm
        · rfl
      have hz2 : (compute (bo := bo) (.const 2 (0 : K))).RunsTo y x pos pos lo hi 1 := by
        rw [← hrest]
        simpa only [BSSCompOp.apply_const] using
          runsTo_compute (K := K) (bo := bo) (.const 2 (0 : K)) y pos lo hi
            (fun j hj => by simp only [BSSCompOp.coords_const,
              Finset.mem_singleton] at hj; subst hj; omega)
      have hc2' : bo.branchCond (y 1) (y 2) := by rw [hy1, hy2]; exact hc2
      have hinner := runsTo_iteBranch_pos ((compute (.const 2 0)).seq Ftrue)
        (((copy (K := K) (bo := bo) 1 2).seq (compute (.const 2 0))).seq Ffalse) hc2' h12
        (hz2.seq (htrue hxeq))
      have houter := runsTo_iteBranch_pos _ Ffalse hc1 h12 (hcp.seq (hz1.seq hinner))
      exact ⟨2 + (1 + (1 + t + 1)) + 1, by omega, houter⟩
    · have hxne : x 1 ≠ 0 := fun h => hc2 ((bo.eq_iff_branchCond_and (x 1) 0).mp h).2
      have hcp2 := runsTo_copy (K := K) (bo := bo) (by decide : (1 : ℤ) ≠ 2) y pos lo hi
        (by omega) (by omega)
      rw [hy2] at hcp2
      have hrest : tapeSet (tapeSet y 1 (x 1)) 2 0 = x := by
        ext i; simp only [y, tapeSet_apply]; split_ifs with h2 h1
        · subst h2; exact hx2.symm
        · subst h1; rfl
        · rfl
      have hz2 : (compute (bo :=
        bo) (.const 2 (0 : K))).RunsTo (tapeSet y 1 (x 1)) x pos pos lo hi 1 := by
        have hc := runsTo_compute (K := K) (bo :=
          bo) (.const 2 (0 : K)) (tapeSet y 1 (x 1)) pos lo hi
          (fun j hj => by simp only [BSSCompOp.coords_const,
            Finset.mem_singleton] at hj; subst hj; omega)
        rw [BSSCompOp.apply_const, hrest] at hc
        exact hc
      have hc2' : ¬ bo.branchCond (y 1) (y 2) := by rw [hy1, hy2]; exact hc2
      have hinner := runsTo_iteBranch_neg ((compute (.const 2 0)).seq Ftrue)
        (((copy (K := K) (bo := bo) 1 2).seq (compute (.const 2 0))).seq Ffalse) hc2' h12
        ((hcp2.seq hz2).seq (hfalse hxne))
      have houter := runsTo_iteBranch_pos _ Ffalse hc1 h12 (hcp.seq (hz1.seq hinner))
      exact ⟨2 + (1 + ((2 + 1) + t + 1)) + 1, by omega, houter⟩
  · have hxne : x 1 ≠ 0 :=
    fun h => hc1 (by rw [h, hx2]; exact ((bo.eq_iff_branchCond_and 0 0).mp rfl).1)
    exact ⟨t + 1, by omega, runsTo_iteBranch_neg _ Ffalse hc1 h12 (hfalse hxne)⟩

/-- Branch on `x 2 = 0` assuming `x 1 = 0`, uniformly in both unordered and ordered modes, leaving
the entire tape `x` unchanged on entry to both branches. -/
def iteEqZeroAt2 (Ftrue : BSSFlow K bo S₁) (Ffalse : BSSFlow K bo S₂) :
    BSSFlow K bo (IteEqZeroAt1State S₁ S₂) :=
  iteBranch
    ((copy (K := K) (bo := bo) 1 2).seq ((compute (.const 2 0)).seq
      (iteBranch ((compute (.const 1 0)).seq Ftrue)
                 (((copy (K := K) (bo := bo) 2 1).seq (compute (.const 1 0))).seq Ffalse))))
    Ffalse

theorem runsTo_iteEqZeroAt2 (Ftrue : BSSFlow K bo S₁) (Ffalse : BSSFlow K bo S₂)
    {x x' : Tape K} {pos pos' lo hi : ℤ} {t : ℕ}
    (hx1 : x 1 = 0) (h12 : lo ≤ pos + 1 ∧ pos + 2 ≤ hi)
    (htrue : x 2 = 0 → Ftrue.RunsTo x x' pos pos' lo hi t)
    (hfalse : x 2 ≠ 0 → Ffalse.RunsTo x x' pos pos' lo hi t) :
    ∃ t' ≤ t + 8, (iteEqZeroAt2 Ftrue Ffalse).RunsTo x x' pos pos' lo hi t' := by
  by_cases hc1 : bo.branchCond (x 1) (x 2)
  · have hc1' : bo.branchCond (0 : K) (x 2) := hx1 ▸ hc1
    have hcp := runsTo_copy (K := K) (bo := bo) (by decide : (1 : ℤ) ≠ 2) x pos lo hi
      (by omega) (by omega)
    have hz2 : (compute (bo := bo) (.const 2 (0 : K))).RunsTo (tapeSet x 1 (x 2))
        (tapeSet (tapeSet x 1 (x 2)) 2 0) pos pos lo hi 1 := by
      simpa only [BSSCompOp.apply_const] using
        runsTo_compute (K := K) (bo := bo) (.const 2 (0 : K)) (tapeSet x 1 (x 2)) pos lo hi
          (fun j hj => by simp only [BSSCompOp.coords_const,
            Finset.mem_singleton] at hj; subst hj; omega)
    set y := tapeSet (tapeSet x 1 (x 2)) 2 0
    have hy1 : y 1 = x 2 := by simp [y, tapeSet_apply]
    have hy2 : y 2 = 0 := by simp [y]
    by_cases hc2 : bo.branchCond (x 2) (0 : K)
    · have hxeq : x 2 = 0 := (bo.eq_iff_branchCond_and (x 2) 0).mpr ⟨hc2, hc1'⟩
      have hrest : tapeSet y 1 0 = x := by
        ext i; simp only [y, tapeSet_apply]; split_ifs with h1 h2
        · subst h1; exact hx1.symm
        · subst h2; exact hxeq.symm
        · rfl
      have hz1 : (compute (bo := bo) (.const 1 (0 : K))).RunsTo y x pos pos lo hi 1 := by
        rw [← hrest]
        simpa only [BSSCompOp.apply_const] using
          runsTo_compute (K := K) (bo := bo) (.const 1 (0 : K)) y pos lo hi
            (fun j hj => by simp only [BSSCompOp.coords_const,
              Finset.mem_singleton] at hj; subst hj; omega)
      have hc2' : bo.branchCond (y 1) (y 2) := by rw [hy1, hy2]; exact hc2
      have hinner := runsTo_iteBranch_pos ((compute (.const 1 0)).seq Ftrue)
        (((copy (K := K) (bo := bo) 2 1).seq (compute (.const 1 0))).seq Ffalse) hc2' h12
        (hz1.seq (htrue hxeq))
      have houter := runsTo_iteBranch_pos _ Ffalse hc1 h12 (hcp.seq (hz2.seq hinner))
      exact ⟨2 + (1 + (1 + t + 1)) + 1, by omega, houter⟩
    · have hxne : x 2 ≠ 0 := fun h => hc2 ((bo.eq_iff_branchCond_and (x 2) 0).mp h).1
      have hcp2 := runsTo_copy (K := K) (bo := bo) (by decide : (2 : ℤ) ≠ 1) y pos lo hi
        (by omega) (by omega)
      rw [hy1] at hcp2
      have hrest : tapeSet (tapeSet y 2 (x 2)) 1 0 = x := by
        ext i; simp only [y, tapeSet_apply]; split_ifs with h1 h2
        · subst h1; exact hx1.symm
        · subst h2; rfl
        · rfl
      have hz1 : (compute (bo :=
        bo) (.const 1 (0 : K))).RunsTo (tapeSet y 2 (x 2)) x pos pos lo hi 1 := by
        have hc := runsTo_compute (K := K) (bo :=
          bo) (.const 1 (0 : K)) (tapeSet y 2 (x 2)) pos lo hi
          (fun j hj => by simp only [BSSCompOp.coords_const,
            Finset.mem_singleton] at hj; subst hj; omega)
        rw [BSSCompOp.apply_const, hrest] at hc
        exact hc
      have hc2' : ¬ bo.branchCond (y 1) (y 2) := by rw [hy1, hy2]; exact hc2
      have hinner := runsTo_iteBranch_neg ((compute (.const 1 0)).seq Ftrue)
        (((copy (K := K) (bo := bo) 2 1).seq (compute (.const 1 0))).seq Ffalse) hc2' h12
        ((hcp2.seq hz1).seq (hfalse hxne))
      have houter := runsTo_iteBranch_pos _ Ffalse hc1 h12 (hcp.seq (hz2.seq hinner))
      exact ⟨2 + (1 + ((2 + 1) + t + 1)) + 1, by omega, houter⟩
  · have hxne : x 2 ≠ 0 :=
    fun h => hc1 (by rw [hx1, h]; exact ((bo.eq_iff_branchCond_and 0 0).mp rfl).1)
    exact ⟨t + 1, by omega, runsTo_iteBranch_neg _ Ffalse hc1 h12 (hfalse hxne)⟩

/-- Control states for zero-scratch `whileNeZeroAt1` and `whileNeZeroAt2`. -/
inductive WhileZeroCtrl : Type
  | test1 | copyA | copyB | zeroA | test2 | restEq | restNeA | restNeB | restNeZ
  deriving DecidableEq

instance : Fintype WhileZeroCtrl :=
  ⟨{.test1, .copyA, .copyB, .zeroA, .test2, .restEq, .restNeA, .restNeB, .restNeZ},
    fun c => by cases c <;> simp⟩

/-- Loop running `body` while `x 1 ≠ 0`, assuming `x 2 = 0` at every loop header, uniformly for
both unordered and ordered modes, preserving `x` on entry to `body` and on exit. -/
def whileNeZeroAt1 (body : BSSFlow K bo S) : BSSFlow K bo (WhileZeroCtrl ⊕ S) where
  entry := some (Sum.inl .test1)
  inst
    | Sum.inl .test1 =>
      .branch (some (Sum.inl .copyA)) (body.entry.map Sum.inr |>.or (some (Sum.inl .test1)))
    | Sum.inl .copyA => .compute (.const 2 0) (some (Sum.inl .copyB))
    | Sum.inl .copyB => .compute (.add 2 2 1) (some (Sum.inl .zeroA))
    | Sum.inl .zeroA => .compute (.const 1 0) (some (Sum.inl .test2))
    | Sum.inl .test2 => .branch (some (Sum.inl .restEq)) (some (Sum.inl .restNeA))
    | Sum.inl .restEq => .compute (.const 2 0) none
    | Sum.inl .restNeA => .compute (.const 1 0) (some (Sum.inl .restNeB))
    | Sum.inl .restNeB => .compute (.add 1 1 2) (some (Sum.inl .restNeZ))
    | Sum.inl .restNeZ =>
      .compute (.const 2 0) (body.entry.map Sum.inr |>.or (some (Sum.inl .test1)))
    | Sum.inr s =>
      (body.inst s).map fun o =>
        match o with
        | some s' => some (Sum.inr s')
        | none => some (Sum.inl .test1)

/-- Loop running `body` while `x 2 ≠ 0`, assuming `x 1 = 0` at every loop header, uniformly for
both unordered and ordered modes, preserving `x` on entry to `body` and on exit. -/
def whileNeZeroAt2 (body : BSSFlow K bo S) : BSSFlow K bo (WhileZeroCtrl ⊕ S) where
  entry := some (Sum.inl .test1)
  inst
    | Sum.inl .test1 =>
      .branch (some (Sum.inl .copyA)) (body.entry.map Sum.inr |>.or (some (Sum.inl .test1)))
    | Sum.inl .copyA => .compute (.const 1 0) (some (Sum.inl .copyB))
    | Sum.inl .copyB => .compute (.add 1 1 2) (some (Sum.inl .zeroA))
    | Sum.inl .zeroA => .compute (.const 2 0) (some (Sum.inl .test2))
    | Sum.inl .test2 => .branch (some (Sum.inl .restEq)) (some (Sum.inl .restNeA))
    | Sum.inl .restEq => .compute (.const 1 0) none
    | Sum.inl .restNeA => .compute (.const 2 0) (some (Sum.inl .restNeB))
    | Sum.inl .restNeB => .compute (.add 2 2 1) (some (Sum.inl .restNeZ))
    | Sum.inl .restNeZ =>
      .compute (.const 1 0) (body.entry.map Sum.inr |>.or (some (Sum.inl .test1)))
    | Sum.inr s =>
      (body.inst s).map fun o =>
        match o with
        | some s' => some (Sum.inr s')
        | none => some (Sum.inl .test1)

private def wzTarget (s : Option S) : Option (WhileZeroCtrl ⊕ S) :=
  match s with
  | some s' => some (Sum.inr s')
  | none => some (Sum.inl .test1)

private theorem eval_whileNeZeroAt1_body (body : BSSFlow K bo S)
    {lo hi : ℤ} {s : Option S} {x x₁ x₂ : Tape K} {pos pos₁ pos₂ : ℤ} {t₁ t₂ : ℕ}
    (h1 : body.Eval lo hi s x pos x₁ pos₁ t₁)
    (h2 : (whileNeZeroAt1 body).Eval lo hi (some (Sum.inl .test1)) x₁ pos₁ x₂ pos₂ t₂) :
    (whileNeZeroAt1 body).Eval lo hi (wzTarget s) x pos x₂ pos₂ (t₁ + t₂) := by
  induction h1 with
  | exit _ _ => simpa [wzTarget] using h2
  | @step s x x₁ pos pos₁ t hband _ ih =>
    have hstep : (whileNeZeroAt1 body).stepState (Sum.inr s) x pos =
        (wzTarget (body.stepState s x pos).1, (body.stepState s x pos).2.1,
          (body.stepState s x pos).2.2) := by
      simp only [stepState, whileNeZeroAt1, wzTarget]
      cases body.inst s with
      | compute _ next => cases next <;> rfl
      | branch n p =>
        simp only [BSSFlowInst.map_branch]
        split_ifs <;> (cases n <;> cases p <;> rfl)
      | shift _ next => cases next <;> rfl
    have hcoords : (whileNeZeroAt1 body).stateCoords (Sum.inr s) = body.stateCoords s := by
      simp only [stateCoords, whileNeZeroAt1]
      cases body.inst s <;> rfl
    rw [Nat.succ_add]
    refine .step (hcoords ▸ hband) ?_
    rw [hstep]
    exact ih h2

private theorem eval_whileNeZeroAt2_body (body : BSSFlow K bo S)
    {lo hi : ℤ} {s : Option S} {x x₁ x₂ : Tape K} {pos pos₁ pos₂ : ℤ} {t₁ t₂ : ℕ}
    (h1 : body.Eval lo hi s x pos x₁ pos₁ t₁)
    (h2 : (whileNeZeroAt2 body).Eval lo hi (some (Sum.inl .test1)) x₁ pos₁ x₂ pos₂ t₂) :
    (whileNeZeroAt2 body).Eval lo hi (wzTarget s) x pos x₂ pos₂ (t₁ + t₂) := by
  induction h1 with
  | exit _ _ => simpa [wzTarget] using h2
  | @step s x x₁ pos pos₁ t hband _ ih =>
    have hstep : (whileNeZeroAt2 body).stepState (Sum.inr s) x pos =
        (wzTarget (body.stepState s x pos).1, (body.stepState s x pos).2.1,
          (body.stepState s x pos).2.2) := by
      simp only [stepState, whileNeZeroAt2, wzTarget]
      cases body.inst s with
      | compute _ next => cases next <;> rfl
      | branch n p =>
        simp only [BSSFlowInst.map_branch]
        split_ifs <;> (cases n <;> cases p <;> rfl)
      | shift _ next => cases next <;> rfl
    have hcoords : (whileNeZeroAt2 body).stateCoords (Sum.inr s) = body.stateCoords s := by
      simp only [stateCoords, whileNeZeroAt2]
      cases body.inst s <;> rfl
    rw [Nat.succ_add]
    refine .step (hcoords ▸ hband) ?_
    rw [hstep]
    exact ih h2

private theorem wzTarget_eq_or (o : Option S) :
    (o.map Sum.inr |>.or (some (Sum.inl .test1))) = wzTarget o := by
  cases o <;> rfl

private theorem wz_band_bounds {pos lo hi : ℤ} (h12 : lo ≤ pos + 1 ∧ pos + 2 ≤ hi) :
    (∀ j ∈ ({1, 2} : Finset ℤ), lo ≤ pos + j ∧ pos + j ≤ hi) ∧
    (∀ j ∈ ({1} : Finset ℤ), lo ≤ pos + j ∧ pos + j ≤ hi) ∧
    (∀ j ∈ ({2} : Finset ℤ), lo ≤ pos + j ∧ pos + j ≤ hi) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rcases hj with rfl | rfl <;> omega
  · simp only [Finset.mem_singleton] at hj; subst hj; omega
  · simp only [Finset.mem_singleton] at hj; subst hj; omega

theorem runsTo_whileNeZeroAt1_exit (body : BSSFlow K bo S) {x : Tape K} {pos lo hi : ℤ}
    (hx1 : x 1 = 0) (hx2 : x 2 = 0) (h12 : lo ≤ pos + 1 ∧ pos + 2 ≤ hi) :
    (whileNeZeroAt1 body).RunsTo x x pos pos lo hi 6 := by
  obtain ⟨hb12, hb1, hb2⟩ := wz_band_bounds h12
  have hc0 : bo.branchCond (0 : K) 0 := ((bo.eq_iff_branchCond_and (0 : K) 0).mp rfl).1
  have h1 : bo.branchCond (x 1) (x 2) := by rw [hx1, hx2]; exact hc0
  have heq_t : tapeSet x 2 0 = x := by
    ext i; simp only [tapeSet_apply]; split_ifs with h <;> [exact h ▸ hx2.symm; rfl]
  have heq_a : tapeSet x 2 (x 2 + x 1) = x := by
    ext i; simp only [tapeSet_apply]; split_ifs with h
    · subst h; simp [hx1, hx2]
    · rfl
  have heq_z1 : tapeSet x 1 0 = x := by
    ext i; simp only [tapeSet_apply]; split_ifs with h <;> [exact h ▸ hx1.symm; rfl]
  unfold RunsTo whileNeZeroAt1
  refine .step (by simpa [stateCoords] using hb12) ?_
  simp only [stepState, h1, ↓reduceIte]
  refine .step (by simpa [stateCoords, BSSCompOp.coords_const] using hb2) ?_
  simp only [stepState, BSSCompOp.apply_const, heq_t]
  refine .step (by intro j hj
                   simp only [stateCoords, BSSCompOp.coords_add, Finset.mem_insert,
                     Finset.mem_singleton] at hj
                   rcases hj with rfl | rfl | rfl <;> omega) ?_
  simp only [stepState, BSSCompOp.apply_add, heq_a]
  refine .step (by simpa [stateCoords, BSSCompOp.coords_const] using hb1) ?_
  simp only [stepState, BSSCompOp.apply_const, heq_z1]
  refine .step (by simpa [stateCoords] using hb12) ?_
  simp only [stepState, h1, ↓reduceIte]
  refine .step (by simpa [stateCoords, BSSCompOp.coords_const] using hb2) ?_
  simp only [stepState, BSSCompOp.apply_const, heq_t]
  exact .exit x pos

theorem runsTo_whileNeZeroAt1_step (body : BSSFlow K bo S)
    {x x₁ x₂ : Tape K} {pos pos₁ pos₂ lo hi : ℤ} {t₁ t₂ : ℕ}
    (hx1 : x 1 ≠ 0) (hx2 : x 2 = 0) (h12 : lo ≤ pos + 1 ∧ pos + 2 ≤ hi)
    (hbody : body.RunsTo x x₁ pos pos₁ lo hi t₁)
    (hrest : (whileNeZeroAt1 body).RunsTo x₁ x₂ pos₁ pos₂ lo hi t₂) :
    ∃ t' ≤ t₁ + t₂ + 8, (whileNeZeroAt1 body).RunsTo x x₂ pos pos₂ lo hi t' := by
  obtain ⟨hb12, hb1, hb2⟩ := wz_band_bounds h12
  have hcont : (whileNeZeroAt1 body).Eval lo hi (wzTarget body.entry) x pos x₂ pos₂ (t₁ + t₂) :=
    eval_whileNeZeroAt1_body body hbody hrest
  by_cases hc1 : bo.branchCond (x 1) (x 2)
  · have hc1' : bo.branchCond (x 1) 0 := hx2 ▸ hc1
    have hc2 : ¬ bo.branchCond (0 : K) (x 1) := fun h =>
      hx1 ((bo.eq_iff_branchCond_and (x 1) 0).mpr ⟨hc1', h⟩)
    refine ⟨t₁ + t₂ + 8, le_rfl, ?_⟩
    unfold RunsTo
    change (whileNeZeroAt1 body).Eval lo hi (some (Sum.inl .test1)) x pos x₂ pos₂
      ((t₁ + t₂) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
    refine .step (by simpa [stateCoords, whileNeZeroAt1] using hb12) ?_
    rw [show (whileNeZeroAt1 body).stepState (Sum.inl .test1) x pos =
        (some (Sum.inl .copyA), x, pos) by simp [stepState, whileNeZeroAt1, hc1]]
    refine .step (by simpa [stateCoords, whileNeZeroAt1, BSSCompOp.coords_const] using hb2) ?_
    have ht1 : tapeSet x 2 0 = x := by
      ext i; simp only [tapeSet_apply]; split_ifs with h <;> [exact h ▸ hx2.symm; rfl]
    rw [show (whileNeZeroAt1 body).stepState (Sum.inl .copyA) x pos =
        (some (Sum.inl .copyB), x, pos) by simp [stepState, whileNeZeroAt1, ht1]]
    refine .step (by dsimp only; intro j hj
                     simp only [stateCoords, whileNeZeroAt1, BSSCompOp.coords_add,
                       Finset.mem_insert, Finset.mem_singleton] at hj
                     rcases hj with rfl | rfl | rfl <;> omega) ?_
    have ht2 : tapeSet x 2 (x 2 + x 1) = tapeSet x 2 (x 1) := by rw [hx2, zero_add]
    rw [show (whileNeZeroAt1 body).stepState (Sum.inl .copyB) x pos =
        (some (Sum.inl .zeroA), tapeSet x 2 (x 1), pos) by simp [stepState, whileNeZeroAt1, ht2]]
    refine .step (by simpa [stateCoords, whileNeZeroAt1, BSSCompOp.coords_const] using hb1) ?_
    set y := tapeSet (tapeSet x 2 (x 1)) 1 0
    rw [show (whileNeZeroAt1 body).stepState (Sum.inl .zeroA) (tapeSet x 2 (x 1)) pos =
        (some (Sum.inl .test2), y, pos) by simp [stepState, whileNeZeroAt1, y]]
    have hy1 : y 1 = 0 := by simp [y]
    have hy2 : y 2 = x 1 := by simp [y, tapeSet_apply]
    have hcy : ¬ bo.branchCond (y 1) (y 2) := by rw [hy1, hy2]; exact hc2
    refine .step (by simpa [stateCoords, whileNeZeroAt1] using hb12) ?_
    rw [show (whileNeZeroAt1 body).stepState (Sum.inl .test2) y pos =
        (some (Sum.inl .restNeA), y, pos) by simp [stepState, whileNeZeroAt1, hcy]]
    refine .step (by simpa [stateCoords, whileNeZeroAt1, BSSCompOp.coords_const] using hb1) ?_
    have hyz : tapeSet y 1 0 = y := by
      ext i; simp only [tapeSet_apply]; split_ifs with h <;> [exact h ▸ hy1.symm; rfl]
    rw [show (whileNeZeroAt1 body).stepState (Sum.inl .restNeA) y pos =
        (some (Sum.inl .restNeB), y, pos) by simp [stepState, whileNeZeroAt1, hyz]]
    refine .step (by dsimp only; intro j hj
                     simp only [stateCoords, whileNeZeroAt1, BSSCompOp.coords_add,
                       Finset.mem_insert, Finset.mem_singleton] at hj
                     rcases hj with rfl | rfl | rfl <;> omega) ?_
    have hyadd : tapeSet y 1 (y 1 + y 2) = tapeSet y 1 (x 1) := by rw [hy1, hy2, zero_add]
    rw [show (whileNeZeroAt1 body).stepState (Sum.inl .restNeB) y pos =
        (some (Sum.inl .restNeZ), tapeSet y 1 (x 1), pos) by simp [stepState, whileNeZeroAt1,
          hyadd]]
    refine .step (by simpa [stateCoords, whileNeZeroAt1, BSSCompOp.coords_const] using hb2) ?_
    have hback : tapeSet (tapeSet y 1 (x 1)) 2 0 = x := by
      ext i; simp only [y, tapeSet_apply]; split_ifs with h2 h1
      · subst h2; exact hx2.symm
      · subst h1; rfl
      · rfl
    rw [show (whileNeZeroAt1 body).stepState (Sum.inl .restNeZ) (tapeSet y 1 (x 1)) pos =
        (wzTarget body.entry, x, pos) by simp [stepState, whileNeZeroAt1, hback, ← wzTarget_eq_or]]
    exact hcont
  · refine ⟨t₁ + t₂ + 1, by omega, ?_⟩
    unfold RunsTo
    change (whileNeZeroAt1 body).Eval lo hi (some (Sum.inl .test1)) x pos x₂ pos₂ ((t₁ + t₂) + 1)
    refine .step (by simpa [stateCoords, whileNeZeroAt1] using hb12) ?_
    rw [show (whileNeZeroAt1 body).stepState (Sum.inl .test1) x pos =
        (wzTarget body.entry, x, pos) by simp [stepState, whileNeZeroAt1, hc1, ← wzTarget_eq_or]]
    exact hcont

theorem runsTo_whileNeZeroAt2_exit (body : BSSFlow K bo S) {x : Tape K} {pos lo hi : ℤ}
    (hx1 : x 1 = 0) (hx2 : x 2 = 0) (h12 : lo ≤ pos + 1 ∧ pos + 2 ≤ hi) :
    (whileNeZeroAt2 body).RunsTo x x pos pos lo hi 6 := by
  obtain ⟨hb12, hb1, hb2⟩ := wz_band_bounds h12
  have hc0 : bo.branchCond (0 : K) 0 := ((bo.eq_iff_branchCond_and (0 : K) 0).mp rfl).1
  have h1 : bo.branchCond (x 1) (x 2) := by rw [hx1, hx2]; exact hc0
  have heq_t : tapeSet x 1 0 = x := by
    ext i; simp only [tapeSet_apply]; split_ifs with h <;> [exact h ▸ hx1.symm; rfl]
  have heq_a : tapeSet x 1 (x 1 + x 2) = x := by
    ext i; simp only [tapeSet_apply]; split_ifs with h
    · subst h; simp [hx1, hx2]
    · rfl
  have heq_z2 : tapeSet x 2 0 = x := by
    ext i; simp only [tapeSet_apply]; split_ifs with h <;> [exact h ▸ hx2.symm; rfl]
  unfold RunsTo whileNeZeroAt2
  refine .step (by simpa [stateCoords] using hb12) ?_
  simp only [stepState, h1, ↓reduceIte]
  refine .step (by simpa [stateCoords, BSSCompOp.coords_const] using hb1) ?_
  simp only [stepState, BSSCompOp.apply_const, heq_t]
  refine .step (by intro j hj
                   simp only [stateCoords, BSSCompOp.coords_add, Finset.mem_insert,
                     Finset.mem_singleton] at hj
                   rcases hj with rfl | rfl | rfl <;> omega) ?_
  simp only [stepState, BSSCompOp.apply_add, heq_a]
  refine .step (by simpa [stateCoords, BSSCompOp.coords_const] using hb2) ?_
  simp only [stepState, BSSCompOp.apply_const, heq_z2]
  refine .step (by simpa [stateCoords] using hb12) ?_
  simp only [stepState, h1, ↓reduceIte]
  refine .step (by simpa [stateCoords, BSSCompOp.coords_const] using hb1) ?_
  simp only [stepState, BSSCompOp.apply_const, heq_t]
  exact .exit x pos

theorem runsTo_whileNeZeroAt2_step (body : BSSFlow K bo S)
    {x x₁ x₂ : Tape K} {pos pos₁ pos₂ lo hi : ℤ} {t₁ t₂ : ℕ}
    (hx1 : x 1 = 0) (hx2 : x 2 ≠ 0) (h12 : lo ≤ pos + 1 ∧ pos + 2 ≤ hi)
    (hbody : body.RunsTo x x₁ pos pos₁ lo hi t₁)
    (hrest : (whileNeZeroAt2 body).RunsTo x₁ x₂ pos₁ pos₂ lo hi t₂) :
    ∃ t' ≤ t₁ + t₂ + 8, (whileNeZeroAt2 body).RunsTo x x₂ pos pos₂ lo hi t' := by
  obtain ⟨hb12, hb1, hb2⟩ := wz_band_bounds h12
  have hcont : (whileNeZeroAt2 body).Eval lo hi (wzTarget body.entry) x pos x₂ pos₂ (t₁ + t₂) :=
    eval_whileNeZeroAt2_body body hbody hrest
  by_cases hc1 : bo.branchCond (x 1) (x 2)
  · have hc1' : bo.branchCond (0 : K) (x 2) := hx1 ▸ hc1
    have hc2 : ¬ bo.branchCond (x 2) (0 : K) := fun h =>
      hx2 ((bo.eq_iff_branchCond_and (x 2) 0).mpr ⟨h, hc1'⟩)
    refine ⟨t₁ + t₂ + 8, le_rfl, ?_⟩
    unfold RunsTo
    change (whileNeZeroAt2 body).Eval lo hi (some (Sum.inl .test1)) x pos x₂ pos₂
      ((t₁ + t₂) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
    refine .step (by simpa [stateCoords, whileNeZeroAt2] using hb12) ?_
    rw [show (whileNeZeroAt2 body).stepState (Sum.inl .test1) x pos =
        (some (Sum.inl .copyA), x, pos) by simp [stepState, whileNeZeroAt2, hc1]]
    refine .step (by simpa [stateCoords, whileNeZeroAt2, BSSCompOp.coords_const] using hb1) ?_
    have ht1 : tapeSet x 1 0 = x := by
      ext i; simp only [tapeSet_apply]; split_ifs with h <;> [exact h ▸ hx1.symm; rfl]
    rw [show (whileNeZeroAt2 body).stepState (Sum.inl .copyA) x pos =
        (some (Sum.inl .copyB), x, pos) by simp [stepState, whileNeZeroAt2, ht1]]
    refine .step (by dsimp only; intro j hj
                     simp only [stateCoords, whileNeZeroAt2, BSSCompOp.coords_add,
                       Finset.mem_insert, Finset.mem_singleton] at hj
                     rcases hj with rfl | rfl | rfl <;> omega) ?_
    have ht2 : tapeSet x 1 (x 1 + x 2) = tapeSet x 1 (x 2) := by rw [hx1, zero_add]
    rw [show (whileNeZeroAt2 body).stepState (Sum.inl .copyB) x pos =
        (some (Sum.inl .zeroA), tapeSet x 1 (x 2), pos) by simp [stepState, whileNeZeroAt2, ht2]]
    refine .step (by simpa [stateCoords, whileNeZeroAt2, BSSCompOp.coords_const] using hb2) ?_
    set y := tapeSet (tapeSet x 1 (x 2)) 2 0
    rw [show (whileNeZeroAt2 body).stepState (Sum.inl .zeroA) (tapeSet x 1 (x 2)) pos =
        (some (Sum.inl .test2), y, pos) by simp [stepState, whileNeZeroAt2, y]]
    have hy1 : y 1 = x 2 := by simp [y, tapeSet_apply]
    have hy2 : y 2 = 0 := by simp [y]
    have hcy : ¬ bo.branchCond (y 1) (y 2) := by rw [hy1, hy2]; exact hc2
    refine .step (by simpa [stateCoords, whileNeZeroAt2] using hb12) ?_
    rw [show (whileNeZeroAt2 body).stepState (Sum.inl .test2) y pos =
        (some (Sum.inl .restNeA), y, pos) by simp [stepState, whileNeZeroAt2, hcy]]
    refine .step (by simpa [stateCoords, whileNeZeroAt2, BSSCompOp.coords_const] using hb2) ?_
    have hyz : tapeSet y 2 0 = y := by
      ext i; simp only [tapeSet_apply]; split_ifs with h <;> [exact h ▸ hy2.symm; rfl]
    rw [show (whileNeZeroAt2 body).stepState (Sum.inl .restNeA) y pos =
        (some (Sum.inl .restNeB), y, pos) by simp [stepState, whileNeZeroAt2, hyz]]
    refine .step (by dsimp only; intro j hj
                     simp only [stateCoords, whileNeZeroAt2, BSSCompOp.coords_add,
                       Finset.mem_insert, Finset.mem_singleton] at hj
                     rcases hj with rfl | rfl | rfl <;> omega) ?_
    have hyadd : tapeSet y 2 (y 2 + y 1) = tapeSet y 2 (x 2) := by rw [hy1, hy2, zero_add]
    rw [show (whileNeZeroAt2 body).stepState (Sum.inl .restNeB) y pos =
        (some (Sum.inl .restNeZ), tapeSet y 2 (x 2), pos) by simp [stepState, whileNeZeroAt2,
          hyadd]]
    refine .step (by simpa [stateCoords, whileNeZeroAt2, BSSCompOp.coords_const] using hb1) ?_
    have hback : tapeSet (tapeSet y 2 (x 2)) 1 0 = x := by
      ext i; simp only [y, tapeSet_apply]; split_ifs with h1 h2
      · subst h1; exact hx1.symm
      · subst h2; rfl
      · rfl
    rw [show (whileNeZeroAt2 body).stepState (Sum.inl .restNeZ) (tapeSet y 2 (x 2)) pos =
        (wzTarget body.entry, x, pos) by simp [stepState, whileNeZeroAt2, hback, ← wzTarget_eq_or]]
    exact hcont
  · refine ⟨t₁ + t₂ + 1, by omega, ?_⟩
    unfold RunsTo
    change (whileNeZeroAt2 body).Eval lo hi (some (Sum.inl .test1)) x pos x₂ pos₂ ((t₁ + t₂) + 1)
    refine .step (by simpa [stateCoords, whileNeZeroAt2] using hb12) ?_
    rw [show (whileNeZeroAt2 body).stepState (Sum.inl .test1) x pos =
        (wzTarget body.entry, x, pos) by simp [stepState, whileNeZeroAt2, hc1, ← wzTarget_eq_or]]
    exact hcont

end ZeroScratchCombinators

/-! ### Forward `Init` Subroutine (`inputMap xs → gapNormalForm xs`) -/

section ForwardInit

variable {K : Type u} [Semiring K] (bo : BranchOrder K)

/-- Tape configuration at outer iteration `k` (`0 ≤ k ≤ xs.length`, `r = xs.length - k`) of `Init`:
`[-r - 2k .. -r - 1]` holds the `k` already-expanded pairs `(xs[0], 1), ..., (xs[k-1], 1)`,
`[1 - r]` holds `0`, `[2 - r .. 1]` holds `r` ones, `[2]` holds `0`, and `[3 .. r + 2]` holds
`xs[k], ..., xs[n - 1]`. -/
noncomputable def initOuterTape (xs : List K) (k : ℕ) : Tape K :=
  tapeOfBounded
    (min (1 - ((xs.length : ℤ) - (k : ℤ)) - 2 * (k : ℤ)) (2 - ((xs.length : ℤ) - (k : ℤ))))
    (max (((xs.length : ℤ) - (k : ℤ)) + 2) (max (-((xs.length : ℤ) - (k : ℤ))) 1))
    (fun i =>
      if h1 : 1 - ((xs.length : ℤ) - (k : ℤ)) - 2 * (k : ℤ) ≤ i ∧
          i ≤ -((xs.length : ℤ) - (k : ℤ)) then
        let off := i - (1 - ((xs.length : ℤ) - (k : ℤ)) - 2 * (k : ℤ))
        if off % 2 = 0 then
          if hlt : (off / 2).toNat < xs.length then xs[(off / 2).toNat]'hlt else 0
        else 1
      else if 2 - ((xs.length : ℤ) - (k : ℤ)) ≤ i ∧ i ≤ 1 then 1
      else if h3 : 3 ≤ i ∧ i ≤ ((xs.length : ℤ) - (k : ℤ)) + 2 then
        if hlt : k + (i - 3).toNat < xs.length then xs[k + (i - 3).toNat]'hlt else 0
      else 0)
    (fun i hi => by
      have hn1 : ¬ (1 - ((xs.length : ℤ) - (k : ℤ)) - 2 * (k : ℤ) ≤ i ∧
          i ≤ -((xs.length : ℤ) - (k : ℤ))) := by omega
      have hn2 : ¬ (2 - ((xs.length : ℤ) - (k : ℤ)) ≤ i ∧ i ≤ 1) := by omega
      have hn3 : ¬ (3 ≤ i ∧ i ≤ ((xs.length : ℤ) - (k : ℤ)) + 2) := by omega
      simp only [hn1, hn2, hn3, ↓reduceDIte, ↓reduceIte])

private theorem initOuterTape_apply_left (xs : List K) (k : ℕ) {i : ℤ}
    (hlo : 1 - ((xs.length : ℤ) - (k : ℤ)) - 2 * (k : ℤ) ≤ i)
    (hhi : i ≤ -((xs.length : ℤ) - (k : ℤ))) :
    initOuterTape xs k i =
      let off := i - (1 - ((xs.length : ℤ) - (k : ℤ)) - 2 * (k : ℤ))
      if off % 2 = 0 then
        if hlt : (off / 2).toNat < xs.length then xs[(off / 2).toNat]'hlt else 0
      else 1 := by
  have h1 : 1 - ((xs.length : ℤ) - (k : ℤ)) - 2 * (k : ℤ) ≤ i ∧
      i ≤ -((xs.length : ℤ) - (k : ℤ)) := ⟨hlo, hhi⟩
  simp only [initOuterTape, tapeOfBounded_apply, h1, and_self, ↓reduceDIte]

private theorem initOuterTape_apply_ones (xs : List K) (k : ℕ) {i : ℤ}
    (hlo : 2 - ((xs.length : ℤ) - (k : ℤ)) ≤ i) (hhi : i ≤ 1) :
    initOuterTape xs k i = 1 := by
  have hn1 : ¬ (1 - ((xs.length : ℤ) - (k : ℤ)) - 2 * (k : ℤ) ≤ i ∧
      i ≤ -((xs.length : ℤ) - (k : ℤ))) := by omega
  have h2 : 2 - ((xs.length : ℤ) - (k : ℤ)) ≤ i ∧ i ≤ 1 := ⟨hlo, hhi⟩
  simp only [initOuterTape, tapeOfBounded_apply, hn1, ↓reduceDIte, h2, and_self, ↓reduceIte]

private theorem initOuterTape_apply_zero (xs : List K) (k : ℕ) {i : ℤ}
    (hn1 : ¬ (1 - ((xs.length : ℤ) - (k : ℤ)) - 2 * (k : ℤ) ≤ i ∧
      i ≤ -((xs.length : ℤ) - (k : ℤ))))
    (hn2 : ¬ (2 - ((xs.length : ℤ) - (k : ℤ)) ≤ i ∧ i ≤ 1))
    (hn3 : ¬ (3 ≤ i ∧ i ≤ ((xs.length : ℤ) - (k : ℤ)) + 2)) :
    initOuterTape xs k i = 0 := by
  simp only [initOuterTape, tapeOfBounded_apply, hn1, ↓reduceDIte, hn2, ↓reduceIte, hn3]

/-- Helper tape during the left-carry walk of `Init` (`r = n - k ≥ 2`, `1 ≤ j ≤ r`, relative to
head `-j`). -/
noncomputable def initCarryTape (xs : List K) (k j : ℕ) : Tape K :=
  let xk : K := if hlt : k < xs.length then xs[k]'hlt else 0
  tapeOfBounded
    (min (min (1 - ((xs.length : ℤ) - (k : ℤ)) - 2 * (k : ℤ))
      (2 - ((xs.length : ℤ) - (k : ℤ)))) (2 - (j : ℤ)) + (j : ℤ))
    (max (max (((xs.length : ℤ) - (k : ℤ)) + 2)
      (max (-((xs.length : ℤ) - (k : ℤ))) 1)) 3 + (j : ℤ))
    (fun i =>
      if i - (j : ℤ) = 3 - (j : ℤ) then xk
      else if i - (j : ℤ) = 2 - (j : ℤ) then 0
      else if 4 - (j : ℤ) ≤ i - (j : ℤ) ∧ i - (j : ℤ) ≤ 2 then 1
      else if i - (j : ℤ) = 3 then 0
      else initOuterTape xs k (i - (j : ℤ)))
    (fun i hi => by
      have h1 : ¬ (i - (j : ℤ) = 3 - (j : ℤ)) := by omega
      have h2 : ¬ (i - (j : ℤ) = 2 - (j : ℤ)) := by omega
      have h3 : ¬ (4 - (j : ℤ) ≤ i - (j : ℤ) ∧ i - (j : ℤ) ≤ 2) := by omega
      have h4 : ¬ (i - (j : ℤ) = 3) := by omega
      have h5 : initOuterTape xs k (i - (j : ℤ)) = 0 := by
        have hn1 : ¬ (1 - ((xs.length : ℤ) - (k : ℤ)) - 2 * (k : ℤ) ≤ i - (j : ℤ) ∧
            i - (j : ℤ) ≤ -((xs.length : ℤ) - (k : ℤ))) := by omega
        have hn2 : ¬ (2 - ((xs.length : ℤ) - (k : ℤ)) ≤ i - (j : ℤ) ∧ i - (j : ℤ) ≤ 1) := by omega
        have hn3 : ¬ (3 ≤ i - (j : ℤ) ∧ i - (j : ℤ) ≤ ((xs.length : ℤ) - (k : ℤ)) + 2) := by omega
        simp only [initOuterTape, tapeOfBounded_apply, hn1, hn2, hn3, ↓reduceDIte, ↓reduceIte]
      simp only [h1, h2, h3, h4, h5, ↓reduceIte])

/-- State type of `initCarryStep`. -/
abbrev InitCarryStepState : Type := (Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ Unit))

/-- One inner carry step: copy `cell 3 → cell 2`, set `cell 3 ← 1`, set `cell 1 ← 0`,
shift right. -/
def initCarryStep : BSSFlow K bo InitCarryStepState :=
  (copy (K := K) (bo := bo) 2 3).seq
    ((compute (.const 3 (1 : K))).seq
      ((compute (.const 1 (0 : K))).seq (shift .right)))

/-- State type of `initWalkRight`. -/
abbrev InitWalkRightState : Type := Unit ⊕ ((WhileZeroCtrl ⊕ (Unit ⊕ (Unit ⊕ Unit))) ⊕ Unit)

/-- Walk right across the `1^{r - 1}` block while `cell 1 = 1` until `cell 2 = 0`. -/
def initWalkRight : BSSFlow K bo InitWalkRightState :=
  (compute (bo := bo) (.const 1 (0 : K))).seq
    ((whileNeZeroAt2 ((compute (.const 1 (1 : K))).seq
        ((shift .left).seq (compute (.const 1 (0 : K)))))).seq
      (compute (.const 1 (1 : K))))

/-- State type of `initOuterBody`. -/
abbrev InitOuterBodyState : Type :=
  Unit ⊕ (Unit ⊕ IteEqZeroAt1State
    ((Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ Fin 2)))
    ((Unit ⊕ Unit) ⊕ (Unit ⊕ ((WhileZeroCtrl ⊕ InitCarryStepState) ⊕
      ((Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ (Fin 3 ⊕ InitWalkRightState))))))))

/-- One outer iteration body of `Init` (assuming `cell 1 = 1` and `cell 2 = 0`). -/
def initOuterBody : BSSFlow K bo InitOuterBodyState :=
  let branchR1 :=
    (copy (K := K) (bo := bo) 1 4).seq
      ((compute (.const 2 (1 : K))).seq
        ((compute (.const 4 (0 : K))).seq (shiftLeftN 2)))
  let branchRGe2 :=
    (copy (K := K) (bo := bo) 3 4).seq
      ((compute (.const 4 (0 : K))).seq
        ((whileNeZeroAt1 (initCarryStep bo)).seq
          ((copy (K := K) (bo := bo) 1 3).seq
            ((compute (.const 2 (1 : K))).seq
              ((compute (.const 3 (0 : K))).seq
                ((shiftLeftN 3).seq (initWalkRight bo)))))))
  (compute (.const 1 (0 : K))).seq ((shift .right).seq (iteEqZeroAt1 branchR1 branchRGe2))

/-- State type of `initRewind`. -/
abbrev InitRewindState : Type :=
  Unit ⊕ IteEqZeroAt1State Unit
    (Fin 2 ⊕ (((Unit ⊕ Unit) ⊕ Unit) ⊕
      ((WhileZeroCtrl ⊕ (((Unit ⊕ Unit) ⊕ Unit) ⊕ (Fin 2 ⊕ ((Unit ⊕ Unit) ⊕ Unit)))) ⊕
        (((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit))))

/-- Final rewind loop of `Init`: starting with `x_0, 1, ..., x_{n-1}, 1` in `[-2n+1 .. 0]` and
head at `0`, rewinds head to `-2n` so the tape becomes `gapNormalForm xs`. -/
def initRewind : BSSFlow K bo InitRewindState :=
  let save23 := (copy (K := K) (bo := bo) 3 2).seq (compute (.const 2 (0 : K)))
  let rest23 := (copy (K := K) (bo := bo) 2 3).seq (compute (.const 3 (1 : K)))
  let rewindLoop :=
    (shiftRightN 2).seq
      (save23.seq
        ((whileNeZeroAt1 (rest23.seq ((shiftRightN 2).seq save23))).seq
          (rest23.seq (shift .left))))
  (shift .right).seq (iteEqZeroAt1 (shift .left) rewindLoop)

/-- State type of `initFlow`. -/
abbrev InitFlowState : Type := Fin 2 ⊕ ((WhileZeroCtrl ⊕ InitOuterBodyState) ⊕ InitRewindState)

/-- Complete `Init` subroutine converting `inputMap xs` into `gapNormalForm xs`. -/
def initFlow : BSSFlow K bo InitFlowState :=
  (shiftRightN 2).seq ((whileNeZeroAt1 (initOuterBody bo)).seq (initRewind bo))

private theorem initOuterTape_zero (xs : List K) :
    initOuterTape xs 0 = shiftBy (-(2 : ℕ) : ℤ) (inputMap xs) := by
  ext i
  rw [shiftBy_apply]
  simp only [initOuterTape, tapeOfBounded_apply, Nat.cast_zero, sub_zero, mul_zero]
  have h1 : ¬ (1 - (xs.length : ℤ) ≤ i ∧ i ≤ -(xs.length : ℤ)) := by omega
  simp only [h1, ↓reduceDIte]
  split_ifs with h2 h3 hlt
  · exact (inputMap_apply_neg xs (by omega) (by omega)).symm
  · have hidx : i + -(2 : ℕ) = (((i - 3).toNat : ℕ) + 1 : ℤ) := by omega
    rw [hidx, inputMap_apply_pos xs (by omega)]
    simp
  · omega
  · by_cases hlt' : i + -(2 : ℕ) < -(xs.length : ℤ)
    · exact (inputMap_apply_lt xs hlt').symm
    · by_cases hz : i + -(2 : ℕ) = 0
      · rw [hz, inputMap_apply_zero]
      · exact (inputMap_apply_gt xs (by omega)).symm

private theorem initCarryTape_step (xs : List K) {k j : ℕ}
    (hk : k + 2 ≤ xs.length) (hj1 : 1 ≤ j) (_hjr : j < xs.length - k) :
    let t0 := initCarryTape xs k j
    shiftRight (tapeSet (tapeSet (tapeSet t0 2 (t0 3)) 3 1) 1 0) =
      initCarryTape xs k (j + 1) := by
  intro t0
  have hxk : t0 3 = xs[k]'(by omega) := by
    simp only [t0, initCarryTape, tapeOfBounded_apply]
    have hlt : k < xs.length := by omega
    simp [hlt]
  ext i
  rw [shiftRight_apply, tapeSet_apply, tapeSet_apply, tapeSet_apply, hxk]
  simp only [initCarryTape, tapeOfBounded_apply]
  have hlt : k < xs.length := by omega
  split_ifs <;> first
    | omega
    | rfl
    | (simp only [t0, initCarryTape, tapeOfBounded_apply];
       split_ifs <;> first | omega | rfl | (congr 1; omega))

private theorem runsTo_initCarryLoop [Nontrivial K] (xs : List K) {k : ℕ}
    (hk : k + 2 ≤ xs.length) (pos0 lo hi : ℤ)
    (hlo : lo ≤ pos0 - ((xs.length - k : ℕ) : ℤ) - 2) (hhi : pos0 + 4 ≤ hi) :
    ∀ j : ℕ, 1 ≤ j → j ≤ xs.length - k →
      ∃ t ≤ 13 * (xs.length - k - j) + 6,
        (whileNeZeroAt1 (initCarryStep bo)).RunsTo
          (initCarryTape xs k j) (initCarryTape xs k (xs.length - k))
          (pos0 - (j : ℤ)) (pos0 - ((xs.length - k : ℕ) : ℤ)) lo hi t := by
  intro j hj1 hjle
  induction hd : xs.length - k - j generalizing j with
  | zero =>
    have hjeq : j = xs.length - k := by omega
    subst hjeq
    refine ⟨6, by omega, ?_⟩
    have hx1 : initCarryTape xs k (xs.length - k) 1 = 0 := by
      simp only [initCarryTape, tapeOfBounded_apply]
      split_ifs <;> try omega
      exact initOuterTape_apply_zero xs k (by omega) (by omega) (by omega)
    have hx2 : initCarryTape xs k (xs.length - k) 2 = 0 := by
      simp only [initCarryTape, tapeOfBounded_apply]
      split_ifs <;> first | omega | rfl
    exact runsTo_whileNeZeroAt1_exit (initCarryStep bo) hx1 hx2 (by omega)
  | succ d ih =>
    have hjr : j < xs.length - k := by omega
    have h12 : lo ≤ pos0 - (j : ℤ) + 1 ∧ pos0 - (j : ℤ) + 2 ≤ hi := by omega
    have hx1 : initCarryTape xs k j 1 = 1 := by
      simp only [initCarryTape, tapeOfBounded_apply]
      split_ifs <;> try omega
      exact initOuterTape_apply_ones xs k (by omega) (by omega)
    have hx2 : initCarryTape xs k j 2 = 0 := by
      simp only [initCarryTape, tapeOfBounded_apply]
      split_ifs <;> first | omega | rfl
    have hstep : (initCarryStep bo).RunsTo (initCarryTape xs k j) (initCarryTape xs k (j + 1))
        (pos0 - (j : ℤ)) (pos0 - ((j + 1 : ℕ) : ℤ)) lo hi 5 := by
      have c1 := runsTo_copy (K := K) (bo := bo) (by decide : (2 : ℤ) ≠ 3)
        (initCarryTape xs k j) (pos0 - (j : ℤ)) lo hi (by omega) (by omega)
      have c2 : (compute (bo := bo) (.const 3 (1 : K))).RunsTo
          (tapeSet (initCarryTape xs k j) 2 (initCarryTape xs k j 3))
          (tapeSet (tapeSet (initCarryTape xs k j) 2 (initCarryTape xs k j 3)) 3 1)
          (pos0 - (j : ℤ)) (pos0 - (j : ℤ)) lo hi 1 := by
        simpa only [BSSCompOp.apply_const] using
          runsTo_compute (K := K) (bo := bo) (.const 3 (1 : K)) _ (pos0 - (j : ℤ)) lo hi
            (fun c hc => by simp only [BSSCompOp.coords_const,
              Finset.mem_singleton] at hc; subst hc; omega)
      have c3 := runsTo_compute (K := K) (bo := bo) (.const 1 (0 : K))
        (tapeSet (tapeSet (initCarryTape xs k j) 2 (initCarryTape xs k j 3)) 3 1)
        (pos0 - (j : ℤ)) lo hi (fun c hc => by
          simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega)
      rw [BSSCompOp.apply_const] at c3
      have c4 := runsTo_shift (K := K) (bo := bo) .right
        (tapeSet (tapeSet (tapeSet (initCarryTape xs k j) 2 (initCarryTape xs k j 3)) 3 1) 1 0)
        (pos0 - (j : ℤ)) lo hi (by omega)
      have hpos_eq : pos0 - (j : ℤ) + BSSShiftDir.right.delta = pos0 - ((j + 1 : ℕ) : ℤ) := by
        simp [BSSShiftDir.delta_right]; omega
      rw [BSSShiftDir.apply_right, initCarryTape_step xs hk hj1 hjr, hpos_eq] at c4
      exact c1.seq (c2.seq (c3.seq c4))
    obtain ⟨t₂, ht₂, hrec⟩ := ih (j + 1) (by omega) (by omega) (by omega)
    obtain ⟨t', ht', hrun⟩ :=
      runsTo_whileNeZeroAt1_step (initCarryStep bo) (hx1 ▸ one_ne_zero) hx2 h12 hstep hrec
    exact ⟨t', by omega, hrun⟩

theorem runsTo_initWalkRight [Nontrivial K] (x : Tape K) (pos lo hi : ℤ) (len : ℕ)
    (hones : ∀ i : ℤ, 1 ≤ i → i ≤ (len : ℤ) + 1 → x i = 1)
    (hzero : x ((len : ℤ) + 2) = 0)
    (hlo : lo ≤ pos) (hhi : pos + (len : ℤ) + 2 ≤ hi) :
    ∃ t ≤ 11 * len + 8,
      (initWalkRight bo).RunsTo x (shiftBy (len : ℤ) x) pos (pos + (len : ℤ)) lo hi t := by
  have hz0 : (compute (bo := bo) (.const 1 (0 : K))).RunsTo x (tapeSet x 1 0) pos pos lo hi 1 := by
    simpa only [BSSCompOp.apply_const] using
      runsTo_compute (K := K) (bo := bo) (.const 1 (0 : K)) x pos lo hi
        (fun c hc => by simp only [BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega)
  have hloop : ∀ (d : ℕ) (p : ℤ) (y : Tape K),
      (∀ i : ℤ, 1 ≤ i → i ≤ (d : ℤ) + 1 → y i = 1) →
      y ((d : ℤ) + 2) = 0 →
      lo ≤ p → p + (d : ℤ) + 2 ≤ hi →
      ∃ t ≤ 11 * d + 6,
        (whileNeZeroAt2 ((compute (bo := bo) (.const 1 (1 : K))).seq
            ((shift .left).seq (compute (.const 1 (0 : K)))))).RunsTo
          (tapeSet y 1 0) (tapeSet (shiftBy (d : ℤ) y) 1 0) p (p + (d : ℤ)) lo hi t := by
    intro d
    induction d with
    | zero =>
      intro p y _ hy0 hp1 hp2
      refine ⟨6, by omega, ?_⟩
      have h1 : tapeSet y 1 0 1 = 0 := by simp
      have h2 : tapeSet y 1 0 2 = 0 := by simpa [tapeSet_apply] using hy0
      simpa using runsTo_whileNeZeroAt2_exit _ h1 h2 (by omega)
    | succ d ih =>
      intro p y hy1 hy0 hp1 hp2
      have h1 : tapeSet y 1 0 1 = 0 := by simp
      have h2 : tapeSet y 1 0 2 = 1 := by
        rw [tapeSet_apply_ne _ (by decide)]
        exact hy1 2 (by omega) (by omega)
      have hrest1 : tapeSet (tapeSet y 1 0) 1 1 = y := by
        ext i; simp only [tapeSet_apply]; split_ifs with h
        · subst h; exact (hy1 1 (by omega) (by omega)).symm
        · rfl
      have c1 : (compute (bo := bo) (.const 1 (1 : K))).RunsTo (tapeSet y 1 0) y p p lo hi 1 := by
        have hc := runsTo_compute (K := K) (bo := bo) (.const 1 (1 : K)) (tapeSet y 1 0) p lo hi
          (fun c hc => by simp only [BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega)
        rw [BSSCompOp.apply_const, hrest1] at hc
        exact hc
      have c2 := runsTo_shift (K := K) (bo := bo) .left y p lo hi (by omega)
      rw [BSSShiftDir.apply_left, BSSShiftDir.delta_left] at c2
      have c3 : (compute (bo := bo) (.const 1 (0 : K))).RunsTo (shiftLeft y)
          (tapeSet (shiftLeft y) 1 0) (p + 1) (p + 1) lo hi 1 := by
        simpa only [BSSCompOp.apply_const] using
          runsTo_compute (K := K) (bo := bo) (.const 1 (0 : K)) (shiftLeft y) (p + 1) lo hi
            (fun c hc => by simp only [BSSCompOp.coords_const,
              Finset.mem_singleton] at hc; subst hc; omega)
      have hy1' : ∀ i : ℤ, 1 ≤ i → i ≤ (d : ℤ) + 1 → shiftLeft y i = 1 := fun i hi1 hi2 => by
        rw [shiftLeft_apply]; exact hy1 (i + 1) (by omega) (by omega)
      have hy0' : shiftLeft y ((d : ℤ) + 2) = 0 := by
        rw [shiftLeft_apply]
        have heq : ((d : ℤ) + 2) + 1 = ((d + 1 : ℕ) : ℤ) + 2 := by omega
        rw [heq]; exact hy0
      obtain ⟨t₂, ht₂, hrec⟩ := ih (p + 1) (shiftLeft y) hy1' hy0' (by omega) (by omega)
      have hsh : shiftBy (d : ℤ) (shiftLeft y) = shiftBy ((d + 1 : ℕ) : ℤ) y := by
        ext i; simp [shiftBy_apply, shiftLeft_apply]; congr 1; omega
      have hpos : p + 1 + (d : ℤ) = p + ((d + 1 : ℕ) : ℤ) := by omega
      rw [hsh, hpos] at hrec
      obtain ⟨t', ht', hrun⟩ :=
        runsTo_whileNeZeroAt2_step _ h1 (h2 ▸ one_ne_zero) (by omega) (c1.seq (c2.seq c3)) hrec
      exact ⟨t', by omega, hrun⟩
  obtain ⟨t₁, ht₁, hl⟩ := hloop len pos x hones hzero hlo hhi
  have hfin : tapeSet (tapeSet (shiftBy (len : ℤ) x) 1 0) 1 1 = shiftBy (len : ℤ) x := by
    ext i; simp only [tapeSet_apply]; split_ifs with h
    · subst h; rw [shiftBy_apply]; exact (hones (1 + (len : ℤ)) (by omega) (by omega)).symm
    · rfl
  have cend : (compute (bo := bo) (.const 1 (1 : K))).RunsTo (tapeSet (shiftBy (len : ℤ) x) 1 0)
      (shiftBy (len : ℤ) x) (pos + (len : ℤ)) (pos + (len : ℤ)) lo hi 1 := by
    have hc := runsTo_compute (K := K) (bo := bo) (.const 1 (1 : K))
      (tapeSet (shiftBy (len : ℤ) x) 1 0) (pos + (len : ℤ)) lo hi
      (fun c hc => by simp only [BSSCompOp.coords_const,
        Finset.mem_singleton] at hc; subst hc; omega)
    rw [BSSCompOp.apply_const, hfin] at hc
    exact hc
  exact ⟨1 + (t₁ + 1), by omega, hz0.seq (hl.seq cend)⟩

private theorem initOuterBody_r2_fin (xs : List K) {k : ℕ}
    (hk2 : k + 2 ≤ xs.length) :
    let r := xs.length - k
    let tc := initCarryTape xs k r
    let tw := shiftBy (3 : ℕ) (tapeSet (tapeSet (tapeSet tc 1 (tc 3)) 2 1) 3 0)
    shiftBy ((r - 2 : ℕ) : ℤ) tw = initOuterTape xs (k + 1) := by
  intro r tc tw
  have hk : k < xs.length := by omega
  have htc3 : tc 3 = xs[k]'hk := by
    simp only [tc, initCarryTape, tapeOfBounded_apply, hk, ↓reduceDIte, ↓reduceIte]
  ext i
  rw [shiftBy_apply, shiftBy_apply]
  simp only [tapeSet_apply, htc3]
  by_cases h3 : i + ((r - 2 : ℕ) : ℤ) + (3 : ℕ) = 3
  · simp only [h3, ↓reduceIte]
    exact (initOuterTape_apply_zero xs (k + 1) (by omega) (by omega) (by omega)).symm
  · by_cases h2 : i + ((r - 2 : ℕ) : ℤ) + (3 : ℕ) = 2
    · rw [h2]
      simp only [show (2 : ℤ) ≠ 3 by decide, ↓reduceIte]
      rw [initOuterTape_apply_left xs (k + 1) (by omega) (by omega)]
      dsimp only
      split_ifs <;> first | omega | rfl
    · by_cases h1 : i + ((r - 2 : ℕ) : ℤ) + (3 : ℕ) = 1
      · rw [h1]
        simp only [show (1 : ℤ) ≠ 3 by decide, show (1 : ℤ) ≠ 2 by decide, ↓reduceIte]
        rw [initOuterTape_apply_left xs (k + 1) (by omega) (by omega)]
        dsimp only
        have heven : (i - (1 - ((xs.length : ℤ) - ((k + 1 : ℕ) : ℤ)) -
            2 * ((k + 1 : ℕ) : ℤ))) % 2 = 0 := by omega
        have hidx : ((i - (1 - ((xs.length : ℤ) - ((k + 1 : ℕ) : ℤ)) -
            2 * ((k + 1 : ℕ) : ℤ))) / 2).toNat = k := by omega
        simp only [heven, ↓reduceIte, hidx, hk, ↓reduceDIte]
      · simp only [h3, h2, h1, ↓reduceIte]
        simp only [tc, initCarryTape, tapeOfBounded_apply]
        have hnA : ¬ i + ((r - 2 : ℕ) : ℤ) + (3 : ℕ) - (r : ℤ) = 3 - (r : ℤ) := by omega
        have hnB : ¬ i + ((r - 2 : ℕ) : ℤ) + (3 : ℕ) - (r : ℤ) = 2 - (r : ℤ) := by omega
        simp only [hnA, hnB, ↓reduceIte]
        by_cases hones : 4 - (r : ℤ) ≤ i + ((r - 2 : ℕ) : ℤ) + (3 : ℕ) - (r : ℤ) ∧
            i + ((r - 2 : ℕ) : ℤ) + (3 : ℕ) - (r : ℤ) ≤ 2
        · simp only [hones, and_self, ↓reduceIte]
          exact (initOuterTape_apply_ones xs (k + 1) (by omega) (by omega)).symm
        · simp only [hones, ↓reduceIte]
          by_cases heq3 : i + ((r - 2 : ℕ) : ℤ) + (3 : ℕ) - (r : ℤ) = 3
          · simp only [heq3, ↓reduceIte]
            exact (initOuterTape_apply_zero xs (k + 1) (by omega) (by omega) (by omega)).symm
          · simp only [heq3, ↓reduceIte, initOuterTape, tapeOfBounded_apply]
            split_ifs <;> first | omega | rfl | (congr 1; omega)

private theorem runsTo_initOuterBody [Nontrivial K] (xs : List K) {k : ℕ}
    (hk : k < xs.length) (pos lo hi : ℤ)
    (hlo : lo ≤ pos - ((xs.length - k : ℕ) : ℤ) - 2) (hhi : pos + 4 ≤ hi) :
    ∃ t ≤ 24 * (xs.length - k) + 40,
      (initOuterBody bo).RunsTo (initOuterTape xs k) (initOuterTape xs (k + 1))
        pos (pos + 1) lo hi t := by
  have c1 : (compute (bo := bo) (.const 1 (0 : K))).RunsTo (initOuterTape xs k)
      (tapeSet (initOuterTape xs k) 1 0) pos pos lo hi 1 := by
    simpa only [BSSCompOp.apply_const] using
      runsTo_compute (K := K) (bo := bo) (.const 1 (0 : K)) _ pos lo hi
        (fun c hc => by simp only [BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega)
  have c2 := runsTo_shift (K := K) (bo := bo) .right (tapeSet (initOuterTape xs k) 1 0) pos lo hi
    (by omega)
  rw [BSSShiftDir.apply_right, BSSShiftDir.delta_right] at c2
  set y := shiftRight (tapeSet (initOuterTape xs k) 1 0)
  have hy2 : y 2 = 0 := by simp [y, shiftRight_apply]
  -- Check both branches (`r = 1` vs `r ≥ 2`)
  by_cases hr1 : xs.length - k = 1
  · have hy1 : y 1 = 0 := by
      simp only [y, shiftRight_apply, tapeSet_apply]
      split_ifs <;> try omega
      exact initOuterTape_apply_zero xs k (by omega) (by omega) (by omega)
    have hbr1 :
        ((copy (K := K) (bo := bo) 1 4).seq
          ((compute (.const 2 (1 : K))).seq
            ((compute (.const 4 (0 : K))).seq (shiftLeftN 2)))).RunsTo
          y (initOuterTape xs (k + 1)) (pos - 1) (pos + 1) lo hi 6 := by
      have s1 := runsTo_copy (K := K) (bo := bo) (by decide : (1 : ℤ) ≠ 4) y (pos - 1) lo hi
        (by omega) (by omega)
      have s2 := runsTo_compute (K := K) (bo := bo) (.const 2 (1 : K)) (tapeSet y 1 (y 4))
        (pos - 1) lo hi (fun c hc => by
          simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega)
      rw [BSSCompOp.apply_const] at s2
      have s3 := runsTo_compute (K := K) (bo := bo) (.const 4 (0 : K))
        (tapeSet (tapeSet y 1 (y 4)) 2 1) (pos - 1) lo hi (fun c hc => by
          simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega)
      rw [BSSCompOp.apply_const] at s3
      have s4 := runsTo_shiftLeftN (K := K) (bo := bo) 2
        (tapeSet (tapeSet (tapeSet y 1 (y 4)) 2 1) 4 0) (pos - 1) lo hi (by omega)
      have hfin : shiftBy (2 : ℕ) (tapeSet (tapeSet (tapeSet y 1 (y 4)) 2 1) 4 0) =
          initOuterTape xs (k + 1) := by
        have hy4 : y 4 = xs[k]'hk := by
          simp only [y, shiftRight_apply, tapeSet_apply]
          split_ifs <;> try omega
          simp only [initOuterTape, tapeOfBounded_apply]
          split_ifs <;> first | omega | rfl
        ext i
        rw [shiftBy_apply, tapeSet_apply, tapeSet_apply, tapeSet_apply, hy4]
        simp only [y, shiftRight_apply, tapeSet_apply, initOuterTape, tapeOfBounded_apply]
        split_ifs <;> first | omega | rfl | (congr 1; omega)
      have hpos_eq : pos - 1 + (2 : ℕ) = pos + 1 := by omega
      rw [hfin, hpos_eq] at s4
      exact s1.seq (s2.seq (s3.seq s4))
    obtain ⟨t', ht', hrun⟩ := runsTo_iteEqZeroAt1 (bo := bo)
      ((copy (K := K) (bo := bo) 1 4).seq
        ((compute (.const 2 (1 : K))).seq ((compute (.const 4 (0 : K))).seq (shiftLeftN 2))))
      _ hy2 (by omega) (fun _ => hbr1) (fun hne => False.elim (hne hy1))
    exact ⟨1 + (1 + t'), by omega, c1.seq (c2.seq hrun)⟩
  · have hk2 : k + 2 ≤ xs.length := by omega
    have hy1 : y 1 = 1 := by
      simp only [y, shiftRight_apply, tapeSet_apply]
      split_ifs <;> try omega
      exact initOuterTape_apply_ones xs k (by omega) (by omega)
    -- Build branch `r ≥ 2`
    have s1 := runsTo_copy (K := K) (bo := bo) (by decide : (3 : ℤ) ≠ 4) y (pos - 1) lo hi
      (by omega) (by omega)
    have s2 := runsTo_compute (K := K) (bo := bo) (.const 4 (0 : K)) (tapeSet y 3 (y 4))
      (pos - 1) lo hi (fun c hc => by
        simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega)
    rw [BSSCompOp.apply_const] at s2
    have hinitC : tapeSet (tapeSet y 3 (y 4)) 4 0 = initCarryTape xs k 1 := by
      have hy4 : y 4 = xs[k]'hk := by
        simp only [y, shiftRight_apply, tapeSet_apply]
        split_ifs <;> try omega
        simp only [initOuterTape, tapeOfBounded_apply]
        split_ifs <;> first | omega | rfl
      ext i
      rw [tapeSet_apply, tapeSet_apply, hy4]
      simp only [y, shiftRight_apply, tapeSet_apply, initCarryTape, tapeOfBounded_apply]
      split_ifs <;> first | omega | rfl
    rw [hinitC] at s2
    obtain ⟨tC, htC, hcarry⟩ :=
      runsTo_initCarryLoop bo xs hk2 pos lo hi hlo hhi 1 (le_refl 1) (by omega)
    set r := xs.length - k
    set tc := initCarryTape xs k r
    have s3 := runsTo_copy (K := K) (bo := bo) (by decide : (1 : ℤ) ≠ 3) tc (pos - (r : ℤ)) lo hi
      (by omega) (by omega)
    have s4 := runsTo_compute (K := K) (bo := bo) (.const 2 (1 : K)) (tapeSet tc 1 (tc 3))
      (pos - (r : ℤ)) lo hi (fun c hc => by
        simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega)
    rw [BSSCompOp.apply_const] at s4
    have s5 := runsTo_compute (K := K) (bo := bo) (.const 3 (0 : K))
      (tapeSet (tapeSet tc 1 (tc 3)) 2 1) (pos - (r : ℤ)) lo hi (fun c hc => by
        simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega)
    rw [BSSCompOp.apply_const] at s5
    have s6 := runsTo_shiftLeftN (K := K) (bo := bo) 3
      (tapeSet (tapeSet (tapeSet tc 1 (tc 3)) 2 1) 3 0) (pos - (r : ℤ)) lo hi (by omega)
    set tw := shiftBy (3 : ℕ) (tapeSet (tapeSet (tapeSet tc 1 (tc 3)) 2 1) 3 0)
    have htw_ones : ∀ i : ℤ, 1 ≤ i → i ≤ ((r - 2 : ℕ) : ℤ) + 1 → tw i = 1 := by
      intro i hi1 hi2
      rw [show tw i = tapeSet (tapeSet (tapeSet tc 1 (tc 3)) 2 1) 3 0 (i + 3) from
        shiftBy_apply _ _ _]
      rw [tapeSet_apply_ne _ (by omega), tapeSet_apply_ne _ (by omega),
        tapeSet_apply_ne _ (by omega)]
      simp only [tc, initCarryTape, tapeOfBounded_apply]
      have h1 : ¬ i + 3 - (r : ℤ) = 3 - (r : ℤ) := by omega
      have h2 : ¬ i + 3 - (r : ℤ) = 2 - (r : ℤ) := by omega
      have h3 : 4 - (r : ℤ) ≤ i + 3 - (r : ℤ) ∧ i + 3 - (r : ℤ) ≤ 2 := by omega
      simp only [h1, h2, h3, and_self, ↓reduceIte]
    have htw_zero : tw (((r - 2 : ℕ) : ℤ) + 2) = 0 := by
      rw [show tw (((r - 2 : ℕ) : ℤ) + 2) =
        tapeSet (tapeSet (tapeSet tc 1 (tc 3)) 2 1) 3 0 (((r - 2 : ℕ) : ℤ) + 2 + 3) from
        shiftBy_apply _ _ _]
      rw [tapeSet_apply_ne _ (by omega), tapeSet_apply_ne _ (by omega),
        tapeSet_apply_ne _ (by omega)]
      simp only [tc, initCarryTape, tapeOfBounded_apply]
      have h4 : ((r - 2 : ℕ) : ℤ) + 2 + 3 - (r : ℤ) = 3 := by omega
      rw [h4]
      split_ifs <;> first | omega | rfl
    obtain ⟨tW, htW, hwalk⟩ :=
      runsTo_initWalkRight bo tw (pos - (r : ℤ) + (3 : ℕ)) lo hi (r - 2)
        htw_ones htw_zero (by omega) (by omega)
    have hfin : shiftBy ((r - 2 : ℕ) : ℤ) tw = initOuterTape xs (k + 1) :=
      initOuterBody_r2_fin xs hk2
    have hpos_eq : pos - (r : ℤ) + (3 : ℕ) + ((r - 2 : ℕ) : ℤ) = pos + 1 := by omega
    rw [hfin, hpos_eq] at hwalk
    have hpos_c : pos - (1 : ℕ) = pos - 1 := by omega
    rw [hpos_c] at hcarry
    have hbr2 := s1.seq (s2.seq (hcarry.seq (s3.seq (s4.seq (s5.seq (s6.seq hwalk))))))
    obtain ⟨t', ht', hrun⟩ := runsTo_iteEqZeroAt1 (bo := bo) _ _ hy2 (by omega)
      (fun heq => False.elim (one_ne_zero (hy1.symm.trans heq))) (fun _ => hbr2)
    exact ⟨1 + (1 + t'), by omega, c1.seq (c2.seq hrun)⟩

/-- Running `initFlow` on `inputMap xs` yields `gapNormalForm xs` in quadratic time and linear
space (`prop:gap`, forward direction). -/
theorem runsTo_initFlow [Nontrivial K] (xs : List K) :
    ∃ t ≤ 32 * xs.length * xs.length + 70 * xs.length + 40,
      (initFlow bo).RunsTo (inputMap xs) (gapNormalForm xs)
        0 (-(xs.length : ℤ) - 2) (-2 * (xs.length : ℤ) - 6) (2 * (xs.length : ℤ) + 6) t := by
  set n := xs.length with hn_eq
  set lo : ℤ := -2 * (n : ℤ) - 6
  set hi : ℤ := 2 * (n : ℤ) + 6
  have hsh0 := runsTo_shiftRightN (K := K) (bo := bo) 2 (inputMap xs) 0 lo hi (by omega)
  rw [← initOuterTape_zero xs] at hsh0
  -- Outer loop by induction on `r = n - k`
  have houter : ∀ (r : ℕ), r ≤ n →
      ∃ t ≤ 32 * r * r + 48 * r + 6,
        (whileNeZeroAt1 (initOuterBody bo)).RunsTo
          (initOuterTape xs (n - r)) (initOuterTape xs n)
          ((n - r : ℕ) - (2 : ℕ) : ℤ) ((n : ℤ) - 2) lo hi t := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨6, by omega, ?_⟩
      have hx1 : initOuterTape xs n 1 = 0 :=
        initOuterTape_apply_zero xs n (by omega) (by omega) (by omega)
      have hx2 : initOuterTape xs n 2 = 0 :=
        initOuterTape_apply_zero xs n (by omega) (by omega) (by omega)
      rw [Nat.sub_zero]
      have hpos : (n : ℤ) - (2 : ℕ) = (n : ℤ) - 2 := by omega
      rw [hpos]
      exact runsTo_whileNeZeroAt1_exit (initOuterBody bo) hx1 hx2 (by omega)
    | succ r ih =>
      intro hr
      set k := n - (r + 1)
      have hk : k < xs.length := by omega
      have hkr : xs.length - k = r + 1 := by omega
      have hx1 : initOuterTape xs k 1 = 1 :=
        initOuterTape_apply_ones xs k (by omega) (by omega)
      have hx2 : initOuterTape xs k 2 = 0 :=
        initOuterTape_apply_zero xs k (by omega) (by omega) (by omega)
      obtain ⟨t₁, ht₁, hbody⟩ :=
        runsTo_initOuterBody bo xs hk ((k : ℤ) - 2) lo hi (by omega) (by omega)
      obtain ⟨t₂, ht₂, hrec⟩ := ih (by omega)
      have hk1 : k + 1 = n - r := by omega
      have hpos1 : (k : ℤ) - 2 + 1 = ((n - r : ℕ) - (2 : ℕ) : ℤ) := by omega
      rw [hk1, hpos1] at hbody
      obtain ⟨t', ht', hrun⟩ :=
        runsTo_whileNeZeroAt1_step (initOuterBody bo) (hx1 ▸ one_ne_zero) hx2 (by omega) hbody hrec
      have hpos0 : ((n - (r + 1) : ℕ) - (2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      rw [hpos0]
      refine ⟨t', ?_, hrun⟩
      nlinarith
  obtain ⟨tO, htO, hO⟩ := houter n (le_refl n)
  rw [Nat.sub_self] at hO
  have hpos_init : (0 : ℤ) - (2 : ℕ) = ((0 : ℕ) : ℤ) - (2 : ℕ) := by simp
  rw [hpos_init] at hsh0
  -- Rewind phase from `initOuterTape xs n` at `pos = n - 2` back to `gapNormalForm xs`
  have hrew : ∃ t ≤ 19 * n + 26,
      (initRewind bo).RunsTo (initOuterTape xs n) (gapNormalForm xs)
        ((n : ℤ) - 2) (-(n : ℤ) - 2) lo hi t := by
    have hr1 := runsTo_shift (K := K) (bo := bo) .right (initOuterTape xs n) ((n : ℤ) - 2) lo hi
      (by omega)
    rw [BSSShiftDir.apply_right, BSSShiftDir.delta_right] at hr1
    set z := shiftRight (initOuterTape xs n)
    have hz2 : z 2 = 0 := by
      rw [shiftRight_apply]
      exact initOuterTape_apply_zero xs n (by omega) (by omega) (by omega)
    rcases hn0 : n with _ | n'
    · have hxs : xs = [] := List.eq_nil_of_length_eq_zero (hn_eq.symm.trans hn0)
      subst hxs
      have hz1 : z 1 = 0 := by
        rw [shiftRight_apply]
        exact initOuterTape_apply_zero [] 0 (by omega) (by omega) (by omega)
      have hshL := runsTo_shift (K := K) (bo := bo) .left z ((0 : ℤ) - 2 + -1) lo hi (by omega)
      have hshL' : shiftLeft z = gapNormalForm ([] : List K) := by
        ext i
        rw [shiftLeft_apply, shiftRight_apply, gapNormalForm_nil]
        exact initOuterTape_apply_zero [] 0 (by omega) (by omega) (by omega)
      rw [BSSShiftDir.apply_left, BSSShiftDir.delta_left, hshL'] at hshL
      have hposL : (0 : ℤ) - 2 + -1 + 1 = -(0 : ℤ) - 2 := by omega
      rw [hposL] at hshL
      rw [hn0] at hr1
      obtain ⟨t', ht', hbr⟩ := runsTo_iteEqZeroAt1 (bo := bo) (shift .left) _ hz2 (by omega)
        (fun _ => hshL) (fun hne => False.elim (hne hz1))
      exact ⟨1 + t', by omega, hr1.seq hbr⟩
    · have hlen_eq : xs.length = n' + 1 := hn_eq.symm.trans hn0
      have hz1 : z 1 = 1 := by
        rw [shiftRight_apply, initOuterTape_apply_left xs n (by omega) (by omega)]
        dsimp only
        split_ifs <;> first | omega | rfl
      -- Helper: `save23` and `rest23` when `x 3 = 1`
      let save23 := (copy (K := K) (bo := bo) 3 2).seq (compute (.const 2 (0 : K)))
      let rest23 := (copy (K := K) (bo := bo) 2 3).seq (compute (.const 3 (1 : K)))
      have hsave (x : Tape K) (p : ℤ) (hp1 : lo ≤ p + 2) (hp2 : p + 3 ≤ hi) :
          save23.RunsTo x (tapeSet (tapeSet x 3 (x 2)) 2 0) p p lo hi 3 := by
        have c1 := runsTo_copy (K := K) (bo := bo) (by decide : (3 : ℤ) ≠ 2) x p lo hi
          (by omega) (by omega)
        have c2 := runsTo_compute (K := K) (bo := bo) (.const 2 (0 : K))
          (tapeSet x 3 (x 2)) p lo hi (fun c hc => by
            simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega)
        rw [BSSCompOp.apply_const] at c2
        exact c1.seq c2
      have hrest (x : Tape K) (p : ℤ) (hx3 : x 3 = 1) (hp1 : lo ≤ p + 2) (hp2 : p + 3 ≤ hi) :
          rest23.RunsTo (tapeSet (tapeSet x 3 (x 2)) 2 0) x p p lo hi 3 := by
        have c1 := runsTo_copy (K := K) (bo := bo) (by decide : (2 : ℤ) ≠ 3)
          (tapeSet (tapeSet x 3 (x 2)) 2 0) p lo hi (by omega) (by omega)
        have hv3 : tapeSet (tapeSet x 3 (x 2)) 2 0 3 = x 2 := by simp [tapeSet_apply]
        rw [hv3] at c1
        have hfin : tapeSet (tapeSet (tapeSet (tapeSet x 3 (x 2)) 2 0) 2 (x 2)) 3 1 = x := by
          ext i; simp only [tapeSet_apply]; split_ifs with h3 h2
          · subst h3; exact hx3.symm
          · subst h2; rfl
          · rfl
        have c2 := runsTo_compute (K := K) (bo := bo) (.const 3 (1 : K))
          (tapeSet (tapeSet (tapeSet x 3 (x 2)) 2 0) 2 (x 2)) p lo hi
          (fun c hc => by simp only [BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega)
        rw [BSSCompOp.apply_const, hfin] at c2
        exact c1.seq c2
      -- Loop over `rem` remaining pairs (`rem` from `n'` down to `0`)
      have hloop : ∀ (rem : ℕ), rem ≤ n' →
          ∃ t ≤ 16 * rem + 6,
            (whileNeZeroAt1 (rest23.seq ((shiftRightN 2).seq save23))).RunsTo
              (tapeSet (tapeSet (shiftBy (-2 * ((n' - rem + 1 : ℕ) : ℤ)) z) 3
                (shiftBy (-2 * ((n' - rem + 1 : ℕ) : ℤ)) z 2)) 2 0)
              (tapeSet (tapeSet (shiftBy (-2 * ((n' + 1 : ℕ) : ℤ)) z) 3
                (shiftBy (-2 * ((n' + 1 : ℕ) : ℤ)) z 2)) 2 0)
              ((n' + 1 : ℤ) - 3 - 2 * ((n' - rem + 1 : ℕ) : ℤ))
              ((n' + 1 : ℤ) - 3 - 2 * ((n' + 1 : ℕ) : ℤ)) lo hi t := by
        intro rem
        induction rem with
        | zero =>
          intro _
          refine ⟨6, by omega, ?_⟩
          have hx1 : tapeSet (tapeSet (shiftBy (-2 * ((n' - 0 + 1 : ℕ) : ℤ)) z) 3
              (shiftBy (-2 * ((n' - 0 + 1 : ℕ) : ℤ)) z 2)) 2 0 1 = 0 := by
            rw [tapeSet_apply_ne _ (by decide), tapeSet_apply_ne _ (by decide), shiftBy_apply,
              shiftRight_apply]
            exact initOuterTape_apply_zero xs n (by omega) (by omega) (by omega)
          have hx2 : tapeSet (tapeSet (shiftBy (-2 * ((n' - 0 + 1 : ℕ) : ℤ)) z) 3
              (shiftBy (-2 * ((n' - 0 + 1 : ℕ) : ℤ)) z 2)) 2 0 2 = 0 := by simp
          simpa using runsTo_whileNeZeroAt1_exit _ hx1 hx2 (by omega)
        | succ rem ih =>
          intro hrem
          set stepIdx := n' - (rem + 1) + 1
          set cur := shiftBy (-2 * (stepIdx : ℤ)) z
          set p := (n' + 1 : ℤ) - 3 - 2 * (stepIdx : ℤ)
          have hcur1 : cur 1 = 1 := by
            rw [shiftBy_apply, shiftRight_apply,
              initOuterTape_apply_left xs n (by omega) (by omega)]
            dsimp only
            split_ifs <;> first | omega | rfl
          have hcur3 : cur 3 = 1 := by
            rw [shiftBy_apply, shiftRight_apply,
              initOuterTape_apply_left xs n (by omega) (by omega)]
            dsimp only
            split_ifs <;> first | omega | rfl
          have hx1 : tapeSet (tapeSet cur 3 (cur 2)) 2 0 1 = 1 := by
            rw [tapeSet_apply_ne _ (by decide), tapeSet_apply_ne _ (by decide)]; exact hcur1
          have hx2 : tapeSet (tapeSet cur 3 (cur 2)) 2 0 2 = 0 := by simp
          have hb1 := hrest cur p hcur3 (by omega) (by omega)
          have hb2 := runsTo_shiftRightN (K := K) (bo := bo) 2 cur p lo hi (by omega)
          have hsh : shiftBy (-(2 : ℕ) : ℤ) cur = shiftBy (-2 * ((n' - rem + 1 : ℕ) : ℤ)) z := by
            ext i; simp only [cur, shiftBy_apply]; congr 1; omega
          have hpnext : p - (2 : ℕ) = (n' + 1 : ℤ) - 3 - 2 * ((n' - rem + 1 : ℕ) : ℤ) := by omega
          rw [hsh, hpnext] at hb2
          have hb3 := hsave (shiftBy (-2 * ((n' - rem + 1 : ℕ) : ℤ)) z)
            ((n' + 1 : ℤ) - 3 - 2 * ((n' - rem + 1 : ℕ) : ℤ)) (by omega) (by omega)
          obtain ⟨t₂, ht₂, hrec⟩ := ih (by omega)
          obtain ⟨t', ht', hrun⟩ := runsTo_whileNeZeroAt1_step _ (hx1 ▸ one_ne_zero) hx2 (by omega)
            (hb1.seq (hb2.seq hb3)) hrec
          exact ⟨t', by omega, hrun⟩
      have s0 := runsTo_shiftRightN (K := K) (bo := bo) 2 z ((n' + 1 : ℤ) - 3) lo hi (by omega)
      have hsh0' : shiftBy (-(2 : ℕ) : ℤ) z = shiftBy (-2 * ((n' - n' + 1 : ℕ) : ℤ)) z := by
        ext i; simp [shiftBy_apply]
      have hp0' : (n' + 1 : ℤ) - 3 - (2 : ℕ) = (n' + 1 : ℤ) - 3 - 2 * ((n' - n' + 1 : ℕ) : ℤ) := by
        omega
      rw [hsh0', hp0'] at s0
      have s1 := hsave (shiftBy (-2 * ((n' - n' + 1 : ℕ) : ℤ)) z)
        ((n' + 1 : ℤ) - 3 - 2 * ((n' - n' + 1 : ℕ) : ℤ)) (by omega) (by omega)
      obtain ⟨tL, htL, hL⟩ := hloop n' (le_refl n')
      set zEnd := shiftBy (-2 * ((n' + 1 : ℕ) : ℤ)) z
      have hzEnd3 : zEnd 3 = 1 := by
        rw [shiftBy_apply, shiftRight_apply,
          initOuterTape_apply_left xs n (by omega) (by omega)]
        dsimp only
        split_ifs <;> first | omega | rfl
      have s2 := hrest zEnd ((n' + 1 : ℤ) - 3 - 2 * ((n' + 1 : ℕ) : ℤ)) hzEnd3 (by omega) (by omega)
      have s3 := runsTo_shift (K := K) (bo := bo) .left zEnd
        ((n' + 1 : ℤ) - 3 - 2 * ((n' + 1 : ℕ) : ℤ)) lo hi (by omega)
      have hfin : shiftLeft zEnd = gapNormalForm xs := by
        ext i
        simp only [shiftLeft_apply, zEnd, shiftBy_apply, z, shiftRight_apply, initOuterTape,
          gapNormalForm, tapeOfBounded_apply]
        split_ifs <;> first | omega | rfl | (congr 1; omega)
      have hposEnd : (n' + 1 : ℤ) - 3 - 2 * ((n' + 1 : ℕ) : ℤ) + BSSShiftDir.left.delta =
          -((n' + 1 : ℕ) : ℤ) - 2 := by
        simp [BSSShiftDir.delta_left]; omega
      rw [BSSShiftDir.apply_left, hfin, hposEnd] at s3
      have hrewLoop := s0.seq (s1.seq (hL.seq (s2.seq s3)))
      rw [hn0] at hr1
      have hposStart : ((n' + 1 : ℕ) : ℤ) - 2 + -1 = (n' + 1 : ℤ) - 3 := by omega
      rw [hposStart] at hr1
      obtain ⟨t', ht', hbr⟩ := runsTo_iteEqZeroAt1 (bo := bo) _ _ hz2 (by omega)
        (fun heq => False.elim (one_ne_zero (hz1.symm.trans heq))) (fun _ => hrewLoop)
      exact ⟨1 + t', by omega, hr1.seq hbr⟩
  obtain ⟨tR, htR, hR⟩ := hrew
  refine ⟨2 + (tO + tR), ?_, hsh0.seq (hO.seq hR)⟩
  nlinarith


@[instance_reducible]
private def fintypeIteEqZeroAt1 {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂] :
    Fintype (IteEqZeroAt1State S₁ S₂) :=
  @instFintypeSum _ _ _ (@instFintypeSum _ _
    (@instFintypeSum _ _ (@instFintypeSum _ _ _ _)
      (@instFintypeSum _ _ _ (@instFintypeSum _ _ _
        (@instFintypeSum _ _ (@instFintypeSum _ _ _ _)
          (@instFintypeSum _ _ (@instFintypeSum _ _ (@instFintypeSum _ _ _ _) _) _)))))
    _)

@[instance_reducible]
private def fintypeInitCarryStep : Fintype InitCarryStepState := inferInstance

@[instance_reducible]
private def fintypeInitWalkRight : Fintype InitWalkRightState := inferInstance

@[instance_reducible]
private def fintypeInitOuterBody : Fintype InitOuterBodyState :=
  let _ : Fintype InitCarryStepState := fintypeInitCarryStep
  let _ : Fintype InitWalkRightState := fintypeInitWalkRight
  @instFintypeSum _ _ _ (@instFintypeSum _ _ _ (@fintypeIteEqZeroAt1
    ((Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ Fin 2)))
    ((Unit ⊕ Unit) ⊕ (Unit ⊕ ((WhileZeroCtrl ⊕ InitCarryStepState) ⊕
      ((Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ (Fin 3 ⊕ InitWalkRightState)))))))
    inferInstance
    (@instFintypeSum _ _ _ (@instFintypeSum _ _ _
      (@instFintypeSum _ _ (@instFintypeSum _ _ _ fintypeInitCarryStep)
        (@instFintypeSum _ _ _ (@instFintypeSum _ _ _ (@instFintypeSum _ _ _
          (@instFintypeSum _ _ _ fintypeInitWalkRight)))))))))

@[instance_reducible]
private def fintypeInitRewind : Fintype InitRewindState :=
  @instFintypeSum _ _ _ (@fintypeIteEqZeroAt1 Unit
    (Fin 2 ⊕ (((Unit ⊕ Unit) ⊕ Unit) ⊕
      ((WhileZeroCtrl ⊕ (((Unit ⊕ Unit) ⊕ Unit) ⊕ (Fin 2 ⊕ ((Unit ⊕ Unit) ⊕ Unit)))) ⊕
        (((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit)))) _ _)

@[instance_reducible]
private def fintypeInitFlow : Fintype InitFlowState :=
  @instFintypeSum _ _ _ (@instFintypeSum _ _
    (@instFintypeSum _ _ _ fintypeInitOuterBody) fintypeInitRewind)

/-- **Proposition `prop:gap` (forward direction, `main.tex:400-403`)**: there is a `BSS_K` machine
converting the initial state `inputMap xs` into `gapNormalForm xs` in `O(|xs|² + 1)` steps and
`O(|xs| + 1)` space. -/
theorem prop_gap_forward [Nontrivial K] :
    ∃ (M : BSSMachine K bo) (c : ℕ),
      ∀ xs : List K,
        ∃ t ≤ c * (xs.length * xs.length + 1),
          M.run t (M.initConfig xs) = ⟨M.haltNode, gapNormalForm xs⟩ ∧
          M.spaceUsed xs t ≤ c * (xs.length + 1) := by
  let _ : Fintype InitFlowState := fintypeInitFlow
  refine ⟨(initFlow bo).toMachine, 150, fun xs => ?_⟩
  obtain ⟨t, ht, hrun⟩ := runsTo_initFlow bo xs
  have hex := hrun.toExecs
  obtain ⟨hfinal, _⟩ := (initFlow bo).toMachine_run_from_tape (inputMap xs) (gapNormalForm xs)
    (-(xs.length : ℤ) - 2) (-2 * (xs.length : ℤ) - 6) (2 * (xs.length : ℤ) + 6) t hex
  obtain ⟨_, hspace⟩ := (initFlow bo).toMachine_halts_and_space xs (gapNormalForm xs)
    (-(xs.length : ℤ) - 2) (-2 * (xs.length : ℤ) - 6) (2 * (xs.length : ℤ) + 6) t hex
  have hout0 : outputLength (gapNormalForm xs) = 0 := by
    rw [outputLength_eq_iff]
    refine ⟨fun j hj => by omega, ?_⟩
    rw [gapNormalForm_apply_le_zero xs (by omega)]
    exact zero_ne_one
  refine ⟨t + 1, ?_, ?_, ?_⟩
  · have hlin : xs.length ≤ xs.length * xs.length + 1 := by nlinarith
    nlinarith
  · have hcfg : (initFlow bo).toMachine.initConfig xs =
        ⟨(initFlow bo).toMachine.startNode, inputMap xs⟩ :=
      BSSConfig.ext (BSSMachine.initConfig_node _ _) (BSSMachine.initConfig_tape _ _)
    rw [hcfg]
    exact hfinal
  · have hnat : ((2 * (xs.length : ℤ) + 6) - (-2 * (xs.length : ℤ) - 6) + 1).toNat =
        4 * xs.length + 13 := by omega
    rw [hnat, hout0] at hspace
    omega


end ForwardInit

end Papers.arxiv_2502_12939
