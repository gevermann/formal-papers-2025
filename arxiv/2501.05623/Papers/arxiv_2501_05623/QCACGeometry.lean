module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo E. Constante-Flores, Can Li, "A
   Quadratically-Constrained Convex Approximation for the AC Optimal Power Flow",
   arXiv:2501.05623, https://arxiv.org/abs/2501.05623. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05623.QCACCore

/-!
# QCAC Sparsity Preservation and Figure 1 Tightness Comparison

This module proves the structural sparsity preservation and two-dimensional geometric tightness
results from Section II.C of Constante-Flores and Li (2026) under standard Lean axioms:

1. **Structural sparsity and locality preservation (Section II.C, item 2)**: decomposition of
   `IsQCACVoltageApprox` into bus-local (`IsQCACBusLocal`) and branch-local (`IsQCACBranchLocal`)
   constraints (`isQCACVoltageApprox_iff_local`), together with exact locality congruence lemmas
   (`isQCACBusLocal_congr`, `isQCACBranchLocal_congr`).
2. **Exact nonconvex difference-of-convex set vs. convex approximations (Section II.C, item 1 /
   Figure 1)**: nonconvexity of `fig1ExactSet = {(x, y) | x^2 - |x| ≤ y}`, convexity of the
   proposed difference-of-convex approximation `fig1DCApproxSet = {(x, y) | x^2 - x ≤ y}` around
   `x = 1`, and convexity of the first-order Taylor linearization
   `fig1TaylorSet = {(x, y) | x - 1 ≤ y}` around `x = 1`.
3. **Strict approximation hierarchy**: `fig1DCApproxSet ⊂ fig1ExactSet ⊂ fig1TaylorSet`.
4. **Exact tightness domains**: `x^2 - x = x^2 - |x|` holds on the entire half-line `0 ≤ x`,
   whereas `x - 1 = x^2 - |x|` holds exclusively at the single base point `x = 1`.

## Main declarations

- `Papers.«arxiv-2501.05623».IsQCACBusLocal`,
  `Papers.«arxiv-2501.05623».IsQCACBranchLocal`,
  `Papers.«arxiv-2501.05623».isQCACVoltageApprox_iff_local`,
  `Papers.«arxiv-2501.05623».isQCACBusLocal_congr`,
  `Papers.«arxiv-2501.05623».isQCACBranchLocal_congr`.
- `Papers.«arxiv-2501.05623».fig1ExactSet`, `Papers.«arxiv-2501.05623».fig1DCApproxSet`,
  `Papers.«arxiv-2501.05623».fig1TaylorSet`, `Papers.«arxiv-2501.05623».not_convex_fig1ExactSet`,
  `Papers.«arxiv-2501.05623».convex_fig1DCApproxSet`,
  `Papers.«arxiv-2501.05623».convex_fig1TaylorSet`,
  `Papers.«arxiv-2501.05623».fig1DCApproxSet_ssubset_fig1ExactSet`,
  `Papers.«arxiv-2501.05623».fig1ExactSet_ssubset_fig1TaylorSet`,
  `Papers.«arxiv-2501.05623».fig1_dc_tight_iff`,
  `Papers.«arxiv-2501.05623».fig1_taylor_tight_iff`.

## Source correspondence

Formalizes Section II.C items 1–2 and Figure 1 (`\label{fig:approximations}`, lines 255–329) of
`main.tex`.

-/

@[expose] public section

namespace Papers.arxiv_2501_05623

/-! ### 5. Structural Sparsity and Locality Preservation -/

section SparsityPreservation

variable {N G E : Type*}

/-- Bus-local QCAC voltage and slack constraints `(4b)`, `(4c)`, `(4h)` at a single bus `i`. -/
def IsQCACBusLocal (vBaseRe_i vBaseIm_i cDiag_i vRe_i vIm_i xiCDiag_i : ℝ) : Prop :=
  vRe_i ^ 2 + vIm_i ^ 2 ≤ cDiag_i ∧
    cDiag_i ≤ 2 * (vBaseRe_i * vRe_i + vBaseIm_i * vIm_i) -
      (vBaseRe_i ^ 2 + vBaseIm_i ^ 2) + xiCDiag_i ∧
    0 ≤ xiCDiag_i

lemma isQCACBusLocal_def (vBaseRe_i vBaseIm_i cDiag_i vRe_i vIm_i xiCDiag_i : ℝ) :
    IsQCACBusLocal vBaseRe_i vBaseIm_i cDiag_i vRe_i vIm_i xiCDiag_i =
      (vRe_i ^ 2 + vIm_i ^ 2 ≤ cDiag_i ∧
        cDiag_i ≤ 2 * (vBaseRe_i * vRe_i + vBaseIm_i * vIm_i) -
          (vBaseRe_i ^ 2 + vBaseIm_i ^ 2) + xiCDiag_i ∧
        0 ≤ xiCDiag_i) := rfl

@[simp, grind =] lemma isQCACBusLocal_iff
    (vBaseRe_i vBaseIm_i cDiag_i vRe_i vIm_i xiCDiag_i : ℝ) :
    IsQCACBusLocal vBaseRe_i vBaseIm_i cDiag_i vRe_i vIm_i xiCDiag_i ↔
      (vRe_i ^ 2 + vIm_i ^ 2 ≤ cDiag_i ∧
        cDiag_i ≤ 2 * (vBaseRe_i * vRe_i + vBaseIm_i * vIm_i) -
          (vBaseRe_i ^ 2 + vBaseIm_i ^ 2) + xiCDiag_i ∧
        0 ≤ xiCDiag_i) := Iff.rfl

/-- Branch-local QCAC voltage and slack constraints `(4d)`–`(4g)`, `(4i)`, `(4j)` at a single
directed branch `(i, j)`. -/
def IsQCACBranchLocal (vBaseRe_i vBaseIm_i vBaseRe_j vBaseIm_j
    cBranch_e sBranch_e vRe_i vIm_i vRe_j vIm_j xiCBranch_e xiSBranch_e : ℝ) : Prop :=
  (vRe_i + vRe_j) ^ 2 + (vIm_i + vIm_j) ^ 2 - 4 * cBranch_e ≤
    xiCBranch_e + 2 * (vRe_i - vRe_j) * (vBaseRe_i - vBaseRe_j) +
      2 * (vIm_i - vIm_j) * (vBaseIm_i - vBaseIm_j) -
      ((vBaseRe_i - vBaseRe_j) ^ 2 + (vBaseIm_i - vBaseIm_j) ^ 2) ∧
  (vRe_i - vRe_j) ^ 2 + (vIm_i - vIm_j) ^ 2 + 4 * cBranch_e ≤
    xiCBranch_e + 2 * (vRe_i + vRe_j) * (vBaseRe_i + vBaseRe_j) +
      2 * (vIm_i + vIm_j) * (vBaseIm_i + vBaseIm_j) -
      ((vBaseRe_i + vBaseRe_j) ^ 2 + (vBaseIm_i + vBaseIm_j) ^ 2) ∧
  (vRe_i - vIm_j) ^ 2 + (vRe_j + vIm_i) ^ 2 + 4 * sBranch_e ≤
    xiSBranch_e + 2 * (vRe_i + vIm_j) * (vBaseRe_i + vBaseIm_j) +
      2 * (vRe_j - vIm_i) * (vBaseRe_j - vBaseIm_i) -
      ((vBaseRe_i + vBaseIm_j) ^ 2 + (vBaseRe_j - vBaseIm_i) ^ 2) ∧
  (vRe_i + vIm_j) ^ 2 + (vRe_j - vIm_i) ^ 2 - 4 * sBranch_e ≤
    xiSBranch_e + 2 * (vRe_i - vIm_j) * (vBaseRe_i - vBaseIm_j) +
      2 * (vRe_j + vIm_i) * (vBaseRe_j + vBaseIm_i) -
      ((vBaseRe_i - vBaseIm_j) ^ 2 + (vBaseRe_j + vBaseIm_i) ^ 2) ∧
  0 ≤ xiCBranch_e ∧ 0 ≤ xiSBranch_e

lemma isQCACBranchLocal_def (vBaseRe_i vBaseIm_i vBaseRe_j vBaseIm_j
    cBranch_e sBranch_e vRe_i vIm_i vRe_j vIm_j xiCBranch_e xiSBranch_e : ℝ) :
    IsQCACBranchLocal vBaseRe_i vBaseIm_i vBaseRe_j vBaseIm_j
      cBranch_e sBranch_e vRe_i vIm_i vRe_j vIm_j xiCBranch_e xiSBranch_e =
      ((vRe_i + vRe_j) ^ 2 + (vIm_i + vIm_j) ^ 2 - 4 * cBranch_e ≤
        xiCBranch_e + 2 * (vRe_i - vRe_j) * (vBaseRe_i - vBaseRe_j) +
          2 * (vIm_i - vIm_j) * (vBaseIm_i - vBaseIm_j) -
          ((vBaseRe_i - vBaseRe_j) ^ 2 + (vBaseIm_i - vBaseIm_j) ^ 2) ∧
      (vRe_i - vRe_j) ^ 2 + (vIm_i - vIm_j) ^ 2 + 4 * cBranch_e ≤
        xiCBranch_e + 2 * (vRe_i + vRe_j) * (vBaseRe_i + vBaseRe_j) +
          2 * (vIm_i + vIm_j) * (vBaseIm_i + vBaseIm_j) -
          ((vBaseRe_i + vBaseRe_j) ^ 2 + (vBaseIm_i + vBaseIm_j) ^ 2) ∧
      (vRe_i - vIm_j) ^ 2 + (vRe_j + vIm_i) ^ 2 + 4 * sBranch_e ≤
        xiSBranch_e + 2 * (vRe_i + vIm_j) * (vBaseRe_i + vBaseIm_j) +
          2 * (vRe_j - vIm_i) * (vBaseRe_j - vBaseIm_i) -
          ((vBaseRe_i + vBaseIm_j) ^ 2 + (vBaseRe_j - vBaseIm_i) ^ 2) ∧
      (vRe_i + vIm_j) ^ 2 + (vRe_j - vIm_i) ^ 2 - 4 * sBranch_e ≤
        xiSBranch_e + 2 * (vRe_i - vIm_j) * (vBaseRe_i - vBaseIm_j) +
          2 * (vRe_j + vIm_i) * (vBaseRe_j + vBaseIm_i) -
          ((vBaseRe_i - vBaseIm_j) ^ 2 + (vBaseRe_j + vBaseIm_i) ^ 2) ∧
      0 ≤ xiCBranch_e ∧ 0 ≤ xiSBranch_e) := rfl

@[simp, grind =] lemma isQCACBranchLocal_iff (vBaseRe_i vBaseIm_i vBaseRe_j vBaseIm_j
    cBranch_e sBranch_e vRe_i vIm_i vRe_j vIm_j xiCBranch_e xiSBranch_e : ℝ) :
    IsQCACBranchLocal vBaseRe_i vBaseIm_i vBaseRe_j vBaseIm_j
      cBranch_e sBranch_e vRe_i vIm_i vRe_j vIm_j xiCBranch_e xiSBranch_e ↔
      ((vRe_i + vRe_j) ^ 2 + (vIm_i + vIm_j) ^ 2 - 4 * cBranch_e ≤
        xiCBranch_e + 2 * (vRe_i - vRe_j) * (vBaseRe_i - vBaseRe_j) +
          2 * (vIm_i - vIm_j) * (vBaseIm_i - vBaseIm_j) -
          ((vBaseRe_i - vBaseRe_j) ^ 2 + (vBaseIm_i - vBaseIm_j) ^ 2) ∧
      (vRe_i - vRe_j) ^ 2 + (vIm_i - vIm_j) ^ 2 + 4 * cBranch_e ≤
        xiCBranch_e + 2 * (vRe_i + vRe_j) * (vBaseRe_i + vBaseRe_j) +
          2 * (vIm_i + vIm_j) * (vBaseIm_i + vBaseIm_j) -
          ((vBaseRe_i + vBaseRe_j) ^ 2 + (vBaseIm_i + vBaseIm_j) ^ 2) ∧
      (vRe_i - vIm_j) ^ 2 + (vRe_j + vIm_i) ^ 2 + 4 * sBranch_e ≤
        xiSBranch_e + 2 * (vRe_i + vIm_j) * (vBaseRe_i + vBaseIm_j) +
          2 * (vRe_j - vIm_i) * (vBaseRe_j - vBaseIm_i) -
          ((vBaseRe_i + vBaseIm_j) ^ 2 + (vBaseRe_j - vBaseIm_i) ^ 2) ∧
      (vRe_i + vIm_j) ^ 2 + (vRe_j - vIm_i) ^ 2 - 4 * sBranch_e ≤
        xiSBranch_e + 2 * (vRe_i - vIm_j) * (vBaseRe_i - vBaseIm_j) +
          2 * (vRe_j + vIm_i) * (vBaseRe_j + vBaseIm_i) -
          ((vBaseRe_i - vBaseIm_j) ^ 2 + (vBaseRe_j + vBaseIm_i) ^ 2) ∧
      0 ≤ xiCBranch_e ∧ 0 ≤ xiSBranch_e) := Iff.rfl

/-- **Structural sparsity decomposition**: `IsQCACVoltageApprox` decomposes cleanly into
independent bus-local and branch-local constraints. -/
theorem isQCACVoltageApprox_iff_local (grid : PowerGrid N G E)
    (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) (xi : QCACSlack N E) :
    IsQCACVoltageApprox grid vBaseRe vBaseIm x xi ↔
      (∀ i : N, IsQCACBusLocal (vBaseRe i) (vBaseIm i) (x.cDiag i) (x.vRe i) (x.vIm i)
        (xi.xiCDiag i)) ∧
      (∀ e : E, IsQCACBranchLocal (vBaseRe (grid.busFrom e)) (vBaseIm (grid.busFrom e))
        (vBaseRe (grid.busTo e)) (vBaseIm (grid.busTo e))
        (x.cBranch e) (x.sBranch e)
        (x.vRe (grid.busFrom e)) (x.vIm (grid.busFrom e))
        (x.vRe (grid.busTo e)) (x.vIm (grid.busTo e))
        (xi.xiCBranch e) (xi.xiSBranch e)) := by
  simp only [isQCACVoltageApprox_iff, isQCACDiagLower_iff, isQCACDiagUpper_iff,
    isQCACCosLower_iff, isQCACCosUpper_iff, isQCACSinUpper_iff, isQCACSinLower_iff,
    isQCACSlackNonneg_iff, isQCACBusLocal_iff, isQCACBranchLocal_iff, forall_and]
  tauto

/-- **Bus-level locality congruence**: bus `i`'s local QCAC constraints depend solely on bus `i`'s
base voltage, lifted diagonal variable, nodal voltage, and diagonal slack. -/
theorem isQCACBusLocal_congr {vBaseRe₁ vBaseRe₂ vBaseIm₁ vBaseIm₂ : N → ℝ}
    {x₁ x₂ : ACState N G E} {xi₁ xi₂ : QCACSlack N E} {i : N}
    (hbRe : vBaseRe₁ i = vBaseRe₂ i) (hbIm : vBaseIm₁ i = vBaseIm₂ i)
    (hcD : x₁.cDiag i = x₂.cDiag i) (hvRe : x₁.vRe i = x₂.vRe i)
    (hvIm : x₁.vIm i = x₂.vIm i) (hxi : xi₁.xiCDiag i = xi₂.xiCDiag i) :
    IsQCACBusLocal (vBaseRe₁ i) (vBaseIm₁ i) (x₁.cDiag i) (x₁.vRe i) (x₁.vIm i)
        (xi₁.xiCDiag i) ↔
      IsQCACBusLocal (vBaseRe₂ i) (vBaseIm₂ i) (x₂.cDiag i) (x₂.vRe i) (x₂.vIm i)
        (xi₂.xiCDiag i) := by
  rw [hbRe, hbIm, hcD, hvRe, hvIm, hxi]

/-- **Branch-level locality congruence**: branch `e`'s local QCAC constraints depend solely on
branch `e`'s variables and the nodal variables at its endpoints `busFrom e` and `busTo e`. -/
theorem isQCACBranchLocal_congr {grid : PowerGrid N G E}
    {vBaseRe₁ vBaseRe₂ vBaseIm₁ vBaseIm₂ : N → ℝ}
    {x₁ x₂ : ACState N G E} {xi₁ xi₂ : QCACSlack N E} {e : E}
    (hbReFr : vBaseRe₁ (grid.busFrom e) = vBaseRe₂ (grid.busFrom e))
    (hbImFr : vBaseIm₁ (grid.busFrom e) = vBaseIm₂ (grid.busFrom e))
    (hbReTo : vBaseRe₁ (grid.busTo e) = vBaseRe₂ (grid.busTo e))
    (hbImTo : vBaseIm₁ (grid.busTo e) = vBaseIm₂ (grid.busTo e))
    (hcB : x₁.cBranch e = x₂.cBranch e) (hsB : x₁.sBranch e = x₂.sBranch e)
    (hvReFr : x₁.vRe (grid.busFrom e) = x₂.vRe (grid.busFrom e))
    (hvImFr : x₁.vIm (grid.busFrom e) = x₂.vIm (grid.busFrom e))
    (hvReTo : x₁.vRe (grid.busTo e) = x₂.vRe (grid.busTo e))
    (hvImTo : x₁.vIm (grid.busTo e) = x₂.vIm (grid.busTo e))
    (hxiC : xi₁.xiCBranch e = xi₂.xiCBranch e)
    (hxiS : xi₁.xiSBranch e = xi₂.xiSBranch e) :
    IsQCACBranchLocal (vBaseRe₁ (grid.busFrom e)) (vBaseIm₁ (grid.busFrom e))
        (vBaseRe₁ (grid.busTo e)) (vBaseIm₁ (grid.busTo e))
        (x₁.cBranch e) (x₁.sBranch e)
        (x₁.vRe (grid.busFrom e)) (x₁.vIm (grid.busFrom e))
        (x₁.vRe (grid.busTo e)) (x₁.vIm (grid.busTo e))
        (xi₁.xiCBranch e) (xi₁.xiSBranch e) ↔
      IsQCACBranchLocal (vBaseRe₂ (grid.busFrom e)) (vBaseIm₂ (grid.busFrom e))
        (vBaseRe₂ (grid.busTo e)) (vBaseIm₂ (grid.busTo e))
        (x₂.cBranch e) (x₂.sBranch e)
        (x₂.vRe (grid.busFrom e)) (x₂.vIm (grid.busFrom e))
        (x₂.vRe (grid.busTo e)) (x₂.vIm (grid.busTo e))
        (xi₂.xiCBranch e) (xi₂.xiSBranch e) := by
  rw [hbReFr, hbImFr, hbReTo, hbImTo, hcB, hsB, hvReFr, hvImFr, hvReTo, hvImTo, hxiC, hxiS]

end SparsityPreservation

/-! ### Figure 1 Difference-of-Convex vs. Taylor Tightness Comparison -/

section Figure1Comparison

/-- Exact nonconvex Figure 1 difference-of-convex set `{(x, y) | x ^ 2 - |x| ≤ y}`. -/
def fig1ExactSet : Set (ℝ × ℝ) := {p | p.1 ^ 2 - |p.1| ≤ p.2}

lemma fig1ExactSet_def : fig1ExactSet = {p : ℝ × ℝ | p.1 ^ 2 - |p.1| ≤ p.2} := rfl

@[simp, grind =] lemma mem_fig1ExactSet_iff (p : ℝ × ℝ) :
    p ∈ fig1ExactSet ↔ p.1 ^ 2 - |p.1| ≤ p.2 := Iff.rfl

/-- Figure 1 proposed difference-of-convex approximation set `{(x, y) | x ^ 2 - x ≤ y}` around
`x = 1`. -/
def fig1DCApproxSet : Set (ℝ × ℝ) := {p | p.1 ^ 2 - p.1 ≤ p.2}

lemma fig1DCApproxSet_def : fig1DCApproxSet = {p : ℝ × ℝ | p.1 ^ 2 - p.1 ≤ p.2} := rfl

@[simp, grind =] lemma mem_fig1DCApproxSet_iff (p : ℝ × ℝ) :
    p ∈ fig1DCApproxSet ↔ p.1 ^ 2 - p.1 ≤ p.2 := Iff.rfl

/-- Figure 1 first-order Taylor series linearization set `{(x, y) | x - 1 ≤ y}` around
`x = 1`. -/
def fig1TaylorSet : Set (ℝ × ℝ) := {p | p.1 - 1 ≤ p.2}

lemma fig1TaylorSet_def : fig1TaylorSet = {p : ℝ × ℝ | p.1 - 1 ≤ p.2} := rfl

@[simp, grind =] lemma mem_fig1TaylorSet_iff (p : ℝ × ℝ) :
    p ∈ fig1TaylorSet ↔ p.1 - 1 ≤ p.2 := Iff.rfl

/-- Nonconvexity of the exact difference-of-convex set `fig1ExactSet`. -/
theorem not_convex_fig1ExactSet : ¬ Convex ℝ fig1ExactSet := by
  intro hconv
  have h1 : ((-(1 / 2 : ℝ)), -(1 / 4 : ℝ)) ∈ fig1ExactSet := by simp; norm_num
  have h2 : ((1 / 2 : ℝ), -(1 / 4 : ℝ)) ∈ fig1ExactSet := by simp; norm_num
  have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp at hmid
  norm_num at hmid

/-- Convexity of the proposed QCAC-style approximation `fig1DCApproxSet`. -/
theorem convex_fig1DCApproxSet : Convex ℝ fig1DCApproxSet := by
  intro x hx y hy a b ha hb hab
  simp only [mem_fig1DCApproxSet_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  have hsq : (a * x.1 + b * y.1) ^ 2 ≤ a * x.1 ^ 2 + b * y.1 ^ 2 := by
    nlinarith [sq_nonneg (x.1 - y.1), mul_nonneg ha hb, hab]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- Convexity of the first-order Taylor linearization `fig1TaylorSet`. -/
theorem convex_fig1TaylorSet : Convex ℝ fig1TaylorSet := by
  intro x hx y hy a b ha hb hab
  simp only [mem_fig1TaylorSet_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  have hc : a * 1 + b * 1 = 1 := by linarith
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- Strict inner-approximation inclusion `fig1DCApproxSet ⊂ fig1ExactSet`. -/
theorem fig1DCApproxSet_ssubset_fig1ExactSet : fig1DCApproxSet ⊂ fig1ExactSet := by
  refine ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [mem_fig1DCApproxSet_iff, mem_fig1ExactSet_iff] at hp ⊢
    linarith [le_abs_self p.1]
  · have hmem : ((-1 : ℝ), (0 : ℝ)) ∈ fig1ExactSet := by simp
    have hbad := hsub hmem
    simp at hbad
    norm_num at hbad

/-- Strict outer-approximation inclusion `fig1ExactSet ⊂ fig1TaylorSet`. -/
theorem fig1ExactSet_ssubset_fig1TaylorSet : fig1ExactSet ⊂ fig1TaylorSet := by
  refine ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [mem_fig1ExactSet_iff, mem_fig1TaylorSet_iff] at hp ⊢
    rcases le_total 0 p.1 with hnonneg | hnonpos
    · rw [abs_of_nonneg hnonneg] at hp
      nlinarith [sq_nonneg (p.1 - 1)]
    · rw [abs_of_nonpos hnonpos] at hp
      nlinarith [sq_nonneg p.1]
  · have hmem : ((0 : ℝ), (-1 : ℝ)) ∈ fig1TaylorSet := by simp
    have hbad := hsub hmem
    simp at hbad
    norm_num at hbad

/-- The Figure 1 difference-of-convex approximation `x^2 - x` matches `x^2 - |x|` on the entire
half-line `x ≥ 0`. -/
theorem fig1_dc_tight_iff (x : ℝ) : x ^ 2 - x = x ^ 2 - |x| ↔ 0 ≤ x := by
  constructor
  · intro h
    have habs : |x| = x := by linarith
    exact abs_eq_self.mp habs
  · intro hx
    rw [abs_of_nonneg hx]

/-- The Figure 1 first-order Taylor linearization `x - 1` matches `x^2 - |x|` exclusively at the
base point `x = 1`. -/
theorem fig1_taylor_tight_iff (x : ℝ) : x - 1 = x ^ 2 - |x| ↔ x = 1 := by
  constructor
  · intro h
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h
      have hsq : (x - 1) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · rw [abs_of_nonpos hx] at h
      nlinarith [sq_nonneg x]
  · rintro rfl; norm_num

end Figure1Comparison

end Papers.arxiv_2501_05623
