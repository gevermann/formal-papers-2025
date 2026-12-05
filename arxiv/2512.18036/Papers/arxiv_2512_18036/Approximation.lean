module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Weyers, N. V. Vinodchandran, "Fast
   Rational Search via Stern-Brocot Tree", arXiv:2512.18036 (v1),
   https://arxiv.org/abs/2512.18036v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2512_18036.SternBrocot

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Best Rational Approximation via Stern–Brocot Traversal and Kwek–Mehlhorn Separation

This module formalizes the best rational approximation problem for an unknown real number via
Stern–Brocot comparison queries (Section 3.4), the Kwek–Mehlhorn distinct-fraction separation bound
and closed-interval uniqueness property (Section 3.5), and certified minimum-denominator rational
approximations for $\sqrt{2}$, $\sqrt{5}$, $\pi$, and $e$ (Section 4, Table 3) from Connor Weyers
and N. V. Vinodchandran, *Fast Rational Search via Stern-Brocot Tree* (`arXiv:2512.18036v1`).

## Main declarations

- `Papers.arxiv_2512_18036.InApproxInterval`,
  `Papers.arxiv_2512_18036.IsBestRationalApprox`,
  `Papers.arxiv_2512_18036.IsUniqueBestRationalApprox`:
  specification of rational approximations in $[r - \delta, r + \delta]$ minimizing the reduced
  denominator and uniqueness of the minimum-denominator approximation.
- `Papers.arxiv_2512_18036.SBBracket.mediantNum_le_num_of_mem_Ioo`,
  `Papers.arxiv_2512_18036.SBBracket.mediantDen_le_den_of_mem_Ioo`,
  `Papers.arxiv_2512_18036.SBBracket.den_eq_mediantDen_iff_eq_mediantRat`,
  `Papers.arxiv_2512_18036.SBBracket.eq_mediantRat_of_mem_Ioo_of_den_le`,
  `Papers.arxiv_2512_18036.SBBracket.isUniqueBestRationalApprox_mediantRat`,
  `Papers.arxiv_2512_18036.SBBracket.isBestRationalApprox_mediantRat`:
  Cauchy–Haros denominator minimality on a Stern–Brocot bracket $(p/q, p'/q')$ and the mediant
  optimality certificate when $[r - \delta, r + \delta] \subset (p/q, p'/q')$.
- `Papers.arxiv_2512_18036.SBBracket.inApproxInterval_stepRat_left_iff`,
  `Papers.arxiv_2512_18036.SBBracket.inApproxInterval_stepRat_left_prev_iff`,
  `Papers.arxiv_2512_18036.SBBracket.inApproxInterval_stepRat_left_mono`,
  `Papers.arxiv_2512_18036.SBBracket.isUniqueBestRationalApprox_stepRat_left`,
  `Papers.arxiv_2512_18036.SBBracket.inApproxInterval_stepRat_right_iff`,
  `Papers.arxiv_2512_18036.SBBracket.inApproxInterval_stepRat_right_prev_iff`,
  `Papers.arxiv_2512_18036.SBBracket.inApproxInterval_stepRat_right_mono`,
  `Papers.arxiv_2512_18036.SBBracket.isUniqueBestRationalApprox_stepRat_right`:
  comparison-query range checks, binary-search monotonicity over $z \in [1, x - 1]$, and unique
  denominator minimality of the first in-range traversal step $z \in [1, x]$.
- `Papers.arxiv_2512_18036.realOracle`,
  `Papers.arxiv_2512_18036.runRealExpSearchAux`,
  `Papers.arxiv_2512_18036.runRealExpSearch`,
  `Papers.arxiv_2512_18036.runRealBinSearch`,
  `Papers.arxiv_2512_18036.runApproxRangeBinSearch`,
  `Papers.arxiv_2512_18036.runBestRatApprox`,
  `Papers.arxiv_2512_18036.runBestRatApprox_spec`,
  `Papers.arxiv_2512_18036.runBestRatApprox_unit_spec`,
  `Papers.arxiv_2512_18036.exists_bestRatApprox_pos_real`:
  real comparison oracle, comparison-query exponential search, binary search, range binary search,
  and the Section 3.4 Best Rational Approximation algorithm with termination and unique optimality
  theorems over any Stern–Brocot bracket, $(0, 1)$, and $(0, \infty)$.
- `Papers.arxiv_2512_18036.one_div_mul_den_le_abs_sub`,
  `Papers.arxiv_2512_18036.kwek_mehlhorn_separation`,
  `Papers.arxiv_2512_18036.kwek_mehlhorn_unique_of_dist_lt`,
  `Papers.arxiv_2512_18036.kwek_mehlhorn_unique_of_dist_le`,
  `Papers.arxiv_2512_18036.kwek_mehlhorn_interval_unique`:
  Kwek–Mehlhorn separation $|q_1 - q_2| \ge 1 / (q_1.\mathrm{den} \cdot q_2.\mathrm{den}) \ge
  1 / n^2$ and uniqueness of a fraction with denominator $\le n$ in $[\mu / n^2, (\mu + 1) / n^2]$
  for $n \ge 2$.
- `Papers.arxiv_2512_18036.table3_sqrt2_e1`..`Papers.arxiv_2512_18036.table3_sqrt2_e6`,
  `Papers.arxiv_2512_18036.table3_sqrt5_e1`..`Papers.arxiv_2512_18036.table3_sqrt5_e6`,
  `Papers.arxiv_2512_18036.table3_pi_e1`..`Papers.arxiv_2512_18036.table3_pi_e6`,
  `Papers.arxiv_2512_18036.table3_exp1_e1`..`Papers.arxiv_2512_18036.table3_exp1_e6`:
  certified unique best rational approximations from Section 4, Table 3 for $\sqrt{2}$, $\sqrt{5}$,
  $\pi$, and $e = \exp(1)$ across tolerances $\delta \in \{10^{-1}, \dots, 10^{-6}\}$.

## Source correspondence

- Section 1 (`intro.tex` lines 40–42) and Section 3.4 (`algorithm.tex` lines 453–462):
  `InApproxInterval`, `IsBestRationalApprox`, `IsUniqueBestRationalApprox`,
  `SBBracket.mediantNum_le_num_of_mem_Ioo`, `SBBracket.mediantDen_le_den_of_mem_Ioo`,
  `SBBracket.den_eq_mediantDen_iff_eq_mediantRat`,
  `SBBracket.eq_mediantRat_of_mem_Ioo_of_den_le`,
  `SBBracket.isUniqueBestRationalApprox_mediantRat`,
  `SBBracket.isBestRationalApprox_mediantRat`,
  `SBBracket.inApproxInterval_stepRat_left_iff`,
  `SBBracket.inApproxInterval_stepRat_left_prev_iff`,
  `SBBracket.inApproxInterval_stepRat_left_mono`,
  `SBBracket.isUniqueBestRationalApprox_stepRat_left`,
  `SBBracket.inApproxInterval_stepRat_right_iff`,
  `SBBracket.inApproxInterval_stepRat_right_prev_iff`,
  `SBBracket.inApproxInterval_stepRat_right_mono`,
  `SBBracket.isUniqueBestRationalApprox_stepRat_right`,
  `realOracle`, `runRealExpSearchAux`, `runRealExpSearch`, `runRealBinSearch`,
  `runApproxRangeBinSearch`, `runBestRatApprox`, `SBBracket.existsUnique_bracketing_step`,
  `SBBracket.bracketing_step_le_ceil`, `SBBracket.add_den_le_ceil_inv_two_mul`,
  `runBestRatApprox_spec`, `runBestRatApprox_unit_spec`, `SBBracket.natInterval`,
  `isUniqueBestRationalApprox_natCast`, `exists_bestRatApprox_pos_real`.
- Section 3.5 (`algorithm.tex` lines 465–474):
  `one_div_mul_den_le_abs_sub`, `kwek_mehlhorn_separation`,
  `kwek_mehlhorn_unique_of_dist_lt`, `kwek_mehlhorn_unique_of_dist_le`,
  `kwek_mehlhorn_interval_unique`.
- Section 4, Table 3 (`experiments.tex` lines 107–131):
  `table3_sqrt2_e1`, `table3_sqrt2_e2`, `table3_sqrt2_e3`, `table3_sqrt2_e4`,
  `table3_sqrt2_e5`, `table3_sqrt2_e6`, `table3_sqrt5_e1`, `table3_sqrt5_e2`,
  `table3_sqrt5_e3`, `table3_sqrt5_e4`, `table3_sqrt5_e5`, `table3_sqrt5_e6`,
  `table3_pi_e1`, `table3_pi_e2`, `table3_pi_e3`, `table3_pi_e4`, `table3_pi_e5`,
  `table3_pi_e6`, `table3_exp1_e1`, `table3_exp1_e2`, `table3_exp1_e3`, `table3_exp1_e4`,
  `table3_exp1_e5`, `table3_exp1_e6`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_18036

/-! ### Section 3.4: Best Rational Approximation Specification and Stern–Brocot Optimality -/

/-- A rational number `q : ℚ` lies within the $\delta$-approximation interval $[r - \delta,
r + \delta]$ of a target real number `r : ℝ` when $|(q : \mathbb{R}) - r| \le \delta$. -/
def InApproxInterval (r δ : ℝ) (q : ℚ) : Prop :=
  |(q : ℝ) - r| ≤ δ

/-- Definitional expansion of `InApproxInterval`. -/
theorem inApproxInterval_def (r δ : ℝ) (q : ℚ) :
    InApproxInterval r δ q ↔ |(q : ℝ) - r| ≤ δ :=
  Iff.rfl

/-- Interval-bound characterization of `InApproxInterval r δ q` as
$r - \delta \le q \le r + \delta$. -/
@[simp, grind =]
theorem inApproxInterval_iff {r δ : ℝ} {q : ℚ} :
    InApproxInterval r δ q ↔ r - δ ≤ (q : ℝ) ∧ (q : ℝ) ≤ r + δ := by
  rw [inApproxInterval_def, abs_sub_le_iff]
  constructor <;> intro h <;> constructor <;> linarith

/-- Any inhabited approximation interval $[r - \delta, r + \delta]$ has nonnegative radius
$\delta \ge 0$. -/
theorem InApproxInterval.nonneg {r δ : ℝ} {q : ℚ} (h : InApproxInterval r δ q) : 0 ≤ δ :=
  (abs_nonneg ((q : ℝ) - r)).trans h

/-- Lower endpoint bound $r - \delta \le q$ from `InApproxInterval r δ q`. -/
theorem InApproxInterval.sub_le {r δ : ℝ} {q : ℚ} (h : InApproxInterval r δ q) :
    r - δ ≤ (q : ℝ) :=
  (inApproxInterval_iff.mp h).1

/-- Upper endpoint bound $q \le r + \delta$ from `InApproxInterval r δ q`. -/
theorem InApproxInterval.le_add {r δ : ℝ} {q : ℚ} (h : InApproxInterval r δ q) :
    (q : ℝ) ≤ r + δ :=
  (inApproxInterval_iff.mp h).2

/-- A rational number `q : ℚ` is a best rational approximation to `r : ℝ` within tolerance
`δ : ℝ` if `q ∈ [r - δ, r + δ]` and `q.den ≤ q'.den` for every `q' ∈ [r - δ, r + δ]`. -/
def IsBestRationalApprox (r δ : ℝ) (q : ℚ) : Prop :=
  InApproxInterval r δ q ∧ ∀ q' : ℚ, InApproxInterval r δ q' → q.den ≤ q'.den

/-- Definitional expansion of `IsBestRationalApprox`. -/
theorem isBestRationalApprox_def (r δ : ℝ) (q : ℚ) :
    IsBestRationalApprox r δ q ↔
      InApproxInterval r δ q ∧ ∀ q' : ℚ, InApproxInterval r δ q' → q.den ≤ q'.den :=
  Iff.rfl

/-- Unfolding characterization of `IsBestRationalApprox`. -/
@[simp, grind =]
theorem isBestRationalApprox_iff {r δ : ℝ} {q : ℚ} :
    IsBestRationalApprox r δ q ↔
      InApproxInterval r δ q ∧ ∀ q' : ℚ, InApproxInterval r δ q' → q.den ≤ q'.den :=
  Iff.rfl

/-- A best rational approximation lies in the approximation interval $[r - \delta, r + \delta]$. -/
theorem IsBestRationalApprox.inApproxInterval {r δ : ℝ} {q : ℚ}
    (h : IsBestRationalApprox r δ q) : InApproxInterval r δ q :=
  h.1

/-- A best rational approximation has denominator at most that of any rational in
$[r - \delta, r + \delta]$. -/
theorem IsBestRationalApprox.den_le {r δ : ℝ} {q q' : ℚ}
    (h : IsBestRationalApprox r δ q) (hq' : InApproxInterval r δ q') : q.den ≤ q'.den :=
  h.2 q' hq'

/-- A rational number `q : ℚ` is the unique best rational approximation to `r : ℝ` within tolerance
`δ : ℝ` if it is a best rational approximation and strictly minimizes the denominator among all
other rationals in $[r - \delta, r + \delta]$. -/
def IsUniqueBestRationalApprox (r δ : ℝ) (q : ℚ) : Prop :=
  IsBestRationalApprox r δ q ∧
    ∀ q' : ℚ, InApproxInterval r δ q' → q'.den ≤ q.den → q' = q

/-- Definitional expansion of `IsUniqueBestRationalApprox`. -/
theorem isUniqueBestRationalApprox_def (r δ : ℝ) (q : ℚ) :
    IsUniqueBestRationalApprox r δ q ↔
      IsBestRationalApprox r δ q ∧
        ∀ q' : ℚ, InApproxInterval r δ q' → q'.den ≤ q.den → q' = q :=
  Iff.rfl

/-- Unfolding characterization of `IsUniqueBestRationalApprox`. -/
@[simp, grind =]
theorem isUniqueBestRationalApprox_iff {r δ : ℝ} {q : ℚ} :
    IsUniqueBestRationalApprox r δ q ↔
      IsBestRationalApprox r δ q ∧
        ∀ q' : ℚ, InApproxInterval r δ q' → q'.den ≤ q.den → q' = q :=
  Iff.rfl

/-- A unique best rational approximation is in particular a best rational approximation. -/
theorem IsUniqueBestRationalApprox.isBestRationalApprox {r δ : ℝ} {q : ℚ}
    (h : IsUniqueBestRationalApprox r δ q) : IsBestRationalApprox r δ q :=
  h.1

/-- A unique best rational approximation lies in $[r - \delta, r + \delta]$. -/
theorem IsUniqueBestRationalApprox.inApproxInterval {r δ : ℝ} {q : ℚ}
    (h : IsUniqueBestRationalApprox r δ q) : InApproxInterval r δ q :=
  h.1.1

/-- Any best rational approximation coincides with a unique best rational approximation. -/
theorem IsUniqueBestRationalApprox.eq_of_isBestRationalApprox {r δ : ℝ} {q q' : ℚ}
    (hq : IsUniqueBestRationalApprox r δ q) (hq' : IsBestRationalApprox r δ q') :
    q' = q :=
  hq.2 q' hq'.1 (hq'.2 q hq.1.1)

/-- Strict denominator inequality for any rational `q' ≠ q` in $[r - \delta, r + \delta]$ when `q`
is the unique best rational approximation. -/
theorem IsUniqueBestRationalApprox.den_lt_of_ne {r δ : ℝ} {q q' : ℚ}
    (hq : IsUniqueBestRationalApprox r δ q) (hq' : InApproxInterval r δ q') (hne : q' ≠ q) :
    q.den < q'.den :=
  lt_of_le_of_ne (hq.1.2 q' hq') ( fun hEq ↦ hne (hq.2 q' hq' hEq.symm.le) )

namespace SBBracket

variable (B : SBBracket)

/-- Cauchy–Haros numerator lower bound on a Stern–Brocot bracket: every rational `q` strictly inside
`(B.leftRat, B.rightRat)` has reduced numerator `q.num ≥ B.p + B.p'`. -/
theorem mediantNum_le_num_of_mem_Ioo {q : ℚ} (hl : B.leftRat < q) (hr : q < B.rightRat) :
    ((B.p + B.p' : ℕ) : ℤ) ≤ q.num := by
  rcases Rat.between_iff_pos_barycentric.mp ⟨hl, hr⟩ with ⟨hu, hv⟩
  have hnum := B.areFareyNeighbors.num_eq_barycentric q
  simp only [B.leftRat_num, B.leftRat_den, B.rightRat_num, B.rightRat_den] at hu hv hnum
  have hp : (0 : ℤ) ≤ B.p := Nat.cast_nonneg B.p
  have hp' : (0 : ℤ) ≤ B.p' := Nat.cast_nonneg B.p'
  push_cast
  nlinarith

/-- Cauchy–Haros denominator lower bound on a Stern–Brocot bracket: every rational `q` strictly
inside `(B.leftRat, B.rightRat)` has reduced denominator `q.den ≥ B.q + B.q'`. -/
theorem mediantDen_le_den_of_mem_Ioo {q : ℚ} (hl : B.leftRat < q) (hr : q < B.rightRat) :
    B.q + B.q' ≤ q.den := by
  have h := B.areFareyNeighbors.add_den_le_of_between hl hr
  rwa [B.leftRat_den, B.rightRat_den] at h

/-- Cauchy–Haros mediant uniqueness on a Stern–Brocot bracket: for any rational `q` strictly inside
`(B.leftRat, B.rightRat)`, `q.den = B.q + B.q'` holds if and only if `q = B.mediantRat`. -/
theorem den_eq_mediantDen_iff_eq_mediantRat {q : ℚ} (hl : B.leftRat < q) (hr : q < B.rightRat) :
    q.den = B.q + B.q' ↔ q = B.mediantRat := by
  have h := B.areFareyNeighbors.den_eq_add_den_iff_eq_mediant hl hr
  rwa [B.leftRat_den, B.rightRat_den, ← B.mediantRat_eq_ratMediant] at h

/-- Any rational `q` strictly inside `(B.leftRat, B.rightRat)` with `q.den ≤ B.q + B.q'` equals the
mediant `B.mediantRat`. -/
theorem eq_mediantRat_of_mem_Ioo_of_den_le {q : ℚ} (hl : B.leftRat < q) (hr : q < B.rightRat)
    (hden : q.den ≤ B.q + B.q') : q = B.mediantRat := by
  apply (B.den_eq_mediantDen_iff_eq_mediantRat hl hr).mp
  exact le_antisymm hden (B.mediantDen_le_den_of_mem_Ioo hl hr)

/-- Stern–Brocot Mediant Certificate Theorem: if the $\delta$-neighborhood
$[r - \delta, r + \delta]$ is strictly contained in `(B.leftRat, B.rightRat)` and contains
`B.mediantRat`, then `B.mediantRat` is the unique best rational approximation to `r` within
tolerance `δ`. -/
theorem isUniqueBestRationalApprox_mediantRat {r δ : ℝ}
    (hl : (B.leftRat : ℝ) + δ < r) (hr : r < (B.rightRat : ℝ) - δ)
    (hm : InApproxInterval r δ B.mediantRat) :
    IsUniqueBestRationalApprox r δ B.mediantRat := by
  have hmem : ∀ q' : ℚ, InApproxInterval r δ q' → B.leftRat < q' ∧ q' < B.rightRat := by
    intro q' hq'
    rw [inApproxInterval_iff] at hq'
    have hlt₁ : (B.leftRat : ℝ) < (q' : ℝ) := by linarith
    have hlt₂ : (q' : ℝ) < (B.rightRat : ℝ) := by linarith
    exact ⟨by exact_mod_cast hlt₁, by exact_mod_cast hlt₂⟩
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · intro q' hq'
    rcases hmem q' hq' with ⟨hql, hqr⟩
    rw [B.mediantRat_den]
    exact B.mediantDen_le_den_of_mem_Ioo hql hqr
  · intro q' hq' hden
    rcases hmem q' hq' with ⟨hql, hqr⟩
    rw [B.mediantRat_den] at hden
    exact B.eq_mediantRat_of_mem_Ioo_of_den_le hql hqr hden

/-- If $[r - \delta, r + \delta] \subset (B.\mathrm{leftRat}, B.\mathrm{rightRat})$ and
`B.mediantRat ∈ [r - δ, r + δ]`, then `B.mediantRat` is a best rational approximation to `r` within
tolerance `δ`. -/
theorem isBestRationalApprox_mediantRat {r δ : ℝ}
    (hl : (B.leftRat : ℝ) + δ < r) (hr : r < (B.rightRat : ℝ) - δ)
    (hm : InApproxInterval r δ B.mediantRat) :
    IsBestRationalApprox r δ B.mediantRat :=
  (B.isUniqueBestRationalApprox_mediantRat hl hr hm).isBestRationalApprox

/-- Certificate helper for `IsUniqueBestRationalApprox r δ q` from rational lower and upper bounds
`l < r < u` and a Stern–Brocot bracket `B` with `B.mediantRat = q`. -/
theorem isUniqueBestRationalApprox_of_bounds {r δ l u : ℝ} {q : ℚ}
    (hrl : l < r) (hru : r < u) (hm : B.mediantRat = q)
    (hleft : (B.leftRat : ℝ) + δ ≤ l) (hright : u ≤ (B.rightRat : ℝ) - δ)
    (hlow : (q : ℝ) - δ ≤ l) (hhigh : u ≤ (q : ℝ) + δ) :
    IsUniqueBestRationalApprox r δ q := by
  subst hm
  refine B.isUniqueBestRationalApprox_mediantRat (by linarith) (by linarith) ?_
  rw [inApproxInterval_iff]
  constructor <;> linarith

/-! ### Section 3.4: Comparison-Query Range Checks and Segment Binary Search -/

/-- Left-traversal denominator growth: `B.stepDen .left x = B.q' + x * B.q` is strictly increasing
in the step count `x`. -/
theorem stepDen_left_strictMono : StrictMono (B.stepDen .left) := by
  intro x₁ x₂ hlt
  simp only [stepDen_left]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hlt B.hq) B.q'

/-- Right-traversal denominator growth: `B.stepDen .right x = B.q + x * B.q'` is strictly
increasing in the step count `x`. -/
theorem stepDen_right_strictMono : StrictMono (B.stepDen .right) := by
  intro x₁ x₂ hlt
  simp only [stepDen_right]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hlt B.hq') B.q

/-- Left-traversal range query at step `x`: when `(B.stepRat .left x : ℝ) ≤ r` and `0 ≤ δ`, the
fraction `B.stepRat .left x` lies in $[r - \delta, r + \delta]$ if and only if the single comparison
query `r ≤ (B.stepRat .left x : ℝ) + δ` holds. -/
theorem inApproxInterval_stepRat_left_iff {r δ : ℝ} {x : ℕ}
    (hx : (B.stepRat .left x : ℝ) ≤ r) (hδ : 0 ≤ δ) :
    InApproxInterval r δ (B.stepRat .left x) ↔ r ≤ (B.stepRat .left x : ℝ) + δ := by
  rw [inApproxInterval_iff]
  constructor
  · intro h
    linarith
  · intro h
    constructor <;> linarith

/-- Left-traversal range query at an earlier step `z ≤ x - 1`: when
`r ≤ (B.stepRat .left (x - 1) : ℝ)` and `0 ≤ δ`, the fraction `B.stepRat .left z` lies in
$[r - \delta, r + \delta]$ if and only if `(B.stepRat .left z : ℝ) - δ ≤ r`. -/
theorem inApproxInterval_stepRat_left_prev_iff {r δ : ℝ} {x z : ℕ}
    (hx : r ≤ (B.stepRat .left (x - 1) : ℝ)) (hδ : 0 ≤ δ) (hz : z ≤ x - 1) :
    InApproxInterval r δ (B.stepRat .left z) ↔ (B.stepRat .left z : ℝ) - δ ≤ r := by
  have hle : (B.stepRat .left (x - 1) : ℝ) ≤ (B.stepRat .left z : ℝ) := by
    exact_mod_cast B.stepRat_left_strictAnti.antitone hz
  rw [inApproxInterval_iff]
  constructor
  · intro h
    linarith
  · intro h
    constructor <;> linarith

/-- Monotonicity of `[r - δ, r + δ]` membership along left traversal steps `z₁ ≤ z₂ ≤ x - 1` when
`r ≤ B.stepRat .left (x - 1)`, justifying binary search for the first in-range step `z`. -/
theorem inApproxInterval_stepRat_left_mono {r δ : ℝ} {x z₁ z₂ : ℕ}
    (hx : r ≤ (B.stepRat .left (x - 1) : ℝ)) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ x - 1)
    (h₁ : InApproxInterval r δ (B.stepRat .left z₁)) :
    InApproxInterval r δ (B.stepRat .left z₂) := by
  have hδ : 0 ≤ δ := h₁.nonneg
  rw [B.inApproxInterval_stepRat_left_prev_iff hx hδ (hz₁₂.trans hz₂)] at h₁
  rw [B.inApproxInterval_stepRat_left_prev_iff hx hδ hz₂]
  have hanti : (B.stepRat .left z₂ : ℝ) ≤ (B.stepRat .left z₁ : ℝ) := by
    exact_mod_cast B.stepRat_left_strictAnti.antitone hz₁₂
  linarith

/-- Any rational strictly inside `(B.leftRat, B.stepRat .left z)` has denominator strictly larger
than `(B.stepRat .left z).den`. -/
theorem stepRat_left_den_lt_of_mem_Ioo {z : ℕ} {q : ℚ}
    (hl : B.leftRat < q) (hr : q < B.stepRat .left z) :
    (B.stepRat .left z).den < q.den := by
  have hle := (B.areFareyNeighbors_leftRat_stepRat_left z).add_den_le_of_between hl hr
  rw [B.leftRat_den] at hle
  have hq : 0 < B.q := B.hq
  omega

/-- Auxiliary bracket `(B.leftRat, B.stepRat .left k)` formed after `k` left-traversal exclusions,
whose mediant is `B.stepRat .left (k + 1)`. -/
def leftPrefixBracket (k : ℕ) : SBBracket where
  p := B.p
  q := B.q
  p' := B.stepNum .left k
  q' := B.stepDen .left k
  hq := B.hq
  hq' := B.stepDen_pos .left k
  hdet := by
    simp only [stepNum_left, stepDen_left, Nat.cast_add, Nat.cast_mul]
    linear_combination B.hdet

@[simp, grind =]
theorem leftPrefixBracket_leftRat (k : ℕ) :
    (B.leftPrefixBracket k).leftRat = B.leftRat := by
  simp [leftRat_def, leftPrefixBracket]

@[simp, grind =]
theorem leftPrefixBracket_rightRat (k : ℕ) :
    (B.leftPrefixBracket k).rightRat = B.stepRat .left k := by
  simp [rightRat_def, stepRat_def, leftPrefixBracket]

@[simp, grind =]
theorem leftPrefixBracket_mediantRat (k : ℕ) :
    (B.leftPrefixBracket k).mediantRat = B.stepRat .left (k + 1) := by
  simp only [mediantRat_def, leftPrefixBracket, stepRat_def, stepNum_left, stepDen_left]
  push_cast
  ring_nf

/-- Optimality of the first in-range left-traversal step `z ≥ 1`: if `B.stepRat .left z` lies in
$[r - \delta, r + \delta]$ while the preceding step `z - 1` satisfies
`r < (B.stepRat .left (z - 1) : ℝ) - δ` and the left boundary satisfies `(B.leftRat : ℝ) + δ < r`,
then `B.stepRat .left z` is the unique best rational approximation to `r` within tolerance `δ`. -/
theorem isUniqueBestRationalApprox_stepRat_left {r δ : ℝ} {z : ℕ} (hz : 1 ≤ z)
    (hl : (B.leftRat : ℝ) + δ < r)
    (hprev : r < (B.stepRat .left (z - 1) : ℝ) - δ)
    (hin : InApproxInterval r δ (B.stepRat .left z)) :
    IsUniqueBestRationalApprox r δ (B.stepRat .left z) := by
  have hz_eq : z - 1 + 1 = z := Nat.sub_add_cancel hz
  have hmed : (B.leftPrefixBracket (z - 1)).mediantRat = B.stepRat .left z := by
    rw [B.leftPrefixBracket_mediantRat (z - 1), hz_eq]
  rw [← B.leftPrefixBracket_leftRat (z - 1)] at hl
  rw [← B.leftPrefixBracket_rightRat (z - 1)] at hprev
  rw [← hmed] at hin ⊢
  exact (B.leftPrefixBracket (z - 1)).isUniqueBestRationalApprox_mediantRat hl hprev hin

/-- Right-traversal range query at step `x`: when `r ≤ (B.stepRat .right x : ℝ)` and `0 ≤ δ`, the
fraction `B.stepRat .right x` lies in $[r - \delta, r + \delta]$ if and only if the single
comparison query `(B.stepRat .right x : ℝ) - δ ≤ r` holds. -/
theorem inApproxInterval_stepRat_right_iff {r δ : ℝ} {x : ℕ}
    (hx : r ≤ (B.stepRat .right x : ℝ)) (hδ : 0 ≤ δ) :
    InApproxInterval r δ (B.stepRat .right x) ↔ (B.stepRat .right x : ℝ) - δ ≤ r := by
  rw [inApproxInterval_iff]
  constructor
  · intro h
    linarith
  · intro h
    constructor <;> linarith

/-- Right-traversal range query at an earlier step `z ≤ x - 1`: when
`(B.stepRat .right (x - 1) : ℝ) ≤ r` and `0 ≤ δ`, the fraction `B.stepRat .right z` lies in
$[r - \delta, r + \delta]$ if and only if `r ≤ (B.stepRat .right z : ℝ) + δ`. -/
theorem inApproxInterval_stepRat_right_prev_iff {r δ : ℝ} {x z : ℕ}
    (hx : (B.stepRat .right (x - 1) : ℝ) ≤ r) (hδ : 0 ≤ δ) (hz : z ≤ x - 1) :
    InApproxInterval r δ (B.stepRat .right z) ↔ r ≤ (B.stepRat .right z : ℝ) + δ := by
  have hle : (B.stepRat .right z : ℝ) ≤ (B.stepRat .right (x - 1) : ℝ) := by
    exact_mod_cast B.stepRat_right_strictMono.monotone hz
  rw [inApproxInterval_iff]
  constructor
  · intro h
    linarith
  · intro h
    constructor <;> linarith

/-- Monotonicity of `[r - δ, r + δ]` membership along right traversal steps `z₁ ≤ z₂ ≤ x - 1` when
`B.stepRat .right (x - 1) ≤ r`, justifying binary search for the first in-range step `z`. -/
theorem inApproxInterval_stepRat_right_mono {r δ : ℝ} {x z₁ z₂ : ℕ}
    (hx : (B.stepRat .right (x - 1) : ℝ) ≤ r) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ x - 1)
    (h₁ : InApproxInterval r δ (B.stepRat .right z₁)) :
    InApproxInterval r δ (B.stepRat .right z₂) := by
  have hδ : 0 ≤ δ := h₁.nonneg
  rw [B.inApproxInterval_stepRat_right_prev_iff hx hδ (hz₁₂.trans hz₂)] at h₁
  rw [B.inApproxInterval_stepRat_right_prev_iff hx hδ hz₂]
  have hmono : (B.stepRat .right z₁ : ℝ) ≤ (B.stepRat .right z₂ : ℝ) := by
    exact_mod_cast B.stepRat_right_strictMono.monotone hz₁₂
  linarith

/-- Any rational strictly inside `(B.stepRat .right z, B.rightRat)` has denominator strictly larger
than `(B.stepRat .right z).den`. -/
theorem stepRat_right_den_lt_of_mem_Ioo {z : ℕ} {q : ℚ}
    (hl : B.stepRat .right z < q) (hr : q < B.rightRat) :
    (B.stepRat .right z).den < q.den := by
  have hle := (B.areFareyNeighbors_stepRat_right_rightRat z).add_den_le_of_between hl hr
  rw [B.rightRat_den] at hle
  have hq' : 0 < B.q' := B.hq'
  omega

/-- Auxiliary bracket `(B.stepRat .right k, B.rightRat)` formed after `k` right-traversal
exclusions, whose mediant is `B.stepRat .right (k + 1)`. -/
def rightPrefixBracket (k : ℕ) : SBBracket where
  p := B.stepNum .right k
  q := B.stepDen .right k
  p' := B.p'
  q' := B.q'
  hq := B.stepDen_pos .right k
  hq' := B.hq'
  hdet := by
    simp only [stepNum_right, stepDen_right, Nat.cast_add, Nat.cast_mul]
    linear_combination B.hdet

@[simp, grind =]
theorem rightPrefixBracket_leftRat (k : ℕ) :
    (B.rightPrefixBracket k).leftRat = B.stepRat .right k := by
  simp [leftRat_def, stepRat_def, rightPrefixBracket]

@[simp, grind =]
theorem rightPrefixBracket_rightRat (k : ℕ) :
    (B.rightPrefixBracket k).rightRat = B.rightRat := by
  simp [rightRat_def, rightPrefixBracket]

@[simp, grind =]
theorem rightPrefixBracket_mediantRat (k : ℕ) :
    (B.rightPrefixBracket k).mediantRat = B.stepRat .right (k + 1) := by
  simp only [mediantRat_def, rightPrefixBracket, stepRat_def, stepNum_right, stepDen_right]
  push_cast
  ring_nf

/-- Optimality of the first in-range right-traversal step `z ≥ 1`: if `B.stepRat .right z` lies in
$[r - \delta, r + \delta]$ while the preceding step `z - 1` satisfies
`(B.stepRat .right (z - 1) : ℝ) + δ < r` and the right boundary satisfies
`r < (B.rightRat : ℝ) - δ`, then `B.stepRat .right z` is the unique best rational approximation to
`r` within tolerance `δ`. -/
theorem isUniqueBestRationalApprox_stepRat_right {r δ : ℝ} {z : ℕ} (hz : 1 ≤ z)
    (hprev : (B.stepRat .right (z - 1) : ℝ) + δ < r)
    (hr : r < (B.rightRat : ℝ) - δ)
    (hin : InApproxInterval r δ (B.stepRat .right z)) :
    IsUniqueBestRationalApprox r δ (B.stepRat .right z) := by
  have hz_eq : z - 1 + 1 = z := Nat.sub_add_cancel hz
  have hmed : (B.rightPrefixBracket (z - 1)).mediantRat = B.stepRat .right z := by
    rw [B.rightPrefixBracket_mediantRat (z - 1), hz_eq]
  rw [← B.rightPrefixBracket_leftRat (z - 1)] at hprev
  rw [← B.rightPrefixBracket_rightRat (z - 1)] at hr
  rw [← hmed] at hin ⊢
  exact (B.rightPrefixBracket (z - 1)).isUniqueBestRationalApprox_mediantRat hprev hr hin

end SBBracket

/-! ### Section 3.5: Kwek–Mehlhorn Algorithm Separation and Interval Uniqueness -/

/-- Any two distinct rationals `q₁ ≠ q₂` are separated by at least the reciprocal of the product of
their denominators: `1 / (q₁.den * q₂.den) ≤ |q₁ - q₂|`. -/
theorem one_div_mul_den_le_abs_sub {q₁ q₂ : ℚ} (hne : q₁ ≠ q₂) :
    (1 : ℚ) / ((q₁.den : ℚ) * (q₂.den : ℚ)) ≤ |q₁ - q₂| := by
  have hd₁ : (0 : ℚ) < q₁.den := Nat.cast_pos.mpr q₁.den_pos
  have hd₂ : (0 : ℚ) < q₂.den := Nat.cast_pos.mpr q₂.den_pos
  have hd₁₂ : (0 : ℚ) < (q₁.den : ℚ) * (q₂.den : ℚ) := mul_pos hd₁ hd₂
  have hsub : q₁ - q₂ =
      ((q₁.num * (q₂.den : ℤ) - q₂.num * (q₁.den : ℤ) : ℤ) : ℚ) /
        ((q₁.den : ℚ) * (q₂.den : ℚ)) := by
    conv_lhs => rw [← q₁.num_div_den, ← q₂.num_div_den]
    rw [div_sub_div _ _ hd₁.ne' hd₂.ne']
    push_cast
    ring
  have hnum_ne : q₁.num * (q₂.den : ℤ) - q₂.num * (q₁.den : ℤ) ≠ 0 := by
    intro hzero
    apply hne
    have hzeroQ : ((q₁.num * (q₂.den : ℤ) - q₂.num * (q₁.den : ℤ) : ℤ) : ℚ) = 0 := by
      exact_mod_cast hzero
    have hdiff : q₁ - q₂ = 0 := by
      rw [hsub, hzeroQ, zero_div]
    linarith
  have hnum_abs : (1 : ℤ) ≤ |q₁.num * (q₂.den : ℤ) - q₂.num * (q₁.den : ℤ)| :=
    Int.one_le_abs hnum_ne
  have hnum_absQ : (1 : ℚ) ≤ |((q₁.num * (q₂.den : ℤ) - q₂.num * (q₁.den : ℤ) : ℤ) : ℚ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hnum_abs
  rw [hsub, abs_div, abs_of_pos hd₁₂]
  exact div_le_div_of_nonneg_right hnum_absQ hd₁₂.le

/-- Kwek–Mehlhorn distinct-fraction separation inequality: for any two distinct rationals
`q₁ ≠ q₂` with `q₁.den ≤ n` and `q₂.den ≤ n`,
`1 / n^2 ≤ 1 / (q₁.den * q₂.den)` and `1 / n^2 ≤ |q₁ - q₂|`. -/
theorem kwek_mehlhorn_separation {q₁ q₂ : ℚ} {n : ℕ} (hne : q₁ ≠ q₂)
    (h₁ : q₁.den ≤ n) (h₂ : q₂.den ≤ n) :
    (1 : ℚ) / ((n : ℚ) ^ 2) ≤ (1 : ℚ) / ((q₁.den : ℚ) * (q₂.den : ℚ)) ∧
      (1 : ℚ) / ((n : ℚ) ^ 2) ≤ |q₁ - q₂| := by
  have hd₁ : (0 : ℚ) < q₁.den := Nat.cast_pos.mpr q₁.den_pos
  have hd₂ : (0 : ℚ) < q₂.den := Nat.cast_pos.mpr q₂.den_pos
  have hle₁ : (q₁.den : ℚ) ≤ n := Nat.cast_le.mpr h₁
  have hle₂ : (q₂.den : ℚ) ≤ n := Nat.cast_le.mpr h₂
  have hmul : (q₁.den : ℚ) * (q₂.den : ℚ) ≤ (n : ℚ) ^ 2 := by
    rw [sq]
    exact mul_le_mul hle₁ hle₂ hd₂.le ( hd₁.le.trans hle₁ )
  have hdiv : (1 : ℚ) / ((n : ℚ) ^ 2) ≤ (1 : ℚ) / ((q₁.den : ℚ) * (q₂.den : ℚ)) :=
    one_div_le_one_div_of_le (mul_pos hd₁ hd₂) hmul
  exact ⟨hdiv, hdiv.trans (one_div_mul_den_le_abs_sub hne)⟩

/-- Any two rationals `q₁, q₂` with denominators at most `n` at distance strictly less than
`1 / n^2` are equal. -/
theorem kwek_mehlhorn_unique_of_dist_lt {q₁ q₂ : ℚ} {n : ℕ}
    (h₁ : q₁.den ≤ n) (h₂ : q₂.den ≤ n) (hdist : |q₁ - q₂| < (1 : ℚ) / ((n : ℚ) ^ 2)) :
    q₁ = q₂ := by
  by_contra hne
  have hsep := (kwek_mehlhorn_separation hne h₁ h₂).2
  linarith

/-- For `n ≥ 2`, any two rationals `q₁, q₂` with denominators at most `n` at distance at most
`1 / n^2` are equal (since equality `q₁.den * q₂.den = n^2` forces `q₁.den = q₂.den = n`, where
distinct fractions differ by at least `1 / n > 1 / n^2`). -/
theorem kwek_mehlhorn_unique_of_dist_le {q₁ q₂ : ℚ} {n : ℕ} (hn : 2 ≤ n)
    (h₁ : q₁.den ≤ n) (h₂ : q₂.den ≤ n) (hdist : |q₁ - q₂| ≤ (1 : ℚ) / ((n : ℚ) ^ 2)) :
    q₁ = q₂ := by
  by_contra hne
  rcases kwek_mehlhorn_separation hne h₁ h₂ with ⟨hdiv, hsep⟩
  have hmid : (1 : ℚ) / ((q₁.den : ℚ) * (q₂.den : ℚ)) ≤ |q₁ - q₂| :=
    one_div_mul_den_le_abs_sub hne
  have hdiv_eq : (1 : ℚ) / ((q₁.den : ℚ) * (q₂.den : ℚ)) = (1 : ℚ) / ((n : ℚ) ^ 2) := by
    linarith
  have hn_pos : (0 : ℚ) < n := by positivity
  have hmulQ : (q₁.den : ℚ) * (q₂.den : ℚ) = (n : ℚ) ^ 2 := by
    rw [one_div, one_div] at hdiv_eq
    exact inv_inj.mp hdiv_eq
  have hmulN : q₁.den * q₂.den = n * n := by
    rw [sq] at hmulQ
    exact_mod_cast hmulQ
  have hden₁ : q₁.den = n := by nlinarith
  have hden₂ : q₂.den = n := by nlinarith
  have hsub : q₁ - q₂ = ((q₁.num - q₂.num : ℤ) : ℚ) / (n : ℚ) := by
    conv_lhs => rw [← q₁.num_div_den, ← q₂.num_div_den]
    rw [hden₁, hden₂, ← sub_div]
    push_cast
    rfl
  have hnum_ne : q₁.num - q₂.num ≠ 0 := by
    intro hzero
    apply hne
    have hzeroQ : ((q₁.num - q₂.num : ℤ) : ℚ) = 0 := by exact_mod_cast hzero
    have hdiff : q₁ - q₂ = 0 := by rw [hsub, hzeroQ, zero_div]
    linarith
  have hnum_abs : (1 : ℚ) ≤ |((q₁.num - q₂.num : ℤ) : ℚ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hnum_ne
  have hge_one_div_n : (1 : ℚ) / (n : ℚ) ≤ |q₁ - q₂| := by
    rw [hsub, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right hnum_abs hn_pos.le
  have hlt_one_div_n : (1 : ℚ) / ((n : ℚ) ^ 2) < (1 : ℚ) / (n : ℚ) := by
    have hn_gt_one : (1 : ℚ) < n := by exact_mod_cast hn
    have hn_lt_n2 : (n : ℚ) < (n : ℚ) ^ 2 := by nlinarith
    exact one_div_lt_one_div_of_lt hn_pos hn_lt_n2
  linarith

/-- Kwek–Mehlhorn Closed-Interval Uniqueness Theorem: for every `n ≥ 2` and `μ : ℤ`, the closed
interval $[\mu / n^2, (\mu + 1) / n^2]$ of length $1 / n^2$ contains at most one rational number
with denominator at most $n$. -/
theorem kwek_mehlhorn_interval_unique {n : ℕ} {μ : ℤ} {q₁ q₂ : ℚ} (hn : 2 ≤ n)
    (h₁ : q₁.den ≤ n) (h₂ : q₂.den ≤ n)
    (hq₁ : (μ : ℚ) / ((n : ℚ) ^ 2) ≤ q₁ ∧ q₁ ≤ ((μ : ℚ) + 1) / ((n : ℚ) ^ 2))
    (hq₂ : (μ : ℚ) / ((n : ℚ) ^ 2) ≤ q₂ ∧ q₂ ≤ ((μ : ℚ) + 1) / ((n : ℚ) ^ 2)) :
    q₁ = q₂ := by
  apply kwek_mehlhorn_unique_of_dist_le hn h₁ h₂
  rw [abs_sub_le_iff]
  have hwidth : ((μ : ℚ) + 1) / ((n : ℚ) ^ 2) - (μ : ℚ) / ((n : ℚ) ^ 2) =
      (1 : ℚ) / ((n : ℚ) ^ 2) := by
    ring
  constructor <;> linarith

/-! ### Section 4, Table 3: Certified Best Rational Approximations -/

/-- Rational lower bound $1.41421356 < \sqrt{2}$ with $10^{-8}$ precision. -/
theorem sqrt_two_gt_d8 : (141421356 : ℝ) / 100000000 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- Rational upper bound $\sqrt{2} < 1.41421357$ with $10^{-8}$ precision. -/
theorem sqrt_two_lt_d8 : Real.sqrt 2 < (141421357 : ℝ) / 100000000 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Rational lower bound $2.23606797 < \sqrt{5}$ with $10^{-8}$ precision. -/
theorem sqrt_five_gt_d8 : (223606797 : ℝ) / 100000000 < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- Rational upper bound $\sqrt{5} < 2.23606798$ with $10^{-8}$ precision. -/
theorem sqrt_five_lt_d8 : Real.sqrt 5 < (223606798 : ℝ) / 100000000 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Certified unique best rational approximation to $\sqrt{2}$ for $\delta = 10^{-1}$: $3 / 2$
(certified by the Stern–Brocot bracket $(1/1, 2/1)$). -/
theorem table3_sqrt2_e1 :
    IsUniqueBestRationalApprox (Real.sqrt 2) (1 / 10) (3 / 2) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨1, 1, 2, 1, by decide, by decide, by decide⟩ sqrt_two_gt_d8 sqrt_two_lt_d8
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\sqrt{2}$ for $\delta = 10^{-2}$: $17 / 12$
(certified by the Stern–Brocot bracket $(7/5, 10/7)$). -/
theorem table3_sqrt2_e2 :
    IsUniqueBestRationalApprox (Real.sqrt 2) (1 / 10 ^ 2) (17 / 12) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨7, 5, 10, 7, by decide, by decide, by decide⟩ sqrt_two_gt_d8 sqrt_two_lt_d8
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\sqrt{2}$ for $\delta = 10^{-3}$: $41 / 29$
(certified by the Stern–Brocot bracket $(24/17, 17/12)$). -/
theorem table3_sqrt2_e3 :
    IsUniqueBestRationalApprox (Real.sqrt 2) (1 / 10 ^ 3) (41 / 29) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨24, 17, 17, 12, by decide, by decide, by decide⟩ sqrt_two_gt_d8 sqrt_two_lt_d8
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\sqrt{2}$ for $\delta = 10^{-4}$: $99 / 70$
(certified by the Stern–Brocot bracket $(41/29, 58/41)$). -/
theorem table3_sqrt2_e4 :
    IsUniqueBestRationalApprox (Real.sqrt 2) (1 / 10 ^ 4) (99 / 70) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨41, 29, 58, 41, by decide, by decide, by decide⟩ sqrt_two_gt_d8 sqrt_two_lt_d8
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\sqrt{2}$ for $\delta = 10^{-5}$: $577 / 408$
(certified by the Stern–Brocot bracket $(239/169, 338/239)$). -/
theorem table3_sqrt2_e5 :
    IsUniqueBestRationalApprox (Real.sqrt 2) (1 / 10 ^ 5) (577 / 408) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨239, 169, 338, 239, by decide, by decide, by decide⟩ sqrt_two_gt_d8 sqrt_two_lt_d8
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\sqrt{2}$ for $\delta = 10^{-6}$: $1393 / 985$
(certified by the Stern–Brocot bracket $(816/577, 577/408)$). -/
theorem table3_sqrt2_e6 :
    IsUniqueBestRationalApprox (Real.sqrt 2) (1 / 10 ^ 6) (1393 / 985) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨816, 577, 577, 408, by decide, by decide, by decide⟩ sqrt_two_gt_d8 sqrt_two_lt_d8
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\sqrt{5}$ for $\delta = 10^{-1}$: $7 / 3$
(certified by the Stern–Brocot bracket $(2/1, 5/2)$). -/
theorem table3_sqrt5_e1 :
    IsUniqueBestRationalApprox (Real.sqrt 5) (1 / 10) (7 / 3) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨2, 1, 5, 2, by decide, by decide, by decide⟩ sqrt_five_gt_d8 sqrt_five_lt_d8
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\sqrt{5}$ for $\delta = 10^{-2}$: $29 / 13$
(certified by the Stern–Brocot bracket $(20/9, 9/4)$). -/
theorem table3_sqrt5_e2 :
    IsUniqueBestRationalApprox (Real.sqrt 5) (1 / 10 ^ 2) (29 / 13) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨20, 9, 9, 4, by decide, by decide, by decide⟩ sqrt_five_gt_d8 sqrt_five_lt_d8
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\sqrt{5}$ for $\delta = 10^{-3}$: $38 / 17$
(certified by the Stern–Brocot bracket $(29/13, 9/4)$). -/
theorem table3_sqrt5_e3 :
    IsUniqueBestRationalApprox (Real.sqrt 5) (1 / 10 ^ 3) (38 / 17) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨29, 13, 9, 4, by decide, by decide, by decide⟩ sqrt_five_gt_d8 sqrt_five_lt_d8
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\sqrt{5}$ for $\delta = 10^{-4}$: $161 / 72$
(certified by the Stern–Brocot bracket $(38/17, 123/55)$). -/
theorem table3_sqrt5_e4 :
    IsUniqueBestRationalApprox (Real.sqrt 5) (1 / 10 ^ 4) (161 / 72) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨38, 17, 123, 55, by decide, by decide, by decide⟩ sqrt_five_gt_d8 sqrt_five_lt_d8
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\sqrt{5}$ for $\delta = 10^{-5}$: $682 / 305$
(certified by the Stern–Brocot bracket $(521/233, 161/72)$). -/
theorem table3_sqrt5_e5 :
    IsUniqueBestRationalApprox (Real.sqrt 5) (1 / 10 ^ 5) (682 / 305) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨521, 233, 161, 72, by decide, by decide, by decide⟩ sqrt_five_gt_d8 sqrt_five_lt_d8
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\sqrt{5}$ for $\delta = 10^{-6}$: $2207 / 987$
(certified by the Stern–Brocot bracket $(682/305, 1525/682)$). -/
theorem table3_sqrt5_e6 :
    IsUniqueBestRationalApprox (Real.sqrt 5) (1 / 10 ^ 6) (2207 / 987) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨682, 305, 1525, 682, by decide, by decide, by decide⟩ sqrt_five_gt_d8 sqrt_five_lt_d8
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\pi$ for $\delta = 10^{-1}$: $16 / 5$
(certified by the Stern–Brocot bracket $(3/1, 13/4)$). -/
theorem table3_pi_e1 :
    IsUniqueBestRationalApprox Real.pi (1 / 10) (16 / 5) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨3, 1, 13, 4, by decide, by decide, by decide⟩ Real.pi_gt_d6 Real.pi_lt_d6
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\pi$ for $\delta = 10^{-2}$: $22 / 7$
(certified by the Stern–Brocot bracket $(3/1, 19/6)$). -/
theorem table3_pi_e2 :
    IsUniqueBestRationalApprox Real.pi (1 / 10 ^ 2) (22 / 7) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨3, 1, 19, 6, by decide, by decide, by decide⟩ Real.pi_gt_d6 Real.pi_lt_d6
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\pi$ for $\delta = 10^{-3}$: $201 / 64$
(certified by the Stern–Brocot bracket $(179/57, 22/7)$). -/
theorem table3_pi_e3 :
    IsUniqueBestRationalApprox Real.pi (1 / 10 ^ 3) (201 / 64) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨179, 57, 22, 7, by decide, by decide, by decide⟩ Real.pi_gt_d6 Real.pi_lt_d6
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\pi$ for $\delta = 10^{-4}$: $333 / 106$
(certified by the Stern–Brocot bracket $(311/99, 22/7)$). -/
theorem table3_pi_e4 :
    IsUniqueBestRationalApprox Real.pi (1 / 10 ^ 4) (333 / 106) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨311, 99, 22, 7, by decide, by decide, by decide⟩ Real.pi_gt_d6 Real.pi_lt_d6
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\pi$ for $\delta = 10^{-5}$: $355 / 113$
(certified by the Stern–Brocot bracket $(333/106, 22/7)$). -/
theorem table3_pi_e5 :
    IsUniqueBestRationalApprox Real.pi (1 / 10 ^ 5) (355 / 113) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨333, 106, 22, 7, by decide, by decide, by decide⟩ Real.pi_gt_d6 Real.pi_lt_d6
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $\pi$ for $\delta = 10^{-6}$: $355 / 113$
(certified by the Stern–Brocot bracket $(333/106, 22/7)$). -/
theorem table3_pi_e6 :
    IsUniqueBestRationalApprox Real.pi (1 / 10 ^ 6) (355 / 113) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨333, 106, 22, 7, by decide, by decide, by decide⟩ Real.pi_gt_d6 Real.pi_lt_d6
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $e = \exp(1)$ for $\delta = 10^{-1}$: $8 / 3$
(certified by the Stern–Brocot bracket $(5/2, 3/1)$). -/
theorem table3_exp1_e1 :
    IsUniqueBestRationalApprox (Real.exp 1) (1 / 10) (8 / 3) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨5, 2, 3, 1, by decide, by decide, by decide⟩ Real.exp_one_gt_d9 Real.exp_one_lt_d9
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $e = \exp(1)$ for $\delta = 10^{-2}$: $19 / 7$
(certified by the Stern–Brocot bracket $(8/3, 11/4)$). -/
theorem table3_exp1_e2 :
    IsUniqueBestRationalApprox (Real.exp 1) (1 / 10 ^ 2) (19 / 7) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨8, 3, 11, 4, by decide, by decide, by decide⟩ Real.exp_one_gt_d9 Real.exp_one_lt_d9
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $e = \exp(1)$ for $\delta = 10^{-3}$: $87 / 32$
(certified by the Stern–Brocot bracket $(19/7, 68/25)$). -/
theorem table3_exp1_e3 :
    IsUniqueBestRationalApprox (Real.exp 1) (1 / 10 ^ 3) (87 / 32) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨19, 7, 68, 25, by decide, by decide, by decide⟩ Real.exp_one_gt_d9 Real.exp_one_lt_d9
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $e = \exp(1)$ for $\delta = 10^{-4}$: $193 / 71$
(certified by the Stern–Brocot bracket $(106/39, 87/32)$). -/
theorem table3_exp1_e4 :
    IsUniqueBestRationalApprox (Real.exp 1) (1 / 10 ^ 4) (193 / 71) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨106, 39, 87, 32, by decide, by decide, by decide⟩ Real.exp_one_gt_d9 Real.exp_one_lt_d9
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $e = \exp(1)$ for $\delta = 10^{-5}$:
$1071 / 394$ (certified by the Stern–Brocot bracket $(878/323, 193/71)$). -/
theorem table3_exp1_e5 :
    IsUniqueBestRationalApprox (Real.exp 1) (1 / 10 ^ 5) (1071 / 394) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨878, 323, 193, 71, by decide, by decide, by decide⟩ Real.exp_one_gt_d9 Real.exp_one_lt_d9
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-- Certified unique best rational approximation to $e = \exp(1)$ for $\delta = 10^{-6}$:
$2721 / 1001$ (certified by the Stern–Brocot bracket $(1264/465, 1457/536)$). -/
theorem table3_exp1_e6 :
    IsUniqueBestRationalApprox (Real.exp 1) (1 / 10 ^ 6) (2721 / 1001) := by
  refine SBBracket.isUniqueBestRationalApprox_of_bounds
    ⟨1264, 465, 1457, 536, by decide, by decide, by decide⟩ Real.exp_one_gt_d9 Real.exp_one_lt_d9
    ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def]

/-! ### Section 3.4: Oracle-Based Best Rational Approximation Algorithm -/

/-- Comparison oracle for an unknown target real number `r : ℝ`, returning `compare x r`. -/
noncomputable def realOracle (r : ℝ) : ℝ → Ordering := fun x ↦ compare x r

/-- Definitional formula for `realOracle`. -/
theorem realOracle_def (r : ℝ) : realOracle r = fun x ↦ compare x r := by rfl

/-- Applying `realOracle r` at `x : ℝ` yields `compare x r`. -/
theorem realOracle_apply (r x : ℝ) : realOracle r x = compare x r := by rfl

/-- `realOracle r x = .lt` if and only if `x < r`. -/
@[simp, grind =] theorem realOracle_lt_iff (r x : ℝ) : realOracle r x = .lt ↔ x < r := by
  rw [realOracle_apply, compare_lt_iff_lt]

/-- `realOracle r x = .eq` if and only if `x = r`. -/
@[simp, grind =] theorem realOracle_eq_iff (r x : ℝ) : realOracle r x = .eq ↔ x = r := by
  rw [realOracle_apply, compare_eq_iff_eq]

/-- `realOracle r x = .gt` if and only if `r < x`. -/
@[simp, grind =] theorem realOracle_gt_iff (r x : ℝ) : realOracle r x = .gt ↔ r < x := by
  rw [realOracle_apply, compare_gt_iff_gt]

/-- Boolean oracle test checking whether `o : Ordering` has reached or passed the target along
direction `D` (`o ≠ .gt` for left traversal, `o ≠ .lt` for right traversal). -/
def Direction.passed (D : Direction) (o : Ordering) : Bool :=
  match D with | .left => o != Ordering.gt | .right => o != Ordering.lt

/-- Definitional formula for `Direction.passed`. -/
theorem Direction.passed_def (D : Direction) (o : Ordering) :
    D.passed o = match D with | .left => o != Ordering.gt | .right => o != Ordering.lt := by rfl

/-- Shifted query point `(B.stepRat .left m : ℝ) - δ` (left) or `(B.stepRat .right m : ℝ) + δ`
(right) for earlier-step range checks. -/
def SBBracket.prevRangePoint (B : SBBracket) (D : Direction) (δ : ℝ) (m : ℕ) : ℝ :=
  match D with | .left => (B.stepRat .left m : ℝ) - δ | .right => (B.stepRat .right m : ℝ) + δ

/-- Definitional formula for `SBBracket.prevRangePoint`. -/
theorem SBBracket.prevRangePoint_def (B : SBBracket) (D : Direction) (δ : ℝ) (m : ℕ) :
    B.prevRangePoint D δ m = match D with
      | .left => (B.stepRat .left m : ℝ) - δ | .right => (B.stepRat .right m : ℝ) + δ := by rfl

/-- Shifted query point `(B.stepRat .left x : ℝ) + δ` (left) or `(B.stepRat .right x : ℝ) - δ`
(right) for terminal-step range checks. -/
def SBBracket.currRangePoint (B : SBBracket) (D : Direction) (δ : ℝ) (x : ℕ) : ℝ :=
  match D with | .left => (B.stepRat .left x : ℝ) + δ | .right => (B.stepRat .right x : ℝ) - δ

/-- Definitional formula for `SBBracket.currRangePoint`. -/
theorem SBBracket.currRangePoint_def (B : SBBracket) (D : Direction) (δ : ℝ) (x : ℕ) :
    B.currRangePoint D δ x = match D with
      | .left => (B.stepRat .left x : ℝ) + δ | .right => (B.stepRat .right x : ℝ) - δ := by rfl

/-- Auxiliary comparison-query exponential search along `B.stepRat D (2 ^ i - 1)` starting at
exponent `i` with bounded fuel, returning `some (k, queries)`. -/
def runRealExpSearchAux (cmp : ℝ → Ordering) (B : SBBracket) (D : Direction) (i : ℕ) :
    ℕ → Option (ℕ × ℕ)
  | 0 => none
  | fuel + 1 =>
    if D.passed (cmp (B.stepRat D (2 ^ i - 1) : ℝ)) then some (i, 1)
    else match runRealExpSearchAux cmp B D (i + 1) fuel with
      | none => none | some (k, q) => some (k, q + 1)

/-- Definitional expansion of `runRealExpSearchAux`. -/
theorem runRealExpSearchAux_def (cmp : ℝ → Ordering) (B : SBBracket) (D : Direction)
    (i fuel : ℕ) :
    runRealExpSearchAux cmp B D i fuel = match fuel with
      | 0 => none
      | fuel' + 1 =>
        if D.passed (cmp (B.stepRat D (2 ^ i - 1) : ℝ)) then some (i, 1)
        else match runRealExpSearchAux cmp B D (i + 1) fuel' with
          | none => none | some (k, q) => some (k, q + 1) := by cases fuel <;> rfl

/-- Comparison-query exponential search along `B.stepRat D` starting at exponent `i = 1`. -/
def runRealExpSearch (cmp : ℝ → Ordering) (B : SBBracket) (D : Direction) (fuel : ℕ) :
    Option (ℕ × ℕ) := runRealExpSearchAux cmp B D 1 fuel

/-- Definitional formula for `runRealExpSearch`. -/
theorem runRealExpSearch_def (cmp : ℝ → Ordering) (B : SBBracket) (D : Direction) (fuel : ℕ) :
    runRealExpSearch cmp B D fuel = runRealExpSearchAux cmp B D 1 fuel := by rfl

/-- Generic comparison-query binary search over `(lo, hi]` for the smallest `z ∈ (lo, hi]`
satisfying a Boolean predicate `p : ℕ → Bool`, returning `(z, queries)`. -/
def binSearchBool (p : ℕ → Bool) (lo hi : ℕ) : ℕ → ℕ × ℕ
  | 0 => (hi, 0)
  | fuel + 1 =>
    if hi ≤ lo + 1 then (hi, 0)
    else
      let mid := (lo + hi) / 2
      let res := if p mid then binSearchBool p lo mid fuel else binSearchBool p mid hi fuel
      (res.1, res.2 + 1)

/-- Definitional expansion of `binSearchBool`. -/
theorem binSearchBool_def (p : ℕ → Bool) (lo hi fuel : ℕ) :
    binSearchBool p lo hi fuel = match fuel with
      | 0 => (hi, 0)
      | fuel' + 1 =>
        if hi ≤ lo + 1 then (hi, 0)
        else
          let mid := (lo + hi) / 2
          let res := if p mid then binSearchBool p lo mid fuel' else binSearchBool p mid hi fuel'
          (res.1, res.2 + 1) := by cases fuel <;> rfl

/-- Comparison-query binary search over `(lo, hi]` for the smallest `x ∈ (lo, hi]` at which
`B.stepRat D x` reaches or passes the target under oracle `cmp`, returning `(x, queries)`. -/
def runRealBinSearch (cmp : ℝ → Ordering) (B : SBBracket) (D : Direction) (lo hi : ℕ) :
    ℕ → ℕ × ℕ :=
  binSearchBool (fun m ↦ D.passed (cmp (B.stepRat D m : ℝ))) lo hi

/-- Definitional formula for `runRealBinSearch`. -/
theorem runRealBinSearch_def (cmp : ℝ → Ordering) (B : SBBracket) (D : Direction)
    (lo hi fuel : ℕ) :
    runRealBinSearch cmp B D lo hi fuel =
      binSearchBool (fun m ↦ D.passed (cmp (B.stepRat D m : ℝ))) lo hi fuel := by rfl

/-- Comparison-query binary search over `(lo, hi]` for the smallest traversal step `z ∈ (lo, hi]`
whose fraction `B.stepRat D z` lies in `[r - δ, r + δ]`, querying only
`cmp ((B.stepRat .left mid : ℝ) - δ)` or `cmp ((B.stepRat .right mid : ℝ) + δ)`. -/
def runApproxRangeBinSearch (cmp : ℝ → Ordering) (δ : ℝ) (B : SBBracket) (D : Direction)
    (lo hi : ℕ) : ℕ → ℕ × ℕ :=
  binSearchBool (fun m ↦ D.passed (cmp (B.prevRangePoint D δ m))) lo hi

/-- Definitional formula for `runApproxRangeBinSearch`. -/
theorem runApproxRangeBinSearch_def (cmp : ℝ → Ordering) (δ : ℝ) (B : SBBracket) (D : Direction)
    (lo hi fuel : ℕ) :
    runApproxRangeBinSearch cmp δ B D lo hi fuel =
      binSearchBool (fun m ↦ D.passed (cmp (B.prevRangePoint D δ m))) lo hi fuel := by rfl

/-- Comparison-query Best Rational Approximation algorithm on a Stern–Brocot bracket `B` and
direction `D` with segment fuel `segFuel` and exponential-search fuel `expFuel`. -/
def runBestRatApprox (cmp : ℝ → Ordering) (δ : ℝ) (B : SBBracket) (D : Direction)
    (segFuel expFuel : ℕ) : Option (ℚ × ℕ) := match segFuel with
  | 0 => none
  | segFuel' + 1 => match runRealExpSearch cmp B D expFuel with
    | none => none
    | some (k, qExp) =>
      let (x, qBin) := runRealBinSearch cmp B D (2 ^ (k - 1) - 1) (2 ^ k - 1) (k - 1)
      if D.passed (cmp (B.prevRangePoint D δ (x - 1))) then
        let (z, qRange) := runApproxRangeBinSearch cmp δ B D 0 (x - 1) (x - 1)
        some (B.stepRat D z, qExp + qBin + 1 + qRange)
      else if D.flip.passed (cmp (B.currRangePoint D δ x)) then
        some (B.stepRat D x, qExp + qBin + 2)
      else if hx : 1 ≤ x then
        match runBestRatApprox cmp δ (B.advanceSegment D x hx) D.flip segFuel' expFuel with
        | none => none | some (q, qRec) => some (q, qExp + qBin + 2 + qRec)
      else none
termination_by segFuel

/-- Definitional unfolding of `runBestRatApprox`. -/
theorem runBestRatApprox_def (cmp : ℝ → Ordering) (δ : ℝ) (B : SBBracket) (D : Direction)
    (segFuel expFuel : ℕ) :
    runBestRatApprox cmp δ B D segFuel expFuel = match segFuel with
      | 0 => none
      | segFuel' + 1 => match runRealExpSearch cmp B D expFuel with
        | none => none
        | some (k, qExp) =>
          let (x, qBin) := runRealBinSearch cmp B D (2 ^ (k - 1) - 1) (2 ^ k - 1) (k - 1)
          if D.passed (cmp (B.prevRangePoint D δ (x - 1))) then
            let (z, qRange) := runApproxRangeBinSearch cmp δ B D 0 (x - 1) (x - 1)
            some (B.stepRat D z, qExp + qBin + 1 + qRange)
          else if D.flip.passed (cmp (B.currRangePoint D δ x)) then
            some (B.stepRat D x, qExp + qBin + 2)
          else if hx : 1 ≤ x then
            match runBestRatApprox cmp δ (B.advanceSegment D x hx) D.flip segFuel' expFuel with
            | none => none | some (q, qRec) => some (q, qExp + qBin + 2 + qRec)
          else none := runBestRatApprox.eq_def cmp δ B D segFuel expFuel

/-! ### Section 3.4: Uniform Step Bounds, Termination, and Unique Optimality -/

namespace SBBracket

/-- Real-valued width `B.rightRat - B.leftRat = 1 / (B.q * B.q')` of a unimodular bracket. -/
theorem rightRat_sub_leftRat_real (B : SBBracket) :
    (B.rightRat : ℝ) - (B.leftRat : ℝ) = 1 / ((B.q : ℝ) * (B.q' : ℝ)) := by
  rw [B.leftRat_def, B.rightRat_def]; push_cast
  rw [div_sub_div _ _ (Nat.cast_ne_zero.mpr B.hq'.ne') (Nat.cast_ne_zero.mpr B.hq.ne')]
  have hdetR : (B.p' : ℝ) * (B.q : ℝ) - (B.p : ℝ) * (B.q' : ℝ) = 1 := by exact_mod_cast B.hdet
  rw [show (B.p' : ℝ) * (B.q : ℝ) - (B.q' : ℝ) * (B.p : ℝ) = 1 by linarith, mul_comm (B.q' : ℝ)]

/-- Distance from the `k`-th left repeated mediant to `B.leftRat`. -/
theorem stepRat_left_sub_leftRat_real (B : SBBracket) (k : ℕ) :
    (B.stepRat .left k : ℝ) - (B.leftRat : ℝ) = 1 / ((B.q : ℝ) * (B.stepDen .left k : ℝ)) := by
  have h := (B.leftPrefixBracket k).rightRat_sub_leftRat_real
  rwa [leftPrefixBracket_rightRat, leftPrefixBracket_leftRat] at h

/-- Distance from `B.rightRat` to the `k`-th right repeated mediant. -/
theorem rightRat_sub_stepRat_right_real (B : SBBracket) (k : ℕ) :
    (B.rightRat : ℝ) - (B.stepRat .right k : ℝ) =
      1 / ((B.stepDen .right k : ℝ) * (B.q' : ℝ)) := by
  have h := (B.rightPrefixBracket k).rightRat_sub_leftRat_real
  rwa [rightPrefixBracket_rightRat, rightPrefixBracket_leftRat] at h

/-- Uniform bracket denominator sum bound: whenever `(B.leftRat + δ, B.rightRat - δ)` is nonempty
with `δ > 0`, `B.q + B.q' ≤ Nat.ceil (1 / (2 * δ))`. -/
theorem add_den_le_ceil_inv_two_mul (B : SBBracket) {r δ : ℝ} (hδ : 0 < δ)
    (hl : (B.leftRat : ℝ) + δ < r) (hr : r < (B.rightRat : ℝ) - δ) :
    B.q + B.q' ≤ Nat.ceil (1 / (2 * δ)) := by
  have hwidth : 2 * δ < 1 / ((B.q : ℝ) * (B.q' : ℝ)) := by
    rw [← B.rightRat_sub_leftRat_real]; linarith
  have hq : (0 : ℝ) < B.q := Nat.cast_pos.mpr B.hq
  have hq' : (0 : ℝ) < B.q' := Nat.cast_pos.mpr B.hq'
  have hprod_lt : (B.q : ℝ) * (B.q' : ℝ) < 1 / (2 * δ) := by
    rw [lt_div_iff₀ (by positivity)] at hwidth ⊢; linarith
  have hprod_nat : B.q * B.q' < Nat.ceil (1 / (2 * δ)) := by
    exact_mod_cast (by push_cast; exact hprod_lt.trans_le (Nat.le_ceil _) :
      ((B.q * B.q' : ℕ) : ℝ) < (Nat.ceil (1 / (2 * δ)) : ℝ))
  have hsum_le : B.q + B.q' ≤ B.q * B.q' + 1 := by have := B.hq; have := B.hq'; nlinarith
  omega

/-- Advancing a bracket by a segment `x ≥ 1` strictly increases the denominator sum `B.q + B.q'`. -/
theorem add_den_lt_advanceSegment (B : SBBracket) (D : Direction) {x : ℕ} (hx : 1 ≤ x) :
    B.q + B.q' + 1 ≤ (B.advanceSegment D x hx).q + (B.advanceSegment D x hx).q' := by
  cases D
  · simp only [advanceSegment_left_q, advanceSegment_left_q', stepDen_left]
    have : B.q ≤ x * B.q := by simpa using Nat.mul_le_mul_right B.q hx
    have := B.hq'; omega
  · simp only [advanceSegment_right_q, advanceSegment_right_q', stepDen_right]
    have : B.q' ≤ x * B.q' := by simpa using Nat.mul_le_mul_right B.q' hx
    have := B.hq; omega

/-- Unimodular unit-width integer bracket `(k / 1, (k + 1) / 1)` for `k : ℕ`. -/
def natInterval (k : ℕ) : SBBracket where
  p := k; q := 1; p' := k + 1; q' := 1
  hq := Nat.one_pos; hq' := Nat.one_pos; hdet := by push_cast; ring

@[simp, grind =] theorem natInterval_p (k : ℕ) : (natInterval k).p = k := by rfl
@[simp, grind =] theorem natInterval_q (k : ℕ) : (natInterval k).q = 1 := by rfl
@[simp, grind =] theorem natInterval_p' (k : ℕ) : (natInterval k).p' = k + 1 := by rfl
@[simp, grind =] theorem natInterval_q' (k : ℕ) : (natInterval k).q' = 1 := by rfl
@[simp, grind =] theorem natInterval_leftRat (k : ℕ) : (natInterval k).leftRat = (k : ℚ) := by
  simp [leftRat_def, natInterval]
@[simp, grind =] theorem natInterval_rightRat (k : ℕ) :
    (natInterval k).rightRat = ((k + 1 : ℕ) : ℚ) := by simp [rightRat_def, natInterval]

end SBBracket

private def stepPassed (B : SBBracket) (D : Direction) (r : ℝ) (k : ℕ) : Prop :=
  match D with | .left => (B.stepRat .left k : ℝ) ≤ r | .right => r ≤ (B.stepRat .right k : ℝ)

private theorem stepPassed_mono (B : SBBracket) (D : Direction) (r : ℝ) {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h₁ : stepPassed B D r k₁) : stepPassed B D r k₂ := by
  cases D
  · exact (by exact_mod_cast B.stepRat_left_strictAnti.antitone hle :
      (B.stepRat .left k₂ : ℝ) ≤ (B.stepRat .left k₁ : ℝ)).trans h₁
  · exact h₁.trans (by exact_mod_cast B.stepRat_right_strictMono.monotone hle)

private theorem one_div_mul_lt_of_ceil_lt {δ : ℝ} {a b : ℕ} (hδ : 0 < δ)
    (ha : 0 < a) (hb : 0 < b) (h : Nat.ceil (1 / δ) < a * b) :
    1 / ((a : ℝ) * (b : ℝ)) < δ := by
  have hpos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have hlt : 1 / δ < (a : ℝ) * (b : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast h)
  rw [div_lt_iff₀ hδ] at hlt; rw [div_lt_iff₀ hpos]; linarith

private theorem stepPassed_ceil (B : SBBracket) (D : Direction) {r δ : ℝ} (hδ : 0 < δ)
    (hl : (B.leftRat : ℝ) + δ < r) (hr : r < (B.rightRat : ℝ) - δ) :
    stepPassed B D r (Nat.ceil (1 / δ)) := by
  set M := Nat.ceil (1 / δ)
  cases D
  · simp only [stepPassed]
    have hnat : M < B.q * B.stepDen .left M := by
      have := Nat.le_mul_of_pos_right M B.hq; have := Nat.le_mul_of_pos_left (B.q' + M * B.q) B.hq
      rw [B.stepDen_left]; have := B.hq'; omega
    have hgap := one_div_mul_lt_of_ceil_lt hδ B.hq (B.stepDen_pos .left M) hnat
    rw [← B.stepRat_left_sub_leftRat_real] at hgap; linarith
  · simp only [stepPassed]
    have hnat : M < B.stepDen .right M * B.q' := by
      have := Nat.le_mul_of_pos_right M B.hq'
      have := Nat.le_mul_of_pos_right (B.q + M * B.q') B.hq'
      rw [B.stepDen_right]; have := B.hq; omega
    have hgap := one_div_mul_lt_of_ceil_lt hδ (B.stepDen_pos .right M) B.hq' hnat
    rw [← B.rightRat_sub_stepRat_right_real] at hgap; linarith

private theorem dirPassed_realOracle_iff (D : Direction) (r x : ℝ) :
    D.passed (realOracle r x) = true ↔ match D with | .left => x ≤ r | .right => r ≤ x := by
  cases D
  · rw [Direction.passed_def, bne_iff_ne, ne_eq, realOracle_gt_iff, not_lt]
  · rw [Direction.passed_def, bne_iff_ne, ne_eq, realOracle_lt_iff, not_lt]

private theorem stepPassed_iff_bool (B : SBBracket) (D : Direction) (r : ℝ) (k : ℕ) :
    D.passed (realOracle r (B.stepRat D k : ℝ)) = true ↔ stepPassed B D r k := by
  cases D <;> simpa [stepPassed] using dirPassed_realOracle_iff _ r (B.stepRat _ k : ℝ)

private theorem bracketing_iff_stepPassed (B : SBBracket) (D : Direction) (r : ℝ) (x : ℕ) :
    (match D with
      | .left => (B.stepRat .left x : ℝ) ≤ r ∧ r < (B.stepRat .left (x - 1) : ℝ)
      | .right => (B.stepRat .right (x - 1) : ℝ) < r ∧ r ≤ (B.stepRat .right x : ℝ)) ↔
      stepPassed B D r x ∧ ¬ stepPassed B D r (x - 1) := by
  cases D <;> simp [stepPassed, not_le, and_comm]

/-- Existence and uniqueness of the bracketing traversal step `x ≥ 1` along `B.stepRat D` for any
target `r` strictly buffered inside `(B.leftRat + δ, B.rightRat - δ)` with `δ > 0`. -/
theorem SBBracket.existsUnique_bracketing_step (B : SBBracket) (D : Direction) {r δ : ℝ}
    (hδ : 0 < δ) (hl : (B.leftRat : ℝ) + δ < r) (hr : r < (B.rightRat : ℝ) - δ) :
    ∃! x : ℕ, 1 ≤ x ∧
      match D with
      | .left => (B.stepRat .left x : ℝ) ≤ r ∧ r < (B.stepRat .left (x - 1) : ℝ)
      | .right => (B.stepRat .right (x - 1) : ℝ) < r ∧ r ≤ (B.stepRat .right x : ℝ) := by
  classical
  have hex : ∃ k : ℕ, stepPassed B D r k := ⟨Nat.ceil (1 / δ), stepPassed_ceil B D hδ hl hr⟩
  refine ⟨Nat.find hex, ?_, ?_⟩
  · have hpass : stepPassed B D r (Nat.find hex) := Nat.find_spec hex
    have hnot0 : ¬ stepPassed B D r 0 := by
      cases D
      · simp only [stepPassed, SBBracket.stepRat_left_zero, not_le]; linarith
      · simp only [stepPassed, SBBracket.stepRat_right_zero, not_le]; linarith
    have hx1 : 1 ≤ Nat.find hex := Nat.pos_of_ne_zero fun h0 ↦ hnot0 (h0 ▸ hpass)
    exact ⟨hx1, (bracketing_iff_stepPassed B D r (Nat.find hex)).mpr
      ⟨hpass, Nat.find_min hex (by omega)⟩⟩
  · intro y ⟨hy1, hybr⟩
    rcases (bracketing_iff_stepPassed B D r y).mp hybr with ⟨hypass, hyprev⟩
    have hle : Nat.find hex ≤ y := Nat.find_min' hex hypass
    have hge : y ≤ Nat.find hex := by
      by_contra hlt; push Not at hlt
      exact hyprev (stepPassed_mono B D r (by omega) (Nat.find_spec hex))
    omega

/-- Uniform step bound: any bracketing traversal step `x ≥ 1` along `B.stepRat D` inside
`(B.leftRat + δ, B.rightRat - δ)` satisfies `x ≤ Nat.ceil (1 / δ)` and
`Nat.log 2 x + 1 ≤ Nat.ceil (1 / δ)`. -/
theorem SBBracket.bracketing_step_le_ceil (B : SBBracket) (D : Direction) {r δ : ℝ} {x : ℕ}
    (hδ : 0 < δ) (hl : (B.leftRat : ℝ) + δ < r) (hr : r < (B.rightRat : ℝ) - δ) (hx : 1 ≤ x)
    (hbr : match D with
      | .left => (B.stepRat .left x : ℝ) ≤ r ∧ r < (B.stepRat .left (x - 1) : ℝ)
      | .right => (B.stepRat .right (x - 1) : ℝ) < r ∧ r ≤ (B.stepRat .right x : ℝ)) :
    x ≤ Nat.ceil (1 / δ) ∧ Nat.log 2 x + 1 ≤ Nat.ceil (1 / δ) := by
  have hprev := ((bracketing_iff_stepPassed B D r x).mp hbr).2
  have hM := stepPassed_ceil B D hδ hl hr
  have hxM : x ≤ Nat.ceil (1 / δ) := by
    by_contra hlt; push Not at hlt; exact hprev (stepPassed_mono B D r (by omega) hM)
  have hlog : Nat.log 2 x < x :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 (by omega))
  exact ⟨hxM, by omega⟩

private theorem runRealExpSearchAux_spec (B : SBBracket) (D : Direction) {r : ℝ} {x : ℕ}
    (hx : 1 ≤ x) (hpass : stepPassed B D r x) (hprev : ¬ stepPassed B D r (x - 1)) :
    ∀ n i fuel : ℕ, 1 ≤ i → i + n = Nat.log 2 x + 1 → n + 1 ≤ fuel →
      runRealExpSearchAux (realOracle r) B D i fuel = some (Nat.log 2 x + 1, n + 1) := by
  intro n; induction n with
  | zero =>
    intro i fuel _ hi hfuel
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have hi_eq : i = Nat.log 2 x + 1 := by omega
    subst hi_eq; rw [runRealExpSearchAux_def]
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
    simp only [(stepPassed_iff_bool B D r (2 ^ (Nat.log 2 x + 1) - 1)).mpr
      (stepPassed_mono B D r (by omega) hpass), ↓reduceIte]
  | succ n ih =>
    intro i fuel hi1 hi hfuel
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    rw [runRealExpSearchAux_def]
    have hpow : 2 ^ i ≤ x :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ Nat.log 2 x)).trans
        (Nat.pow_log_le_self 2 (by omega))
    have hb : D.passed (realOracle r (B.stepRat D (2 ^ i - 1) : ℝ)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦
        hprev (stepPassed_mono B D r (by omega) ((stepPassed_iff_bool B D r (2 ^ i - 1)).mp ht))
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [ih (i + 1) fuel' (by omega) (by omega) (by omega)]

private theorem binSearchBool_spec (p : ℕ → Bool) (P : ℕ → Prop) (hiff : ∀ m, p m = true ↔ P m) :
    ∀ fuel lo hi : ℕ, lo < hi → hi - lo ≤ 2 ^ fuel → ¬ P lo → P hi →
      let z := (binSearchBool p lo hi fuel).1
      lo < z ∧ z ≤ hi ∧ P z ∧ ¬ P (z - 1) := by
  intro fuel; induction fuel with
  | zero =>
    intro lo hi hlt _ hlo hhi; rw [binSearchBool_def]
    exact ⟨hlt, le_rfl, hhi, by rwa [show hi - 1 = lo by omega]⟩
  | succ fuel ih =>
    intro lo hi hlt hwidth hlo hhi; rw [binSearchBool_def]
    by_cases hsmall : hi ≤ lo + 1
    · simp only [hsmall, ↓reduceIte]; exact ⟨hlt, le_rfl, hhi, by rwa [show hi - 1 = lo by omega]⟩
    · simp only [hsmall, ↓reduceIte]; set mid := (lo + hi) / 2
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
      by_cases hmid : P mid
      · simp only [(hiff mid).mpr hmid, ↓reduceIte]
        rcases ih lo mid (by omega) (by omega) hlo hmid with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2.trans (by omega), h3, h4⟩
      · have hb : p mid = false := Bool.eq_false_iff.mpr fun ht ↦ hmid ((hiff mid).mp ht)
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rcases ih mid hi (by omega) (by omega) hmid hhi with ⟨h1, h2, h3, h4⟩
        exact ⟨lt_trans (by omega) h1, h2, h3, h4⟩

private def approxInRangePrev (B : SBBracket) (D : Direction) (r δ : ℝ) (m : ℕ) : Prop :=
  match D with
  | .left => (B.stepRat .left m : ℝ) - δ ≤ r
  | .right => r ≤ (B.stepRat .right m : ℝ) + δ

private theorem approxInRangePrev_iff_bool (B : SBBracket) (D : Direction) (r δ : ℝ) (m : ℕ) :
    D.passed (realOracle r (B.prevRangePoint D δ m)) = true ↔ approxInRangePrev B D r δ m := by
  cases D <;> rw [dirPassed_realOracle_iff, SBBracket.prevRangePoint_def] <;> rfl

/-- Termination and unique optimality of `runBestRatApprox`: for any real target `r`, tolerance
`δ > 0`, Stern–Brocot bracket `B` with `(B.leftRat : ℝ) + δ < r < (B.rightRat : ℝ) - δ`, direction
`D`, and sufficient segment and exponential-search fuel, `runBestRatApprox (realOracle r) δ B D`
terminates and returns the unique best rational approximation to `r` within tolerance `δ`. -/
theorem runBestRatApprox_spec {r δ : ℝ} (hδ : 0 < δ) (B : SBBracket) (D : Direction)
    (hl : (B.leftRat : ℝ) + δ < r) (hr : r < (B.rightRat : ℝ) - δ)
    {segFuel expFuel : ℕ}
    (hseg : Nat.ceil (1 / (2 * δ)) + 1 ≤ segFuel + B.q + B.q')
    (hexp : Nat.ceil (1 / δ) ≤ expFuel) :
    ∃ q : ℚ, ∃ queries : ℕ,
      runBestRatApprox (realOracle r) δ B D segFuel expFuel = some (q, queries) ∧
        IsUniqueBestRationalApprox r δ q := by
  induction segFuel generalizing B D with
  | zero => have hden := B.add_den_le_ceil_inv_two_mul hδ hl hr; omega
  | succ segFuel ih =>
    rcases B.existsUnique_bracketing_step D hδ hl hr with ⟨x, ⟨hx1, hbr⟩, hx_uniq⟩
    rcases (bracketing_iff_stepPassed B D r x).mp hbr with ⟨hpass, hprev⟩
    have hlog_le := (B.bracketing_step_le_ceil D hδ hl hr hx1 hbr).2.trans hexp
    have hexp_eq :
        runRealExpSearch (realOracle r) B D expFuel =
          some (Nat.log 2 x + 1, Nat.log 2 x + 1) := by
      rw [runRealExpSearch_def]
      exact runRealExpSearchAux_spec B D hx1 hpass hprev (Nat.log 2 x) 1 expFuel
        le_rfl (by omega) hlog_le
    set k := Nat.log 2 x + 1; set lo := 2 ^ (k - 1) - 1; set hi := 2 ^ k - 1
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    have hlo_lt_x : lo < x := by
      have : 2 ^ (k - 1) ≤ x := by simpa [k] using Nat.pow_log_le_self 2 (by omega)
      omega
    have hx_le_hi : x ≤ hi := by
      have : x < 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x; omega
    have hwidth : hi - lo ≤ 2 ^ (k - 1) := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by
        dsimp only [k]; rw [Nat.add_sub_cancel, pow_succ, mul_comm]
      omega
    have hbin_spec := binSearchBool_spec _ _ (stepPassed_iff_bool B D r) (k - 1) lo hi
      (lt_of_lt_of_le hlo_lt_x hx_le_hi) hwidth
      (fun hp ↦ hprev (stepPassed_mono B D r (by omega) hp))
      (stepPassed_mono B D r hx_le_hi hpass)
    rw [← runRealBinSearch_def] at hbin_spec
    set binRes := runRealBinSearch (realOracle r) B D lo hi (k - 1)
    have hbin_fst : binRes.1 = x := by
      rcases hbin_spec with ⟨hlo_z, _, hz_pass, hz_prev⟩
      exact hx_uniq binRes.1 ⟨by omega, (bracketing_iff_stepPassed B D r binRes.1).mpr
        ⟨hz_pass, hz_prev⟩⟩
    rw [runBestRatApprox_def, hexp_eq]; dsimp only
    rw [show runRealBinSearch (realOracle r) B D (2 ^ (k - 1) - 1) (2 ^ k - 1) (k - 1) =
      (x, binRes.2) from Prod.ext hbin_fst rfl]; dsimp only
    by_cases hprev_in : approxInRangePrev B D r δ (x - 1)
    · simp only [(approxInRangePrev_iff_bool B D r δ (x - 1)).mpr hprev_in, ↓reduceIte]
      have hnot0 : ¬ approxInRangePrev B D r δ 0 := by
        cases D <;> simp only [approxInRangePrev, SBBracket.stepRat_left_zero,
          SBBracket.stepRat_right_zero, not_le] <;> linarith
      have hx_prev_pos : 0 < x - 1 := by
        by_contra h0; exact hnot0 ((show x - 1 = 0 by omega) ▸ hprev_in)
      have hrange := binSearchBool_spec _ _ (approxInRangePrev_iff_bool B D r δ) (x - 1) 0 (x - 1)
        hx_prev_pos (by simpa using (Nat.lt_two_pow_self (n := x - 1)).le) hnot0 hprev_in
      rw [← runApproxRangeBinSearch_def] at hrange
      set rRes := runApproxRangeBinSearch (realOracle r) δ B D 0 (x - 1) (x - 1)
      rcases hrange with ⟨hz_pos, hz_le, hz_in, hz_prev⟩
      refine ⟨B.stepRat D rRes.1, k + binRes.2 + 1 + rRes.2, rfl, ?_⟩
      cases D
      · exact B.isUniqueBestRationalApprox_stepRat_left hz_pos hl
          (by simp only [approxInRangePrev, not_le] at hz_prev; exact hz_prev)
          ((B.inApproxInterval_stepRat_left_prev_iff hbr.2.le hδ.le hz_le).mpr hz_in)
      · exact B.isUniqueBestRationalApprox_stepRat_right hz_pos
          (by simp only [approxInRangePrev, not_le] at hz_prev; exact hz_prev) hr
          ((B.inApproxInterval_stepRat_right_prev_iff hbr.1.le hδ.le hz_le).mpr hz_in)
    · have hb_prev : D.passed (realOracle r (B.prevRangePoint D δ (x - 1))) = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hprev_in ((approxInRangePrev_iff_bool B D r δ (x - 1)).mp ht)
      simp only [hb_prev, Bool.false_eq_true, ↓reduceIte]
      have hcurr_iff : D.flip.passed (realOracle r (B.currRangePoint D δ x)) = true ↔
          InApproxInterval r δ (B.stepRat D x) := by
        cases D
        · rw [Direction.flip_left, dirPassed_realOracle_iff, SBBracket.currRangePoint_def,
            B.inApproxInterval_stepRat_left_iff hbr.1 hδ.le]
        · rw [Direction.flip_right, dirPassed_realOracle_iff, SBBracket.currRangePoint_def,
            B.inApproxInterval_stepRat_right_iff hbr.2 hδ.le]
      by_cases hcurr_in : InApproxInterval r δ (B.stepRat D x)
      · simp only [hcurr_iff.mpr hcurr_in, ↓reduceIte]
        refine ⟨B.stepRat D x, k + binRes.2 + 2, rfl, ?_⟩
        cases D
        · exact B.isUniqueBestRationalApprox_stepRat_left hx1 hl
            (by simp only [approxInRangePrev, not_le] at hprev_in; exact hprev_in) hcurr_in
        · exact B.isUniqueBestRationalApprox_stepRat_right hx1
            (by simp only [approxInRangePrev, not_le] at hprev_in; exact hprev_in) hr hcurr_in
      · have hb_curr : D.flip.passed (realOracle r (B.currRangePoint D δ x)) = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hcurr_in (hcurr_iff.mp ht)
        simp only [hb_curr, Bool.false_eq_true, ↓reduceIte, hx1, ↓reduceDIte]
        have hl' : ((B.advanceSegment D x hx1).leftRat : ℝ) + δ < r := by
          cases D
          · simp only [SBBracket.advanceSegment_left_leftRat]
            have : ¬ r ≤ (B.stepRat .left x : ℝ) + δ :=
              (B.inApproxInterval_stepRat_left_iff hbr.1 hδ.le).not.mp hcurr_in
            linarith
          · simp only [SBBracket.advanceSegment_right_leftRat]
            simp only [approxInRangePrev, not_le] at hprev_in; exact hprev_in
        have hr' : r < ((B.advanceSegment D x hx1).rightRat : ℝ) - δ := by
          cases D
          · simp only [SBBracket.advanceSegment_left_rightRat]
            simp only [approxInRangePrev, not_le] at hprev_in; exact hprev_in
          · simp only [SBBracket.advanceSegment_right_rightRat]
            have : ¬ (B.stepRat .right x : ℝ) - δ ≤ r :=
              (B.inApproxInterval_stepRat_right_iff hbr.2 hδ.le).not.mp hcurr_in
            linarith
        have hden_inc := B.add_den_lt_advanceSegment D hx1
        rcases ih (B.advanceSegment D x hx1) D.flip hl' hr' (by omega) with ⟨q, qRec, hrec, hopt⟩
        rw [hrec]; exact ⟨q, k + binRes.2 + 2 + qRec, rfl, hopt⟩

/-- Specialization of `runBestRatApprox_spec` to `(0, 1)` starting at `SBBracket.unit`. -/
theorem runBestRatApprox_unit_spec {r δ : ℝ} (hδ : 0 < δ) (hl : δ < r) (hr : r < 1 - δ)
    {segFuel expFuel : ℕ} (hseg : Nat.ceil (1 / (2 * δ)) ≤ segFuel)
    (hexp : Nat.ceil (1 / δ) ≤ expFuel) :
    ∃ q : ℚ, ∃ queries : ℕ,
      runBestRatApprox (realOracle r) δ SBBracket.unit .left segFuel expFuel = some (q, queries) ∧
        IsUniqueBestRationalApprox r δ q :=
  runBestRatApprox_spec hδ SBBracket.unit .left
    (by simpa [SBBracket.unit_leftRat] using hl) (by simpa [SBBracket.unit_rightRat] using hr)
    (by simp only [SBBracket.unit_q, SBBracket.unit_q']; omega) hexp

/-- If `r` lies within `δ < 1 / 2` of a natural number `k`, then `(k : ℚ)` is the unique best
rational approximation to `r` within tolerance `δ`. -/
theorem isUniqueBestRationalApprox_natCast {r δ : ℝ} {k : ℕ} (hδ : δ < 1 / 2)
    (hin : InApproxInterval r δ (k : ℚ)) : IsUniqueBestRationalApprox r δ (k : ℚ) := by
  refine ⟨⟨hin, fun q' _ ↦ by
    simp only [Rat.den_natCast]; exact Nat.one_le_iff_ne_zero.mpr q'.den_pos.ne'⟩, ?_⟩
  intro q' hq' hden
  have hden1 : q'.den = 1 :=
    le_antisymm (by simpa using hden) (Nat.one_le_iff_ne_zero.mpr q'.den_pos.ne')
  have hq'_int : q' = (q'.num : ℚ) := by conv_lhs => rw [← q'.num_div_den]; rw [hden1]; simp
  have hint_lt : |q'.num - (k : ℤ)| < 1 := by
    rw [inApproxInterval_iff] at hin hq'
    have hcast : ((|q'.num - (k : ℤ)| : ℤ) : ℝ) < (1 : ℝ) := by
      rw [Int.cast_abs, show ((q'.num - (k : ℤ) : ℤ) : ℝ) = (q' : ℝ) - ((k : ℚ) : ℝ) by
        rw [hq'_int]; push_cast; rfl, abs_lt]
      constructor <;> linarith
    exact_mod_cast hcast
  rcases abs_lt.mp hint_lt with ⟨h1, h2⟩
  rw [hq'_int, show q'.num = (k : ℤ) by omega]; simp

/-- Extension of best rational approximation to `(0, ∞)`: for any `r, δ : ℝ` with
`0 < δ < 1 / 2` and `δ < r`, either `r` lies within `δ` of a unique natural number `k`, or
`B = SBBracket.natInterval ⌊r⌋₊` brackets `r` with buffer `δ` and `runBestRatApprox` terminates
and returns the unique best rational approximation. -/
theorem exists_bestRatApprox_pos_real {r δ : ℝ} (hδ : 0 < δ) (hδ_half : δ < 1 / 2)
    (hr : δ < r) {segFuel expFuel : ℕ}
    (hseg : Nat.ceil (1 / (2 * δ)) ≤ segFuel) (hexp : Nat.ceil (1 / δ) ≤ expFuel) :
    (∃! k : ℕ, IsUniqueBestRationalApprox r δ (k : ℚ)) ∨
      (∃ q : ℚ, ∃ queries : ℕ,
        runBestRatApprox (realOracle r) δ (SBBracket.natInterval ⌊r⌋₊) .left segFuel expFuel =
          some (q, queries) ∧ IsUniqueBestRationalApprox r δ q) := by
  have hfl : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hfu : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
  have mkNat : ∀ k : ℕ, InApproxInterval r δ (k : ℚ) →
      ∃! m : ℕ, IsUniqueBestRationalApprox r δ (m : ℚ) := fun k hk ↦
    let hopt := isUniqueBestRationalApprox_natCast hδ_half hk
    ⟨k, hopt, fun m hm ↦
      Nat.cast_injective (R := ℚ) (hopt.eq_of_isBestRationalApprox hm.isBestRationalApprox)⟩
  by_cases hlow : r ≤ (⌊r⌋₊ : ℝ) + δ
  · exact Or.inl (mkNat ⌊r⌋₊ (inApproxInterval_iff.mpr (by push_cast; constructor <;> linarith)))
  · by_cases hhigh : (⌊r⌋₊ : ℝ) + 1 - δ ≤ r
    · exact Or.inl (mkNat (⌊r⌋₊ + 1)
        (inApproxInterval_iff.mpr (by push_cast; constructor <;> linarith)))
    · exact Or.inr (runBestRatApprox_spec hδ (SBBracket.natInterval ⌊r⌋₊) .left
        (by simp only [SBBracket.natInterval_leftRat, Rat.cast_natCast]; linarith)
        (by simp only [SBBracket.natInterval_rightRat]; push_cast; linarith)
        (by simp only [SBBracket.natInterval_q, SBBracket.natInterval_q']; omega) hexp)

end Papers.arxiv_2512_18036
