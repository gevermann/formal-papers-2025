module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Woźny, Filip Chudy, "Fast subdivision
   of Bézier curves", arXiv:2509.15691 (v3), https://arxiv.org/abs/2509.15691. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Bernstein
public import PaperLib.NumericalAnalysis.Approximation.BezierCurve
public import PaperLib.NumericalAnalysis.FastFourier.ArithmeticCircuit
public import PaperLib.NumericalAnalysis.FastFourier.Radix2FFT
public import Papers.arxiv_2509_15691.Basic
public import Papers.arxiv_2509_15691.BatchChannelCircuit
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Fast FFT-Based Subdivision of Rational Bézier Curves

Formalization under standard Lean axioms of Section 5.2 of
`BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`), extending the
scaled FFT subdivision method to `O(d n log n)` left subdivision of degree-`n` rational Bézier
curves in $\mathbb{E}^d$.

## Main declarations

- `Papers.arxiv_2509_15691.rationalBezierDenominator`,
  `Papers.arxiv_2509_15691.rationalBezierDenominator_def`,
  `Papers.arxiv_2509_15691.rationalBezierDenominator_apply`,
  `Papers.arxiv_2509_15691.rationalBezierDenominator_pos`,
  `Papers.arxiv_2509_15691.rationalBezierDenominator_zero`,
  `Papers.arxiv_2509_15691.rationalBezierDenominator_one`
- `Papers.arxiv_2509_15691.rationalBezierCurve`,
  `Papers.arxiv_2509_15691.rationalBezierCurve_def`,
  `Papers.arxiv_2509_15691.rationalBezierCurve_apply`,
  `Papers.arxiv_2509_15691.rationalBezierCurve_coord`,
  `Papers.arxiv_2509_15691.continuousOn_rationalBezierCurve`,
  `Papers.arxiv_2509_15691.rationalBezierCurve_zero`,
  `Papers.arxiv_2509_15691.rationalBezierCurve_one`
- `Papers.arxiv_2509_15691.rationalLeftWeights`,
  `Papers.arxiv_2509_15691.rationalLeftWeights_def`,
  `Papers.arxiv_2509_15691.rationalLeftWeights_apply`,
  `Papers.arxiv_2509_15691.rationalLeftWeights_pos`
- `Papers.arxiv_2509_15691.rationalLeftControlPoints`,
  `Papers.arxiv_2509_15691.rationalLeftControlPoints_def`,
  `Papers.arxiv_2509_15691.rationalLeftControlPoints_apply`,
  `Papers.arxiv_2509_15691.rationalLeftControlPoints_coord`
- `Papers.arxiv_2509_15691.rationalLeftSubdivisionCurve_eq`,
  `Papers.arxiv_2509_15691.image_rationalLeftSubdivisionCurve_Icc`,
  `Papers.arxiv_2509_15691.fastRationalSubdivisionCircuit`,
  `Papers.arxiv_2509_15691.fastRationalSubdivisionCircuit_eval`,
  `Papers.arxiv_2509_15691.fastRationalSubdivisionCircuit_size_bound_all`,
  `Papers.arxiv_2509_15691.fastRationalSubdivisionCircuit_size_bound`, and
  `Papers.arxiv_2509_15691.fastRationalSubdivisionCircuit_isBigO`.

## Source correspondence

From `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):
- Section 5.2, Eq. (5.4):
  `rationalBezierDenominator`, `rationalBezierCurve`, `rationalLeftWeights`,
  `rationalLeftControlPoints`, `rationalLeftSubdivisionCurve_eq`,
  `image_rationalLeftSubdivisionCurve_Icc`, and `fastRationalSubdivisionCircuit`.
-/

public section

namespace Papers.arxiv_2509_15691

private theorem continuous_finset_sum_rat {ι α M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem pos_sum_of_nonneg_sum_one_rat {m : ℕ} {u w : Fin (m + 1) → ℝ}
    (hu_nonneg : ∀ i, 0 ≤ u i) (hu_sum : ∑ i : Fin (m + 1), u i = 1)
    (hw : ∀ i, 0 < w i) :
    0 < ∑ i : Fin (m + 1), w i * u i := by
  by_contra! hle
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))), w i * u i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hw i).le (hu_nonneg i)).mp
      (le_antisymm hle (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (hu_nonneg i)))
  have hu0 : ∀ i : Fin (m + 1), u i = 0 := fun i ↦
    (mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_left (hw i).ne'
  simp [hu0] at hu_sum

/-! ### Rational Bézier Curves -/

/-- Scalar weight denominator $\sum_{i = 0}^{n} \omega_i B_i^n(t)$ of a degree-`n` rational Bézier
curve with weights `w : Fin (n + 1) → ℝ`. -/
public noncomputable abbrev rationalBezierDenominator (n : ℕ) (w : Fin (n + 1) → ℝ)
    (t : ℝ) : ℝ :=
  NumericalAnalysis.rationalBezierDenom n w t

/-- Function-level definitional unfolding of `rationalBezierDenominator`. -/
theorem rationalBezierDenominator_def (n : ℕ) (w : Fin (n + 1) → ℝ) :
    rationalBezierDenominator n w = fun t ↦ ∑ i : Fin (n + 1), w i * bernsteinBasis n i.val t :=
  NumericalAnalysis.rationalBezierDenom_def n w

/-- Pointwise definitional unfolding of `rationalBezierDenominator n w t`. -/
theorem rationalBezierDenominator_apply (n : ℕ) (w : Fin (n + 1) → ℝ) (t : ℝ) :
    rationalBezierDenominator n w t = ∑ i : Fin (n + 1), w i * bernsteinBasis n i.val t :=
  NumericalAnalysis.rationalBezierDenom_apply n w t

/-- Strict positivity of `rationalBezierDenominator n w t` on `[0, 1]` when all weights `w i` are
strictly positive. -/
theorem rationalBezierDenominator_pos (n : ℕ) {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < rationalBezierDenominator n w t :=
  NumericalAnalysis.rationalBezierDenom_pos n hw ht.1 ht.2

/-- Endpoint evaluation `rationalBezierDenominator n w 0 = w 0`. -/
@[grind =]
theorem rationalBezierDenominator_zero (n : ℕ) (w : Fin (n + 1) → ℝ) :
    rationalBezierDenominator n w 0 = w 0 := by
  rw [rationalBezierDenominator_apply, Fin.sum_univ_succ]
  have htail : (∑ i : Fin n, w i.succ * bernsteinBasis n i.succ.val 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [bernsteinBasis_eval_zero]
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero]
  rw [htail, add_zero, bernsteinBasis_eval_zero]
  simp

/-- Endpoint evaluation `rationalBezierDenominator n w 1 = w ⟨n, Nat.lt_succ_self n⟩`. -/
@[grind =]
theorem rationalBezierDenominator_one (n : ℕ) (w : Fin (n + 1) → ℝ) :
    rationalBezierDenominator n w 1 = w ⟨n, Nat.lt_succ_self n⟩ := by
  rw [rationalBezierDenominator_apply, Fin.sum_univ_castSucc]
  have hhead : (∑ i : Fin n, w i.castSucc * bernsteinBasis n i.castSucc.val 1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [bernsteinBasis_eval_one]
      have hne : i.val ≠ n := Nat.ne_of_lt i.isLt
      simp only [Fin.val_castSucc, hne, ↓reduceIte, mul_zero]
  rw [hhead, zero_add, bernsteinBasis_eval_one]
  simp only [Fin.val_last, ↓reduceIte, mul_one]
  rfl

/-- A degree-`n` rational Bézier curve in `EuclideanSpace ℝ (Fin d)` determined by weights
`w : Fin (n + 1) → ℝ` and control points `W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)`. -/
public noncomputable abbrev rationalBezierCurve {d : ℕ} (n : ℕ) (w : Fin (n + 1) → ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  NumericalAnalysis.rationalBezierEval n w W t

/-- Function-level definitional unfolding of `rationalBezierCurve`. -/
theorem rationalBezierCurve_def {d : ℕ} (n : ℕ) (w : Fin (n + 1) → ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    rationalBezierCurve n w W = fun t ↦
      (rationalBezierDenominator n w t)⁻¹ •
        ∑ i : Fin (n + 1), (w i * bernsteinBasis n i.val t) • W i :=
  funext fun t ↦
    (NumericalAnalysis.rationalBezierEval_apply n w W t).trans
      (congrArg ((rationalBezierDenominator n w t)⁻¹ • ·)
        (NumericalAnalysis.rationalBezierNumer_apply n w W t))

/-- Pointwise definitional unfolding of `rationalBezierCurve n w W t`. -/
theorem rationalBezierCurve_apply {d : ℕ} (n : ℕ) (w : Fin (n + 1) → ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    rationalBezierCurve n w W t =
      (rationalBezierDenominator n w t)⁻¹ •
        ∑ i : Fin (n + 1), (w i * bernsteinBasis n i.val t) • W i :=
  (NumericalAnalysis.rationalBezierEval_apply n w W t).trans
    (congrArg ((rationalBezierDenominator n w t)⁻¹ • ·)
      (NumericalAnalysis.rationalBezierNumer_apply n w W t))

/-- Coordinatewise expansion of `rationalBezierCurve n w W t` in `EuclideanSpace ℝ (Fin d)`. -/
theorem rationalBezierCurve_coord {d : ℕ} (n : ℕ) (w : Fin (n + 1) → ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) (j : Fin d) :
    (rationalBezierCurve n w W t) j =
      (∑ i : Fin (n + 1), w i * bernsteinBasis n i.val t * W i j) /
        rationalBezierDenominator n w t := by
  rw [rationalBezierCurve_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, mul_assoc]
  rw [div_eq_inv_mul]

/-- Continuity of `rationalBezierCurve n w W` on `[0, 1]` when all weights `w i` are strictly
positive. -/
theorem continuousOn_rationalBezierCurve {d : ℕ} (n : ℕ) {w : Fin (n + 1) → ℝ}
    (hw : ∀ i, 0 < w i) (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (rationalBezierCurve n w W) (Set.Icc 0 1) := by
  rw [rationalBezierCurve_def]
  have hden : Continuous (rationalBezierDenominator n w) := by
    rw [rationalBezierDenominator_def]
    simp_rw [bernsteinBasis_def]
    exact continuous_finset_sum_rat Finset.univ _ fun i _ ↦
      continuous_const.mul (bernsteinPolynomial ℝ n i.val).continuous
  have hnum : Continuous (fun t ↦ ∑ i : Fin (n + 1), (w i * bernsteinBasis n i.val t) • W i) := by
    simp_rw [bernsteinBasis_def]
    exact continuous_finset_sum_rat Finset.univ _ fun i _ ↦
      (continuous_const.mul (bernsteinPolynomial ℝ n i.val).continuous).smul continuous_const
  exact (hden.continuousOn.inv₀ fun t ht ↦ (rationalBezierDenominator_pos n hw ht).ne').smul
    hnum.continuousOn

/-- Endpoint interpolation at `t = 0`: `rationalBezierCurve n w W 0 = W 0` whenever `w 0 ≠ 0`. -/
@[grind =]
theorem rationalBezierCurve_zero {d : ℕ} (n : ℕ) {w : Fin (n + 1) → ℝ} (hw0 : w 0 ≠ 0)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    rationalBezierCurve n w W 0 = W 0 :=
  NumericalAnalysis.rationalBezierEval_zero n hw0 W

/-- Endpoint interpolation at `t = 1`: `rationalBezierCurve n w W 1 = W n` whenever `w n ≠ 0`. -/
@[grind =]
theorem rationalBezierCurve_one {d : ℕ} (n : ℕ) {w : Fin (n + 1) → ℝ}
    (hwn : w ⟨n, Nat.lt_succ_self n⟩ ≠ 0)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    rationalBezierCurve n w W 1 = W ⟨n, Nat.lt_succ_self n⟩ :=
  NumericalAnalysis.rationalBezierEval_one n hwn W

/-- Left subdivision weights $\nu_k(c) = \sum_{i = 0}^{k} \omega_i B_i^k(c)$ for $0 \le k \le n$.
-/
@[expose]
noncomputable def rationalLeftWeights (n : ℕ) (c : ℝ) (w : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  fun k ↦ ∑ i : Fin (k.val + 1),
    w ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
      (Nat.lt_succ_iff.mp k.isLt))⟩ * bernsteinBasis k.val i.val c

/-- Function-level definitional unfolding of `rationalLeftWeights`. -/
theorem rationalLeftWeights_def (n : ℕ) (c : ℝ) (w : Fin (n + 1) → ℝ) :
    rationalLeftWeights n c w = fun k ↦ ∑ i : Fin (k.val + 1),
      w ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
        (Nat.lt_succ_iff.mp k.isLt))⟩ * bernsteinBasis k.val i.val c :=
  rfl

/-- Pointwise definitional unfolding of `rationalLeftWeights n c w k`. -/
theorem rationalLeftWeights_apply (n : ℕ) (c : ℝ) (w : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    rationalLeftWeights n c w k = ∑ i : Fin (k.val + 1),
      w ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
        (Nat.lt_succ_iff.mp k.isLt))⟩ * bernsteinBasis k.val i.val c :=
  rfl

/-- Strict positivity of `rationalLeftWeights n c w k` for `c ∈ [0, 1]` when all `w i > 0`. -/
theorem rationalLeftWeights_pos (n : ℕ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) (k : Fin (n + 1)) :
    0 < rationalLeftWeights n c w k := by
  rw [rationalLeftWeights_apply]
  exact pos_sum_of_nonneg_sum_one_rat
    (fun i ↦ bernsteinBasis_nonneg hc.1 hc.2) (sum_bernsteinBasis k.val c)
    (fun i ↦ hw _)

/-- Left subdivision control points
$\mathbf{V}_k(c) = \frac{1}{\nu_k(c)} \sum_{i = 0}^{k} \omega_i B_i^k(c)\, \mathbf{W}_i$ for a
rational Bézier curve. -/
@[expose]
noncomputable def rationalLeftControlPoints {d : ℕ} (n : ℕ) (c : ℝ) (w : Fin (n + 1) → ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin d) :=
  fun k ↦ (rationalLeftWeights n c w k)⁻¹ •
    ∑ i : Fin (k.val + 1),
      (w ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
        (Nat.lt_succ_iff.mp k.isLt))⟩ * bernsteinBasis k.val i.val c) •
      W ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
        (Nat.lt_succ_iff.mp k.isLt))⟩

/-- Function-level definitional unfolding of `rationalLeftControlPoints`. -/
theorem rationalLeftControlPoints_def {d : ℕ} (n : ℕ) (c : ℝ) (w : Fin (n + 1) → ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    rationalLeftControlPoints n c w W = fun k ↦ (rationalLeftWeights n c w k)⁻¹ •
      ∑ i : Fin (k.val + 1),
        (w ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
          (Nat.lt_succ_iff.mp k.isLt))⟩ * bernsteinBasis k.val i.val c) •
        W ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
          (Nat.lt_succ_iff.mp k.isLt))⟩ :=
  rfl

/-- Pointwise definitional unfolding of `rationalLeftControlPoints n c w W k`. -/
theorem rationalLeftControlPoints_apply {d : ℕ} (n : ℕ) (c : ℝ) (w : Fin (n + 1) → ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) :
    rationalLeftControlPoints n c w W k = (rationalLeftWeights n c w k)⁻¹ •
      ∑ i : Fin (k.val + 1),
        (w ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
          (Nat.lt_succ_iff.mp k.isLt))⟩ * bernsteinBasis k.val i.val c) •
        W ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
          (Nat.lt_succ_iff.mp k.isLt))⟩ :=
  rfl

/-- Coordinatewise expansion of `rationalLeftControlPoints n c w W k`. -/
theorem rationalLeftControlPoints_coord {d : ℕ} (n : ℕ) (c : ℝ) (w : Fin (n + 1) → ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) (j : Fin d) :
    (rationalLeftControlPoints n c w W k) j =
      (∑ i : Fin (k.val + 1),
        w ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
          (Nat.lt_succ_iff.mp k.isLt))⟩ * bernsteinBasis k.val i.val c *
        W ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
          (Nat.lt_succ_iff.mp k.isLt))⟩ j) /
        rationalLeftWeights n c w k := by
  rw [rationalLeftControlPoints_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, mul_assoc]
  rw [div_eq_inv_mul]

/-- Reparameterization identity for rational Bézier curve subdivision: for `c ∈ [0, 1]`, positive
weights `w`, and any `t : ℝ`, the left rational subdivision curve at `t` equals
`rationalBezierCurve n w W (c * t)`. -/
theorem rationalLeftSubdivisionCurve_eq {d : ℕ} (n : ℕ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    rationalBezierCurve n (rationalLeftWeights n c w) (rationalLeftControlPoints n c w W) t =
      rationalBezierCurve n w W (c * t) := by
  rw [rationalBezierCurve_apply n (rationalLeftWeights n c w),
    rationalBezierCurve_apply n w W]
  let Wtilde : Fin (n + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ w i • W i
  let W1 : Fin (n + 1) → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 (fun _ ↦ w i)
  have hnum :
      (∑ k : Fin (n + 1),
        (rationalLeftWeights n c w k * bernsteinBasis n k.val t) •
          rationalLeftControlPoints n c w W k) =
        ∑ i : Fin (n + 1), (w i * bernsteinBasis n i.val (c * t)) • W i := by
    have hsub := leftSubdivisionCurve_eq n c Wtilde t
    rw [leftSubdivisionCurve_apply, bezierCurve_apply, bezierCurve_apply] at hsub
    trans ∑ k : Fin (n + 1), bernsteinBasis n k.val t • leftSubdivisionControlPoints n c Wtilde k
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnu : rationalLeftWeights n c w k ≠ 0 := (rationalLeftWeights_pos n hc hw k).ne'
      rw [rationalLeftControlPoints_apply, smul_smul,
        show (rationalLeftWeights n c w k * bernsteinBasis n k.val t) *
            (rationalLeftWeights n c w k)⁻¹ = bernsteinBasis n k.val t from by
          rw [mul_comm (rationalLeftWeights n c w k), mul_assoc, mul_inv_cancel₀ hnu, mul_one],
        leftSubdivisionControlPoints_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Wtilde]
      rw [smul_smul, mul_comm (w _) (bernsteinBasis k.val i.val c)]
    · refine hsub.trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Wtilde]
      rw [smul_smul, mul_comm (w i) (bernsteinBasis n i.val (c * t))]
  have hden :
      rationalBezierDenominator n (rationalLeftWeights n c w) t =
        rationalBezierDenominator n w (c * t) := by
    have hsub1 := congrArg (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0)
      (leftSubdivisionCurve_eq n c W1 t)
    rw [leftSubdivisionCurve_apply, bezierCurve_apply, bezierCurve_apply] at hsub1
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hsub1
    rw [rationalBezierDenominator_apply, rationalBezierDenominator_apply]
    trans ∑ k : Fin (n + 1), bernsteinBasis n k.val t * (leftSubdivisionControlPoints n c W1 k) 0
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [rationalLeftWeights_apply, leftSubdivisionControlPoints_apply]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, W1]
      rw [mul_comm (bernsteinBasis n k.val t)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm]
    · refine hsub1.trans ?_
      simp only [W1, mul_comm]
  rw [hnum, hden]

/-- Geometric segment identity for rational left subdivision: for `c ∈ Set.Ioo (0 : ℝ) 1` and
positive weights `w`, the image of `[0, 1]` under the left rational subdivision curve equals the
image of `[0, c]` under `rationalBezierCurve n w W`. -/
theorem image_rationalLeftSubdivisionCurve_Icc {d : ℕ} (n : ℕ) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    rationalBezierCurve n (rationalLeftWeights n c w) (rationalLeftControlPoints n c w W) ''
        Set.Icc 0 1 =
      rationalBezierCurve n w W '' Set.Icc 0 c := by
  have hfun :
      rationalBezierCurve n (rationalLeftWeights n c w) (rationalLeftControlPoints n c w W) =
        rationalBezierCurve n w W ∘ (fun t : ℝ ↦ c * t) :=
    funext (rationalLeftSubdivisionCurve_eq n ⟨hc.1.le, hc.2.le⟩ hw W)
  rw [hfun, Set.image_comp]
  congr 1
  ext u
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨mul_nonneg hc.1.le ht0, mul_le_of_le_one_right hc.1.le ht1⟩
  · rintro ⟨hu0, huc⟩
    exact ⟨u / c, ⟨div_nonneg hu0 hc.1.le, (div_le_one hc.1).mpr huc⟩,
      mul_div_cancel₀ u hc.1.ne'⟩

private noncomputable def ratPreCircuit (d n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × (Unit ⊕ Fin d)))
      ((Unit ⊕ Unit) ⊕ (Fin (d + 1) × Fin (n + 1))) :=
  let consts := NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
    ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × (Unit ⊕ Fin d))) (Unit ⊕ Unit)
    (fun (u : Unit ⊕ Unit) ↦ .inr (.inl u))
  let chans := gateLayer fun (p : Fin (d + 1) × Fin (n + 1)) ↦
    if hp : p.1.val = 0 then
      ⟨.mul, .const 1, .input (.inr (p.2, .inl ()))⟩
    else
      ⟨.mul, .input (.inr (p.2, .inl ())), .input (.inr (p.2, .inr ⟨p.1.val - 1, by omega⟩))⟩
  consts.prod chans

private theorem ratPreCircuit_size (d n : ℕ) :
    (ratPreCircuit d n).size = (d + 1) * (n + 1) := by
  rw [ratPreCircuit, NumericalAnalysis.ArithmeticCircuit.prod_size,
    NumericalAnalysis.ArithmeticCircuit.wireMap_size, zero_add, gateLayer_size,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private noncomputable def ratPostCircuit (d n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      (Fin (d + 1) × Fin (n + 1)) (Fin (n + 1) × (Unit ⊕ Fin d)) :=
  gateLayer fun (x : Fin (n + 1) × (Unit ⊕ Fin d)) ↦
    match x.2 with
    | .inl () => ⟨.mul, .const 1, .input (⟨0, Nat.zero_lt_succ d⟩, x.1)⟩
    | .inr j =>
      ⟨.div, .input (⟨j.val + 1, by omega⟩, x.1), .input (⟨0, Nat.zero_lt_succ d⟩, x.1)⟩

private theorem ratPostCircuit_size (d n : ℕ) :
    (ratPostCircuit d n).size = (d + 1) * (n + 1) := by
  rw [ratPostCircuit, gateLayer_size, Fintype.card_prod, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_fin, Fintype.card_fin]
  ring

/-- Scaled FFT-based real straight-line arithmetic circuit computing all left subdivision weights
`rationalLeftWeights n c w k` (`.inl ()`) and rational control point coordinates
`rationalLeftControlPoints n c w W k j` (`.inr j`) in `O(d n log n)` gates using a single shared
radix-2 FFT across all `d + 1` channels. -/
noncomputable def fastRationalSubdivisionCircuit (d n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × (Unit ⊕ Fin d))) (Fin (n + 1) × (Unit ⊕ Fin d)) :=
  (ratPostCircuit d n).comp ((batchScaledChannelCircuit (d + 1) n).comp (ratPreCircuit d n))

/-- Exact evaluation of `fastRationalSubdivisionCircuit d n` on subdivision point `c`, nonzero
scaling `s`, weights `w`, and control points `W`. -/
theorem fastRationalSubdivisionCircuit_eval {d n : ℕ} (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (w : Fin (n + 1) → ℝ) (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (k : Fin (n + 1)) (q : Unit ⊕ Fin d) :
    (fastRationalSubdivisionCircuit d n).eval
        (Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ s))
          (fun p : Fin (n + 1) × (Unit ⊕ Fin d) ↦
            match p.2 with | .inl () => w p.1 | .inr j => W p.1 j))
        (k, q) =
      match q with
      | .inl () => rationalLeftWeights n c w k
      | .inr j => rationalLeftControlPoints n c w W k j := by
  let env : (Unit ⊕ Unit) ⊕ (Fin (n + 1) × (Unit ⊕ Fin d)) → ℝ :=
    Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ s))
      (fun p : Fin (n + 1) × (Unit ⊕ Fin d) ↦
        match p.2 with | .inl () => w p.1 | .inr j => W p.1 j)
  let chan : Fin (d + 1) → Fin (n + 1) → ℝ := fun ℓ i ↦
    if hℓ : ℓ.val = 0 then w i else w i * W i ⟨ℓ.val - 1, by omega⟩
  have hpre :
      (ratPreCircuit d n).eval env =
        Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ s))
          (fun p : Fin (d + 1) × Fin (n + 1) ↦ chan p.1 p.2) := by
    ext x
    rcases x with (u | v) | ⟨ℓ, i⟩
    · rw [ratPreCircuit, NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
        NumericalAnalysis.ArithmeticCircuit.eval_wireMap]; rfl
    · rw [ratPreCircuit, NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
        NumericalAnalysis.ArithmeticCircuit.eval_wireMap]; rfl
    · rw [ratPreCircuit, NumericalAnalysis.ArithmeticCircuit.eval_prod_inr, gateLayer_eval]
      by_cases hℓ : ℓ.val = 0
      · rw [dite_eq_left hℓ]
        simp only [NumericalAnalysis.ArithmeticOp.eval_mul,
          NumericalAnalysis.ArithmeticWire.evalVal_const,
          NumericalAnalysis.ArithmeticWire.evalVal_input, one_mul]
        dsimp only [Sum.elim, env, chan]
        rw [dite_eq_left hℓ]
      · rw [dite_eq_right hℓ]
        simp only [NumericalAnalysis.ArithmeticOp.eval_mul,
          NumericalAnalysis.ArithmeticWire.evalVal_input]
        dsimp only [Sum.elim, env, chan]
        rw [dite_eq_right hℓ]
  change (fastRationalSubdivisionCircuit d n).eval env (k, q) = _
  rw [fastRationalSubdivisionCircuit, NumericalAnalysis.ArithmeticCircuit.eval_comp,
    ratPostCircuit, gateLayer_eval]
  have hbatch :
      ∀ (ℓ : Fin (d + 1)) (k' : Fin (n + 1)),
        ((batchScaledChannelCircuit (d + 1) n).comp (ratPreCircuit d n)).eval env (ℓ, k') =
          ∑ i : Fin (k'.val + 1),
            bernsteinBasis k'.val i.val c *
              chan ℓ ⟨i.val, Nat.lt_succ_of_le
                (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp k'.isLt))⟩ := by
    intro ℓ k'
    rw [NumericalAnalysis.ArithmeticCircuit.eval_comp, hpre]
    exact batchScaledChannelCircuit_eval (d + 1) n c hs chan ℓ k'
  have hweight :
      ((batchScaledChannelCircuit (d + 1) n).comp (ratPreCircuit d n)).eval env
          (⟨0, Nat.zero_lt_succ d⟩, k) =
        rationalLeftWeights n c w k := by
    rw [hbatch ⟨0, Nat.zero_lt_succ d⟩ k, rationalLeftWeights_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [chan, ↓reduceDIte, mul_comm]
  rcases q with ⟨⟩ | j
  · simp only [NumericalAnalysis.ArithmeticOp.eval_mul,
      NumericalAnalysis.ArithmeticWire.evalVal_const,
      NumericalAnalysis.ArithmeticWire.evalVal_input, one_mul]
    exact hweight
  · simp only [NumericalAnalysis.ArithmeticOp.eval_div,
      NumericalAnalysis.ArithmeticWire.evalVal_input]
    rw [hweight, rationalLeftControlPoints_coord, hbatch ⟨j.val + 1, by omega⟩ k]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : (⟨j.val + 1, by omega⟩ : Fin (d + 1)).val ≠ 0 := Nat.succ_ne_zero j.val
    simp only [chan, hne, ↓reduceDIte, Nat.add_sub_cancel]
    ring

/-- Explicit `O((d + 1) (n + 2) log (n + 2))` gate-count bound for
`fastRationalSubdivisionCircuit d n` valid for all `d, n : ℕ`. -/
theorem fastRationalSubdivisionCircuit_size_bound_all :
    ∃ C > 0, ∀ d n : ℕ,
      ((fastRationalSubdivisionCircuit d n).size : ℝ) ≤
        C * ((d : ℝ) + 1) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
  obtain ⟨C, hC, hbatch⟩ := batchScaledChannelCircuit_size_bound_all
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 / Real.log 2 + C, by positivity, fun d n ↦ ?_⟩
  rw [fastRationalSubdivisionCircuit, NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.comp_size, ratPreCircuit_size, ratPostCircuit_size]
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  have hlin : (((d + 1) * (n + 1) + (d + 1) * (n + 1) : ℕ) : ℝ) ≤
      (2 / Real.log 2) * ((d : ℝ) + 1) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
    have hnat : (((d + 1) * (n + 1) + (d + 1) * (n + 1) : ℕ) : ℝ) ≤
        2 * ((d : ℝ) + 1) * ((n : ℝ) + 2) := by
      exact_mod_cast (by
        calc
          (d + 1) * (n + 1) + (d + 1) * (n + 1) = 2 * (d + 1) * (n + 1) := by ring
          _ ≤ 2 * (d + 1) * (n + 2) := by gcongr; omega)
    calc
      (((d + 1) * (n + 1) + (d + 1) * (n + 1) : ℕ) : ℝ)
        ≤ 2 * ((d : ℝ) + 1) * ((n : ℝ) + 2) := hnat
      _ ≤ 2 * ((d : ℝ) + 1) * ((1 / Real.log 2) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) := by
          gcongr
          exact linear_le_mul_log n
      _ = (2 / Real.log 2) * ((d : ℝ) + 1) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by ring
  have hb :
      ((batchScaledChannelCircuit (d + 1) n).size : ℝ) ≤
        C * ((d : ℝ) + 1) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
    simpa [Nat.cast_add, Nat.cast_one] using hbatch (d + 1) n
  have hcast :
      (((d + 1) * (n + 1) + (batchScaledChannelCircuit (d + 1) n).size +
          (d + 1) * (n + 1) : ℕ) : ℝ) =
        (((d + 1) * (n + 1) + (d + 1) * (n + 1) : ℕ) : ℝ) +
          ((batchScaledChannelCircuit (d + 1) n).size : ℝ) := by
    push_cast
    ring
  rw [hcast]
  calc
    (((d + 1) * (n + 1) + (d + 1) * (n + 1) : ℕ) : ℝ) +
        ((batchScaledChannelCircuit (d + 1) n).size : ℝ)
      ≤ (2 / Real.log 2) * ((d : ℝ) + 1) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) +
          C * ((d : ℝ) + 1) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := add_le_add hlin hb
    _ = (2 / Real.log 2 + C) * ((d : ℝ) + 1) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by ring

/-- Explicit `O(d n log n)` gate-count bound for `fastRationalSubdivisionCircuit d n` valid for
all `1 ≤ d` and `2 ≤ n`. -/
theorem fastRationalSubdivisionCircuit_size_bound :
    ∃ C > 0, ∀ d n : ℕ, 1 ≤ d → 2 ≤ n →
      ((fastRationalSubdivisionCircuit d n).size : ℝ) ≤
        C * (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨C, hC, hall⟩ := fastRationalSubdivisionCircuit_size_bound_all
  refine ⟨8 * C, by positivity, fun d n hd hn ↦ ?_⟩
  have hd1 : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    linarith
  have hstep : ∀ k : ℕ,
      ((fastRationalSubdivisionCircuit d k).size : ℝ) ≤
        (2 * C * (d : ℝ)) * ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) := by
    intro k
    have hk := hall d k
    have hlogk : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
    calc
      ((fastRationalSubdivisionCircuit d k).size : ℝ)
        ≤ C * ((d : ℝ) + 1) * ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) := hk
      _ ≤ C * (2 * (d : ℝ)) * ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) := by gcongr
      _ = (2 * C * (d : ℝ)) * ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) := by ring
  have h := log_bound_two_le
    (fun k ↦ ((fastRationalSubdivisionCircuit d k).size : ℝ)) (2 * C * (d : ℝ)) (by positivity)
    hstep n hn
  calc
    ((fastRationalSubdivisionCircuit d n).size : ℝ)
      ≤ 4 * (2 * C * (d : ℝ)) * (n : ℝ) * Real.log (n : ℝ) := h
    _ = (8 * C) * (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by ring

/-- Asymptotic `O(d n log n)` gate complexity of `fastRationalSubdivisionCircuit d n` for every
positive ambient dimension `1 ≤ d`. -/
theorem fastRationalSubdivisionCircuit_isBigO {d : ℕ} (hd : 1 ≤ d) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((fastRationalSubdivisionCircuit d n).size : ℝ))
      (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨C, _, hbound⟩ := fastRationalSubdivisionCircuit_size_bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have h1 : (0 : ℝ) ≤ ((fastRationalSubdivisionCircuit d n).size : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (by linarith)) (Real.log_nonneg (by linarith))
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, ← mul_assoc, ← mul_assoc]
  simpa [mul_assoc] using hbound d n hd hn

end Papers.arxiv_2509_15691
