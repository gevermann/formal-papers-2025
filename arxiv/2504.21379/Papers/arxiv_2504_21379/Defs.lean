module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Anastasiou, Piotr Fryzlewicz,
   "Non-parametric multiple change-point detection", arXiv:2504.21379,
   https://arxiv.org/abs/2504.21379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Definitions for Non-Parametric Isolate-Detect (NPID)

Faithful formalization of the statistical model, non-parametric CUSUM contrasts, Carlstein (1988)
mean-dominant norms, the NPID expanding-interval algorithm, the §2.3 solution path and BIC
objective, and the §3.3 sparse grid variant from Andreas Anastasiou and Piotr Fryzlewicz,
*"Non-parametric multiple change-point detection"* (`arXiv:2504.21379`).

## Main declarations

* `Papers.arxiv_2504_21379.MeanDominantNorm`,
  `l1MeanDominantNorm`, `l2MeanDominantNorm`, `lInfMeanDominantNorm`
* `Papers.arxiv_2504_21379.ecdf`, `nonparamCusum`, `popCusum`, `aggregation`
* `Papers.arxiv_2504_21379.IsChangePointPartition`, `IsPiecewiseLaw`
* `Papers.arxiv_2504_21379.minSpacing`, `rightEndpoints`, `leftEndpoints`, `npid`, `npidSorted`
* `Papers.arxiv_2504_21379.segJump`, `minSignalStrength`
* `Papers.arxiv_2504_21379.solutionPath`, `profileLogLik`, `npidBic`, `sparseGrid`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21379v1`):
  * Eq. (1) (`main_arxiv.tex:106`): `IsChangePointPartition`, `IsPiecewiseLaw`.
  * Eq. (2) (`main_arxiv.tex:137`): `MeanDominantNorm`, `l1MeanDominantNorm`, `l2MeanDominantNorm`,
    `lInfMeanDominantNorm`.
  * Eq. (4) (`main_arxiv.tex:298`), Eq. (5) (`main_arxiv.tex:353`), Appendix B Eq. (16)
    (`main_arxiv.tex:1199`): `ecdf`, `nonparamCusum`, `popCusum`, `aggregation`.
  * Eqs. (6)–(8) (`main_arxiv.tex:392–406`):
    `minSpacing`, `numBlocks`, `rightGridPoint`, `leftGridPoint`, `rightEndpoints`, `leftEndpoints`.
  * Section 2.1 (`NONPARAMETRICISOLATEDETECT`, `main_arxiv.tex:410`): `npid`, `npidSorted`.
  * Eq. (9) (`main_arxiv.tex:444`), Assumption `(A1)` (`main_arxiv.tex:452`):
    `segSpacing`, `segJump`, `minSignalStrength`.
  * Section 2.3 Eqs. (12)–(14) (`main_arxiv.tex:503–520`):
    `solutionPath`, `bicModel`, `profileLogLik`, `npidBic`.
  * Section 3.3 Eq. (15) (`main_arxiv.tex:678`): `sparseGrid`.

## Formalization Notes

See `README.md#formalization-notes`, `Papers/arxiv_2504_21379/ErrataIsolation.lean`, and
`Papers/arxiv_2504_21379/Errata.lean` for discrepancies regarding the missing `λ_T ≤ δ_T / 3`
isolation constraint and growing-`N(T)` uniformity in Theorem 1.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2504_21379

/-! ### 1. Carlstein (1988) Mean-Dominant Norms -/

section MeanDominantNorms

/-- A Carlstein (1988) mean-dominant norm on `ι → ℝ`: a lattice-monotone norm satisfying
`L₁(x) ≤ L(x) ≤ L_∞(x)` with normalization `L(1) = 1` whenever `ι` is nonempty. -/
@[ext]
structure MeanDominantNorm (ι : Type*) [Fintype ι] where
  /-- Underlying norm functional `(ι → ℝ) → ℝ`. -/
  toFun : (ι → ℝ) → ℝ
  /-- Nonnegativity of the norm. -/
  nonneg' : ∀ x, 0 ≤ toFun x
  /-- Definiteness: `L(x) = 0 ↔ x = 0`. -/
  eq_zero_iff' : ∀ x, toFun x = 0 ↔ x = 0
  /-- Positive/absolute homogeneity under scalar multiplication. -/
  smul' : ∀ (c : ℝ) (x : ι → ℝ), toFun (c • x) = |c| * toFun x
  /-- Subadditivity (triangle inequality). -/
  add_le' : ∀ x y : ι → ℝ, toFun (x + y) ≤ toFun x + toFun y
  /-- Coordinatewise absolute monotonicity (`|x_i| ≤ |y_i| ∀ i → L(x) ≤ L(y)`). -/
  abs_mono' : ∀ x y : ι → ℝ, (∀ i, |x i| ≤ |y i|) → toFun x ≤ toFun y
  /-- Mean-dominance lower bound `L₁(x) ≤ L(x)`. -/
  mean_le' : ∀ x : ι → ℝ, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, |x i|) ≤ toFun x
  /-- Unit vector normalization `L(1) = 1` on nonempty finite index types. -/
  apply_one' : Nonempty ι → toFun (fun _ ↦ 1) = 1

/-- Coercion from `MeanDominantNorm ι` to functions `(ι → ℝ) → ℝ`. -/
instance instCoeFunMeanDominantNorm {ι : Type*} [Fintype ι] :
    CoeFun (MeanDominantNorm ι) (fun _ ↦ (ι → ℝ) → ℝ) :=
  ⟨MeanDominantNorm.toFun⟩

namespace MeanDominantNorm

variable {ι : Type*} [Fintype ι] (L : MeanDominantNorm ι)

/-- Nonnegativity of `L x`. -/
theorem nonneg (x : ι → ℝ) : 0 ≤ L x := L.nonneg' x

/-- Definiteness `L x = 0 ↔ x = 0`. -/
@[simp]
theorem eq_zero_iff (x : ι → ℝ) : L x = 0 ↔ x = 0 := L.eq_zero_iff' x

/-- Zero vector evaluation `L 0 = 0`. -/
@[simp]
theorem map_zero : L 0 = 0 := (L.eq_zero_iff 0).mpr rfl

/-- Absolute homogeneity `L (c • x) = |c| * L x`. -/
theorem smul (c : ℝ) (x : ι → ℝ) : L (c • x) = |c| * L x := L.smul' c x

/-- Triangle inequality `L (x + y) ≤ L x + L y`. -/
theorem add_le (x y : ι → ℝ) : L (x + y) ≤ L x + L y := L.add_le' x y

/-- Negation invariance `L (-x) = L x`. -/
@[simp]
theorem map_neg (x : ι → ℝ) : L (-x) = L x := by
  rw [show -x = (-1 : ℝ) • x by simp, L.smul (-1) x, abs_neg, abs_one, one_mul]

/-- Absolute-value invariance `L (fun i ↦ |x i|) = L x`. -/
@[simp]
theorem map_abs (x : ι → ℝ) : L (fun i ↦ |x i|) = L x :=
  le_antisymm
    (L.abs_mono' _ x fun i ↦ by rw [abs_abs])
    (L.abs_mono' x _ fun i ↦ by rw [abs_abs])

/-- Coordinatewise absolute monotonicity. -/
theorem abs_mono {x y : ι → ℝ} (h : ∀ i, |x i| ≤ |y i|) : L x ≤ L y := L.abs_mono' x y h

/-- Mean-dominance lower bound `(|ι|⁻¹ ∑ i, |x i|) ≤ L x`. -/
theorem mean_le (x : ι → ℝ) : ((Fintype.card ι : ℝ)⁻¹ * ∑ i, |x i|) ≤ L x := L.mean_le' x

/-- Reverse triangle inequality `|L x - L y| ≤ L (x - y)`. -/
theorem abs_sub_le (x y : ι → ℝ) : |L x - L y| ≤ L (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : L (y + (x - y)) ≤ L y + L (x - y) := L.add_le y (x - y)
    rw [add_sub_cancel] at h1
    linarith
  · have h2 : L (x + (y - x)) ≤ L x + L (y - x) := L.add_le x (y - x)
    rw [add_sub_cancel, show y - x = -(x - y) by abel, L.map_neg] at h2
    linarith

/-- Reverse triangle inequality on coordinatewise magnitudes:
`|L (fun i ↦ |x i|) - L (fun i ↦ |y i|)| ≤ L (fun i ↦ |x i - y i|)`. -/
theorem abs_sub_abs_le_abs_sub (x y : ι → ℝ) :
    |L (fun i ↦ |x i|) - L (fun i ↦ |y i|)| ≤ L (fun i ↦ |x i - y i|) := by
  refine (L.abs_sub_le (fun i ↦ |x i|) (fun i ↦ |y i|)).trans ?_
  refine L.abs_mono fun i ↦ ?_
  simpa only [Pi.sub_apply, abs_abs] using abs_abs_sub_abs_le_abs_sub (x i) (y i)

/-- Uniform supremum bound: if `0 ≤ B` and `|v i| ≤ B` for every `i`, then `L v ≤ B`. -/
theorem le_of_forall_abs_le {v : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hv : ∀ i, |v i| ≤ B) :
    L v ≤ B := by
  by_cases hne : Nonempty ι
  · have hmono : L v ≤ L (B • fun _ : ι ↦ (1 : ℝ)) := by
      refine L.abs_mono fun i ↦ ?_
      simpa only [Pi.smul_apply, smul_eq_mul, mul_one, abs_of_nonneg hB] using hv i
    calc L v ≤ L (B • fun _ : ι ↦ (1 : ℝ)) := hmono
      _ = |B| * L (fun _ : ι ↦ (1 : ℝ)) := L.smul B _
      _ = B := by rw [abs_of_nonneg hB, L.apply_one' hne, mul_one]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hv0 : v = 0 := Subsingleton.elim v 0
    rw [hv0, L.map_zero]
    exact hB

/-- Unit vector normalization `L (fun _ ↦ 1) = 1` on nonempty finite index types. -/
theorem apply_one (h : Nonempty ι) : L (fun _ ↦ 1) = 1 :=
  L.apply_one' h

end MeanDominantNorm

/-- The $L_1$ mean-dominant norm `(|ι|⁻¹) ∑ i, |x i|` (`§1 Eq. (2)`). -/
@[expose] def l1MeanDominantNorm (ι : Type*) [Fintype ι] : MeanDominantNorm ι where
  toFun x := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |x i|
  nonneg' x := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  eq_zero_iff' x := by
    by_cases hne : Nonempty ι
    · have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [mul_eq_zero, inv_eq_zero, or_iff_right hcard.ne',
        Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (x i))]
      simp [funext_iff]
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp [Subsingleton.elim x 0]
  smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
    ring
  add_le' x y := by
    have hsum : ∑ i : ι, |x i + y i| ≤ ∑ i : ι, |x i| + ∑ i : ι, |y i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
    calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |x i + y i|
        ≤ (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, |x i| + ∑ i : ι, |y i|) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = _ := by ring
  abs_mono' x y h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h i)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  mean_le' _ := le_rfl
  apply_one' hne := by
    have hne' : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hne']

/-- The $L_2$ mean-dominant norm `√((|ι|⁻¹) ∑ i, x i ^ 2)` (`§1 Eq. (2)`). -/
@[expose] def l2MeanDominantNorm (ι : Type*) [Fintype ι] : MeanDominantNorm ι where
  toFun x := √((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i ^ 2)
  nonneg' _ := Real.sqrt_nonneg _
  eq_zero_iff' x := by
    by_cases hne : Nonempty ι
    · have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hnn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i ^ 2 := by positivity
      rw [Real.sqrt_eq_zero hnn, mul_eq_zero, inv_eq_zero, or_iff_right hcard.ne',
        Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i))]
      simp [funext_iff]
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp [Subsingleton.elim x 0]
  smul' c x := by
    have heq : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (c * x i) ^ 2 =
        c ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i ^ 2) := by
      simp_rw [mul_pow, ← Finset.mul_sum]; ring
    simp only [Pi.smul_apply, smul_eq_mul, heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  add_le' x y := by
    let a := √((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i ^ 2)
    let b := √((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, y i ^ 2)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg ha hb, ?_⟩
    have hcs : (∑ i : ι, |x i| * |y i|) ^ 2 ≤
        (∑ i : ι, x i ^ 2) * (∑ i : ι, y i ^ 2) := by
      simpa only [sq_abs] using
        (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun i ↦ |x i|) (fun i ↦ |y i|))
    have hcs' : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i * y i ≤ a * b := by
      have h1 : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i * y i ≤
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |x i| * |y i| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
        rw [← abs_mul]
        exact le_abs_self _
      have hsq : ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |x i| * |y i|) ^ 2 ≤ (a * b) ^ 2 := by
        rw [mul_pow, mul_pow]
        dsimp only [a, b]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        calc ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (∑ i : ι, |x i| * |y i|) ^ 2
            ≤ ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ((∑ i : ι, x i ^ 2) * (∑ i : ι, y i ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i ^ 2) *
                ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, y i ^ 2) := by ring
      have h2 := (Real.sqrt_sq (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, |x i| * |y i|)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg ha hb)))
      exact h1.trans h2
    have hexp : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (x i + y i) ^ 2 =
        a ^ 2 + 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i * y i) + b ^ 2 := by
      dsimp only [a, b]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hsum : ∑ i : ι, (x i + y i) ^ 2 =
          ∑ i : ι, x i ^ 2 + 2 * ∑ i : ι, x i * y i + ∑ i : ι, y i ^ 2 := by
        simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum]
      ring
    simp only [Pi.add_apply]
    rw [hexp, add_sq]
    linarith
  abs_mono' x y h := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _)))
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (x i), h i]) (h i)
  mean_le' x := by
    by_cases hne : Nonempty ι
    · have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        sq_abs] at hcs
      have hsq : ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |x i|) ^ 2 ≤
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i ^ 2 := by
        rw [mul_pow, inv_pow]
        calc ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (∑ i : ι, |x i|) ^ 2
            ≤ ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ((Fintype.card ι : ℝ) * ∑ i : ι, x i ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i ^ 2 := by field_simp [hcard.ne']
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp [Subsingleton.elim x 0]
  apply_one' hne := by
    have hne' : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hne']

/-- The $L_\infty$ mean-dominant norm `⨆ i, |x i|` (`§1 Eq. (2)`). -/
@[expose] def lInfMeanDominantNorm (ι : Type*) [Fintype ι] : MeanDominantNorm ι where
  toFun x := ⨆ i : ι, |x i|
  nonneg' x := by
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      exact (abs_nonneg (x i₀)).trans (le_ciSup (Finite.bddAbove_range fun i ↦ |x i|) i₀)
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp
  eq_zero_iff' x := by
    by_cases hne : Nonempty ι
    · constructor
      · intro hx
        ext i
        exact abs_eq_zero.mp (le_antisymm
          (hx ▸ le_ciSup (Finite.bddAbove_range fun j ↦ |x j|) i) (abs_nonneg _))
      · rintro rfl; simp
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp [Subsingleton.elim x 0]
  smul' c x := by
    by_cases hne : Nonempty ι
    · apply le_antisymm
      · refine ciSup_le fun i ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (le_ciSup (Finite.bddAbove_range fun j ↦ |x j|) i) (abs_nonneg c)
      · by_cases hc : c = 0
        · subst hc; simp
        · rw [mul_comm |c|, ← le_div_iff₀ (abs_pos.mpr hc)]
          refine ciSup_le fun i ↦ ?_
          rw [le_div_iff₀ (abs_pos.mpr hc), mul_comm |x i|]
          have h1 : |c * x i| ≤ ⨆ j : ι, |(c • x) j| :=
            le_ciSup (Finite.bddAbove_range fun j ↦ |(c • x) j|) i
          rwa [abs_mul] at h1
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp
  add_le' x y := by
    by_cases hne : Nonempty ι
    · refine ciSup_le fun i ↦ ?_
      exact (abs_add_le (x i) (y i)).trans
        (add_le_add (le_ciSup (Finite.bddAbove_range fun j ↦ |x j|) i)
          (le_ciSup (Finite.bddAbove_range fun j ↦ |y j|) i))
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp
  abs_mono' x y h := by
    by_cases hne : Nonempty ι
    · exact ciSup_le fun i ↦ (h i).trans (le_ciSup (Finite.bddAbove_range fun j ↦ |y j|) i)
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp
  mean_le' x := by
    by_cases hne : Nonempty ι
    · have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hsum : ∑ i : ι, |x i| ≤ (Fintype.card ι : ℝ) * ⨆ i : ι, |x i| := by
        calc ∑ i : ι, |x i|
            ≤ ∑ _ : ι, ⨆ j : ι, |x j| :=
              Finset.sum_le_sum fun i _ ↦ le_ciSup (Finite.bddAbove_range fun j ↦ |x j|) i
          _ = (Fintype.card ι : ℝ) * ⨆ j : ι, |x j| := by simp
      calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |x i|
          ≤ (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * ⨆ j : ι, |x j|) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)
        _ = ⨆ j : ι, |x j| := inv_mul_cancel_left₀ hcard.ne' _
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp
  apply_one' hne := by
    have : Nonempty ι := hne
    obtain ⟨i₀⟩ := hne
    exact le_antisymm (ciSup_le fun _ ↦ by norm_num)
      (le_ciSup_of_le (Finite.bddAbove_range _) i₀ (by norm_num))

/-- Evaluation of `l1MeanDominantNorm`. -/
@[simp]
theorem l1MeanDominantNorm_apply (ι : Type*) [Fintype ι] (x : ι → ℝ) :
    l1MeanDominantNorm ι x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |x i| :=
  rfl

/-- Evaluation of `l2MeanDominantNorm`. -/
@[simp]
theorem l2MeanDominantNorm_apply (ι : Type*) [Fintype ι] (x : ι → ℝ) :
    l2MeanDominantNorm ι x = √((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i ^ 2) :=
  rfl

/-- Evaluation of `lInfMeanDominantNorm`. -/
@[simp]
theorem lInfMeanDominantNorm_apply (ι : Type*) [Fintype ι] (x : ι → ℝ) :
    lInfMeanDominantNorm ι x = ⨆ i : ι, |x i| :=
  rfl

/-- Lower mean-dominance inequality `L₁(x) ≤ L(x)` for any Carlstein mean-dominant norm
(`main_arxiv.tex:1436`). -/
theorem l1MeanDominantNorm_le {ι : Type*} [Fintype ι] (L : MeanDominantNorm ι) (x : ι → ℝ) :
    l1MeanDominantNorm ι x ≤ L x :=
  L.mean_le x

/-- Upper supremum bound `L(x) ≤ L_∞(x)` for any Carlstein mean-dominant norm
(`main_arxiv.tex:1436`). -/
theorem le_lInfMeanDominantNorm {ι : Type*} [Fintype ι] (L : MeanDominantNorm ι) (x : ι → ℝ) :
    L x ≤ lInfMeanDominantNorm ι x := by
  refine L.le_of_forall_abs_le ((lInfMeanDominantNorm ι).nonneg x) fun i ↦ ?_
  rw [lInfMeanDominantNorm_apply]
  exact le_ciSup (Finite.bddAbove_range fun j ↦ |x j|) i

end MeanDominantNorms

/-! ### 2. Empirical CDF, Non-Parametric CUSUM, and Aggregation -/

section EmpiricalAndCusum

/-- Sample empirical cumulative distribution function `\hat{F}_T(u)` (`§2.1 Eq. (4)`)
on `1 ≤ t ≤ T`. -/
@[expose] def ecdf (X : ℕ → ℝ) (T : ℕ) (u : ℝ) : ℝ :=
  ((T : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, if X t ≤ u then (1 : ℝ) else 0

/-- Unfolding identity for `ecdf`. -/
theorem ecdf_def (X : ℕ → ℝ) (T : ℕ) (u : ℝ) :
    ecdf X T u = ((T : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, if X t ≤ u then (1 : ℝ) else 0 :=
  rfl

/-- Definitional bridge to `ProbabilityTheory.empiricalCdf` on `Fin (n + 1)`. -/
theorem ecdf_succ_eq_empiricalCdf (X : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    ecdf X (n + 1) u = ProbabilityTheory.empiricalCdf (fun k ↦ X (k + 1)) n u := by
  rw [ecdf, ProbabilityTheory.empiricalCdf_apply]
  congr 1
  have h1 : ∑ t ∈ Finset.Icc 1 (n + 1), (if X t ≤ u then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.range (n + 1), (if X (k + 1) ≤ u then (1 : ℝ) else 0) := by
    rw [show Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) by rfl, Finset.sum_Ico_eq_sum_range]
    simp only [show n + 2 - 1 = n + 1 by omega]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [add_comm 1]
  rw [h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : X (k + 1) ≤ u <;> simp [h]

/-- Non-parametric CUSUM contrast `\tilde{B}_{s,e}^b(u)` (`§2.1 Eq. (5)`). -/
@[expose] def nonparamCusum (X : ℕ → ℝ) (s b e : ℕ) (u : ℝ) : ℝ :=
  √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
      (∑ t ∈ Finset.Icc s b, if X t ≤ u then (1 : ℝ) else 0) -
    √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
      (∑ t ∈ Finset.Icc (b + 1) e, if X t ≤ u then (1 : ℝ) else 0)

/-- Unfolding identity for `nonparamCusum`. -/
theorem nonparamCusum_def (X : ℕ → ℝ) (s b e : ℕ) (u : ℝ) :
    nonparamCusum X s b e u =
      √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
          (∑ t ∈ Finset.Icc s b, if X t ≤ u then (1 : ℝ) else 0) -
        √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
          (∑ t ∈ Finset.Icc (b + 1) e, if X t ≤ u then (1 : ℝ) else 0) :=
  rfl

/-- Population non-parametric CUSUM `\tilde{F}_{s,e}^b(u)` (`App. B Eq. (16)`). -/
@[expose] def popCusum (F : ℕ → Measure ℝ) (s b e : ℕ) (u : ℝ) : ℝ :=
  √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
      (∑ t ∈ Finset.Icc s b, cdf (F t) u) -
    √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
      (∑ t ∈ Finset.Icc (b + 1) e, cdf (F t) u)

/-- Unfolding identity for `popCusum`. -/
theorem popCusum_def (F : ℕ → Measure ℝ) (s b e : ℕ) (u : ℝ) :
    popCusum F s b e u =
      √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
          (∑ t ∈ Finset.Icc s b, cdf (F t) u) -
        √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
          (∑ t ∈ Finset.Icc (b + 1) e, cdf (F t) u) :=
  rfl

/-- Sample-evaluated vector `\boldsymbol{\tilde{B}}_{s,e}^b` (`Supp. §S3 Eq. (S11)`). -/
@[expose] def aggVec (X : ℕ → ℝ) (T s b e : ℕ) : Fin T → ℝ :=
  fun i ↦ nonparamCusum X s b e (X (i.val + 1))

/-- Coordinate evaluation of `aggVec`. -/
@[simp]
theorem aggVec_apply (X : ℕ → ℝ) (T s b e : ℕ) (i : Fin T) :
    aggVec X T s b e i = nonparamCusum X s b e (X (i.val + 1)) :=
  rfl

/-- Sample-evaluated population vector `\boldsymbol{\tilde{F}}_{s,e}^b`
(`Supp. §S3 Eq. (S11)`). -/
@[expose] def popAggVec (X : ℕ → ℝ) (F : ℕ → Measure ℝ) (T s b e : ℕ) : Fin T → ℝ :=
  fun i ↦ popCusum F s b e (X (i.val + 1))

/-- Coordinate evaluation of `popAggVec`. -/
@[simp]
theorem popAggVec_apply (X : ℕ → ℝ) (F : ℕ → Measure ℝ) (T s b e : ℕ) (i : Fin T) :
    popAggVec X F T s b e i = popCusum F s b e (X (i.val + 1)) :=
  rfl

/-- Aggregated CUSUM contrast value `v_b = L(\boldsymbol{y}_b)` (`AGGREGATION`). -/
@[expose] def aggregation (X : ℕ → ℝ) (T s e : ℕ) (L : MeanDominantNorm (Fin T)) (b : ℕ) : ℝ :=
  L (aggVec X T s b e)

/-- Unfolding identity for `aggregation`. -/
theorem aggregation_def (X : ℕ → ℝ) (T s e : ℕ) (L : MeanDominantNorm (Fin T)) (b : ℕ) :
    aggregation X T s e L b = L (aggVec X T s b e) :=
  rfl

/-- When `b < e`, the CUSUM left and right weights satisfy `(b-s+1) w_L = (e-b) w_R`. -/
theorem cusum_weights_balanced {s b e : ℕ} (hbe : b < e) :
    ((b - s + 1 : ℕ) : ℝ) *
        √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) =
      ((e - b : ℕ) : ℝ) *
        √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) := by
  have hl : (0 : ℝ) < ((b - s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : (0 : ℝ) < ((e - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : (0 : ℝ) < ((e - s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq :
      (((b - s + 1 : ℕ) : ℝ) *
          √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))) ^ 2 =
        (((e - b : ℕ) : ℝ) *
          √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hl.ne', hr.ne', ht.ne']
  exact (Real.sqrt_sq (by positivity)).symm.trans
    ((congrArg Real.sqrt hsq).trans (Real.sqrt_sq (by positivity)))

/-- When `s ≤ b < e`, the squared CUSUM weights sum to `1`. -/
theorem cusum_weights_sq_sum {s b e : ℕ} (hsb : s ≤ b) (hbe : b < e) :
    ((b - s + 1 : ℕ) : ℝ) *
        (√(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))) ^ 2 +
      ((e - b : ℕ) : ℝ) *
        (√(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))) ^ 2 = 1 := by
  have hl : (0 : ℝ) < ((b - s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : (0 : ℝ) < ((e - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : (0 : ℝ) < ((e - s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : ((b - s + 1 : ℕ) : ℝ) + ((e - b : ℕ) : ℝ) = ((e - s + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show b - s + 1 + (e - b) = e - s + 1 by omega)
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hl.ne', hr.ne', ht.ne']
  nlinarith [hsum]

/-- If all `F t` (`s ≤ t ≤ e`) agree with a single measure `μ`, then `popCusum F s b e u = 0`. -/
theorem popCusum_eq_zero_of_const {F : ℕ → Measure ℝ} {μ : Measure ℝ} {s b e : ℕ}
    (hsb : s ≤ b) (hbe : b < e) (hconst : ∀ t ∈ Finset.Icc s e, F t = μ) (u : ℝ) :
    popCusum F s b e u = 0 := by
  rw [popCusum]
  have hL : ∑ t ∈ Finset.Icc s b, cdf (F t) u = ((b - s + 1 : ℕ) : ℝ) * cdf μ u := by
    have heq : ∑ t ∈ Finset.Icc s b, cdf (F t) u = ∑ _ ∈ Finset.Icc s b, cdf μ u :=
      Finset.sum_congr rfl fun t ht ↦ by
        rw [hconst t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.1 ht).1,
          (Finset.mem_Icc.1 ht).2.trans hbe.le⟩)]
    rw [heq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show b + 1 - s = b - s + 1 by omega]
  have hR : ∑ t ∈ Finset.Icc (b + 1) e, cdf (F t) u = ((e - b : ℕ) : ℝ) * cdf μ u := by
    have heq : ∑ t ∈ Finset.Icc (b + 1) e, cdf (F t) u = ∑ _ ∈ Finset.Icc (b + 1) e, cdf μ u :=
      Finset.sum_congr rfl fun t ht ↦ by
        rw [hconst t (Finset.mem_Icc.mpr ⟨hsb.trans (by
          have := (Finset.mem_Icc.1 ht).1; omega), (Finset.mem_Icc.1 ht).2⟩)]
    rw [heq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show e + 1 - (b + 1) = e - b by omega]
  rw [hL, hR]
  have hbal := cusum_weights_balanced (s := s) hbe
  rw [show √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
        (((b - s + 1 : ℕ) : ℝ) * cdf μ u) =
      (((b - s + 1 : ℕ) : ℝ) *
        √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))) * cdf μ u
    by ring,
    show √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
        (((e - b : ℕ) : ℝ) * cdf μ u) =
      (((e - b : ℕ) : ℝ) *
        √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))) * cdf μ u
    by ring, hbal, sub_self]

end EmpiricalAndCusum

/-! ### 3. Change-Point Model, Expanding Intervals, and NPID Algorithm -/

section ModelAndNpid

/-- Strictly increasing partition `0 = r_0 < r_1 < ... < r_N < r_{N+1} = T`
(`§1 Eq. (1)`). -/
@[expose] def IsChangePointPartition (T N : ℕ) (r : ℕ → ℕ) : Prop :=
  r 0 = 0 ∧ r (N + 1) = T ∧ ∀ k ≤ N, r k < r (k + 1)

/-- Unfolding equivalence for `IsChangePointPartition`. -/
theorem isChangePointPartition_iff (T N : ℕ) (r : ℕ → ℕ) :
    IsChangePointPartition T N r ↔ r 0 = 0 ∧ r (N + 1) = T ∧ ∀ k ≤ N, r k < r (k + 1) :=
  Iff.rfl

/-- Monotonicity on `[0, N + 1]` for a change-point partition. -/
theorem IsChangePointPartition.mono {T N : ℕ} {r : ℕ → ℕ}
    (hr : IsChangePointPartition T N r) {a b : ℕ} (ha : a ≤ b) (hb : b ≤ N + 1) :
    r a ≤ r b := by
  have hstep : ∀ d : ℕ, a + d ≤ N + 1 → r a ≤ r (a + d) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (hr.2.2 (a + d) (by omega)).le
  simpa only [Nat.add_sub_of_le ha] using hstep (b - a) (by omega)

/-- Strict monotonicity on `[0, N + 1]` for a change-point partition. -/
theorem IsChangePointPartition.strictMono {T N : ℕ} {r : ℕ → ℕ}
    (hr : IsChangePointPartition T N r) {a b : ℕ} (ha : a < b) (hb : b ≤ N + 1) :
    r a < r b :=
  lt_of_lt_of_le (hr.2.2 a (by omega)) (hr.mono ha hb)

/-- Segment index `k ∈ {1, ..., N + 1}` containing time `t ∈ {1, ..., T}`: the smallest `k`
with `t ≤ r k`. -/
@[expose] def timeSegment (N : ℕ) (r : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((List.range' 1 (N + 1)).find? fun k ↦ t ≤ r k).getD (N + 1)

/-- Unfolding identity for `timeSegment`. -/
theorem timeSegment_def (N : ℕ) (r : ℕ → ℕ) (t : ℕ) :
    timeSegment N r t = ((List.range' 1 (N + 1)).find? fun k ↦ t ≤ r k).getD (N + 1) :=
  rfl

private lemma find?_range'_ge {r : ℕ → ℕ} {t a m : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hlt : r (a - 1) < t) (hle : t ≤ r (a + m - 1)) :
    ∃ k, ((List.range' a m).find? fun j ↦ decide (t ≤ r j)) = some k ∧
      a ≤ k ∧ k ≤ a + m - 1 ∧ r (k - 1) + 1 ≤ t ∧ t ≤ r k := by
  induction m generalizing a with
  | zero => omega
  | succ m' ih =>
    rw [List.range'_succ, List.find?_cons]
    by_cases hta : t ≤ r a
    · simp only [decide_eq_true hta]
      exact ⟨a, rfl, le_rfl, by omega, by omega, hta⟩
    · simp only [decide_eq_false hta]
      cases m' with
      | zero =>
        rw [show a + 1 - 1 = a by omega] at hle
        exact absurd hle hta
      | succ m'' =>
        have hlt' : r (a + 1 - 1) < t := by
          simpa only [Nat.add_sub_cancel] using Nat.lt_of_not_ge hta
        have hle' : t ≤ r (a + 1 + (m'' + 1) - 1) := by
          simpa only [show a + 1 + (m'' + 1) - 1 = a + (m'' + 1 + 1) - 1 by omega] using hle
        obtain ⟨k, hk_eq, hk1, hk2, h1, h2⟩ := ih (by omega) (by omega) hlt' hle'
        exact ⟨k, hk_eq, by omega, by omega, h1, h2⟩

/-- Segment characterization: for `1 ≤ t ≤ T`, `timeSegment N r t = k` iff `1 ≤ k ≤ N + 1` and
`r (k - 1) + 1 ≤ t ≤ r k`. -/
theorem IsChangePointPartition.timeSegment_eq_iff {T N : ℕ} {r : ℕ → ℕ}
    (hr : IsChangePointPartition T N r) {t k : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    timeSegment N r t = k ↔ 1 ≤ k ∧ k ≤ N + 1 ∧ r (k - 1) + 1 ≤ t ∧ t ≤ r k := by
  have hlt0 : r (1 - 1) < t := by
    simp only [Nat.sub_self, hr.1]
    exact ht1
  have hleN : t ≤ r (1 + (N + 1) - 1) := by
    simpa only [show 1 + (N + 1) - 1 = N + 1 by omega, hr.2.1] using htT
  obtain ⟨k₀, hk₀_eq, hk₀1, hk₀2, hk₀_lo, hk₀_hi⟩ :=
    find?_range'_ge (by omega : 1 ≤ N + 1) le_rfl hlt0 hleN
  have hts : timeSegment N r t = k₀ := by
    rw [timeSegment_def, hk₀_eq, Option.getD_some]
  rw [hts]
  constructor
  · rintro rfl
    exact ⟨hk₀1, by omega, hk₀_lo, hk₀_hi⟩
  · rintro ⟨hk1, hkN, hk_lo, hk_hi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : r k₀ ≤ r (k - 1) := hr.mono (by omega) (by omega)
      omega
    · have hmono : r k ≤ r (k₀ - 1) := hr.mono (by omega) (by omega)
      omega

/-- `IsPiecewiseLaw P X T N r segDist`: the statistical model (`§1 Eq. (1)`) where
`X_1, ..., X_T` are mutually independent measurable random variables with `X_t ~ segDist k`
on `r_{k-1} + 1 ≤ t ≤ r_k` and distinct adjacent distributions `segDist k ≠ segDist (k + 1)`. -/
@[expose] def IsPiecewiseLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (T N : ℕ) (r : ℕ → ℕ) (segDist : ℕ → Measure ℝ) : Prop :=
  IsChangePointPartition T N r ∧
    (∀ k, 1 ≤ k → k ≤ N + 1 → IsProbabilityMeasure (segDist k)) ∧
    (∀ k, 1 ≤ k → k ≤ N → segDist k ≠ segDist (k + 1)) ∧
    (∀ t, 1 ≤ t → t ≤ T → Measurable (X t)) ∧
    iIndepFun (fun i : Fin T ↦ X (i.val + 1)) P ∧
    (∀ k, 1 ≤ k → k ≤ N + 1 → ∀ t, r (k - 1) + 1 ≤ t → t ≤ r k → P.map (X t) = segDist k)

/-- Unfolding equivalence for `IsPiecewiseLaw`. -/
theorem isPiecewiseLaw_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (T N : ℕ) (r : ℕ → ℕ) (segDist : ℕ → Measure ℝ) :
    IsPiecewiseLaw P X T N r segDist ↔
      IsChangePointPartition T N r ∧
        (∀ k, 1 ≤ k → k ≤ N + 1 → IsProbabilityMeasure (segDist k)) ∧
        (∀ k, 1 ≤ k → k ≤ N → segDist k ≠ segDist (k + 1)) ∧
        (∀ t, 1 ≤ t → t ≤ T → Measurable (X t)) ∧
        iIndepFun (fun i : Fin T ↦ X (i.val + 1)) P ∧
        (∀ k, 1 ≤ k → k ≤ N + 1 → ∀ t, r (k - 1) + 1 ≤ t → t ≤ r k →
          P.map (X t) = segDist k) :=
  Iff.rfl

/-- Individual segment length `\delta_j = r_j - r_{j-1}` (`§2.2 Eq. (9)`). -/
@[expose] def segSpacing (r : ℕ → ℕ) (j : ℕ) : ℕ := r j - r (j - 1)

/-- Unfolding identity for `segSpacing`. -/
theorem segSpacing_def (r : ℕ → ℕ) (j : ℕ) : segSpacing r j = r j - r (j - 1) := rfl

/-- Minimum segment length `\delta_T = \min_{j=1,...,N+1} (r_j - r_{j-1})`
(`§2.1 Eq. (6)`). -/
@[expose] def minSpacing (N : ℕ) (r : ℕ → ℕ) : ℕ :=
  (Finset.Icc 1 (N + 1)).inf' (Finset.nonempty_Icc.mpr (by omega)) (segSpacing r)

/-- Unfolding identity for `minSpacing`. -/
theorem minSpacing_def (N : ℕ) (r : ℕ → ℕ) :
    minSpacing N r =
      (Finset.Icc 1 (N + 1)).inf' (Finset.nonempty_Icc.mpr (by omega)) (segSpacing r) :=
  rfl

/-- Minimum spacing upper bound on each segment `1 ≤ j ≤ N + 1`. -/
theorem minSpacing_le {N : ℕ} {r : ℕ → ℕ} {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ N + 1) :
    minSpacing N r ≤ segSpacing r j :=
  Finset.inf'_le (segSpacing r) (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)

/-- Lower-bound equivalence for `minSpacing`. -/
theorem le_minSpacing_iff {N d : ℕ} {r : ℕ → ℕ} :
    d ≤ minSpacing N r ↔ ∀ j, 1 ≤ j → j ≤ N + 1 → d ≤ segSpacing r j := by
  simp only [minSpacing_def, Finset.le_inf'_iff, Finset.mem_Icc, and_imp]

/-- Minimum segment spacing is strictly positive for any valid change-point partition. -/
theorem minSpacing_pos {T N : ℕ} {r : ℕ → ℕ} (hr : IsChangePointPartition T N r) :
    0 < minSpacing N r := by
  rw [← Nat.succ_le_iff, le_minSpacing_iff]
  intro j hj1 hj2
  rw [segSpacing_def]
  have hlt := hr.2.2 (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hlt
  omega

/-- Number of expanding blocks `K = ⌈T / λ_T⌉` (`§2.1 Eq. (7)`). -/
@[expose] def numBlocks (T lam : ℕ) : ℕ := (T + lam - 1) / lam

/-- Unfolding identity for `numBlocks`. -/
theorem numBlocks_def (T lam : ℕ) : numBlocks T lam = (T + lam - 1) / lam := rfl

/-- Right-expanding grid endpoint `c_j^r = min (j * λ_T + 1) T` (`j ∈ 1..K`). -/
@[expose] def rightGridPoint (T lam j : ℕ) : ℕ := min (j * lam + 1) T

/-- Unfolding identity for `rightGridPoint`. -/
theorem rightGridPoint_def (T lam j : ℕ) : rightGridPoint T lam j = min (j * lam + 1) T := rfl

/-- Left-expanding grid startpoint `c_j^l = max (T - j * λ_T) 1` (`j ∈ 1..K`). -/
@[expose] def leftGridPoint (T lam j : ℕ) : ℕ :=
  if T ≤ j * lam + 1 then 1 else T - j * lam

/-- Unfolding identity for `leftGridPoint`. -/
theorem leftGridPoint_def (T lam j : ℕ) :
    leftGridPoint T lam j = if T ≤ j * lam + 1 then 1 else T - j * lam := rfl

/-- Right-expanding interval endpoints `R_{s,e}` (`§2.1 Eq. (8)`). -/
@[expose] def rightEndpoints (T lam s e : ℕ) : List ℕ :=
  ((List.range' 1 (numBlocks T lam)).map (rightGridPoint T lam)).filter
    (fun x ↦ s < x ∧ x < e) ++ [e]

/-- Unfolding identity for `rightEndpoints`. -/
theorem rightEndpoints_def (T lam s e : ℕ) :
    rightEndpoints T lam s e =
      ((List.range' 1 (numBlocks T lam)).map (rightGridPoint T lam)).filter
        (fun x ↦ s < x ∧ x < e) ++ [e] := rfl

/-- Left-expanding interval startpoints `L_{s,e}` (`§2.1 Eq. (8)`). -/
@[expose] def leftEndpoints (T lam s e : ℕ) : List ℕ :=
  ((List.range' 1 (numBlocks T lam)).map (leftGridPoint T lam)).filter
    (fun x ↦ s < x ∧ x < e) ++ [s]

/-- Unfolding identity for `leftEndpoints`. -/
theorem leftEndpoints_def (T lam s e : ℕ) :
    leftEndpoints T lam s e =
      ((List.range' 1 (numBlocks T lam)).map (leftGridPoint T lam)).filter
        (fun x ↦ s < x ∧ x < e) ++ [s] := rfl

/-- Every endpoint `e'` in `rightEndpoints T lam s e` satisfies `s < e' ≤ e` when `s < e`. -/
theorem mem_rightEndpoints_bounds {T lam s e e' : ℕ} (hse : s < e)
    (he' : e' ∈ rightEndpoints T lam s e) : s < e' ∧ e' ≤ e := by
  simp only [rightEndpoints, List.mem_append, List.mem_filter, List.mem_map,
    List.mem_range', List.mem_singleton, decide_eq_true_eq] at he'
  rcases he' with ⟨⟨j, _, rfl⟩, hs, he⟩ | rfl
  · exact ⟨hs, he.le⟩
  · exact ⟨hse, le_rfl⟩

/-- Every startpoint `s'` in `leftEndpoints T lam s e` satisfies `s ≤ s' < e` when `s < e`. -/
theorem mem_leftEndpoints_bounds {T lam s e s' : ℕ} (hse : s < e)
    (hs' : s' ∈ leftEndpoints T lam s e) : s ≤ s' ∧ s' < e := by
  simp only [leftEndpoints, List.mem_append, List.mem_filter, List.mem_map,
    List.mem_range', List.mem_singleton, decide_eq_true_eq] at hs'
  rcases hs' with ⟨⟨j, _, rfl⟩, hs, he⟩ | rfl
  · exact ⟨hs.le, he⟩
  · exact ⟨le_rfl, hse⟩

/-- Alternating right/left interval schedule `(isRight, s*, e*)` on `[s, e]`. -/
def interleaveIntervals (s e : ℕ) : List ℕ → List ℕ → List (Bool × ℕ × ℕ)
  | [], [] => []
  | e' :: rs, [] => (true, s, e') :: interleaveIntervals s e rs []
  | [], s' :: ls => (false, s', e) :: interleaveIntervals s e [] ls
  | e' :: rs, s' :: ls =>
      (true, s, e') :: (false, s', e) :: interleaveIntervals s e rs ls

@[simp]
theorem interleaveIntervals_nil_nil (s e : ℕ) :
    interleaveIntervals s e [] [] = [] := by
  simp [interleaveIntervals]

@[simp]
theorem interleaveIntervals_cons_nil (s e e' : ℕ) (rs : List ℕ) :
    interleaveIntervals s e (e' :: rs) [] = (true, s, e') :: interleaveIntervals s e rs [] := by
  simp [interleaveIntervals]

@[simp]
theorem interleaveIntervals_nil_cons (s e s' : ℕ) (ls : List ℕ) :
    interleaveIntervals s e [] (s' :: ls) = (false, s', e) :: interleaveIntervals s e [] ls := by
  simp [interleaveIntervals]

@[simp]
theorem interleaveIntervals_cons_cons (s e e' s' : ℕ) (rs ls : List ℕ) :
    interleaveIntervals s e (e' :: rs) (s' :: ls) =
      (true, s, e') :: (false, s', e) :: interleaveIntervals s e rs ls := by
  simp [interleaveIntervals]

/-- Maximizing split point `b* = argmax_{s ≤ b < e} v_b` in `[s, e)`. -/
@[expose] def intervalArgmax (X : ℕ → ℝ) (T s e : ℕ) (L : MeanDominantNorm (Fin T)) : ℕ :=
  if hse : s < e then
    Classical.choose (Finset.exists_mem_eq_sup' (Finset.nonempty_Ico.mpr hse)
      (aggregation X T s e L))
  else s

/-- Unfolding identity for `intervalArgmax`. -/
theorem intervalArgmax_def (X : ℕ → ℝ) (T s e : ℕ) (L : MeanDominantNorm (Fin T)) :
    intervalArgmax X T s e L =
      if hse : s < e then
        Classical.choose (Finset.exists_mem_eq_sup' (Finset.nonempty_Ico.mpr hse)
          (aggregation X T s e L))
      else s := rfl

/-- Bounds `s ≤ intervalArgmax X T s e L < e` whenever `s < e`. -/
theorem intervalArgmax_mem {X : ℕ → ℝ} {T s e : ℕ} {L : MeanDominantNorm (Fin T)}
    (hse : s < e) : s ≤ intervalArgmax X T s e L ∧ intervalArgmax X T s e L < e := by
  rw [intervalArgmax]
  simp only [hse, ↓reduceDIte]
  exact Finset.mem_Ico.mp (Classical.choose_spec
    (Finset.exists_mem_eq_sup' (Finset.nonempty_Ico.mpr hse) (aggregation X T s e L))).1

/-- Maximality: `aggregation X T s e L b ≤ aggregation X T s e L (intervalArgmax X T s e L)`
for all `b ∈ [s, e)`. -/
theorem le_aggregation_intervalArgmax {X : ℕ → ℝ} {T s e : ℕ} {L : MeanDominantNorm (Fin T)}
    (hse : s < e) {b : ℕ} (hsb : s ≤ b) (hbe : b < e) :
    aggregation X T s e L b ≤ aggregation X T s e L (intervalArgmax X T s e L) := by
  have heq : (Finset.Ico s e).sup' (Finset.nonempty_Ico.mpr hse) (aggregation X T s e L) =
      aggregation X T s e L (intervalArgmax X T s e L) := by
    rw [intervalArgmax]
    simp only [hse, ↓reduceDIte]
    exact (Classical.choose_spec
      (Finset.exists_mem_eq_sup' (Finset.nonempty_Ico.mpr hse) (aggregation X T s e L))).2
  rw [← heq]
  exact Finset.le_sup' (aggregation X T s e L) (Finset.mem_Ico.mpr ⟨hsb, hbe⟩)

/-- First interval in the alternating schedule `[s, e]` whose maximum aggregated contrast
strictly exceeds `zeta`. -/
@[expose] def firstDetection (X : ℕ → ℝ) (T s e lam : ℕ) (zeta : ℝ)
    (L : MeanDominantNorm (Fin T)) : Option (Bool × ℕ × ℕ) :=
  (interleaveIntervals s e (rightEndpoints T lam s e) (leftEndpoints T lam s e)).find?
    fun p ↦ decide (p.2.1 < p.2.2 ∧ zeta < aggregation X T p.2.1 p.2.2 L
      (intervalArgmax X T p.2.1 p.2.2 L))

/-- Unfolding identity for `firstDetection`. -/
theorem firstDetection_def (X : ℕ → ℝ) (T s e lam : ℕ) (zeta : ℝ)
    (L : MeanDominantNorm (Fin T)) :
    firstDetection X T s e lam zeta L =
      (interleaveIntervals s e (rightEndpoints T lam s e) (leftEndpoints T lam s e)).find?
        fun p ↦ decide (p.2.1 < p.2.2 ∧ zeta < aggregation X T p.2.1 p.2.2 L
          (intervalArgmax X T p.2.1 p.2.2 L)) := rfl

/-- Every entry of `interleaveIntervals s e R L_ep` satisfies `R`/`L_ep` bounds, ensuring
strict progress of interval length `e - s`. -/
private lemma interleaveIntervals_mem {T lam s e : ℕ} (hse : s < e)
    {isR : Bool} {s' e' : ℕ}
    (hp : (isR, s', e') ∈
      interleaveIntervals s e (rightEndpoints T lam s e) (leftEndpoints T lam s e)) :
    (isR = true ∧ s' = s ∧ s < e' ∧ e' ≤ e) ∨ (isR = false ∧ e' = e ∧ s ≤ s' ∧ s' < e) := by
  suffices h : ∀ R L_ep, (∀ x ∈ R, s < x ∧ x ≤ e) → (∀ y ∈ L_ep, s ≤ y ∧ y < e) →
      (isR, s', e') ∈ interleaveIntervals s e R L_ep →
      (isR = true ∧ s' = s ∧ s < e' ∧ e' ≤ e) ∨
        (isR = false ∧ e' = e ∧ s ≤ s' ∧ s' < e) from
    h _ _ (fun _ hx ↦ mem_rightEndpoints_bounds hse hx)
      (fun _ hy ↦ mem_leftEndpoints_bounds hse hy) hp
  intro R
  induction R with
  | nil =>
    intro L_ep _ hL hp'
    induction L_ep with
    | nil => simp at hp'
    | cons y ys ih =>
      simp only [interleaveIntervals_nil_cons, List.mem_cons, Prod.mk.injEq] at hp'
      rcases hp' with ⟨rfl, rfl, rfl⟩ | htail
      · right; exact ⟨rfl, rfl, hL s' List.mem_cons_self⟩
      · exact ih (fun z hz ↦ hL z (List.mem_cons_of_mem y hz)) htail
  | cons x xs ihR =>
    intro L_ep hR hL hp'
    cases L_ep with
    | nil =>
      simp only [interleaveIntervals_cons_nil, List.mem_cons, Prod.mk.injEq] at hp'
      rcases hp' with ⟨rfl, rfl, rfl⟩ | htail
      · left; exact ⟨rfl, rfl, hR e' List.mem_cons_self⟩
      · exact ihR [] (fun z hz ↦ hR z (List.mem_cons_of_mem x hz)) (fun _ h ↦ by simp at h) htail
    | cons y ys =>
      simp only [interleaveIntervals_cons_cons, List.mem_cons, Prod.mk.injEq] at hp'
      rcases hp' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | htail
      · left; exact ⟨rfl, rfl, hR e' List.mem_cons_self⟩
      · right; exact ⟨rfl, rfl, hL s' List.mem_cons_self⟩
      · exact ihR ys (fun z hz ↦ hR z (List.mem_cons_of_mem x hz))
          (fun z hz ↦ hL z (List.mem_cons_of_mem y hz)) htail

/-- Non-Parametric Isolate-Detect (`NONPARAMETRICISOLATEDETECT`, Section 2.1).
Returns the list of estimated change-points in detection order. -/
def npid (X : ℕ → ℝ) (T s e lam : ℕ) (zeta : ℝ) (L : MeanDominantNorm (Fin T)) : List ℕ :=
  if hse : s < e then
    match hfd : firstDetection X T s e lam zeta L with
    | none => []
    | some (true, s', e') =>
        have hmem : (true, s', e') ∈ interleaveIntervals s e
            (rightEndpoints T lam s e) (leftEndpoints T lam s e) := by
          rw [firstDetection] at hfd
          exact List.mem_of_find?_eq_some hfd
        have hbd : e - e' < e - s := by
          rcases interleaveIntervals_mem hse hmem with ⟨_, _, hs, he⟩ | ⟨habs, _⟩
          · omega
          · exact absurd habs (by decide)
        intervalArgmax X T s' e' L :: npid X T e' e lam zeta L
    | some (false, s', e') =>
        have hmem : (false, s', e') ∈ interleaveIntervals s e
            (rightEndpoints T lam s e) (leftEndpoints T lam s e) := by
          rw [firstDetection] at hfd
          exact List.mem_of_find?_eq_some hfd
        have hbd : s' - s < e - s := by
          rcases interleaveIntervals_mem hse hmem with ⟨habs, _⟩ | ⟨_, _, hs, he⟩
          · exact absurd habs (by decide)
          · omega
        intervalArgmax X T s' e' L :: npid X T s s' lam zeta L
  else []
termination_by e - s

/-- `npid` vanishes when `¬ s < e`. -/
theorem npid_eq_nil_of_not_lt {X : ℕ → ℝ} {T s e lam : ℕ} {zeta : ℝ}
    {L : MeanDominantNorm (Fin T)} (hse : ¬ s < e) :
    npid X T s e lam zeta L = [] := by
  rw [npid]; simp [hse]

/-- `npid` vanishes when `firstDetection` returns `none`. -/
theorem npid_eq_nil_of_none {X : ℕ → ℝ} {T s e lam : ℕ} {zeta : ℝ}
    {L : MeanDominantNorm (Fin T)} (hse : s < e)
    (hfd : firstDetection X T s e lam zeta L = none) :
    npid X T s e lam zeta L = [] := by
  rw [npid]; simp only [hse, ↓reduceDIte]; split <;> simp_all

/-- `npid` right-expanding recursive step when `firstDetection` returns `some (true, s', e')`. -/
theorem npid_eq_cons_true {X : ℕ → ℝ} {T s e lam s' e' : ℕ} {zeta : ℝ}
    {L : MeanDominantNorm (Fin T)} (hse : s < e)
    (hfd : firstDetection X T s e lam zeta L = some (true, s', e')) :
    npid X T s e lam zeta L =
      intervalArgmax X T s' e' L :: npid X T e' e lam zeta L := by
  rw [npid]; simp only [hse, ↓reduceDIte]; split <;> simp_all

/-- `npid` left-expanding recursive step when `firstDetection` returns `some (false, s', e')`. -/
theorem npid_eq_cons_false {X : ℕ → ℝ} {T s e lam s' e' : ℕ} {zeta : ℝ}
    {L : MeanDominantNorm (Fin T)} (hse : s < e)
    (hfd : firstDetection X T s e lam zeta L = some (false, s', e')) :
    npid X T s e lam zeta L =
      intervalArgmax X T s' e' L :: npid X T s s' lam zeta L := by
  rw [npid]; simp only [hse, ↓reduceDIte]; split <;> simp_all

/-- Full-sequence NPID output sorted in increasing order (`\hat{r}_1, ..., \hat{r}_{\hat{N}}`). -/
@[expose] def npidSorted (X : ℕ → ℝ) (T lam : ℕ) (zeta : ℝ) (L : MeanDominantNorm (Fin T)) :
    List ℕ :=
  (npid X T 1 T lam zeta L).mergeSort (· ≤ ·)

/-- Unfolding identity for `npidSorted`. -/
theorem npidSorted_def (X : ℕ → ℝ) (T lam : ℕ) (zeta : ℝ) (L : MeanDominantNorm (Fin T)) :
    npidSorted X T lam zeta L = (npid X T 1 T lam zeta L).mergeSort (· ≤ ·) := rfl

/-- Distributional jump `\Delta_j(u) = F_{r_{j+1}}(u) - F_{r_j}(u)`
(`§2.2 Eq. (9)`). -/
@[expose] def segJump (segDist : ℕ → Measure ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  cdf (segDist (j + 1)) u - cdf (segDist j) u

/-- Unfolding identity for `segJump`. -/
theorem segJump_def (segDist : ℕ → Measure ℝ) (j : ℕ) (u : ℝ) :
    segJump segDist j u = cdf (segDist (j + 1)) u - cdf (segDist j) u := rfl

/-- Minimum signal strength
`\underline{m}_T = \min_{j=1..N} \tilde{C}_j \sqrt{\min(\delta_j, \delta_{j+1})} / \gamma_{j,T}`
(Assumption `(A1)`, for `1 ≤ N`). -/
@[expose] def minSignalStrength (N : ℕ) (hN : 1 ≤ N) (r : ℕ → ℕ) (C_tilde gamma : ℕ → ℝ) : ℝ :=
  (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN) fun j ↦
    C_tilde j * √(min (segSpacing r j) (segSpacing r (j + 1)) : ℝ) / gamma j

/-- Pointwise lower bound from `minSignalStrength` for every `1 ≤ j ≤ N`. -/
theorem minSignalStrength_le {N : ℕ} (hN : 1 ≤ N) (r : ℕ → ℕ) (C_tilde gamma : ℕ → ℝ)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ N) :
    minSignalStrength N hN r C_tilde gamma ≤
      C_tilde j * √(min (segSpacing r j) (segSpacing r (j + 1)) : ℝ) / gamma j :=
  Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)

/-- Unfolding identity for `minSignalStrength`. -/
theorem minSignalStrength_def (N : ℕ) (hN : 1 ≤ N) (r : ℕ → ℕ) (C_tilde gamma : ℕ → ℝ) :
    minSignalStrength N hN r C_tilde gamma =
      (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN) fun j ↦
        C_tilde j * √(min (segSpacing r j) (segSpacing r (j + 1)) : ℝ) / gamma j :=
  rfl

end ModelAndNpid

/-! ### 4. Solution Path, Profile BIC, and Sparse Grid (§2.3, §3.3) -/

section SolutionPathAndBic

/-- Single pruning step for the §2.3 solution path algorithm: given current sorted estimates `S`
(with boundary `0` and `T`), computes the CUSUM norm `L(\boldsymbol{B}^{\tilde{r}_j})` on
`[\tilde{r}_{j-1} + 1, \tilde{r}_{j+1}]` and removes a minimizer. -/
@[expose] def removeLeastContrast (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T))
    (S : List ℕ) : ℕ × List ℕ :=
  match S with
  | [] => (0, [])
  | r0 :: _ =>
    let padded := [0] ++ S ++ [T]
    let scores := (List.range S.length).map fun j ↦
      let s := padded.getD j 0
      let b := padded.getD (j + 1) r0
      let e := padded.getD (j + 2) T
      (j, b, aggregation X T (s + 1) e L b)
    let best := scores.foldl (fun a c ↦ if c.2.2 < a.2.2 then c else a)
      (0, r0, aggregation X T 1 (padded.getD 2 T) L r0)
    (best.2.1, S.eraseIdx (min best.1 (S.length - 1)))

/-- Empty-list simplification for `removeLeastContrast`. -/
@[simp]
theorem removeLeastContrast_nil (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T)) :
    removeLeastContrast X T L [] = (0, []) :=
  rfl

/-- Cons-cell unfolding for `removeLeastContrast`. -/
theorem removeLeastContrast_cons (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T))
    (r0 : ℕ) (rs : List ℕ) :
    removeLeastContrast X T L (r0 :: rs) =
      let S := r0 :: rs
      let padded := [0] ++ S ++ [T]
      let scores := (List.range S.length).map fun j ↦
        let s := padded.getD j 0
        let b := padded.getD (j + 1) r0
        let e := padded.getD (j + 2) T
        (j, b, aggregation X T (s + 1) e L b)
      let best := scores.foldl (fun a c ↦ if c.2.2 < a.2.2 then c else a)
        (0, r0, aggregation X T 1 (padded.getD 2 T) L r0)
      (best.2.1, S.eraseIdx (min best.1 (S.length - 1))) :=
  rfl

/-- Auxiliary accumulator for `solutionPath`, ordered from most to least prominent. -/
def solutionPathAux (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T)) :
    List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | r0 :: rs, acc =>
      let res := removeLeastContrast X T L (r0 :: rs)
      have hlen : res.2.length < (r0 :: rs).length := by
        dsimp only [res, removeLeastContrast]
        rw [List.length_eraseIdx_of_lt] <;> simp
      solutionPathAux X T L res.2 (res.1 :: acc)
  termination_by S _ => S.length
  decreasing_by exact hlen

/-- Base case for `solutionPathAux`. -/
@[simp]
theorem solutionPathAux_nil (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T))
    (acc : List ℕ) :
    solutionPathAux X T L [] acc = acc :=
  solutionPathAux.eq_1 X T L acc

/-- Recursive step for `solutionPathAux`. -/
theorem solutionPathAux_cons (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T))
    (r0 : ℕ) (rs acc : List ℕ) :
    solutionPathAux X T L (r0 :: rs) acc =
      let res := removeLeastContrast X T L (r0 :: rs)
      solutionPathAux X T L res.2 (res.1 :: acc) := by
  conv_lhs => rw [solutionPathAux]

/-- The §2.3 solution path vector `\boldsymbol{b} = (b_1, \dots, b_J)`
(Eq. (12), `main_arxiv.tex:503`). -/
@[expose] def solutionPath (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T)) (S : List ℕ) :
    List ℕ :=
  solutionPathAux X T L (S.mergeSort (· ≤ ·)) []

/-- Unfolding identity for `solutionPath`. -/
theorem solutionPath_def (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T)) (S : List ℕ) :
    solutionPath X T L S = solutionPathAux X T L (S.mergeSort (· ≤ ·)) [] :=
  rfl

/-- Candidate model `\mathcal{M}_j` taking the top `j` elements of the solution path sorted in
increasing order (Eq. (13), `main_arxiv.tex:511`). -/
@[expose] def bicModel (b : List ℕ) (j : ℕ) : List ℕ :=
  (b.take j).mergeSort (· ≤ ·)

/-- Unfolding identity for `bicModel`. -/
theorem bicModel_def (b : List ℕ) (j : ℕ) :
    bicModel b j = (b.take j).mergeSort (· ≤ ·) :=
  rfl

/-- Segment empirical CDF `\hat{F}_{a}^{b}(u)` on `(a, b]`. -/
@[expose] def segEcdf (X : ℕ → ℝ) (a b : ℕ) (u : ℝ) : ℝ :=
  (((b - a : ℕ) : ℝ)⁻¹) * ∑ t ∈ Finset.Icc (a + 1) b, if X t ≤ u then (1 : ℝ) else 0

/-- Unfolding identity for `segEcdf`. -/
theorem segEcdf_def (X : ℕ → ℝ) (a b : ℕ) (u : ℝ) :
    segEcdf X a b u =
      (((b - a : ℕ) : ℝ)⁻¹) * ∑ t ∈ Finset.Icc (a + 1) b, if X t ≤ u then (1 : ℝ) else 0 :=
  rfl

/-- Integrated empirical profile log-likelihood `S_T` (Eq. (14), `main_arxiv.tex:516`) evaluated
along sorted sample order statistics `(X_{[l]})_{l=2}^{T-1}`. -/
@[expose] def profileLogLik (X : ℕ → ℝ) (T : ℕ) (pts : List ℕ) : ℝ :=
  let ord := ((List.range' 1 T).map X).mergeSort (· ≤ ·)
  let pairs := pts.zip (pts.drop 1)
  (T : ℝ) * ∑ p ∈ pairs.toFinset, ∑ l ∈ Finset.Icc 2 (T - 1),
    let u := ord.getD (l - 1) 0
    let fhat := segEcdf X p.1 p.2 u
    (((p.2 - p.1 : ℕ) : ℝ) / (((l : ℝ) * ((T - l : ℕ) : ℝ)))) *
      (fhat * Real.log fhat + (1 - fhat) * Real.log (1 - fhat))

/-- Unfolding identity for `profileLogLik`. -/
theorem profileLogLik_def (X : ℕ → ℝ) (T : ℕ) (pts : List ℕ) :
    profileLogLik X T pts =
      let ord := ((List.range' 1 T).map X).mergeSort (· ≤ ·)
      let pairs := pts.zip (pts.drop 1)
      (T : ℝ) * ∑ p ∈ pairs.toFinset, ∑ l ∈ Finset.Icc 2 (T - 1),
        let u := ord.getD (l - 1) 0
        let fhat := segEcdf X p.1 p.2 u
        (((p.2 - p.1 : ℕ) : ℝ) / (((l : ℝ) * ((T - l : ℕ) : ℝ)))) *
          (fhat * Real.log fhat + (1 - fhat) * Real.log (1 - fhat)) :=
  rfl

/-- BIC criterion `BIC(j) = -S_T(...) + j * p_T` (Eq. (13), `main_arxiv.tex:511`). -/
@[expose] def npidBic (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T)) (S : List ℕ) (pT : ℝ)
    (j : ℕ) : ℝ :=
  -profileLogLik X T (0 :: bicModel (solutionPath X T L S) j ++ [T]) + (j : ℝ) * pT

/-- Unfolding identity for `npidBic`. -/
theorem npidBic_def (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T)) (S : List ℕ) (pT : ℝ)
    (j : ℕ) :
    npidBic X T L S pT j =
      -profileLogLik X T (0 :: bicModel (solutionPath X T L S) j ++ [T]) + (j : ℝ) * pT :=
  rfl

/-- Sparse equally-spaced quantile grid `l_j = X_{[1]} + j R / (Q + 1)`
(Eq. (15), `main_arxiv.tex:678`). -/
@[expose] def sparseGrid (X : ℕ → ℝ) (T Q j : ℕ) : ℝ :=
  let ord := ((List.range' 1 T).map X).mergeSort (· ≤ ·)
  let xMin := ord.headD 0
  let xMax := ord.getLastD xMin
  xMin + (j : ℝ) * (xMax - xMin) / ((Q + 1 : ℕ) : ℝ)

/-- Unfolding identity for `sparseGrid`. -/
theorem sparseGrid_def (X : ℕ → ℝ) (T Q j : ℕ) :
    sparseGrid X T Q j =
      let ord := ((List.range' 1 T).map X).mergeSort (· ≤ ·)
      let xMin := ord.headD 0
      let xMax := ord.getLastD xMin
      xMin + (j : ℝ) * (xMax - xMin) / ((Q + 1 : ℕ) : ℝ) :=
  rfl

end SolutionPathAndBic

/-! ### 5. Non-Degenerate Sanity Checks -/

section SanityChecks

/-- The $L_1$, $L_2$, and $L_\infty$ Carlstein mean-dominant norms are mutually distinct
on `Fin 2`. -/
theorem norms_distinct_finTwo :
    l1MeanDominantNorm (Fin 2) ![1, 0] ≠ l2MeanDominantNorm (Fin 2) ![1, 0] ∧
    l2MeanDominantNorm (Fin 2) ![1, 0] ≠ lInfMeanDominantNorm (Fin 2) ![1, 0] := by
  have hl1 : l1MeanDominantNorm (Fin 2) ![1, 0] = 1 / 2 := by
    simp [l1MeanDominantNorm, Fin.sum_univ_two]
  have hl2 : l2MeanDominantNorm (Fin 2) ![1, 0] = √(1 / 2) := by
    simp [l2MeanDominantNorm, Fin.sum_univ_two]
  have hlinf : lInfMeanDominantNorm (Fin 2) ![1, 0] = 1 := by
    apply le_antisymm
    · exact ciSup_le fun i ↦ by fin_cases i <;> norm_num
    · exact le_ciSup_of_le (Finite.bddAbove_range _) 0 (by norm_num)
  rw [hl1, hl2, hlinf]
  constructor
  · intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

end SanityChecks

end Papers.arxiv_2504_21379

end
