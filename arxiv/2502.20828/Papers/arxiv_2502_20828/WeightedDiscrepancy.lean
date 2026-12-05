module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Nagel, "On the $L_2$-discrepancy of
   Latin hypercubes", arXiv:2502.20828, https://arxiv.org/abs/2502.20828v1, DOI:
   https://doi.org/10.1007/s00605-025-02065-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Weighted $L_2$-Discrepancy and Warnock Formulas

Theory of weighted $L_2$ star, extreme, and periodic geometric discrepancies for finite weighted
point sets $(X, w)$ on $[0, 1)^d$ (`MeasureTheory.unitCube d`), allowing signed real weights
$w : \mathbb{R}^d \to \mathbb{R}$, together with the bridge to unweighted point configurations,
the extreme-to-periodic domination bound, the weighted Lev geometric-shift identity, and Warnock's
closed-form formulas.

## Main declarations

* `Papers.arxiv_2502_20828.weightedPointWeight`,
  `Papers.arxiv_2502_20828.weightedLocalDiscrepancy`:
  weighted point sum $\sum_{z \in X \cap B} w(z)$ and weighted local discrepancy
  $D_{(X, w)}(B) = \sum_{z \in X \cap B} w(z) - \left(\sum_{z \in X} w(z)\right) \lambda(B)$,
  with agreement with `pointCount` and `localDiscrepancy` on injective configurations with unit
  weights.
* `Papers.arxiv_2502_20828.weightedL2StarDiscrepancySq`,
  `Papers.arxiv_2502_20828.weightedL2StarDiscrepancy`,
  `Papers.arxiv_2502_20828.weightedL2ExtremeDiscrepancySq`,
  `Papers.arxiv_2502_20828.weightedL2ExtremeDiscrepancy`,
  `Papers.arxiv_2502_20828.weightedL2PeriodicDiscrepancySq`,
  `Papers.arxiv_2502_20828.weightedL2PeriodicDiscrepancy`:
  squared and unsquared weighted $L_2$ star, extreme, and periodic discrepancies, domination
  $L_{2}^{\mathrm{extr}}(X, w) \le L_{2}^{\mathrm{per}}(X, w)$, and bridges to unweighted $L_2$
  discrepancies.
* `Papers.arxiv_2502_20828.weightedL2PeriodicDiscrepancySq_eq_integral_geomShift`:
  weighted Lev geometric-shift identity expressing $L_{2}^{\mathrm{per}}(X, w)^2$ as the average
  over $\delta \in [0, 1)^d$ of the shifted weighted star $L_2$ discrepancy squared.
* `Papers.arxiv_2502_20828.weightedL2StarDiscrepancySq_eq_warnock`,
  `Papers.arxiv_2502_20828.weightedL2ExtremeDiscrepancySq_eq_warnock`,
  `Papers.arxiv_2502_20828.weightedL2PeriodicDiscrepancySq_eq_warnock`:
  Warnock's exact closed-form formulas for weighted point sets in $[0, 1)^d$ for all dimensions
  $d \in \mathbb{N}$ (plus `*_of_pos` variants for $d \ge 1$).
* `Papers.arxiv_2502_20828.weightedL2PeriodicDiscrepancySq_signed_example`,
  `Papers.arxiv_2502_20828.weightedL2PeriodicDiscrepancySq_signed_example_pos`:
  concrete signed-weight witness in dimension $d = 2$ with weights $+1$ and $-1$.

## Source correspondence

* `sn-article.tex` (`arXiv:2502.20828v1`):
  - Section definitions (`D_{(X,w)}`, `L_2^*, L_2^{\mathrm{extr}}, L_2^{\mathrm{per}}`):
    `weightedPointWeight`, `weightedLocalDiscrepancy`, `weightedL2StarDiscrepancySq`,
    `weightedL2StarDiscrepancy`, `weightedL2ExtremeDiscrepancySq`, `weightedL2ExtremeDiscrepancy`,
    `weightedL2PeriodicDiscrepancySq`, `weightedL2PeriodicDiscrepancy`.
  - `\label{prop:weighted_Warnock}`: `weightedL2StarDiscrepancySq_eq_warnock`,
    `weightedL2StarDiscrepancySq_eq_warnock_of_pos`,
    `weightedL2ExtremeDiscrepancySq_eq_warnock`,
    `weightedL2ExtremeDiscrepancySq_eq_warnock_of_pos`,
    `weightedL2PeriodicDiscrepancySq_eq_warnock`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_20828

open MeasureTheory Set NumberTheory.Discrepancy
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal

/-! ### 1. Weighted Point Sums and Weighted Local Discrepancy -/

/-- Total weight $\sum_{z \in X \cap B} w(z)$ of points of a finite set `X` lying in `B`. -/
noncomputable def weightedPointWeight {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) (B : Set (Fin d → ℝ)) : ℝ := by
  classical exact ∑ z ∈ X.filter (· ∈ B), w z

theorem weightedPointWeight_def {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) (B : Set (Fin d → ℝ)) :
    weightedPointWeight X w B =
      ∑ z ∈ @Finset.filter (Fin d → ℝ) (· ∈ B) (fun _ ↦ Classical.propDecidable _) X,
        w z := rfl

@[simp, grind =] theorem weightedPointWeight_eq_sum_filter {d : ℕ}
    (X : Finset (Fin d → ℝ)) (w : (Fin d → ℝ) → ℝ) (B : Set (Fin d → ℝ))
    [DecidablePred fun z : Fin d → ℝ ↦ z ∈ B] :
    weightedPointWeight X w B = ∑ z ∈ X.filter (fun z ↦ z ∈ B), w z := by
  rw [weightedPointWeight_def]
  exact Subsingleton.elim (fun _ ↦ Classical.propDecidable _) _ ▸ rfl

theorem weightedPointWeight_empty {d : ℕ} (X : Finset (Fin d → ℝ)) (w : (Fin d → ℝ) → ℝ) :
    weightedPointWeight X w (∅ : Set (Fin d → ℝ)) = 0 := by
  classical simp [weightedPointWeight_eq_sum_filter]

theorem weightedPointWeight_univ {d : ℕ} (X : Finset (Fin d → ℝ)) (w : (Fin d → ℝ) → ℝ) :
    weightedPointWeight X w (Set.univ : Set (Fin d → ℝ)) = ∑ z ∈ X, w z := by
  classical simp [weightedPointWeight_eq_sum_filter]

/-- Expresses `weightedPointWeight X w B` as a finite sum of weighted indicator values. -/
theorem weightedPointWeight_eq_sum_indicator {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) (B : Set (Fin d → ℝ)) :
    weightedPointWeight X w B =
      ∑ z ∈ X, w z * B.indicator (1 : (Fin d → ℝ) → ℝ) z := by
  classical
  rw [weightedPointWeight_eq_sum_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ ↦ by by_cases hz : z ∈ B <;> simp [hz]

/-- On the image of an injective configuration `P` with unit weights, `weightedPointWeight`
equals `(pointCount P B : ℝ)`. -/
theorem weightedPointWeight_image_one {d N : ℕ} [DecidableEq (Fin d → ℝ)]
    {P : Fin N → Fin d → ℝ} (hP : Function.Injective P) (B : Set (Fin d → ℝ)) :
    weightedPointWeight (Finset.univ.image P) (fun _ ↦ 1) B = (pointCount P B : ℝ) := by
  rw [weightedPointWeight_eq_sum_indicator, cast_pointCount_eq_sum_indicator,
    Finset.sum_image (fun k _ l _ h ↦ hP h)]
  exact Finset.sum_congr rfl fun k _ ↦ one_mul _

/-- Weighted unnormalized local discrepancy
$D_{(X, w)}(B) = \sum_{z \in X \cap B} w(z) - \left(\sum_{z \in X} w(z)\right) \lambda(B)$. -/
noncomputable def weightedLocalDiscrepancy {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) (B : Set (Fin d → ℝ)) : ℝ :=
  weightedPointWeight X w B - (∑ z ∈ X, w z) * volume.real B

theorem weightedLocalDiscrepancy_def {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) (B : Set (Fin d → ℝ)) :
    weightedLocalDiscrepancy X w B =
      weightedPointWeight X w B - (∑ z ∈ X, w z) * volume.real B := rfl

@[simp] theorem weightedLocalDiscrepancy_empty {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) :
    weightedLocalDiscrepancy X w (∅ : Set (Fin d → ℝ)) = 0 := by
  simp [weightedLocalDiscrepancy_def]

/-- If $\lambda(B) \le 1$, then $|D_{(X, w)}(B)| \le \sum_{z \in X} |w(z)|$. -/
theorem abs_weightedLocalDiscrepancy_le {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) {B : Set (Fin d → ℝ)} (hvol : volume.real B ≤ 1) :
    |weightedLocalDiscrepancy X w B| ≤ ∑ z ∈ X, |w z| := by
  rw [weightedLocalDiscrepancy_def, weightedPointWeight_eq_sum_indicator, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  calc |∑ z ∈ X, (w z * B.indicator (1 : (Fin d → ℝ) → ℝ) z - w z * volume.real B)|
      ≤ ∑ z ∈ X, |w z * B.indicator (1 : (Fin d → ℝ) → ℝ) z - w z * volume.real B| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ X, |w z| := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [← mul_sub, abs_mul]
        have hV0 : 0 ≤ volume.real B := measureReal_nonneg
        have hI : |B.indicator (1 : (Fin d → ℝ) → ℝ) z - volume.real B| ≤ 1 := by
          rw [abs_le]
          by_cases hz : z ∈ B <;> simp only [hz, Set.indicator_of_mem, Set.indicator_of_notMem,
            Pi.one_apply, not_false_eq_true] <;> constructor <;> linarith
        exact (mul_le_mul_of_nonneg_left hI (abs_nonneg _)).trans_eq (mul_one _)

/-- On the image of an injective configuration `P` with unit weights, `weightedLocalDiscrepancy`
equals `localDiscrepancy P B`. -/
theorem weightedLocalDiscrepancy_image_one {d N : ℕ} [DecidableEq (Fin d → ℝ)]
    {P : Fin N → Fin d → ℝ} (hP : Function.Injective P) (B : Set (Fin d → ℝ)) :
    weightedLocalDiscrepancy (Finset.univ.image P) (fun _ ↦ 1) B = localDiscrepancy P B := by
  rw [weightedLocalDiscrepancy_def, localDiscrepancy_def, weightedPointWeight_image_one hP,
    Finset.sum_image (fun k _ l _ h ↦ hP h)]
  simp

/-! ### 2. Weighted $L_2$ Discrepancies and Basic Properties -/

/-- Squared weighted $L_2$ star discrepancy
$L_{2}^*(X, w)^2 = \int_{[0, 1)^d} D_{(X, w)}([0, t))^2\, dt$. -/
noncomputable def weightedL2StarDiscrepancySq {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ t in unitCube d, (weightedLocalDiscrepancy X w (axisBox 0 t)) ^ 2

theorem weightedL2StarDiscrepancySq_def {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2StarDiscrepancySq X w =
      ∫ t in unitCube d, (weightedLocalDiscrepancy X w (axisBox 0 t)) ^ 2 := rfl

/-- Weighted $L_2$ star discrepancy $L_2^*(X, w)$. -/
noncomputable def weightedL2StarDiscrepancy {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) : ℝ :=
  Real.sqrt (weightedL2StarDiscrepancySq X w)

theorem weightedL2StarDiscrepancy_def {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2StarDiscrepancy X w = Real.sqrt (weightedL2StarDiscrepancySq X w) := rfl

/-- Squared weighted $L_2$ extreme discrepancy
$L_{2}^{\mathrm{extr}}(X, w)^2 = \int_{[0, 1)^d} \int_{\prod (x_i, 1)}
D_{(X, w)}([x, y))^2\, dy\, dx$. -/
noncomputable def weightedL2ExtremeDiscrepancySq {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x in unitCube d, ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
    (weightedLocalDiscrepancy X w (axisBox x y)) ^ 2

theorem weightedL2ExtremeDiscrepancySq_def {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2ExtremeDiscrepancySq X w =
      ∫ x in unitCube d, ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
        (weightedLocalDiscrepancy X w (axisBox x y)) ^ 2 := rfl

/-- Weighted $L_2$ extreme discrepancy $L_{2}^{\mathrm{extr}}(X, w)$. -/
noncomputable def weightedL2ExtremeDiscrepancy {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) : ℝ :=
  Real.sqrt (weightedL2ExtremeDiscrepancySq X w)

theorem weightedL2ExtremeDiscrepancy_def {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2ExtremeDiscrepancy X w = Real.sqrt (weightedL2ExtremeDiscrepancySq X w) := rfl

/-- Squared weighted $L_2$ periodic discrepancy
$L_{2}^{\mathrm{per}}(X, w)^2 = \int_{[0, 1)^d} \int_{[0, 1)^d}
D_{(X, w)}(B(x, y))^2\, dy\, dx$. -/
noncomputable def weightedL2PeriodicDiscrepancySq {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x in unitCube d, ∫ y in unitCube d,
    (weightedLocalDiscrepancy X w (periodicBox x y)) ^ 2

theorem weightedL2PeriodicDiscrepancySq_def {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2PeriodicDiscrepancySq X w =
      ∫ x in unitCube d, ∫ y in unitCube d,
        (weightedLocalDiscrepancy X w (periodicBox x y)) ^ 2 := rfl

/-- Weighted $L_2$ periodic discrepancy $L_{2}^{\mathrm{per}}(X, w)$. -/
noncomputable def weightedL2PeriodicDiscrepancy {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) : ℝ :=
  Real.sqrt (weightedL2PeriodicDiscrepancySq X w)

theorem weightedL2PeriodicDiscrepancy_def {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2PeriodicDiscrepancy X w = Real.sqrt (weightedL2PeriodicDiscrepancySq X w) := rfl

theorem weightedL2StarDiscrepancySq_nonneg {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) : 0 ≤ weightedL2StarDiscrepancySq X w :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem weightedL2ExtremeDiscrepancySq_nonneg {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) : 0 ≤ weightedL2ExtremeDiscrepancySq X w :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

theorem weightedL2PeriodicDiscrepancySq_nonneg {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) : 0 ≤ weightedL2PeriodicDiscrepancySq X w :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

theorem weightedL2StarDiscrepancy_nonneg {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) : 0 ≤ weightedL2StarDiscrepancy X w := Real.sqrt_nonneg _

theorem weightedL2ExtremeDiscrepancy_nonneg {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) : 0 ≤ weightedL2ExtremeDiscrepancy X w := Real.sqrt_nonneg _

theorem weightedL2PeriodicDiscrepancy_nonneg {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) : 0 ≤ weightedL2PeriodicDiscrepancy X w := Real.sqrt_nonneg _

@[simp, grind =] theorem weightedL2StarDiscrepancy_sq {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2StarDiscrepancy X w ^ 2 = weightedL2StarDiscrepancySq X w :=
  Real.sq_sqrt (weightedL2StarDiscrepancySq_nonneg X w)

@[simp, grind =] theorem weightedL2ExtremeDiscrepancy_sq {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2ExtremeDiscrepancy X w ^ 2 = weightedL2ExtremeDiscrepancySq X w :=
  Real.sq_sqrt (weightedL2ExtremeDiscrepancySq_nonneg X w)

@[simp, grind =] theorem weightedL2PeriodicDiscrepancy_sq {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2PeriodicDiscrepancy X w ^ 2 = weightedL2PeriodicDiscrepancySq X w :=
  Real.sq_sqrt (weightedL2PeriodicDiscrepancySq_nonneg X w)

/-- Bridge to unweighted `l2StarDiscrepancySq` on injective configurations with unit weights. -/
theorem weightedL2StarDiscrepancySq_image_one {d N : ℕ} [DecidableEq (Fin d → ℝ)]
    {P : Fin N → Fin d → ℝ} (hP : Function.Injective P) :
    weightedL2StarDiscrepancySq (Finset.univ.image P) (fun _ ↦ 1) = l2StarDiscrepancySq P := by
  simp_rw [weightedL2StarDiscrepancySq_def, l2StarDiscrepancySq_def,
    weightedLocalDiscrepancy_image_one hP]

/-- Bridge to unweighted `l2StarDiscrepancy` on injective configurations with unit weights. -/
theorem weightedL2StarDiscrepancy_image_one {d N : ℕ} [DecidableEq (Fin d → ℝ)]
    {P : Fin N → Fin d → ℝ} (hP : Function.Injective P) :
    weightedL2StarDiscrepancy (Finset.univ.image P) (fun _ ↦ 1) = l2StarDiscrepancy P := by
  rw [weightedL2StarDiscrepancy_def, l2StarDiscrepancy_def,
    weightedL2StarDiscrepancySq_image_one hP]

/-- Bridge to unweighted `l2ExtremeDiscrepancySq` on injective configurations with unit weights. -/
theorem weightedL2ExtremeDiscrepancySq_image_one {d N : ℕ} [DecidableEq (Fin d → ℝ)]
    {P : Fin N → Fin d → ℝ} (hP : Function.Injective P) :
    weightedL2ExtremeDiscrepancySq (Finset.univ.image P) (fun _ ↦ 1) =
      l2ExtremeDiscrepancySq P := by
  simp_rw [weightedL2ExtremeDiscrepancySq_def, l2ExtremeDiscrepancySq_def,
    weightedLocalDiscrepancy_image_one hP]

/-- Bridge to unweighted `l2ExtremeDiscrepancy` on injective configurations with unit weights. -/
theorem weightedL2ExtremeDiscrepancy_image_one {d N : ℕ} [DecidableEq (Fin d → ℝ)]
    {P : Fin N → Fin d → ℝ} (hP : Function.Injective P) :
    weightedL2ExtremeDiscrepancy (Finset.univ.image P) (fun _ ↦ 1) =
      l2ExtremeDiscrepancy P := by
  rw [weightedL2ExtremeDiscrepancy_def, l2ExtremeDiscrepancy_def,
    weightedL2ExtremeDiscrepancySq_image_one hP]

/-- Bridge to unweighted `l2PeriodicDiscrepancySq` on injective configurations with unit weights. -/
theorem weightedL2PeriodicDiscrepancySq_image_one {d N : ℕ} [DecidableEq (Fin d → ℝ)]
    {P : Fin N → Fin d → ℝ} (hP : Function.Injective P) :
    weightedL2PeriodicDiscrepancySq (Finset.univ.image P) (fun _ ↦ 1) =
      l2PeriodicDiscrepancySq P := by
  simp_rw [weightedL2PeriodicDiscrepancySq_def, l2PeriodicDiscrepancySq_def,
    weightedLocalDiscrepancy_image_one hP]

/-- Bridge to unweighted `l2PeriodicDiscrepancy` on injective configurations with unit weights. -/
theorem weightedL2PeriodicDiscrepancy_image_one {d N : ℕ} [DecidableEq (Fin d → ℝ)]
    {P : Fin N → Fin d → ℝ} (hP : Function.Injective P) :
    weightedL2PeriodicDiscrepancy (Finset.univ.image P) (fun _ ↦ 1) =
      l2PeriodicDiscrepancy P := by
  rw [weightedL2PeriodicDiscrepancy_def, l2PeriodicDiscrepancy_def,
    weightedL2PeriodicDiscrepancySq_image_one hP]

/-! ### 3. Domination and Integral Helpers -/

private lemma setIntegral_pi_prod {d : ℕ} (s : Fin d → Set ℝ) (f : Fin d → ℝ → ℝ) :
    ∫ x in Set.pi Set.univ s, ∏ i, f i (x i) = ∏ i, ∫ t in s i, f i t := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

private lemma setIntegral_unitCube_prod {d : ℕ} (f : Fin d → ℝ → ℝ) :
    ∫ x in unitCube d, ∏ i, f i (x i) = ∏ i, ∫ t in Set.Ico (0 : ℝ) 1, f i t :=
  setIntegral_pi_prod (fun _ ↦ Set.Ico (0 : ℝ) 1) f

private lemma integrableOn_pi_prod {d : ℕ} {s : Fin d → Set ℝ}
    (hs_sub : ∀ i, s i ⊆ Set.Ico (0 : ℝ) 1) (hs_meas : ∀ i, MeasurableSet (s i))
    {h : Fin d → ℝ → ℝ} (hm : ∀ i, Measurable (h i)) (hb : ∀ i, ∀ t ∈ s i, |h i t| ≤ 1) :
    IntegrableOn (fun x : Fin d → ℝ ↦ ∏ i : Fin d, h i (x i))
      (Set.pi Set.univ s) volume := by
  have hS_vol : volume (Set.pi Set.univ s) < ⊤ :=
    (measure_mono (show Set.pi Set.univ s ⊆ unitCube d from fun x hx ↦
      mem_unitCube.mpr fun i ↦ hs_sub i (hx i (Set.mem_univ i)))).trans_lt
      (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
  refine IntegrableOn.of_bound hS_vol
    (Finset.measurable_prod _ fun i _ ↦ (hm i).comp (measurable_pi_apply i)).aestronglyMeasurable
    1 ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi hs_meas)] with x hx
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
    fun i _ ↦ hb i (x i) (hx i (Set.mem_univ i))

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hφ : MeasurePreserving φ μ ν) {f : β → ℝ} (hf : AEStronglyMeasurable f ν) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable (hφ.map_eq.symm ▸ hf)]

private lemma setIntegral_Ico_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Ico a b, f t = ∫ t in a..b, f t := by
  rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma setIntegral_Ioo_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Ioo a b, f t = ∫ t in a..b, f t := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma intervalIntegral_quad (c₂ c₁ c₀ a b : ℝ) :
    ∫ t in a..b, (c₂ * t ^ 2 + c₁ * t + c₀) =
      c₂ * (b ^ 3 - a ^ 3) / 3 + c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) a b)
      (Continuous.intervalIntegrable (by fun_prop) a b),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) a b)
      (Continuous.intervalIntegrable (by fun_prop) a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma intervalIntegral_lin (c₁ c₀ a b : ℝ) :
    ∫ t in a..b, (c₁ * t + c₀) = c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  simpa using intervalIntegral_quad 0 c₁ c₀ a b

private lemma setIntegral_sub_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {f g h : α → ℝ} (hf : IntegrableOn f S μ) (hg : IntegrableOn g S μ)
    (hh : IntegrableOn h S μ) :
    ∫ x in S, (f x - g x + h x) ∂μ =
      (∫ x in S, f x ∂μ) - (∫ x in S, g x ∂μ) + (∫ x in S, h x ∂μ) := by
  have h1 : ∫ x in S, (f x - g x + h x) ∂μ = (∫ x in S, (f x - g x) ∂μ) + ∫ x in S, h x ∂μ :=
    integral_add (hf.sub hg) hh
  have h2 : ∫ x in S, (f x - g x) ∂μ = (∫ x in S, f x ∂μ) - ∫ x in S, g x ∂μ := integral_sub hf hg
  rw [h1, h2]

private lemma measurable_coord_pair {d : ℕ} (i : Fin d) :
    Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ (q.1 i, q.2 i) :=
  ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)

private lemma measurable_periodicIco_indicator (p : ℝ) :
    Measurable fun q : ℝ × ℝ ↦ (periodicIco q.1 q.2).indicator (1 : ℝ → ℝ) p := by
  have hmeas : MeasurableSet {q : ℝ × ℝ | p ∈ periodicIco q.1 q.2} := by
    have hEq : {q : ℝ × ℝ | p ∈ periodicIco q.1 q.2} =
        ({q : ℝ × ℝ | q.1 < q.2} ∩ ({q | q.1 ≤ p} ∩ {q | p < q.2})) ∪
        ({q : ℝ × ℝ | q.1 < q.2}ᶜ ∩ (({q | q.1 ≤ p} ∩ {q | p < 1}) ∪
          ({q | 0 ≤ p} ∩ {q | p < q.2}))) := by
      ext ⟨u, v⟩; by_cases huv : u < v <;> simp [huv, Set.mem_Ico]
    rw [hEq]
    have hlt : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
      measurableSet_lt measurable_fst measurable_snd
    exact (hlt.inter ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const measurable_snd))).union
      (hlt.compl.inter (((measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const measurable_const)).union
        ((measurableSet_le measurable_const measurable_const).inter
          (measurableSet_lt measurable_const measurable_snd))))
  have hfun : (fun q : ℝ × ℝ ↦ (periodicIco q.1 q.2).indicator (1 : ℝ → ℝ) p) =
      Set.indicator {q : ℝ × ℝ | p ∈ periodicIco q.1 q.2} (fun _ ↦ (1 : ℝ)) := by
    ext q; by_cases h : p ∈ periodicIco q.1 q.2
    · rw [Set.indicator_of_mem h,
        Set.indicator_of_mem (s := {q : ℝ × ℝ | p ∈ periodicIco q.1 q.2}) h]; rfl
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (s := {q : ℝ × ℝ | p ∈ periodicIco q.1 q.2}) h]
  rw [hfun]; exact measurable_const.indicator hmeas

private lemma indicator_pi_eq_prod {d : ℕ} (s : Fin d → Set ℝ) (p : Fin d → ℝ) :
    (Set.pi Set.univ s).indicator (1 : (Fin d → ℝ) → ℝ) p =
      ∏ i : Fin d, (s i).indicator (1 : ℝ → ℝ) (p i) := by
  by_cases h : p ∈ Set.pi Set.univ s
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Set.indicator_of_mem (h i (Set.mem_univ i)), Pi.one_apply]).symm
  · rw [Set.indicator_of_notMem h]
    obtain ⟨i, hi⟩ : ∃ i, p i ∉ s i := by simpa [Set.mem_pi] using h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm

private lemma measurable_periodicBox_indicator {d : ℕ} (p : Fin d → ℝ) :
    Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (periodicBox q.1 q.2).indicator (1 : (Fin d → ℝ) → ℝ) p := by
  simp_rw [periodicBox_def, indicator_pi_eq_prod]
  exact Finset.measurable_prod _ fun i _ ↦
    (measurable_periodicIco_indicator (p i)).comp (measurable_coord_pair i)

private noncomputable def weightedPeriodicSqProxy {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) (q : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ((∑ z ∈ X, w z * (periodicBox q.1 q.2).indicator (1 : (Fin d → ℝ) → ℝ) z) -
    (∑ z ∈ X, w z) *
      ∏ i : Fin d, if q.1 i < q.2 i then q.2 i - q.1 i else 1 - (q.1 i - q.2 i)) ^ 2

private lemma measurable_weightedPeriodicSqProxy {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) : Measurable (weightedPeriodicSqProxy X w) := by
  have hlen : Measurable fun q : ℝ × ℝ ↦
      if q.1 < q.2 then q.2 - q.1 else 1 - (q.1 - q.2) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (measurable_snd.sub measurable_fst) (measurable_const.sub (measurable_fst.sub measurable_snd))
  exact ((Finset.measurable_sum _ fun z _ ↦
      measurable_const.mul (measurable_periodicBox_indicator z)).sub
    (measurable_const.mul
      (Finset.measurable_prod _ fun i _ ↦ hlen.comp (measurable_coord_pair i)))).pow_const 2

private lemma weightedPeriodicSqProxy_eq {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) {x y : Fin d → ℝ} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    weightedPeriodicSqProxy X w (x, y) = (weightedLocalDiscrepancy X w (periodicBox x y)) ^ 2 := by
  simp only [weightedPeriodicSqProxy, weightedLocalDiscrepancy_def,
    weightedPointWeight_eq_sum_indicator, volume_real_periodicBox hx hy]

private lemma integrable_prod_weightedPeriodic_sq {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) :
    let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
    Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (weightedLocalDiscrepancy X w (periodicBox q.1 q.2)) ^ 2) (μ.prod μ) := by
  intro μ
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩
  have hmem : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ unitCube d ∧ q.2 ∈ unitCube d :=
    (Measure.ae_prod_iff_ae_ae
      (p := fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ q.1 ∈ unitCube d ∧ q.2 ∈ unitCube d)
      (((measurableSet_unitCube d).preimage measurable_fst).inter
        ((measurableSet_unitCube d).preimage measurable_snd))).mpr
      ((ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hx ↦
        (ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hy ↦ ⟨hx, hy⟩)
  refine (Integrable.of_bound (measurable_weightedPeriodicSqProxy X w).aestronglyMeasurable
    ((∑ z ∈ X, |w z|) ^ 2) (hmem.mono fun q ⟨hx, hy⟩ ↦ ?_)).congr
      (hmem.mono fun q ⟨hx, hy⟩ ↦ weightedPeriodicSqProxy_eq X w hx hy)
  have hvol : volume.real (periodicBox q.1 q.2) ≤ 1 := by
    rw [volume_real_periodicBox hx hy]
    refine Finset.prod_le_one₀ ?_ ?_ <;> intro i _ <;>
      [have hxi := mem_unitCube.mp hx i; have hxi := mem_unitCube.mp hx i] <;>
      [have hyi := mem_unitCube.mp hy i; have hyi := mem_unitCube.mp hy i] <;>
      split_ifs <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
  rw [weightedPeriodicSqProxy_eq X w hx hy, Real.norm_eq_abs, abs_sq]
  exact sq_le_sq.mpr ((abs_weightedLocalDiscrepancy_le X w hvol).trans (le_abs_self _))

/-- For every weighted point set `(X, w)`, the squared weighted extreme $L_2$ discrepancy is at
most the squared weighted periodic $L_2$ discrepancy. -/
theorem weightedL2ExtremeDiscrepancySq_le_periodic {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2ExtremeDiscrepancySq X w ≤ weightedL2PeriodicDiscrepancySq X w := by
  let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩
  let f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ :=
    fun q ↦ (weightedLocalDiscrepancy X w (periodicBox q.1 q.2)) ^ 2
  have hf_int : Integrable f (μ.prod μ) := integrable_prod_weightedPeriodic_sq X w
  let ltSet : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {q | ∀ i : Fin d, q.1 i < q.2 i}
  have hlt_meas : MeasurableSet ltSet := by
    rw [show ltSet = ⋂ i : Fin d, {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 i < q.2 i} by
      ext; simp [ltSet]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
  have hlt_int : Integrable (ltSet.indicator f) (μ.prod μ) := hf_int.indicator hlt_meas
  have hLHS : weightedL2ExtremeDiscrepancySq X w =
      ∫ x, (∫ y, ltSet.indicator f (x, y) ∂μ) ∂μ := by
    rw [weightedL2ExtremeDiscrepancySq_def]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun x hx ↦ ?_
    have hsub : Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1) ⊆ unitCube d := fun y hy ↦
      mem_unitCube.mpr fun i ↦
        ⟨(mem_unitCube.mp hx i).1.trans (hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
    rw [← Set.inter_eq_right.mpr hsub, ← setIntegral_indicator
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun y hy ↦ ?_
    by_cases hxy : ∀ i, x i < y i
    · have hyS : y ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1) :=
        fun i _ ↦ ⟨hxy i, (mem_unitCube.mp hy i).2⟩
      simp only [Set.indicator_of_mem hyS, Set.indicator_of_mem (show (x, y) ∈ ltSet from hxy),
        f, periodicBox_eq_axisBox_of_lt hxy]
    · have hyS : y ∉ Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1) :=
        fun h ↦ hxy fun i ↦ (h i (Set.mem_univ i)).1
      simp only [Set.indicator_of_notMem hyS,
        Set.indicator_of_notMem (show (x, y) ∉ ltSet from hxy)]
  rw [hLHS, weightedL2PeriodicDiscrepancySq_def]
  change ∫ x, (∫ y, ltSet.indicator f (x, y) ∂μ) ∂μ ≤ ∫ x, (∫ y, f (x, y) ∂μ) ∂μ
  rw [← integral_prod _ hlt_int, ← integral_prod _ hf_int]
  exact integral_mono hlt_int hf_int fun q ↦ by
    by_cases hq : q ∈ ltSet <;> simp [hq, f, sq_nonneg]

/-- For every weighted point set `(X, w)`,
$L_{2}^{\mathrm{extr}}(X, w) \le L_{2}^{\mathrm{per}}(X, w)$. -/
theorem weightedL2ExtremeDiscrepancy_le_periodic {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2ExtremeDiscrepancy X w ≤ weightedL2PeriodicDiscrepancy X w :=
  Real.sqrt_le_sqrt (weightedL2ExtremeDiscrepancySq_le_periodic X w)

/-! ### 4. Weighted Warnock Formulas for Star and Extreme $L_2$ Discrepancy -/

private lemma sq_weighted_sum_sub_mul {α : Type*} (X : Finset α) (w a : α → ℝ) (v : ℝ) :
    ((∑ x ∈ X, w x * a x) - (∑ x ∈ X, w x) * v) ^ 2 =
      ((∑ x ∈ X, w x) ^ 2 * v ^ 2 - 2 * (∑ x ∈ X, w x) * ∑ x ∈ X, w x * (v * a x)) +
        ∑ x ∈ X, ∑ y ∈ X, w x * w y * (a x * a y) := by
  have h1 : ∑ x ∈ X, w x * (v * a x) = v * ∑ x ∈ X, w x * a x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have h2 : (∑ x ∈ X, w x * a x) ^ 2 = ∑ x ∈ X, ∑ y ∈ X, w x * w y * (a x * a y) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [h1, ← h2]; ring

private lemma setIntegral_pi_sq_weighted_sum_sub_mul {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) (s : Fin d → Set ℝ)
    (hs_sub : ∀ i, s i ⊆ Set.Ico (0 : ℝ) 1) (hs_meas : ∀ i, MeasurableSet (s i))
    (v : Fin d → ℝ → ℝ) (a : (Fin d → ℝ) → Fin d → ℝ → ℝ)
    (hv_m : ∀ i, Measurable (v i)) (ha_m : ∀ x i, Measurable (a x i))
    (hv_b : ∀ i, ∀ t ∈ s i, |v i t| ≤ 1) (ha_b : ∀ x i t, |a x i t| ≤ 1) :
    ∫ t in Set.pi Set.univ s,
      ((∑ x ∈ X, w x * ∏ i : Fin d, a x i (t i)) -
        (∑ x ∈ X, w x) * ∏ i : Fin d, v i (t i)) ^ 2 =
      ((∑ x ∈ X, w x) ^ 2 * (∏ i : Fin d, ∫ u in s i, (v i u) ^ 2) -
        2 * (∑ x ∈ X, w x) *
          (∑ x ∈ X, w x * ∏ i : Fin d, ∫ u in s i, v i u * a x i u)) +
        ∑ x ∈ X, ∑ y ∈ X, w x * w y * ∏ i : Fin d, ∫ u in s i, a x i u * a y i u := by
  let S : Set (Fin d → ℝ) := Set.pi Set.univ s
  have h1 : IntegrableOn (fun t ↦ (∑ x ∈ X, w x) ^ 2 * ∏ i : Fin d, (v i (t i)) ^ 2) S volume :=
    (integrableOn_pi_prod hs_sub hs_meas (h := fun i u ↦ (v i u) ^ 2)
      (fun i ↦ (hv_m i).pow_const 2) fun i u hu ↦ by
      rw [abs_sq, ← sq_abs]; nlinarith [hv_b i u hu, abs_nonneg (v i u)]).const_mul _
  have h2 (x : Fin d → ℝ) :
      IntegrableOn (fun t ↦ w x * ∏ i : Fin d, v i (t i) * a x i (t i)) S volume :=
    (integrableOn_pi_prod hs_sub hs_meas (h := fun i u ↦ v i u * a x i u)
      (fun i ↦ (hv_m i).mul (ha_m x i)) fun i u hu ↦ by
      rw [abs_mul]
      exact (mul_le_mul (hv_b i u hu) (ha_b x i u) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)).const_mul _
  have h3 (x y : Fin d → ℝ) :
      IntegrableOn (fun t ↦ w x * w y * ∏ i : Fin d, a x i (t i) * a y i (t i)) S volume :=
    (integrableOn_pi_prod hs_sub hs_meas (h := fun i u ↦ a x i u * a y i u)
      (fun i ↦ (ha_m x i).mul (ha_m y i)) fun i u _ ↦ by
      rw [abs_mul]
      exact (mul_le_mul (ha_b x i u) (ha_b y i u) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)).const_mul _
  have h2s := (integrable_finsetSum X fun x _ ↦ h2 x).const_mul (2 * ∑ x ∈ X, w x)
  have h3s := integrable_finsetSum X fun x _ ↦ integrable_finsetSum X fun y _ ↦ h3 x y
  have hExp : (fun t : Fin d → ℝ ↦
      ((∑ x ∈ X, w x * ∏ i : Fin d, a x i (t i)) -
        (∑ x ∈ X, w x) * ∏ i : Fin d, v i (t i)) ^ 2) =
      fun t ↦ ((∑ x ∈ X, w x) ^ 2 * (∏ i : Fin d, (v i (t i)) ^ 2) -
        2 * (∑ x ∈ X, w x) * ∑ x ∈ X, w x * ∏ i : Fin d, v i (t i) * a x i (t i)) +
        ∑ x ∈ X, ∑ y ∈ X, w x * w y * ∏ i : Fin d, a x i (t i) * a y i (t i) := by
    ext t; rw [sq_weighted_sum_sub_mul]
    rw [show (∏ i : Fin d, v i (t i)) ^ 2 = ∏ i : Fin d, (v i (t i)) ^ 2 from
      (Finset.prod_pow Finset.univ 2 fun i ↦ v i (t i)).symm]
    simp_rw [← Finset.prod_mul_distrib]
  change ∫ t in S, ((∑ x ∈ X, w x * ∏ i, a x i (t i)) -
    (∑ x ∈ X, w x) * ∏ i, v i (t i)) ^ 2 = _
  rw [hExp, setIntegral_sub_add h1 h2s h3s, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun x _ ↦ h2 x,
    integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ h3 x y]
  dsimp only [S]
  have hS1 : ∫ t in Set.pi Set.univ s, ∏ i, (v i (t i)) ^ 2 =
      ∏ i, ∫ u in s i, (v i u) ^ 2 := setIntegral_pi_prod s (fun i u ↦ (v i u) ^ 2)
  have hS2 (x : Fin d → ℝ) :
      ∫ t in Set.pi Set.univ s, w x * ∏ i, v i (t i) * a x i (t i) =
      w x * ∏ i, ∫ u in s i, v i u * a x i u := by
    rw [integral_const_mul, setIntegral_pi_prod s (fun i u ↦ v i u * a x i u)]
  have hS3 (x : Fin d → ℝ) :
      ∫ t in Set.pi Set.univ s, ∑ y ∈ X, w x * w y * ∏ i, a x i (t i) * a y i (t i) =
      ∑ y ∈ X, w x * w y * ∏ i, ∫ u in s i, a x i u * a y i u := by
    rw [integral_finsetSum _ fun y _ ↦ h3 x y]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [integral_const_mul, setIntegral_pi_prod s (fun i u ↦ a x i u * a y i u)]
  rw [hS1]; simp_rw [hS2, hS3]

private lemma weightedPointWeight_axisBox {d : ℕ} (X : Finset (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ) :
    weightedPointWeight X w (axisBox x y) =
      ∑ z ∈ X, w z * ∏ i : Fin d, (Set.Ico (x i) (y i)).indicator (1 : ℝ → ℝ) (z i) := by
  simp_rw [weightedPointWeight_eq_sum_indicator, axisBox_def, indicator_pi_eq_prod]

private lemma measurable_indicator_Ico_right (a p : ℝ) :
    Measurable (fun b : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) p) := by
  by_cases hap : a ≤ p
  · rw [show (fun b : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) p) =
      (Set.Ioi p).indicator (fun _ ↦ (1 : ℝ)) from by
        ext b; by_cases hpb : p < b <;> simp [Set.mem_Ico, Set.mem_Ioi, hap, hpb]]
    exact measurable_const.indicator measurableSet_Ioi
  · rw [show (fun b : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) p) = fun _ ↦ 0 from by
      ext b; simp [Set.mem_Ico, hap]]
    exact measurable_const

private lemma integral_extreme_inner_sq {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∫ v in Set.Ioo u 1, (v - u) ^ 2 = (1 - u) ^ 3 / 3 := by
  rw [setIntegral_Ioo_eq_interval hu.2.le,
    show (fun v : ℝ ↦ (v - u) ^ 2) = fun v ↦ 1 * v ^ 2 + (-2 * u) * v + u ^ 2 by ext; ring,
    intervalIntegral_quad]; ring

private noncomputable def extremeCrossKernel (p u : ℝ) : ℝ :=
  (Set.Icc 0 p).indicator (fun t ↦ (p - 1) * t + (1 - p ^ 2) / 2) u

private lemma extremeCrossKernel_def (p u : ℝ) :
    extremeCrossKernel p u = (Set.Icc 0 p).indicator (fun t ↦ (p - 1) * t + (1 - p ^ 2) / 2) u :=
  rfl

private noncomputable def extremePairKernel (p q u : ℝ) : ℝ :=
  (Set.Icc 0 (min p q)).indicator (fun _ ↦ 1 - max p q) u

private lemma extremePairKernel_def (p q u : ℝ) :
    extremePairKernel p q u = (Set.Icc 0 (min p q)).indicator (fun _ ↦ 1 - max p q) u := rfl

private lemma integral_extreme_inner_cross {p u : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∫ v in Set.Ioo u 1, (v - u) * (Set.Ico u v).indicator (1 : ℝ → ℝ) p =
      extremeCrossKernel p u := by
  by_cases hup : u ≤ p
  · have hcongr : Set.EqOn (fun v ↦ (v - u) * (Set.Ico u v).indicator (1 : ℝ → ℝ) p)
        ((Set.Ioo p 1).indicator fun v ↦ v - u) (Set.Ioo u 1) := fun v hv ↦ by
      by_cases hpv : p < v <;> simp [Set.mem_Ico, Set.mem_Ioo, hup, hpv, hv.2]
    have hsub : Set.Ioo p 1 ⊆ Set.Ioo u 1 := fun _ hv ↦ ⟨lt_of_le_of_lt hup hv.1, hv.2⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr hsub, setIntegral_Ioo_eq_interval hp.2.le,
      show (fun v : ℝ ↦ v - u) = fun v ↦ 1 * v + (-u) by ext; ring, intervalIntegral_lin,
      extremeCrossKernel, Set.indicator_of_mem (show u ∈ Set.Icc 0 p from ⟨hu.1, hup⟩)]; ring
  · rw [extremeCrossKernel,
      Set.indicator_of_notMem (show u ∉ Set.Icc 0 p from fun h ↦ hup h.2)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ _ ↦ by simp [Set.mem_Ico, hup]

private lemma integral_extreme_inner_pair {p q u : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∫ v in Set.Ioo u 1,
      (Set.Ico u v).indicator (1 : ℝ → ℝ) p * (Set.Ico u v).indicator (1 : ℝ → ℝ) q =
      extremePairKernel p q u := by
  by_cases hum : u ≤ min p q
  · have hup := hum.trans (min_le_left p q); have huq := hum.trans (min_le_right p q)
    have hcongr : Set.EqOn
        (fun v ↦ (Set.Ico u v).indicator (1 : ℝ → ℝ) p *
          (Set.Ico u v).indicator (1 : ℝ → ℝ) q)
        ((Set.Ioo (max p q) 1).indicator fun _ ↦ (1 : ℝ)) (Set.Ioo u 1) := fun v hv ↦ by
      by_cases hmv : max p q < v
      · simp [Set.mem_Ico, Set.mem_Ioo, hup, huq, hmv, hv.2, (le_max_left p q).trans_lt hmv,
          (le_max_right p q).trans_lt hmv]
      · rw [Set.indicator_of_notMem (by simp [Set.mem_Ioo, hmv])]
        rcases not_and_or.mp (max_lt_iff.not.mp hmv) with hp' | hq' <;> simp [Set.mem_Ico, *]
    have hsub : Set.Ioo (max p q) 1 ⊆ Set.Ioo u 1 :=
      fun _ hv ↦ ⟨lt_of_le_of_lt (hup.trans (le_max_left p q)) hv.1, hv.2⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (max_le hp.2.le hq.2.le)),
      extremePairKernel, Set.indicator_of_mem (show u ∈ Set.Icc 0 (min p q) from ⟨hu.1, hum⟩)]
  · rw [extremePairKernel,
      Set.indicator_of_notMem (show u ∉ Set.Icc 0 (min p q) from fun h ↦ hum h.2)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun _ _ ↦ ?_
    rcases not_and_or.mp (le_min_iff.not.mp hum) with hp' | hq' <;> simp [Set.mem_Ico, *]

/-- Warnock's exact formula for the squared weighted $L_2$ star discrepancy of any weighted point
set in $[0, 1)^d$ (valid for all $d \in \mathbb{N}$, including $d = 0$). -/
theorem weightedL2StarDiscrepancySq_eq_warnock {d : ℕ} {X : Finset (Fin d → ℝ)}
    (w : (Fin d → ℝ) → ℝ) (hX : ∀ x ∈ X, x ∈ unitCube d) :
    weightedL2StarDiscrepancySq X w =
      (∑ x ∈ X, w x) ^ 2 / (3 : ℝ) ^ d -
        (2 * (∑ x ∈ X, w x) / (2 : ℝ) ^ d) * ∑ x ∈ X, w x * ∏ i : Fin d, (1 - (x i) ^ 2) +
        ∑ x ∈ X, ∑ y ∈ X, w x * w y * ∏ i : Fin d, (1 - max (x i) (y i)) := by
  have hEq : weightedL2StarDiscrepancySq X w =
      ∫ t in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
        ((∑ x ∈ X, w x * ∏ i : Fin d, (Set.Ico 0 (t i)).indicator (1 : ℝ → ℝ) (x i)) -
          (∑ x ∈ X, w x) * ∏ i : Fin d, t i) ^ 2 := by
    rw [weightedL2StarDiscrepancySq_def, unitCube_def]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun t ht ↦ ?_
    rw [weightedLocalDiscrepancy_def, weightedPointWeight_axisBox,
      volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp ht i).1]; rfl
  rw [hEq, setIntegral_pi_sq_weighted_sum_sub_mul X w (fun _ ↦ Set.Ico (0 : ℝ) 1)
    (fun _ ↦ Subset.rfl) (fun _ ↦ measurableSet_Ico) (fun _ t ↦ t)
    (fun x i t ↦ (Set.Ico 0 t).indicator (1 : ℝ → ℝ) (x i))
    (fun _ ↦ measurable_id) (fun x i ↦ measurable_indicator_Ico_right 0 (x i))
    (fun _ t ht ↦ by rw [abs_of_nonneg ht.1]; exact ht.2.le)
    (fun x i t ↦ by by_cases h : x i ∈ Set.Ico 0 t <;> simp [h])]
  have h1 : ∫ t in Set.Ico (0 : ℝ) 1, t ^ 2 = 1 / 3 := by
    rw [setIntegral_Ico_eq_interval zero_le_one, integral_pow]; norm_num
  have h2 (x : Fin d → ℝ) (hx : x ∈ X) : (∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1,
      t * (Set.Ico 0 t).indicator (1 : ℝ → ℝ) (x i)) =
      (1 / (2 : ℝ) ^ d) * ∏ i : Fin d, (1 - (x i) ^ 2) := by
    have hi (i : Fin d) : ∫ t in Set.Ico (0 : ℝ) 1,
        t * (Set.Ico 0 t).indicator (1 : ℝ → ℝ) (x i) = (1 - (x i) ^ 2) / 2 := by
      have hp := mem_unitCube.mp (hX x hx) i
      rw [setIntegral_congr_set Ioo_ae_eq_Ico.symm]
      simpa [extremeCrossKernel, hp.1] using
        integral_extreme_inner_cross hp ⟨le_rfl, zero_lt_one⟩
    rw [Finset.prod_congr rfl fun i _ ↦ hi i, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]; ring
  have h3 (x : Fin d → ℝ) (hx : x ∈ X) (y : Fin d → ℝ) (hy : y ∈ X) :
      (∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1,
        (Set.Ico 0 t).indicator (1 : ℝ → ℝ) (x i) *
          (Set.Ico 0 t).indicator (1 : ℝ → ℝ) (y i)) =
      ∏ i : Fin d, (1 - max (x i) (y i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hp := mem_unitCube.mp (hX x hx) i; have hq := mem_unitCube.mp (hX y hy) i
    rw [setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    simpa [extremePairKernel, le_min hp.1 hq.1] using
      integral_extreme_inner_pair hp hq ⟨le_rfl, zero_lt_one⟩
  have h2s : (∑ x ∈ X, w x * ∏ i : Fin d,
      ∫ t in Set.Ico (0 : ℝ) 1, t * (Set.Ico 0 t).indicator (1 : ℝ → ℝ) (x i)) =
      (1 / (2 : ℝ) ^ d) * ∑ x ∈ X, w x * ∏ i : Fin d, (1 - (x i) ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx ↦ by rw [h2 x hx]; ring
  have h3s : (∑ x ∈ X, ∑ y ∈ X, w x * w y * ∏ i : Fin d,
      ∫ t in Set.Ico (0 : ℝ) 1, (Set.Ico 0 t).indicator (1 : ℝ → ℝ) (x i) *
        (Set.Ico 0 t).indicator (1 : ℝ → ℝ) (y i)) =
      ∑ x ∈ X, ∑ y ∈ X, w x * w y * ∏ i : Fin d, (1 - max (x i) (y i)) :=
    Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by rw [h3 x hx y hy]
  rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow, h2s, h3s]
  ring

/-- Warnock's formula for weighted $L_2$ star discrepancy written with $\sum w(x) / 2^{d - 1}$
in positive dimension $d \ge 1$. -/
theorem weightedL2StarDiscrepancySq_eq_warnock_of_pos {d : ℕ} (hd : 1 ≤ d)
    {X : Finset (Fin d → ℝ)} (w : (Fin d → ℝ) → ℝ) (hX : ∀ x ∈ X, x ∈ unitCube d) :
    weightedL2StarDiscrepancySq X w =
      (∑ x ∈ X, w x) ^ 2 / (3 : ℝ) ^ d -
        ((∑ x ∈ X, w x) / (2 : ℝ) ^ (d - 1)) * ∑ x ∈ X, w x * ∏ i : Fin d, (1 - (x i) ^ 2) +
        ∑ x ∈ X, ∑ y ∈ X, w x * w y * ∏ i : Fin d, (1 - max (x i) (y i)) := by
  rw [weightedL2StarDiscrepancySq_eq_warnock w hX,
    show (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) from by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]]
  ring

/-- Warnock's exact formula for the squared weighted $L_2$ extreme discrepancy of any weighted
point set in $[0, 1)^d$ (valid for all $d \in \mathbb{N}$, including $d = 0$). -/
theorem weightedL2ExtremeDiscrepancySq_eq_warnock {d : ℕ} {X : Finset (Fin d → ℝ)}
    (w : (Fin d → ℝ) → ℝ) (hX : ∀ x ∈ X, x ∈ unitCube d) :
    weightedL2ExtremeDiscrepancySq X w =
      (∑ x ∈ X, w x) ^ 2 / (12 : ℝ) ^ d -
        (2 * (∑ x ∈ X, w x) / (2 : ℝ) ^ d) * ∑ x ∈ X, w x * ∏ i : Fin d, x i * (1 - x i) +
        ∑ x ∈ X, ∑ y ∈ X, w x * w y * ∏ i : Fin d, (min (x i) (y i) - x i * y i) := by
  let f1 (x : Fin d → ℝ) : ℝ := ∏ i : Fin d, (1 - x i) ^ 3 / 3
  let f2 (z x : Fin d → ℝ) : ℝ := ∏ i : Fin d, extremeCrossKernel (z i) (x i)
  let f3 (z u x : Fin d → ℝ) : ℝ := ∏ i : Fin d, extremePairKernel (z i) (u i) (x i)
  have hinner : Set.EqOn
      (fun x ↦ ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
        (weightedLocalDiscrepancy X w (axisBox x y)) ^ 2)
      (fun x ↦ ((∑ z ∈ X, w z) ^ 2 * f1 x - 2 * (∑ z ∈ X, w z) * ∑ z ∈ X, w z * f2 z x) +
        ∑ z ∈ X, ∑ u ∈ X, w z * w u * f3 z u x) (unitCube d) := by
    intro x hx; dsimp only
    have hEq_y : ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
        (weightedLocalDiscrepancy X w (axisBox x y)) ^ 2 =
        ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
          ((∑ z ∈ X, w z * ∏ i : Fin d, (Set.Ico (x i) (y i)).indicator (1 : ℝ → ℝ) (z i)) -
            (∑ z ∈ X, w z) * ∏ i : Fin d, (y i - x i)) ^ 2 := by
      refine setIntegral_congr_fun
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun y hy ↦ ?_
      rw [weightedLocalDiscrepancy_def, weightedPointWeight_axisBox,
        volume_real_axisBox fun i ↦ (hy i (Set.mem_univ i)).1.le]
    rw [hEq_y, setIntegral_pi_sq_weighted_sum_sub_mul X w (fun i ↦ Set.Ioo (x i) 1)
      (fun i _ hv ↦ ⟨(mem_unitCube.mp hx i).1.trans hv.1.le, hv.2⟩)
      (fun _ ↦ measurableSet_Ioo) (fun i v ↦ v - x i)
      (fun z i v ↦ (Set.Ico (x i) v).indicator (1 : ℝ → ℝ) (z i))
      (fun _ ↦ measurable_id.sub measurable_const)
      (fun z i ↦ measurable_indicator_Ico_right (x i) (z i))
      (fun i v hv ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr hv.1.le)]
        linarith [(mem_unitCube.mp hx i).1, hv.2])
      (fun z i v ↦ by by_cases h : z i ∈ Set.Ico (x i) v <;> simp [h])]
    dsimp only [f1, f2, f3]
    have h1x : ∏ i : Fin d, ∫ t in Set.Ioo (x i) 1, (t - x i) ^ 2 =
        ∏ i : Fin d, (1 - x i) ^ 3 / 3 :=
      Finset.prod_congr rfl fun i _ ↦ integral_extreme_inner_sq (mem_unitCube.mp hx i)
    have h2x : ∑ z ∈ X, w z * ∏ i : Fin d, ∫ t in Set.Ioo (x i) 1,
        (t - x i) * (Set.Ico (x i) t).indicator (1 : ℝ → ℝ) (z i) =
        ∑ z ∈ X, w z * ∏ i : Fin d, extremeCrossKernel (z i) (x i) :=
      Finset.sum_congr rfl fun z hz ↦ congrArg (w z * ·) <|
        Finset.prod_congr rfl fun i _ ↦
          integral_extreme_inner_cross (mem_unitCube.mp (hX z hz) i) (mem_unitCube.mp hx i)
    have h3x : ∑ z ∈ X, ∑ u ∈ X, w z * w u * ∏ i : Fin d, ∫ t in Set.Ioo (x i) 1,
        (Set.Ico (x i) t).indicator (1 : ℝ → ℝ) (z i) *
          (Set.Ico (x i) t).indicator (1 : ℝ → ℝ) (u i) =
        ∑ z ∈ X, ∑ u ∈ X, w z * w u * ∏ i : Fin d, extremePairKernel (z i) (u i) (x i) :=
      Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun u hu ↦
        congrArg (w z * w u * ·) <| Finset.prod_congr rfl fun i _ ↦
          integral_extreme_inner_pair (mem_unitCube.mp (hX z hz) i)
            (mem_unitCube.mp (hX u hu) i) (mem_unitCube.mp hx i)
    rw [h1x, h2x, h3x]
  have hf1 : IntegrableOn (fun x ↦ (∑ z ∈ X, w z) ^ 2 * f1 x) (unitCube d) volume :=
    (integrableOn_pi_prod (fun _ ↦ Subset.rfl) (fun _ ↦ measurableSet_Ico)
      (h := fun _ u ↦ (1 - u) ^ 3 / 3) (fun _ ↦ by fun_prop) fun _ u hu ↦ by
        have h0 : 0 ≤ 1 - u := by linarith [hu.2]
        have h1 : 1 - u ≤ 1 := by linarith [hu.1]
        rw [abs_of_nonneg (by positivity)]; linarith [pow_le_one₀ h0 h1 (n := 3)]).const_mul _
  have hf2 (z : Fin d → ℝ) (hz : z ∈ X) : IntegrableOn (fun x ↦ w z * f2 z x) (unitCube d) volume :=
    (integrableOn_pi_prod (fun _ ↦ Subset.rfl) (fun _ ↦ measurableSet_Ico)
      (h := fun i u ↦ extremeCrossKernel (z i) u)
      (fun i ↦ ((measurable_const.mul measurable_id).add measurable_const).indicator
        measurableSet_Icc) fun i u hu ↦ by
      have hp := mem_unitCube.mp (hX z hz) i
      dsimp only [extremeCrossKernel]
      by_cases h : u ∈ Set.Icc (0 : ℝ) (z i)
      · rw [Set.indicator_of_mem h, abs_le]; constructor <;> nlinarith [hu.1, hu.2, hp.1, hp.2, h.2]
      · simp [h]).const_mul _
  have hf3 (z u : Fin d → ℝ) (hz : z ∈ X) (hu : u ∈ X) :
      IntegrableOn (fun x ↦ w z * w u * f3 z u x) (unitCube d) volume :=
    (integrableOn_pi_prod (fun _ ↦ Subset.rfl) (fun _ ↦ measurableSet_Ico)
      (h := fun i t ↦ extremePairKernel (z i) (u i) t)
      (fun _ ↦ measurable_const.indicator measurableSet_Icc) fun i t _ ↦ by
      have hp := mem_unitCube.mp (hX z hz) i; have hq := mem_unitCube.mp (hX u hu) i
      dsimp only [extremePairKernel]
      by_cases h : t ∈ Set.Icc (0 : ℝ) (min (z i) (u i))
      · rw [Set.indicator_of_mem h, abs_of_nonneg (sub_nonneg.mpr (max_le hp.2.le hq.2.le))]
        linarith [hp.1, le_max_left (z i) (u i)]
      · simp [h]).const_mul _
  have hf2s := (integrable_finsetSum X fun z hz ↦ hf2 z hz).const_mul (2 * ∑ z ∈ X, w z)
  have hf3s := integrable_finsetSum X fun z hz ↦ integrable_finsetSum X fun u hu ↦ hf3 z u hz hu
  rw [weightedL2ExtremeDiscrepancySq_def, setIntegral_congr_fun (measurableSet_unitCube d) hinner,
    setIntegral_sub_add hf1 hf2s hf3s, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun z hz ↦ hf2 z hz,
    integral_finsetSum _ fun z hz ↦ integrable_finsetSum _ fun u hu ↦ hf3 z u hz hu]
  have hI1 : ∫ x in unitCube d, f1 x = 1 / (12 : ℝ) ^ d := by
    rw [setIntegral_unitCube_prod (fun _ u ↦ (1 - u) ^ 3 / 3)]
    have h1 : ∫ u in Set.Ico (0 : ℝ) 1, (1 - u) ^ 3 / 3 = 1 / 12 := by
      rw [setIntegral_Ico_eq_interval zero_le_one,
        show (fun u : ℝ ↦ (1 - u) ^ 3 / 3) = fun u ↦ (1 / 3 : ℝ) * (1 - u) ^ 3 by ext; ring,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ 3) 1, integral_pow]; norm_num
    simp [h1]
  have hI2 (z : Fin d → ℝ) (hz : z ∈ X) : ∫ x in unitCube d, w z * f2 z x =
      w z * ((1 / (2 : ℝ) ^ d) * ∏ i : Fin d, z i * (1 - z i)) := by
    rw [integral_const_mul, setIntegral_unitCube_prod (fun i u ↦ extremeCrossKernel (z i) u)]
    congr 1
    have hprod : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        ∫ u in Set.Ico (0 : ℝ) 1, extremeCrossKernel (z i) u = z i * (1 - z i) / 2 := fun i _ ↦ by
      have hp := mem_unitCube.mp (hX z hz) i
      have hsub : Set.Icc (0 : ℝ) (z i) ⊆ Set.Ico 0 1 := fun _ hu ↦ ⟨hu.1, hu.2.trans_lt hp.2⟩
      simp_rw [extremeCrossKernel_def]
      rw [setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_right.mpr hsub, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le hp.1, intervalIntegral_lin]; ring
    rw [Finset.prod_congr rfl hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; ring
  have hI3 (z u : Fin d → ℝ) (hz : z ∈ X) (hu : u ∈ X) :
      ∫ x in unitCube d, w z * w u * f3 z u x =
      w z * w u * ∏ i : Fin d, (min (z i) (u i) - z i * u i) := by
    rw [integral_const_mul, setIntegral_unitCube_prod (fun i t ↦ extremePairKernel (z i) (u i) t)]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hp := mem_unitCube.mp (hX z hz) i; have hq := mem_unitCube.mp (hX u hu) i
    have hsub : Set.Icc (0 : ℝ) (min (z i) (u i)) ⊆ Set.Ico 0 1 :=
      fun _ ht ↦ ⟨ht.1, ht.2.trans_lt ((min_le_left _ _).trans_lt hp.2)⟩
    simp_rw [extremePairKernel_def]
    rw [setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, measureReal_def,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (le_min hp.1 hq.1), mul_sub, mul_one]
    rcases le_total (z i) (u i) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  have h2s : (∑ z ∈ X, ∫ x in unitCube d, w z * f2 z x) =
      (1 / (2 : ℝ) ^ d) * ∑ z ∈ X, w z * ∏ i : Fin d, z i * (1 - z i) := by
    rw [Finset.sum_congr rfl fun z hz ↦ hI2 z hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  have h3s : (∑ z ∈ X, ∫ x in unitCube d, ∑ u ∈ X, w z * w u * f3 z u x) =
      ∑ z ∈ X, ∑ u ∈ X, w z * w u * ∏ i : Fin d, (min (z i) (u i) - z i * u i) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [integral_finsetSum _ fun u hu ↦ hf3 z u hz hu]
    exact Finset.sum_congr rfl fun u hu ↦ hI3 z u hz hu
  rw [hI1, h2s, h3s]; ring

/-- Warnock's formula for weighted $L_2$ extreme discrepancy written with $\sum w(x) / 2^{d - 1}$
in positive dimension $d \ge 1$. -/
theorem weightedL2ExtremeDiscrepancySq_eq_warnock_of_pos {d : ℕ} (hd : 1 ≤ d)
    {X : Finset (Fin d → ℝ)} (w : (Fin d → ℝ) → ℝ) (hX : ∀ x ∈ X, x ∈ unitCube d) :
    weightedL2ExtremeDiscrepancySq X w =
      (∑ x ∈ X, w x) ^ 2 / (12 : ℝ) ^ d -
        ((∑ x ∈ X, w x) / (2 : ℝ) ^ (d - 1)) * ∑ x ∈ X, w x * ∏ i : Fin d, x i * (1 - x i) +
        ∑ x ∈ X, ∑ y ∈ X, w x * w y * ∏ i : Fin d, (min (x i) (y i) - x i * y i) := by
  rw [weightedL2ExtremeDiscrepancySq_eq_warnock w hX,
    show (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) from by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]]
  ring

/-! ### 5. Weighted Lev Geometric-Shift Identity and Periodic $L_2$ Warnock Formula -/

private lemma fract_sub_one_eq {x : ℝ} (h1 : 1 ≤ x) (h2 : x < 2) : Int.fract x = x - 1 := by
  conv_lhs => rw [show x = (x - 1) + 1 by ring]
  rw [Int.fract_add_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

private lemma fract_add_one_eq {x : ℝ} (h1 : -1 ≤ x) (h2 : x < 0) : Int.fract x = x + 1 := by
  rw [← Int.fract_add_one x, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

private lemma fract_fract_add_sub {x δ : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Int.fract (Int.fract (x + δ) - δ) = x := by
  rw [show Int.fract (x + δ) - δ = x + ((-⌊x + δ⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
    Int.fract_add_intCast, Int.fract_eq_self.mpr hx]

private lemma fract_add_injOn_unitCube {d : ℕ} (δ : Fin d → ℝ) :
    Set.InjOn (fun (z : Fin d → ℝ) i ↦ Int.fract (z i + δ i)) (unitCube d) := by
  intro x hx y hy hxy
  ext i
  have hxi := mem_unitCube.mp hx i
  have hyi := mem_unitCube.mp hy i
  have hsub : x i - y i = ((⌊x i + δ i⌋ - ⌊y i + δ i⌋ : ℤ) : ℝ) := by
    have hfi : Int.fract (x i + δ i) = Int.fract (y i + δ i) := congrFun hxy i
    simp only [Int.fract] at hfi
    push_cast; linarith
  have h0 : (⌊x i + δ i⌋ - ⌊y i + δ i⌋ : ℤ) = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((⌊x i + δ i⌋ - ⌊y i + δ i⌋ : ℤ) : ℝ) ≤ -1 := by
        exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith [hxi.1, hyi.2]
    · have : (1 : ℝ) ≤ ((⌊x i + δ i⌋ - ⌊y i + δ i⌋ : ℤ) : ℝ) := by exact_mod_cast hgt
      linarith [hxi.2, hyi.1]
  rw [h0, Int.cast_zero] at hsub; linarith

private lemma sum_image_fract_add {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {X : Finset (Fin d → ℝ)} (hX : ∀ x ∈ X, x ∈ unitCube d) (δ : Fin d → ℝ)
    (g : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) :
    ∑ z ∈ X.image (fun z i ↦ Int.fract (z i + δ i)),
      g (fun i ↦ Int.fract (z i - δ i)) z =
      ∑ x ∈ X, g x (fun i ↦ Int.fract (x i + δ i)) := by
  rw [Finset.sum_image fun z₁ hz₁ z₂ hz₂ ↦
    fract_add_injOn_unitCube δ (hX z₁ hz₁) (hX z₂ hz₂)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [show (fun i ↦ Int.fract (Int.fract (x i + δ i) - δ i)) = x from
    funext fun i ↦ fract_fract_add_sub (mem_unitCube.mp (hX x hx) i)]

private lemma measurePreserving_Ico_fract_add {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    MeasurePreserving (fun t : ℝ ↦ Int.fract (t + c))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hf : Measurable (fun t : ℝ ↦ Int.fract (t + c)) :=
    measurable_fract.comp (measurable_id.add measurable_const)
  refine ⟨hf, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs), Measure.restrict_apply hs]
  have hA : ((fun t : ℝ ↦ Int.fract (t + c)) ⁻¹' s) ∩ Set.Ico (0 : ℝ) (1 - c) =
      (· + c) ⁻¹' (s ∩ Set.Ico c 1) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun ⟨hts, h1, h2⟩ ↦
        ⟨by rwa [Int.fract_eq_self.mpr ⟨by linarith [hc.1], by linarith⟩] at hts,
          by linarith, by linarith⟩,
      fun ⟨hts, h1, h2⟩ ↦
        ⟨by rwa [Int.fract_eq_self.mpr ⟨by linarith [hc.1], by linarith⟩],
          by linarith [hc.1], by linarith⟩⟩
  have hB : ((fun t : ℝ ↦ Int.fract (t + c)) ⁻¹' s) ∩ Set.Ico (1 - c) 1 =
      (· + (c - 1)) ⁻¹' (s ∩ Set.Ico 0 c) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor <;> rintro ⟨hts, h1, h2⟩
    · rw [fract_sub_one_eq (by linarith) (by linarith [hc.2])] at hts
      exact ⟨by convert hts using 1; ring, by linarith, by linarith [hc.2]⟩
    · rw [fract_sub_one_eq (by linarith) (by linarith [hc.2])]
      exact ⟨by convert hts using 1; ring, by linarith, by linarith [hc.2]⟩
  have hdisj1 : Disjoint (((fun t : ℝ ↦ Int.fract (t + c)) ⁻¹' s) ∩ Set.Ico (0 : ℝ) (1 - c))
      (((fun t : ℝ ↦ Int.fract (t + c)) ⁻¹' s) ∩ Set.Ico (1 - c) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2.2 h2.2.1
  have hdisj2 : Disjoint (s ∩ Set.Ico 0 c) (s ∩ Set.Ico c 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2.2 h2.2.1
  conv_lhs => rw [← Set.Ico_union_Ico_eq_Ico (sub_nonneg.mpr hc.2.le) (by linarith [hc.1])]
  rw [Set.inter_union_distrib_left, measure_union hdisj1 ((hf hs).inter measurableSet_Ico), hA, hB,
    measure_preimage_add_right, measure_preimage_add_right, add_comm,
    ← measure_union hdisj2 (hs.inter measurableSet_Ico), ← Set.inter_union_distrib_left,
    Set.Ico_union_Ico_eq_Ico hc.1 hc.2.le]

private lemma measurePreserving_Ico_fract_sub {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    MeasurePreserving (fun t : ℝ ↦ Int.fract (t - c))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  rcases eq_or_lt_of_le hc.1 with rfl | hc0
  · simpa using measurePreserving_Ico_fract_add (c := 0) ⟨le_rfl, zero_lt_one⟩
  · have hEq : (fun t : ℝ ↦ Int.fract (t - c)) = fun t ↦ Int.fract (t + (1 - c)) := by
      ext t; rw [show t + (1 - c) = (t - c) + 1 by ring, Int.fract_add_one]
    rw [hEq]; exact measurePreserving_Ico_fract_add ⟨by linarith [hc.2], by linarith⟩

private lemma measurePreserving_Ico_fract_neg :
    MeasurePreserving (fun t : ℝ ↦ Int.fract (-t))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hf : Measurable (fun t : ℝ ↦ Int.fract (-t)) := measurable_fract.comp measurable_neg
  refine ⟨hf, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf hs, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm,
    Measure.restrict_apply (hf hs), Measure.restrict_apply hs]
  have hEq : ((fun t : ℝ ↦ Int.fract (-t)) ⁻¹' s) ∩ Set.Ioo (0 : ℝ) 1 =
      ((-1 : ℝ) * ·) ⁻¹' ((· + (1 : ℝ)) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) 1)) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨hts, h1, h2⟩
    · rw [fract_add_one_eq (by linarith) (by linarith)] at hts
      exact ⟨by convert hts using 1; ring, by linarith, by linarith⟩
    · rw [fract_add_one_eq (by linarith) (by linarith)]
      exact ⟨by convert hts using 1; ring, by linarith, by linarith⟩
  rw [hEq, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0), measure_preimage_add_right]
  norm_num

private lemma mem_Ico_fract_add_iff_periodicIco {p δ t : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Int.fract (p + δ) ∈ Set.Ico 0 t ↔
      p ∈ periodicIco (Int.fract (-δ)) (Int.fract (t - δ)) := by
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ0
  · simp [periodicIco_def, Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩,
      Int.fract_eq_self.mpr hp, ht.1]
  · have hu : Int.fract (-δ) = 1 - δ := by
      rw [fract_add_one_eq (by linarith [hδ.2]) (by linarith)]; ring
    by_cases hδt : δ ≤ t
    · have hv : Int.fract (t - δ) = t - δ :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith [ht.2]⟩
      rw [hu, hv, periodicIco_def, ite_eq_right_iff.mpr (fun h ↦ by linarith [ht.2])]
      by_cases hpδ : p + δ < 1
      · rw [Int.fract_eq_self.mpr ⟨by linarith [hp.1], hpδ⟩]
        simp only [Set.mem_Ico, Set.mem_union]
        exact ⟨fun h ↦ Or.inr ⟨hp.1, by linarith [h.2]⟩, fun h ↦ h.elim (fun h ↦ by linarith [h.1])
          (fun h ↦ ⟨by linarith [hp.1, hδ0], by linarith [h.2]⟩)⟩
      · rw [fract_sub_one_eq (by linarith) (by linarith [hp.2, hδ.2])]
        simp only [Set.mem_Ico, Set.mem_union]
        exact ⟨fun _ ↦ Or.inl ⟨by linarith, hp.2⟩, fun _ ↦ ⟨by linarith, by linarith [hp.2]⟩⟩
    · have hv : Int.fract (t - δ) = 1 + t - δ := by
        rw [fract_add_one_eq (by linarith [ht.1, hδ.2]) (by linarith)]; ring
      rw [hu, hv, periodicIco_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [ht.1]) h)]
      by_cases hpδ : p + δ < 1
      · rw [Int.fract_eq_self.mpr ⟨by linarith [hp.1], hpδ⟩]; simp only [Set.mem_Ico]
        exact ⟨fun h ↦ by linarith [h.2, hp.1], fun h ↦ by linarith [h.1]⟩
      · rw [fract_sub_one_eq (by linarith) (by linarith [hp.2, hδ.2])]; simp only [Set.mem_Ico]
        exact ⟨fun h ↦ ⟨by linarith, by linarith [h.2]⟩, fun h ↦ ⟨by linarith, by linarith [h.2]⟩⟩

private lemma volume_real_periodicIco_fract {δ t : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    volume.real (periodicIco (Int.fract (-δ)) (Int.fract (t - δ))) = t := by
  rw [volume_real_periodicIco ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ0
  · simp [Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩, ht.1]
  · have hu : Int.fract (-δ) = 1 - δ := by
      rw [fract_add_one_eq (by linarith [hδ.2]) (by linarith)]; ring
    by_cases hδt : δ ≤ t
    · rw [hu, Int.fract_eq_self.mpr ⟨by linarith, by linarith [ht.2]⟩,
        ite_eq_right_iff.mpr (fun h ↦ by linarith [ht.2])]; ring
    · rw [hu, fract_add_one_eq (by linarith [ht.1, hδ.2]) (by linarith),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [ht.1]) h)]; ring

/-- Weighted Lev geometric-shift identity: for any weighted point set `(X, w)` in $[0, 1)^d$,
the squared weighted periodic $L_2$ discrepancy equals the average over $\delta \in [0, 1)^d$ of
the squared weighted $L_2$ star discrepancy of the shifted set $X + \delta \pmod 1$ with
pulled-back weights $w(\cdot - \delta \pmod 1)$. -/
theorem weightedL2PeriodicDiscrepancySq_eq_integral_geomShift {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {X : Finset (Fin d → ℝ)} (w : (Fin d → ℝ) → ℝ) (hX : ∀ x ∈ X, x ∈ unitCube d) :
    weightedL2PeriodicDiscrepancySq X w =
      ∫ δ in unitCube d,
        weightedL2StarDiscrepancySq (X.image fun z i ↦ Int.fract (z i + δ i))
          (fun z ↦ w fun i ↦ Int.fract (z i - δ i)) := by
  have hμ_eq : volume.restrict (unitCube d) =
      Measure.pi (fun _ : Fin d ↦ volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [unitCube_def, volume_pi, Measure.restrict_pi_pi]
  have hcube_Ioo : volume.restrict (unitCube d) =
      volume.restrict (Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1)) := by
    rw [hμ_eq, volume_pi, Measure.restrict_pi_pi]
    exact congrArg Measure.pi <| funext fun _ ↦
      Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := (0 : ℝ)) (b := 1)).symm
  let ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun δ i ↦ Int.fract (-δ i)
  have hψ_mp :
      MeasurePreserving ψ (volume.restrict (unitCube d)) (volume.restrict (unitCube d)) := by
    rw [hμ_eq]; exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_Ico_fract_neg
  have hshift (δ : Fin d → ℝ) (hδ : δ ∈ unitCube d) :
      weightedL2StarDiscrepancySq (X.image fun z i ↦ Int.fract (z i + δ i))
          (fun z ↦ w fun i ↦ Int.fract (z i - δ i)) =
        ∫ y in unitCube d, (weightedLocalDiscrepancy X w (periodicBox (ψ δ) y)) ^ 2 := by
    let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun t i ↦ Int.fract (t i - δ i)
    have hφ_mp :
        MeasurePreserving φ (volume.restrict (unitCube d)) (volume.restrict (unitCube d)) := by
      rw [hμ_eq]; exact measurePreserving_pi _ _ fun i ↦
        measurePreserving_Ico_fract_sub (mem_unitCube.mp hδ i)
    have hcongr : Set.EqOn
        (fun t ↦ (weightedLocalDiscrepancy (X.image fun z i ↦ Int.fract (z i + δ i))
          (fun z ↦ w fun i ↦ Int.fract (z i - δ i)) (axisBox 0 t)) ^ 2)
        (fun t ↦ (weightedLocalDiscrepancy X w (periodicBox (ψ δ) (φ t))) ^ 2)
        (Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1)) := fun t ht ↦ by
      dsimp only; congr 1
      rw [weightedLocalDiscrepancy_def, weightedLocalDiscrepancy_def,
        weightedPointWeight_eq_sum_indicator, weightedPointWeight_eq_sum_indicator,
        volume_real_axisBox_zero fun i ↦ (ht i (Set.mem_univ i)).1.le,
        sum_image_fract_add hX δ (fun x _ ↦ w x),
        sum_image_fract_add hX δ
          (fun x y ↦ w x * (axisBox 0 t).indicator (1 : (Fin d → ℝ) → ℝ) y)]
      have hcnt :
          ∑ z ∈ X, w z * (axisBox 0 t).indicator (1 : (Fin d → ℝ) → ℝ)
            (fun i ↦ Int.fract (z i + δ i)) =
          ∑ z ∈ X, w z * (periodicBox (ψ δ) (φ t)).indicator (1 : (Fin d → ℝ) → ℝ) z := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hiff : (fun i ↦ Int.fract (z i + δ i)) ∈ axisBox 0 t ↔
            z ∈ periodicBox (ψ δ) (φ t) := by
          simp only [mem_axisBox, mem_periodicBox, Pi.zero_apply]
          exact forall_congr' fun i ↦ mem_Ico_fract_add_iff_periodicIco
            (mem_unitCube.mp (hX z hz) i) (mem_unitCube.mp hδ i) (ht i (Set.mem_univ i))
        by_cases hk : z ∈ periodicBox (ψ δ) (φ t) <;>
          [simp [hiff.mpr hk, hk]; simp [hiff.not.mpr hk, hk]]
      have hvol : volume.real (periodicBox (ψ δ) (φ t)) = ∏ i : Fin d, t i := by
        rw [measureReal_def, periodicBox_def, volume_pi_pi, ENNReal.toReal_prod]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [← measureReal_def]; exact volume_real_periodicIco_fract
            (mem_unitCube.mp hδ i) (ht i (Set.mem_univ i))
      rw [hcnt, hvol]
    have hae_m : AEStronglyMeasurable
        (fun y : Fin d → ℝ ↦ (weightedLocalDiscrepancy X w (periodicBox (ψ δ) y)) ^ 2)
        (volume.restrict (unitCube d)) := by
      refine ((measurable_weightedPeriodicSqProxy X w).comp
        (show Measurable fun y : Fin d → ℝ ↦ (ψ δ, y) from
          measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with y hy
      exact weightedPeriodicSqProxy_eq X w
        (mem_unitCube.mpr fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) hy
    rw [weightedL2StarDiscrepancySq_def, hcube_Ioo,
      setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) hcongr,
      ← hcube_Ioo]
    exact integral_comp_measurePreserving hφ_mp hae_m
  rw [setIntegral_congr_fun (measurableSet_unitCube d) hshift, weightedL2PeriodicDiscrepancySq_def]
  exact (integral_comp_measurePreserving hψ_mp
    (integrable_prod_weightedPeriodic_sq X w).aestronglyMeasurable.integral_prod_right').symm

private lemma integral_Ico_one_sub_fract_sq {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∫ δ in Set.Ico (0 : ℝ) 1, (1 - (Int.fract (x + δ)) ^ 2) = 2 / 3 := by
  have hEq := integral_comp_measurePreserving (measurePreserving_Ico_fract_add hx)
    (f := fun t : ℝ ↦ 1 - t ^ 2)
    (measurable_const.sub (measurable_id.pow_const 2)).aestronglyMeasurable
  have hEq' : ∫ δ in Set.Ico (0 : ℝ) 1, (1 - Int.fract (x + δ) ^ 2) =
      ∫ t in Set.Ico (0 : ℝ) 1, (1 - t ^ 2) := by simpa [add_comm] using hEq
  rw [hEq', setIntegral_Ico_eq_interval zero_le_one,
    show (fun t : ℝ ↦ 1 - t ^ 2) = fun t ↦ (-1) * t ^ 2 + 0 * t + 1 by ext; ring,
    intervalIntegral_quad]; norm_num

private lemma integral_Ico_one_sub_max_fract_of_le {a b : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hb : b ∈ Set.Ico (0 : ℝ) 1) (hab : a ≤ b) :
    ∫ δ in Set.Ico (0 : ℝ) 1, (1 - max (Int.fract (a + δ)) (Int.fract (b + δ))) =
      1 / 2 - (b - a) + (b - a) ^ 2 := by
  set h : ℝ := b - a
  have hh0 : 0 ≤ h := sub_nonneg.mpr hab; have hh1 : h < 1 := by linarith [ha.1, hb.2]
  have hcomp : (fun δ : ℝ ↦ 1 - max (Int.fract (a + δ)) (Int.fract (b + δ))) =
      fun δ ↦ (fun u : ℝ ↦ 1 - max u (Int.fract (u + h))) (Int.fract (δ + a)) := by
    ext δ; have hfr : Int.fract (b + δ) = Int.fract (Int.fract (δ + a) + h) := by
      rw [show b + δ = (Int.fract (δ + a) + h) + (⌊δ + a⌋ : ℤ) by
          simp only [Int.fract, h]; ring, Int.fract_add_intCast]
    rw [add_comm a δ, hfr]
  have hm : Measurable (fun u : ℝ ↦ 1 - max u (Int.fract (u + h))) :=
    measurable_const.sub
      (measurable_id.max (measurable_fract.comp (measurable_id.add measurable_const)))
  rw [hcomp, integral_comp_measurePreserving (measurePreserving_Ico_fract_add ha)
    hm.aestronglyMeasurable]
  have hI {u₀ u₁ : ℝ} (hu₀ : 0 ≤ u₀) (hu₁ : u₁ ≤ 1) :
      IntegrableOn (fun u : ℝ ↦ 1 - max u (Int.fract (u + h))) (Set.Ico u₀ u₁) volume := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
      hm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg
      (sub_nonneg.mpr (max_le (hu.2.le.trans hu₁) (Int.fract_lt_one _).le))]
    linarith [le_max_left u (Int.fract (u + h)), hu₀.trans hu.1]
  have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 - h)) (Set.Ico (1 - h) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2.1
  rw [← Set.Ico_union_Ico_eq_Ico (sub_nonneg.mpr hh1.le) (by linarith),
    setIntegral_union hdisj measurableSet_Ico (hI le_rfl (by linarith)) (hI (by linarith) le_rfl)]
  have hpart1 : ∫ u in Set.Ico (0 : ℝ) (1 - h), (1 - max u (Int.fract (u + h))) =
      (1 - h) ^ 2 / 2 := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ 1 - max u (Int.fract (u + h)))
        (fun u ↦ (-1) * u + (1 - h)) (Set.Ico (0 : ℝ) (1 - h)) := fun u hu ↦ by
      dsimp only; rw [Int.fract_eq_self.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        max_eq_right (by linarith : u ≤ u + h)]; ring
    rw [setIntegral_congr_fun measurableSet_Ico hcongr,
      setIntegral_Ico_eq_interval (sub_nonneg.mpr hh1.le), intervalIntegral_lin]; ring
  have hpart2 : ∫ u in Set.Ico (1 - h) 1, (1 - max u (Int.fract (u + h))) = h ^ 2 / 2 := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ 1 - max u (Int.fract (u + h)))
        (fun u ↦ (-1) * u + 1) (Set.Ico (1 - h) 1) := fun u hu ↦ by
      dsimp only; rw [fract_sub_one_eq (by linarith [hu.1]) (by linarith [hu.2]),
        max_eq_left (by linarith : u + h - 1 ≤ u)]; ring
    rw [setIntegral_congr_fun measurableSet_Ico hcongr,
      setIntegral_Ico_eq_interval (by linarith : 1 - h ≤ 1), intervalIntegral_lin]; ring
  rw [hpart1, hpart2]; ring

private lemma integral_Ico_one_sub_max_fract {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ∫ δ in Set.Ico (0 : ℝ) 1, (1 - max (Int.fract (x + δ)) (Int.fract (y + δ))) =
      1 / 2 - |x - y| + (x - y) ^ 2 := by
  rcases le_total x y with hxy | hyx
  · rw [integral_Ico_one_sub_max_fract_of_le hx hy hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · simp_rw [max_comm (Int.fract (x + _))]
    rw [integral_Ico_one_sub_max_fract_of_le hy hx hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]

private lemma integrableOn_fract_warnock_terms {d : ℕ} :
    (∀ x : Fin d → ℝ, IntegrableOn (fun δ : Fin d → ℝ ↦
      ∏ i : Fin d, (1 - (Int.fract (x i + δ i)) ^ 2)) (unitCube d) volume) ∧
    (∀ x y : Fin d → ℝ, IntegrableOn (fun δ : Fin d → ℝ ↦
      ∏ i : Fin d, (1 - max (Int.fract (x i + δ i)) (Int.fract (y i + δ i))))
      (unitCube d) volume) := by
  refine ⟨fun x ↦ integrableOn_pi_prod (fun _ ↦ Subset.rfl) (fun _ ↦ measurableSet_Ico)
    (h := fun i u ↦ 1 - (Int.fract (x i + u)) ^ 2)
    (fun i ↦ measurable_const.sub
      ((measurable_fract.comp (measurable_const.add measurable_id)).pow_const 2))
    fun i u _ ↦ by
      have hf0 := Int.fract_nonneg (x i + u); have hf1 := Int.fract_lt_one (x i + u)
      rw [abs_of_nonneg (by nlinarith)]; nlinarith,
    fun x y ↦ integrableOn_pi_prod (fun _ ↦ Subset.rfl) (fun _ ↦ measurableSet_Ico)
      (h := fun i u ↦ 1 - max (Int.fract (x i + u)) (Int.fract (y i + u)))
      (fun i ↦ measurable_const.sub
        ((measurable_fract.comp (measurable_const.add measurable_id)).max
          (measurable_fract.comp (measurable_const.add measurable_id))))
      fun i u _ ↦ by
        have hf0 := Int.fract_nonneg (x i + u); have hf1 := Int.fract_lt_one (x i + u)
        have hf2 := Int.fract_lt_one (y i + u)
        rw [abs_of_nonneg (sub_nonneg.mpr (max_le hf1.le hf2.le))]
        linarith [le_max_left (Int.fract (x i + u)) (Int.fract (y i + u))]⟩

/-- Warnock's exact formula for the squared weighted $L_2$ periodic discrepancy of any weighted
point set in $[0, 1)^d$ (valid for all $d \in \mathbb{N}$, including $d = 0$). -/
theorem weightedL2PeriodicDiscrepancySq_eq_warnock {d : ℕ} {X : Finset (Fin d → ℝ)}
    (w : (Fin d → ℝ) → ℝ) (hX : ∀ x ∈ X, x ∈ unitCube d) :
    weightedL2PeriodicDiscrepancySq X w =
      -((∑ x ∈ X, w x) ^ 2 / (3 : ℝ) ^ d) +
        ∑ x ∈ X, ∑ y ∈ X, w x * w y *
          ∏ i : Fin d, (1 / 2 - |x i - y i| + (x i - y i) ^ 2) := by
  classical
  rw [weightedL2PeriodicDiscrepancySq_eq_integral_geomShift w hX]
  have hshift (δ : Fin d → ℝ) :
      weightedL2StarDiscrepancySq (X.image fun z i ↦ Int.fract (z i + δ i))
          (fun z ↦ w fun i ↦ Int.fract (z i - δ i)) =
        ((∑ x ∈ X, w x) ^ 2 / (3 : ℝ) ^ d -
          (2 * (∑ x ∈ X, w x) / (2 : ℝ) ^ d) *
            ∑ x ∈ X, w x * ∏ i : Fin d, (1 - (Int.fract (x i + δ i)) ^ 2)) +
          ∑ x ∈ X, ∑ y ∈ X, w x * w y *
            ∏ i : Fin d, (1 - max (Int.fract (x i + δ i)) (Int.fract (y i + δ i))) := by
    rw [weightedL2StarDiscrepancySq_eq_warnock _ fun z hz ↦
      mem_unitCube.mpr fun _ ↦ by
        rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      sum_image_fract_add hX δ (fun x _ ↦ w x),
      sum_image_fract_add hX δ (fun x y ↦ w x * ∏ i : Fin d, (1 - (y i) ^ 2)),
      sum_image_fract_add hX δ (fun x z₁ ↦ ∑ y ∈ X.image (fun z i ↦ Int.fract (z i + δ i)),
        w x * w (fun i ↦ Int.fract (y i - δ i)) * ∏ i : Fin d, (1 - max (z₁ i) (y i)))]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact sum_image_fract_add hX δ
      (fun u z₂ ↦ w x * w u * ∏ i : Fin d, (1 - max (Int.fract (x i + δ i)) (z₂ i)))
  simp_rw [hshift]
  have hvol_u : volume (unitCube d) ≠ ⊤ := by rw [volume_unitCube]; simp
  obtain ⟨hg2, hg3⟩ := integrableOn_fract_warnock_terms (d := d)
  have hg1 : IntegrableOn (fun _ : Fin d → ℝ ↦ (∑ x ∈ X, w x) ^ 2 / (3 : ℝ) ^ d)
      (unitCube d) volume := integrableOn_const (hs := hvol_u)
  have hg2' (x : Fin d → ℝ) : IntegrableOn (fun δ : Fin d → ℝ ↦
      w x * ∏ i : Fin d, (1 - (Int.fract (x i + δ i)) ^ 2)) (unitCube d) volume :=
    (hg2 x).const_mul _
  have hg3' (x y : Fin d → ℝ) : IntegrableOn (fun δ : Fin d → ℝ ↦
      w x * w y * ∏ i : Fin d, (1 - max (Int.fract (x i + δ i)) (Int.fract (y i + δ i))))
      (unitCube d) volume := (hg3 x y).const_mul _
  have hg2s := (integrable_finsetSum X fun x _ ↦ hg2' x).const_mul
    (2 * (∑ x ∈ X, w x) / (2 : ℝ) ^ d)
  have hg3s := integrable_finsetSum X fun x _ ↦ integrable_finsetSum X fun y _ ↦ hg3' x y
  rw [setIntegral_sub_add hg1 hg2s hg3s, setIntegral_const, smul_eq_mul, volume_real_unitCube,
    one_mul, integral_const_mul, integral_finsetSum _ fun x _ ↦ hg2' x,
    integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hg3' x y]
  have hI2 (x : Fin d → ℝ) (hx : x ∈ X) : ∫ δ in unitCube d,
      w x * ∏ i : Fin d, (1 - (Int.fract (x i + δ i)) ^ 2) = w x * (2 / 3 : ℝ) ^ d := by
    rw [integral_const_mul, setIntegral_unitCube_prod (fun i t ↦ 1 - (Int.fract (x i + t)) ^ 2)]
    simp_rw [fun i ↦ integral_Ico_one_sub_fract_sq (mem_unitCube.mp (hX x hx) i)]
    simp [div_pow]
  have hI3 (x y : Fin d → ℝ) (hx : x ∈ X) (hy : y ∈ X) : ∫ δ in unitCube d,
      w x * w y * ∏ i : Fin d, (1 - max (Int.fract (x i + δ i)) (Int.fract (y i + δ i))) =
      w x * w y * ∏ i : Fin d, (1 / 2 - |x i - y i| + (x i - y i) ^ 2) := by
    rw [integral_const_mul, setIntegral_unitCube_prod (fun i t ↦
      1 - max (Int.fract (x i + t)) (Int.fract (y i + t)))]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦
      integral_Ico_one_sub_max_fract (mem_unitCube.mp (hX x hx) i) (mem_unitCube.mp (hX y hy) i)
  have h2s : (∑ x ∈ X, ∫ δ in unitCube d,
      w x * ∏ i : Fin d, (1 - (Int.fract (x i + δ i)) ^ 2)) =
      (∑ x ∈ X, w x) * (2 / 3 : ℝ) ^ d := by
    rw [Finset.sum_congr rfl fun x hx ↦ hI2 x hx, ← Finset.sum_mul]
  have h3s : (∑ x ∈ X, ∫ δ in unitCube d, ∑ y ∈ X, w x * w y *
      ∏ i : Fin d, (1 - max (Int.fract (x i + δ i)) (Int.fract (y i + δ i)))) =
      ∑ x ∈ X, ∑ y ∈ X, w x * w y * ∏ i : Fin d, (1 / 2 - |x i - y i| + (x i - y i) ^ 2) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [integral_finsetSum _ fun y _ ↦ hg3' x y]
    exact Finset.sum_congr rfl fun y hy ↦ hI3 x y hx hy
  rw [h2s, h3s, div_pow]
  have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [h2ne]; ring

/-! ### 6. Signed-Weight Witness -/

/-- Concrete signed-weight sanity check in dimension $d = 2$: for the two distinct points
$(0, 0)$ (weight $1 - 4 \cdot 0 = +1$) and $(1/2, 1/2)$ (weight $1 - 4 \cdot \frac{1}{2} = -1$)
in $[0, 1)^2$, the squared weighted periodic $L_2$ discrepancy evaluates to $3 / 8$. -/
theorem weightedL2PeriodicDiscrepancySq_signed_example :
    weightedL2PeriodicDiscrepancySq
      (Finset.cons (0 : Fin 2 → ℝ) {fun _ ↦ 1 / 2} (by
        intro h; simpa using congrFun (Finset.mem_singleton.mp h) 0))
      (fun x ↦ 1 - 4 * x 0) = 3 / 8 := by
  have hp_mem : (0 : Fin 2 → ℝ) ∈ unitCube 2 := zero_mem_unitCube 2
  have hq_mem : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ unitCube 2 := mem_unitCube.mpr fun _ ↦ by norm_num
  have hX : ∀ x ∈ Finset.cons (0 : Fin 2 → ℝ) {fun _ ↦ 1 / 2} (by
      intro h; simpa using congrFun (Finset.mem_singleton.mp h) 0),
      x ∈ unitCube 2 := by
    intro x hx
    rcases Finset.mem_cons.mp hx with rfl | hx'
    · exact hp_mem
    · rw [Finset.mem_singleton.mp hx']; exact hq_mem
  rw [weightedL2PeriodicDiscrepancySq_eq_warnock _ hX]
  simp only [Finset.sum_cons, Finset.sum_singleton, Fin.prod_univ_two, Pi.zero_apply]
  norm_num

/-- Positivity of the signed-weight witness in dimension $d = 2$. -/
theorem weightedL2PeriodicDiscrepancySq_signed_example_pos :
    0 < weightedL2PeriodicDiscrepancySq
      (Finset.cons (0 : Fin 2 → ℝ) {fun _ ↦ 1 / 2} (by
        intro h; simpa using congrFun (Finset.mem_singleton.mp h) 0))
      (fun x ↦ 1 - 4 * x 0) := by
  rw [weightedL2PeriodicDiscrepancySq_signed_example]; norm_num

end Papers.arxiv_2502_20828
