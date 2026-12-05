module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "A Universal Space of
   Arithmetic Functions:The Banach--Hilbert Hybrid Space U", arXiv:2510.00008 (v1),
   https://arxiv.org/abs/2510.00008. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The Banach--Hilbert Hybrid Space $\mathbf{U}$

This module formalizes Section 2 (`Definition 2.1`) and the Banach-space completeness claim from
the Abstract of Es-said En-naoui, *"A Universal Space of Arithmetic Functions: The Banach--Hilbert
Hybrid Space $\mathbf{U}$"*, `arXiv:2510.00008v1`. Classical membership examples (`Remark 2.2`)
and the $\ell^2(\mathbb{N}_+)$ embedding are formalized in `HybridSpaceExamples`.

## Main Definitions

* `Papers.«arxiv-2510.00008».hilbertENorm`: the Hilbert-type extended seminorm
  $\sup_{s > 1} \bigl(\sum_{n=1}^{\infty} |f(n)|^2 / (n^{2s} \log^2(2+n))\bigr)^{1/2}$.
* `Papers.«arxiv-2510.00008».avgENorm`: the logarithmic-average extended seminorm
  $\sup_{x \ge 1} \log(2+x)^{-1} |\sum_{n \le x} f(n)/n|$.
* `Papers.«arxiv-2510.00008».hybridENorm`: the extended hybrid norm
  $\|f\|_{\mathbf{U}} = \mathrm{hilbertENorm}(f) + \mathrm{avgENorm}(f)$.
* `Papers.«arxiv-2510.00008».HybridSpaceU`: the complex Banach space $\mathbf{U}$ of arithmetic
  functions $f : \mathbb{N} \to \mathbb{C}$ with $\|f\|_{\mathbf{U}} < \infty$.

## Main Results

* `Papers.«arxiv-2510.00008».instNormedAddCommGroupHybridSpaceU`,
  `Papers.«arxiv-2510.00008».instNormedSpaceComplexHybridSpaceU`, and
  `Papers.«arxiv-2510.00008».instCompleteSpaceHybridSpaceU`: $\mathbf{U}$ is a complete complex
  normed (Banach) space under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_00008

open Filter Topology
open scoped BigOperators ENNReal NNReal

/-! ### Auxiliary Weight Bounds -/

private lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have hlt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hlt).le

private lemma log_two_add_nat_pos (n : ℕ) : 0 < Real.log (2 + (n : ℝ)) := by
  apply Real.log_pos
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private lemma one_le_log_two_add_nat {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ Real.log (2 + (n : ℝ)) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))

private lemma one_le_log_two_add_real {x : ℝ} (hx : 1 ≤ x) :
    (1 : ℝ) ≤ Real.log (2 + x) :=
  one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))

private lemma log_two_add_real_pos {x : ℝ} (hx : 1 ≤ x) : 0 < Real.log (2 + x) :=
  lt_of_lt_of_le zero_lt_one (one_le_log_two_add_real hx)

private noncomputable def hilbertWeight (s : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ s * Real.log (2 + (n : ℝ))

private lemma hilbertWeight_nonneg (s : ℝ) (n : ℕ) : 0 ≤ hilbertWeight s n :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s) (log_two_add_nat_pos n).le

private lemma hilbertWeight_pos {s : ℝ} {n : ℕ} (hn : 1 ≤ n) : 0 < hilbertWeight s n := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  exact mul_pos (Real.rpow_pos_of_pos hn' s) (log_two_add_nat_pos n)

private lemma hilbertWeight_sq (s : ℝ) (n : ℕ) :
    hilbertWeight s n ^ 2 = (n : ℝ) ^ (2 * s) * (Real.log (2 + (n : ℝ))) ^ 2 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold hilbertWeight
  rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ s) 2, ← Real.rpow_mul hn, mul_comm s]
  norm_num

private noncomputable def hilbertSummand (f : ArithmeticFunction ℂ) (s : ℝ) (n : ℕ) : ℝ :=
  ‖f n‖ ^ 2 / ((n : ℝ) ^ (2 * s) * (Real.log (2 + (n : ℝ))) ^ 2)

private lemma hilbertSummand_eq_div_sq (f : ArithmeticFunction ℂ) (s : ℝ) (n : ℕ) :
    hilbertSummand f s n = (‖f n‖ / hilbertWeight s n) ^ 2 := by
  rw [hilbertSummand, ← hilbertWeight_sq, div_pow]

private lemma hilbertSummand_nonneg (f : ArithmeticFunction ℂ) (s : ℝ) (n : ℕ) :
    0 ≤ hilbertSummand f s n := by
  rw [hilbertSummand_eq_div_sq]
  exact sq_nonneg _

/-! ### Extended Hybrid Norm Definitions -/

/-- The Hilbert-type extended seminorm component of the hybrid norm on arithmetic functions:
$$\sup_{s > 1} \left( \sum_{n=1}^{\infty} \frac{|f(n)|^2}{n^{2s} (\log(2+n))^2} \right)^{1/2}.$$
Since `f 0 = 0` for `f : ArithmeticFunction ℂ`, the `n = 0` summand vanishes automatically. -/
@[expose]
noncomputable def hilbertENorm (f : ArithmeticFunction ℂ) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 1 < s),
    (∑' n : ℕ,
      ENNReal.ofReal (‖f n‖ ^ 2 / ((n : ℝ) ^ (2 * s) * (Real.log (2 + (n : ℝ))) ^ 2))) ^
      (1 / 2 : ℝ)

/-- Unfolding lemma for `hilbertENorm`. -/
theorem hilbertENorm_def (f : ArithmeticFunction ℂ) :
    hilbertENorm f =
      ⨆ (s : ℝ) (_ : 1 < s),
        (∑' n : ℕ,
          ENNReal.ofReal
            (‖f n‖ ^ 2 / ((n : ℝ) ^ (2 * s) * (Real.log (2 + (n : ℝ))) ^ 2))) ^
          (1 / 2 : ℝ) :=
  rfl

/-- The logarithmic-average extended seminorm component of the hybrid norm:
$$\sup_{x \ge 1} \frac{1}{\log(2+x)} \left| \sum_{1 \le n \le \lfloor x \rfloor} \frac{f(n)}{n}
\right|.$$ -/
@[expose]
noncomputable def avgENorm (f : ArithmeticFunction ℂ) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (_ : 1 ≤ x),
    ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖ / Real.log (2 + x))

/-- Unfolding lemma for `avgENorm`. -/
theorem avgENorm_def (f : ArithmeticFunction ℂ) :
    avgENorm f =
      ⨆ (x : ℝ) (_ : 1 ≤ x),
        ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖ / Real.log (2 + x)) :=
  rfl

/-- The extended Banach--Hilbert hybrid norm $\|f\|_{\mathbf{U}} \in [0, \infty]$ from
Definition 2.1 of En-naoui. -/
@[expose]
noncomputable def hybridENorm (f : ArithmeticFunction ℂ) : ℝ≥0∞ :=
  hilbertENorm f + avgENorm f

/-- Unfolding lemma for `hybridENorm`. -/
theorem hybridENorm_def (f : ArithmeticFunction ℂ) :
    hybridENorm f = hilbertENorm f + avgENorm f :=
  rfl

private lemma hilbertENorm_eq_iSup_subtype (f : ArithmeticFunction ℂ) :
    hilbertENorm f =
      ⨆ s : {s : ℝ // 1 < s},
        (∑' n : ℕ, ENNReal.ofReal (hilbertSummand f s.1 n)) ^ (1 / 2 : ℝ) := by
  rw [hilbertENorm_def, iSup_subtype']
  rfl

private lemma avgENorm_eq_iSup_subtype (f : ArithmeticFunction ℂ) :
    avgENorm f =
      ⨆ x : {x : ℝ // 1 ≤ x},
        ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, f n / (n : ℂ)‖ / Real.log (2 + x.1)) := by
  rw [avgENorm_def, iSup_subtype']

/-! ### Seminorm and Definiteness Properties of `hybridENorm` -/

/-- The Hilbert component of `0` is `0`. -/
@[simp]
theorem hilbertENorm_zero : hilbertENorm 0 = 0 := by
  simp [hilbertENorm_def]

/-- The logarithmic-average component of `0` is `0`. -/
@[simp]
theorem avgENorm_zero : avgENorm 0 = 0 := by
  simp [avgENorm_def]

/-- The extended hybrid norm of `0` is `0`. -/
@[simp]
theorem hybridENorm_zero : hybridENorm 0 = 0 := by
  simp [hybridENorm_def]

/-- Absolute homogeneity of `hilbertENorm` under complex scalar multiplication. -/
theorem hilbertENorm_smul (c : ℂ) (f : ArithmeticFunction ℂ) :
    hilbertENorm (c • f) = ENNReal.ofReal ‖c‖ * hilbertENorm f := by
  rw [hilbertENorm_eq_iSup_subtype, hilbertENorm_eq_iSup_subtype, ENNReal.mul_iSup]
  refine iSup_congr fun s ↦ ?_
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal (hilbertSummand (c • f) s.1 n) =
        ENNReal.ofReal (‖c‖ ^ 2) * ENNReal.ofReal (hilbertSummand f s.1 n) := by
    intro n
    have h1 : hilbertSummand (c • f) s.1 n = ‖c‖ ^ 2 * hilbertSummand f s.1 n := by
      simp [hilbertSummand, mul_pow, mul_div_assoc]
    rw [h1, ENNReal.ofReal_mul (sq_nonneg ‖c‖)]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg ‖c‖) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Real.rpow_natCast ‖c‖ 2, ← Real.rpow_mul (norm_nonneg c)]
  norm_num

/-- Absolute homogeneity of `avgENorm` under complex scalar multiplication. -/
theorem avgENorm_smul (c : ℂ) (f : ArithmeticFunction ℂ) :
    avgENorm (c • f) = ENNReal.ofReal ‖c‖ * avgENorm f := by
  rw [avgENorm_eq_iSup_subtype, avgENorm_eq_iSup_subtype, ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ ?_
  have hsum :
      ∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, (c • f) n / (n : ℂ) =
        c * ∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, f n / (n : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [mul_div_assoc]
  rw [hsum, norm_mul, mul_div_assoc, ENNReal.ofReal_mul (norm_nonneg c)]

/-- Absolute homogeneity of `hybridENorm` under complex scalar multiplication. -/
theorem hybridENorm_smul (c : ℂ) (f : ArithmeticFunction ℂ) :
    hybridENorm (c • f) = ENNReal.ofReal ‖c‖ * hybridENorm f := by
  simp only [hybridENorm_def, hilbertENorm_smul, avgENorm_smul, mul_add]

/-- Negation invariance of `hilbertENorm`. -/
@[simp]
theorem hilbertENorm_neg (f : ArithmeticFunction ℂ) : hilbertENorm (-f) = hilbertENorm f := by
  rw [← neg_one_smul ℂ f, hilbertENorm_smul]
  simp

/-- Negation invariance of `avgENorm`. -/
@[simp]
theorem avgENorm_neg (f : ArithmeticFunction ℂ) : avgENorm (-f) = avgENorm f := by
  rw [← neg_one_smul ℂ f, avgENorm_smul]
  simp

/-- Negation invariance of `hybridENorm`. -/
@[simp]
theorem hybridENorm_neg (f : ArithmeticFunction ℂ) : hybridENorm (-f) = hybridENorm f := by
  simp only [hybridENorm_def, hilbertENorm_neg, avgENorm_neg]

private lemma minkowski_finset_hilbert (f g : ArithmeticFunction ℂ) (s : ℝ) (F : Finset ℕ) :
    (∑ n ∈ F, ENNReal.ofReal (hilbertSummand (f + g) s n)) ^ (1 / 2 : ℝ) ≤
      (∑ n ∈ F, ENNReal.ofReal (hilbertSummand f s n)) ^ (1 / 2 : ℝ) +
        (∑ n ∈ F, ENNReal.ofReal (hilbertSummand g s n)) ^ (1 / 2 : ℝ) := by
  have hsum_eq : ∀ h : ArithmeticFunction ℂ,
      (∑ n ∈ F, ENNReal.ofReal (hilbertSummand h s n)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ((∑ n ∈ F, hilbertSummand h s n) ^ (1 / 2 : ℝ)) := by
    intro h
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hilbertSummand_nonneg h s n),
      ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun n _ ↦ hilbertSummand_nonneg h s n) (by norm_num)]
  rw [hsum_eq (f + g), hsum_eq f, hsum_eq g,
    ← ENNReal.ofReal_add
      (Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦ hilbertSummand_nonneg f s n) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦ hilbertSummand_nonneg g s n) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  let u : EuclideanSpace ℝ F :=
    WithLp.toLp 2 (fun i : F ↦ ‖f i.1‖ / hilbertWeight s i.1)
  let v : EuclideanSpace ℝ F :=
    WithLp.toLp 2 (fun i : F ↦ ‖g i.1‖ / hilbertWeight s i.1)
  have hu_norm : ‖u‖ = (∑ n ∈ F, hilbertSummand f s n) ^ (1 / 2 : ℝ) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    congr 1
    rw [← Finset.sum_coe_sort F (fun n ↦ hilbertSummand f s n)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hilbertSummand_eq_div_sq, Real.norm_eq_abs, sq_abs]
  have hv_norm : ‖v‖ = (∑ n ∈ F, hilbertSummand g s n) ^ (1 / 2 : ℝ) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    congr 1
    rw [← Finset.sum_coe_sort F (fun n ↦ hilbertSummand g s n)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hilbertSummand_eq_div_sq, Real.norm_eq_abs, sq_abs]
  have huv_norm :
      (∑ n ∈ F, hilbertSummand (f + g) s n) ^ (1 / 2 : ℝ) ≤ ‖u + v‖ := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun n _ ↦ hilbertSummand_nonneg (f + g) s n) ?_
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Finset.sum_coe_sort F (fun n ↦ hilbertSummand (f + g) s n)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hilbertSummand_eq_div_sq, Real.norm_eq_abs, sq_abs]
    have htri : ‖(f + g) i.1‖ / hilbertWeight s i.1 ≤
        ‖f i.1‖ / hilbertWeight s i.1 + ‖g i.1‖ / hilbertWeight s i.1 := by
      rw [← add_div, add_apply]
      exact div_le_div_of_nonneg_right (norm_add_le (f i.1) (g i.1))
        (hilbertWeight_nonneg s i.1)
    have hnonneg : 0 ≤ ‖(f + g) i.1‖ / hilbertWeight s i.1 :=
      div_nonneg (norm_nonneg _) (hilbertWeight_nonneg s i.1)
    exact pow_le_pow_left₀ hnonneg htri 2
  calc
    (∑ n ∈ F, hilbertSummand (f + g) s n) ^ (1 / 2 : ℝ) ≤ ‖u + v‖ := huv_norm
    _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ = (∑ n ∈ F, hilbertSummand f s n) ^ (1 / 2 : ℝ) +
          (∑ n ∈ F, hilbertSummand g s n) ^ (1 / 2 : ℝ) := by rw [hu_norm, hv_norm]

/-- Triangle inequality for `hilbertENorm` (via Minkowski's inequality on finite partial sums). -/
theorem hilbertENorm_add_le (f g : ArithmeticFunction ℂ) :
    hilbertENorm (f + g) ≤ hilbertENorm f + hilbertENorm g := by
  rw [hilbertENorm_eq_iSup_subtype]
  refine iSup_le fun s ↦ ?_
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
    tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2),
    ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  calc
    (∑ n ∈ F, ENNReal.ofReal (hilbertSummand (f + g) s.1 n)) ^ (1 / 2 : ℝ)
      ≤ (∑ n ∈ F, ENNReal.ofReal (hilbertSummand f s.1 n)) ^ (1 / 2 : ℝ) +
          (∑ n ∈ F, ENNReal.ofReal (hilbertSummand g s.1 n)) ^ (1 / 2 : ℝ) :=
      minkowski_finset_hilbert f g s.1 F
    _ ≤ (∑' n : ℕ, ENNReal.ofReal (hilbertSummand f s.1 n)) ^ (1 / 2 : ℝ) +
          (∑' n : ℕ, ENNReal.ofReal (hilbertSummand g s.1 n)) ^ (1 / 2 : ℝ) := by
      gcongr
      · exact sum_le_tsum F
      · exact sum_le_tsum F
    _ ≤ hilbertENorm f + hilbertENorm g := by
      gcongr
      · rw [hilbertENorm_eq_iSup_subtype]
        exact le_iSup (fun t : {t : ℝ // 1 < t} ↦
          (∑' n : ℕ, ENNReal.ofReal (hilbertSummand f t.1 n)) ^ (1 / 2 : ℝ)) s
      · rw [hilbertENorm_eq_iSup_subtype]
        exact le_iSup (fun t : {t : ℝ // 1 < t} ↦
          (∑' n : ℕ, ENNReal.ofReal (hilbertSummand g t.1 n)) ^ (1 / 2 : ℝ)) s

/-- Triangle inequality for `avgENorm`. -/
theorem avgENorm_add_le (f g : ArithmeticFunction ℂ) :
    avgENorm (f + g) ≤ avgENorm f + avgENorm g := by
  rw [avgENorm_eq_iSup_subtype]
  refine iSup_le fun x ↦ ?_
  have hlog : 0 < Real.log (2 + x.1) := log_two_add_real_pos x.2
  have hsum :
      ∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, (f + g) n / (n : ℂ) =
        (∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, f n / (n : ℂ)) +
          (∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, g n / (n : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [add_div]
  have hle :
      ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, (f + g) n / (n : ℂ)‖ / Real.log (2 + x.1)) ≤
        ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, f n / (n : ℂ)‖ / Real.log (2 + x.1)) +
          ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, g n / (n : ℂ)‖ / Real.log (2 + x.1)) := by
    rw [← ENNReal.ofReal_add (div_nonneg (norm_nonneg _) hlog.le)
      (div_nonneg (norm_nonneg _) hlog.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hsum, ← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) hlog.le
  refine hle.trans (add_le_add ?_ ?_)
  · rw [avgENorm_eq_iSup_subtype]
    exact le_iSup (fun y : {y : ℝ // 1 ≤ y} ↦
      ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊y.1⌋₊, f n / (n : ℂ)‖ / Real.log (2 + y.1))) x
  · rw [avgENorm_eq_iSup_subtype]
    exact le_iSup (fun y : {y : ℝ // 1 ≤ y} ↦
      ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊y.1⌋₊, g n / (n : ℂ)‖ / Real.log (2 + y.1))) x

/-- Triangle inequality for `hybridENorm`. -/
theorem hybridENorm_add_le (f g : ArithmeticFunction ℂ) :
    hybridENorm (f + g) ≤ hybridENorm f + hybridENorm g := by
  simp only [hybridENorm_def]
  calc
    hilbertENorm (f + g) + avgENorm (f + g)
      ≤ (hilbertENorm f + hilbertENorm g) + (avgENorm f + avgENorm g) :=
      add_le_add (hilbertENorm_add_le f g) (avgENorm_add_le f g)
    _ = (hilbertENorm f + avgENorm f) + (hilbertENorm g + avgENorm g) := add_add_add_comm ..

/-- Each weighted coordinate $|f(n)| / (n^s \log(2+n))$ for $s > 1$ is bounded by
`hilbertENorm f`. -/
theorem term_le_hilbertENorm (f : ArithmeticFunction ℂ) {s : ℝ} (hs : 1 < s) (n : ℕ) :
    ENNReal.ofReal (‖f n‖ / ((n : ℝ) ^ s * Real.log (2 + (n : ℝ)))) ≤ hilbertENorm f := by
  have hsingle :
      ENNReal.ofReal (‖f n‖ / hilbertWeight s n) =
        (ENNReal.ofReal (hilbertSummand f s n)) ^ (1 / 2 : ℝ) := by
    rw [hilbertSummand_eq_div_sq,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.rpow_natCast (‖f n‖ / hilbertWeight s n) 2,
      ← Real.rpow_mul (div_nonneg (norm_nonneg _) (hilbertWeight_nonneg s n))]
    norm_num
  rw [show ((n : ℝ) ^ s * Real.log (2 + (n : ℝ))) = hilbertWeight s n from rfl, hsingle,
    hilbertENorm_eq_iSup_subtype]
  calc
    (ENNReal.ofReal (hilbertSummand f s n)) ^ (1 / 2 : ℝ)
      ≤ (∑' m : ℕ, ENNReal.ofReal (hilbertSummand f s m)) ^ (1 / 2 : ℝ) := by
      gcongr
      exact le_tsum (fun m ↦ ENNReal.ofReal (hilbertSummand f s m)) n
    _ ≤ ⨆ t : {t : ℝ // 1 < t},
          (∑' m : ℕ, ENNReal.ofReal (hilbertSummand f t.1 m)) ^ (1 / 2 : ℝ) :=
      le_iSup (fun t : {t : ℝ // 1 < t} ↦
        (∑' m : ℕ, ENNReal.ofReal (hilbertSummand f t.1 m)) ^ (1 / 2 : ℝ)) ⟨s, hs⟩

/-- Coordinatewise bound $|f(n)| \le \mathrm{hilbertENorm}(f).\mathrm{toReal} \cdot n^s \log(2+n)$
for any $s > 1$ whenever `hilbertENorm f < ⊤`. -/
theorem norm_apply_le_hilbertENorm_mul {f : ArithmeticFunction ℂ}
    (hf : hilbertENorm f < ⊤) {s : ℝ} (hs : 1 < s) (n : ℕ) :
    ‖f n‖ ≤ (hilbertENorm f).toReal * ((n : ℝ) ^ s * Real.log (2 + (n : ℝ))) := by
  have hw_nonneg : 0 ≤ (n : ℝ) ^ s * Real.log (2 + (n : ℝ)) := hilbertWeight_nonneg s n
  have hle := ENNReal.toReal_mono hf.ne (term_le_hilbertENorm f hs n)
  rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hw_nonneg)] at hle
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [ArithmeticFunction.map_zero, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg hw_nonneg
  · have hw : 0 < (n : ℝ) ^ s * Real.log (2 + (n : ℝ)) :=
      hilbertWeight_pos (Nat.one_le_iff_ne_zero.mpr hn0)
    exact (div_le_iff₀ hw).mp hle

/-- Every logarithmic partial sum is bounded by `avgENorm f`. -/
theorem partialSum_le_avgENorm (f : ArithmeticFunction ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖ / Real.log (2 + x)) ≤ avgENorm f := by
  rw [avgENorm_eq_iSup_subtype]
  exact le_iSup (fun y : {y : ℝ // 1 ≤ y} ↦
    ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊y.1⌋₊, f n / (n : ℂ)‖ / Real.log (2 + y.1))) ⟨x, hx⟩

/-- Definiteness of `hilbertENorm`: if `hilbertENorm f = 0`, then `f = 0`. -/
theorem eq_zero_of_hilbertENorm_eq_zero {f : ArithmeticFunction ℂ} (hf : hilbertENorm f = 0) :
    f = 0 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hle := term_le_hilbertENorm f (by norm_num : (1 : ℝ) < 2) n
    rw [hf, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    have hw : 0 < (n : ℝ) ^ (2 : ℝ) * Real.log (2 + (n : ℝ)) :=
      hilbertWeight_pos (Nat.one_le_iff_ne_zero.mpr hn0)
    have hnorm : ‖f n‖ ≤ 0 :=
      ((div_nonpos_iff.mp hle).resolve_left (fun h ↦ by linarith [h.2])).1
    exact norm_le_zero_iff.mp hnorm

/-- Definiteness of `hybridENorm`: if `hybridENorm f = 0`, then `f = 0`. -/
theorem eq_zero_of_hybridENorm_eq_zero {f : ArithmeticFunction ℂ} (hf : hybridENorm f = 0) :
    f = 0 := by
  rw [hybridENorm_def, add_eq_zero] at hf
  exact eq_zero_of_hilbertENorm_eq_zero hf.1

/-! ### The Banach--Hilbert Hybrid Space `HybridSpaceU` -/

/-- The Banach--Hilbert hybrid space $\mathbf{U}$ of arithmetic functions
$f : \mathbb{N} \to \mathbb{C}$ with finite hybrid norm $\|f\|_{\mathbf{U}} < \infty$
(Definition 2.1 of En-naoui). -/
@[ext]
structure HybridSpaceU where
  /-- The underlying arithmetic function $f : \mathbb{N} \to \mathbb{C}$. -/
  toFun : ArithmeticFunction ℂ
  /-- Finiteness of the extended hybrid norm $\|f\|_{\mathbf{U}} < \infty$. -/
  mem' : hybridENorm toFun < ⊤

instance : CoeOut HybridSpaceU (ArithmeticFunction ℂ) := ⟨HybridSpaceU.toFun⟩

instance : FunLike HybridSpaceU ℕ ℂ where
  coe f n := f.toFun n
  coe_injective _ _ h := HybridSpaceU.ext (DFunLike.ext' h)

/-- Coercing a constructor `⟨f, hf⟩ : HybridSpaceU` to `ArithmeticFunction ℂ` yields `f`. -/
@[simp]
theorem HybridSpaceU.coe_mk (f : ArithmeticFunction ℂ) (hf : hybridENorm f < ⊤) :
    ((⟨f, hf⟩ : HybridSpaceU) : ArithmeticFunction ℂ) = f :=
  rfl

/-- Pointwise evaluation of `(f : ArithmeticFunction ℂ)` agrees with `f n`. -/
@[simp]
theorem HybridSpaceU.coe_apply (f : HybridSpaceU) (n : ℕ) :
    (f : ArithmeticFunction ℂ) n = f n :=
  rfl

/-- Pointwise evaluation of `⟨f, hf⟩ : HybridSpaceU` agrees with `f n`. -/
@[simp]
theorem HybridSpaceU.mk_apply (f : ArithmeticFunction ℂ) (hf : hybridENorm f < ⊤) (n : ℕ) :
    (⟨f, hf⟩ : HybridSpaceU) n = f n :=
  rfl

/-- Every element of `HybridSpaceU` vanishes at `0`. -/
@[simp]
theorem HybridSpaceU.map_zero (f : HybridSpaceU) : f 0 = 0 :=
  f.toFun.map_zero

/-- Every element of `HybridSpaceU` has finite extended hybrid norm. -/
theorem HybridSpaceU.hybridENorm_lt_top (f : HybridSpaceU) :
    hybridENorm (f : ArithmeticFunction ℂ) < ⊤ :=
  f.mem'

/-- Every element of `HybridSpaceU` has finite Hilbert-type seminorm. -/
theorem HybridSpaceU.hilbertENorm_lt_top (f : HybridSpaceU) :
    hilbertENorm (f : ArithmeticFunction ℂ) < ⊤ :=
  lt_of_le_of_lt (le_self_add.trans_eq (hybridENorm_def _).symm) f.mem'

/-- Every element of `HybridSpaceU` has finite logarithmic-average seminorm. -/
theorem HybridSpaceU.avgENorm_lt_top (f : HybridSpaceU) :
    avgENorm (f : ArithmeticFunction ℂ) < ⊤ :=
  lt_of_le_of_lt (le_add_self.trans_eq (hybridENorm_def _).symm) f.mem'

/-! ### Complex Vector Space Structure on `HybridSpaceU` -/

noncomputable instance : Zero HybridSpaceU where
  zero := ⟨0, by simp⟩

noncomputable instance : Add HybridSpaceU where
  add f g := ⟨(f : ArithmeticFunction ℂ) + (g : ArithmeticFunction ℂ),
    lt_of_le_of_lt (hybridENorm_add_le _ _) (ENNReal.add_lt_top.mpr ⟨f.mem', g.mem'⟩)⟩

noncomputable instance : Neg HybridSpaceU where
  neg f := ⟨-(f : ArithmeticFunction ℂ), by simpa using f.mem'⟩

noncomputable instance : Sub HybridSpaceU where
  sub f g := ⟨(f : ArithmeticFunction ℂ) - (g : ArithmeticFunction ℂ), by
    rw [sub_eq_add_neg]
    exact lt_of_le_of_lt (hybridENorm_add_le _ _)
      (ENNReal.add_lt_top.mpr ⟨f.mem', by simpa using g.mem'⟩)⟩

noncomputable instance : SMul ℂ HybridSpaceU where
  smul c f := ⟨c • (f : ArithmeticFunction ℂ), by
    rw [hybridENorm_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.mem'⟩

/-- Coercion of `0 : HybridSpaceU` to `ArithmeticFunction ℂ`. -/
@[simp]
theorem HybridSpaceU.coe_zero : ((0 : HybridSpaceU) : ArithmeticFunction ℂ) = 0 :=
  rfl

/-- Coercion of `f + g` in `HybridSpaceU` to `ArithmeticFunction ℂ`. -/
@[simp]
theorem HybridSpaceU.coe_add (f g : HybridSpaceU) :
    ((f + g : HybridSpaceU) : ArithmeticFunction ℂ) =
      (f : ArithmeticFunction ℂ) + (g : ArithmeticFunction ℂ) :=
  rfl

/-- Coercion of `-f` in `HybridSpaceU` to `ArithmeticFunction ℂ`. -/
@[simp]
theorem HybridSpaceU.coe_neg (f : HybridSpaceU) :
    ((-f : HybridSpaceU) : ArithmeticFunction ℂ) = -(f : ArithmeticFunction ℂ) :=
  rfl

/-- Coercion of `f - g` in `HybridSpaceU` to `ArithmeticFunction ℂ`. -/
@[simp]
theorem HybridSpaceU.coe_sub (f g : HybridSpaceU) :
    ((f - g : HybridSpaceU) : ArithmeticFunction ℂ) =
      (f : ArithmeticFunction ℂ) - (g : ArithmeticFunction ℂ) :=
  rfl

/-- Coercion of `c • f` in `HybridSpaceU` to `ArithmeticFunction ℂ`. -/
@[simp]
theorem HybridSpaceU.coe_smul (c : ℂ) (f : HybridSpaceU) :
    ((c • f : HybridSpaceU) : ArithmeticFunction ℂ) = c • (f : ArithmeticFunction ℂ) :=
  rfl

/-- Pointwise evaluation of `0 : HybridSpaceU`. -/
@[simp]
theorem HybridSpaceU.zero_apply (n : ℕ) : (0 : HybridSpaceU) n = 0 :=
  rfl

/-- Pointwise evaluation of `f + g` in `HybridSpaceU`. -/
@[simp]
theorem HybridSpaceU.add_apply (f g : HybridSpaceU) (n : ℕ) : (f + g) n = f n + g n :=
  rfl

/-- Pointwise evaluation of `-f` in `HybridSpaceU`. -/
@[simp]
theorem HybridSpaceU.neg_apply (f : HybridSpaceU) (n : ℕ) : (-f) n = -f n :=
  rfl

/-- Pointwise evaluation of `f - g` in `HybridSpaceU`. -/
@[simp]
theorem HybridSpaceU.sub_apply (f g : HybridSpaceU) (n : ℕ) : (f - g) n = f n - g n :=
  rfl

/-- Pointwise evaluation of `c • f` in `HybridSpaceU`. -/
@[simp]
theorem HybridSpaceU.smul_apply (c : ℂ) (f : HybridSpaceU) (n : ℕ) : (c • f) n = c * f n :=
  rfl

noncomputable instance : AddCommGroup HybridSpaceU where
  add_assoc _ _ _ := HybridSpaceU.ext (add_assoc _ _ _)
  zero_add _ := HybridSpaceU.ext (zero_add _)
  add_zero _ := HybridSpaceU.ext (add_zero _)
  neg_add_cancel _ := HybridSpaceU.ext (neg_add_cancel _)
  add_comm _ _ := HybridSpaceU.ext (add_comm _ _)
  sub_eq_add_neg _ _ := HybridSpaceU.ext (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance : Module ℂ HybridSpaceU where
  one_smul _ := HybridSpaceU.ext (one_smul _ _)
  mul_smul _ _ _ := HybridSpaceU.ext (mul_smul _ _ _)
  smul_zero _ := HybridSpaceU.ext (smul_zero _)
  smul_add _ _ _ := HybridSpaceU.ext (smul_add _ _ _)
  add_smul _ _ _ := HybridSpaceU.ext (add_smul _ _ _)
  zero_smul _ := HybridSpaceU.ext (zero_smul _ _)

/-! ### Banach Space Structure on `HybridSpaceU` -/

/-- The `AddGroupNorm` on `HybridSpaceU` given by `(hybridENorm f).toReal`. -/
@[expose]
noncomputable def hybridAddGroupNorm : AddGroupNorm HybridSpaceU where
  toFun f := (hybridENorm (f : ArithmeticFunction ℂ)).toReal
  map_zero' := by simp
  add_le' f g := by
    have hfin :
        hybridENorm (f : ArithmeticFunction ℂ) + hybridENorm (g : ArithmeticFunction ℂ) ≠ ⊤ :=
      (ENNReal.add_lt_top.mpr ⟨f.mem', g.mem'⟩).ne
    calc
      (hybridENorm ((f + g : HybridSpaceU) : ArithmeticFunction ℂ)).toReal
        ≤ (hybridENorm (f : ArithmeticFunction ℂ) +
            hybridENorm (g : ArithmeticFunction ℂ)).toReal :=
        ENNReal.toReal_mono hfin (hybridENorm_add_le _ _)
      _ = (hybridENorm (f : ArithmeticFunction ℂ)).toReal +
            (hybridENorm (g : ArithmeticFunction ℂ)).toReal :=
        ENNReal.toReal_add f.mem'.ne g.mem'.ne
  neg' f := by simp
  eq_zero_of_map_eq_zero' f hf := by
    rw [ENNReal.toReal_eq_zero_iff] at hf
    rcases hf with hzero | htop
    · exact HybridSpaceU.ext (eq_zero_of_hybridENorm_eq_zero hzero)
    · exact absurd htop f.mem'.ne

noncomputable instance instNormedAddCommGroupHybridSpaceU : NormedAddCommGroup HybridSpaceU :=
  hybridAddGroupNorm.toNormedAddCommGroup

/-- Unfolding lemma for the norm on `HybridSpaceU`: `‖f‖ = (hybridENorm f).toReal`. -/
theorem HybridSpaceU.norm_def (f : HybridSpaceU) :
    ‖f‖ = (hybridENorm (f : ArithmeticFunction ℂ)).toReal :=
  rfl

/-- `ENNReal.ofReal ‖f‖` recovers `hybridENorm f` for `f : HybridSpaceU`. -/
theorem HybridSpaceU.ofReal_norm (f : HybridSpaceU) :
    ENNReal.ofReal ‖f‖ = hybridENorm (f : ArithmeticFunction ℂ) := by
  rw [HybridSpaceU.norm_def, ENNReal.ofReal_toReal f.mem'.ne]

noncomputable instance instNormedSpaceComplexHybridSpaceU : NormedSpace ℂ HybridSpaceU where
  norm_smul_le c f := by
    rw [HybridSpaceU.norm_def, HybridSpaceU.coe_smul, hybridENorm_smul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg c), HybridSpaceU.norm_def]

/-- Coordinatewise bound `‖f n‖ ≤ ‖f‖ * (n^2 * log(2 + n))` for `f : HybridSpaceU`. -/
theorem HybridSpaceU.norm_apply_le_norm (f : HybridSpaceU) (n : ℕ) :
    ‖f n‖ ≤ ‖f‖ * ((n : ℝ) ^ (2 : ℝ) * Real.log (2 + (n : ℝ))) := by
  have h1 := norm_apply_le_hilbertENorm_mul f.hilbertENorm_lt_top (by norm_num : (1 : ℝ) < 2) n
  have h2 : (hilbertENorm (f : ArithmeticFunction ℂ)).toReal ≤ ‖f‖ :=
    ENNReal.toReal_mono f.mem'.ne (le_self_add.trans_eq (hybridENorm_def _).symm)
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (hilbertWeight_nonneg 2 n))

private lemma tendsto_finset_sum_ennreal {α : Type*} (F : Finset α)
    (f : ℕ → α → ℝ≥0∞) (l : α → ℝ≥0∞) (hf : ∀ a ∈ F, Tendsto (fun j ↦ f j a) atTop (nhds (l a))) :
    Tendsto (fun j ↦ ∑ a ∈ F, f j a) atTop (nhds (∑ a ∈ F, l a)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_finset_sum_complex {α : Type*} (F : Finset α)
    (f : ℕ → α → ℂ) (l : α → ℂ) (hf : ∀ a ∈ F, Tendsto (fun j ↦ f j a) atTop (nhds (l a))) :
    Tendsto (fun j ↦ ∑ a ∈ F, f j a) atTop (nhds (∑ a ∈ F, l a)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma hybridENorm_sub_le_of_cauchy {u : ℕ → HybridSpaceU}
    {g : ArithmeticFunction ℂ} (hg : ∀ n : ℕ, Tendsto (fun k ↦ (u k) n) atTop (nhds (g n)))
    {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (hK : ∀ j ≥ K, ∀ k ≥ K, dist (u j) (u k) < ε / 2) :
    ∀ k ≥ K, hybridENorm (g - (u k : ArithmeticFunction ℂ)) ≤ ENNReal.ofReal ε := by
  intro k hk
  have hball : ∀ j ≥ K,
      hybridENorm ((u j : ArithmeticFunction ℂ) - (u k : ArithmeticFunction ℂ)) ≤
        ENNReal.ofReal (ε / 2) := by
    intro j hj
    have hd : ‖u j - u k‖ ≤ ε / 2 := by
      rw [← dist_eq_norm]
      exact (hK j hj k hk).le
    rw [← HybridSpaceU.coe_sub, ← HybridSpaceU.ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hd
  have hhilbert :
      hilbertENorm (g - (u k : ArithmeticFunction ℂ)) ≤ ENNReal.ofReal (ε / 2) := by
    rw [hilbertENorm_eq_iSup_subtype]
    refine iSup_le fun s ↦ ?_
    rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    have ht : Tendsto
        (fun j ↦ ∑ n ∈ F,
          ENNReal.ofReal (hilbertSummand
            ((u j : ArithmeticFunction ℂ) - (u k : ArithmeticFunction ℂ)) s.1 n))
        atTop
        (nhds (∑ n ∈ F,
          ENNReal.ofReal (hilbertSummand (g - (u k : ArithmeticFunction ℂ)) s.1 n))) := by
      refine tendsto_finset_sum_ennreal F _ _ fun n _ ↦ ?_
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      simp only [hilbertSummand, sub_apply, HybridSpaceU.coe_apply]
      refine Tendsto.div_const ?_ _
      exact ((hg n).sub tendsto_const_nhds).norm.pow 2
    refine le_of_tendsto ht (eventually_atTop.mpr ⟨K, fun j hj ↦ ?_⟩)
    rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2),
      ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    calc
      (∑ n ∈ F,
        ENNReal.ofReal (hilbertSummand ((u j : ArithmeticFunction ℂ) - (u k : ArithmeticFunction ℂ))
          s.1 n)) ^ (1 / 2 : ℝ)
        ≤ (∑' n : ℕ,
            ENNReal.ofReal (hilbertSummand ((u j : ArithmeticFunction ℂ) -
              (u k : ArithmeticFunction ℂ)) s.1 n)) ^ (1 / 2 : ℝ) := by
          gcongr
          exact sum_le_tsum F
      _ ≤ hilbertENorm ((u j : ArithmeticFunction ℂ) - (u k : ArithmeticFunction ℂ)) := by
          rw [hilbertENorm_eq_iSup_subtype]
          exact le_iSup (fun t : {t : ℝ // 1 < t} ↦
            (∑' n : ℕ, ENNReal.ofReal (hilbertSummand
              ((u j : ArithmeticFunction ℂ) - (u k : ArithmeticFunction ℂ)) t.1 n)) ^
              (1 / 2 : ℝ)) s
      _ ≤ hybridENorm ((u j : ArithmeticFunction ℂ) - (u k : ArithmeticFunction ℂ)) :=
          le_self_add.trans_eq (hybridENorm_def _).symm
      _ ≤ ENNReal.ofReal (ε / 2) := hball j hj
  have havg :
      avgENorm (g - (u k : ArithmeticFunction ℂ)) ≤ ENNReal.ofReal (ε / 2) := by
    rw [avgENorm_eq_iSup_subtype]
    refine iSup_le fun x ↦ ?_
    have ht : Tendsto
        (fun j ↦ ENNReal.ofReal
          (‖∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊,
              ((u j : ArithmeticFunction ℂ) - (u k : ArithmeticFunction ℂ)) n / (n : ℂ)‖ /
            Real.log (2 + x.1)))
        atTop
        (nhds (ENNReal.ofReal
          (‖∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, (g - (u k : ArithmeticFunction ℂ)) n / (n : ℂ)‖ /
            Real.log (2 + x.1)))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      refine Tendsto.div_const ?_ _
      refine Tendsto.norm ?_
      refine tendsto_finset_sum_complex _ _ _ fun n _ ↦ ?_
      simp only [sub_apply, HybridSpaceU.coe_apply]
      exact ((hg n).sub tendsto_const_nhds).div_const _
    refine le_of_tendsto ht (eventually_atTop.mpr ⟨K, fun j hj ↦ ?_⟩)
    calc
      ENNReal.ofReal
          (‖∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊,
              ((u j : ArithmeticFunction ℂ) - (u k : ArithmeticFunction ℂ)) n / (n : ℂ)‖ /
            Real.log (2 + x.1))
        ≤ avgENorm ((u j : ArithmeticFunction ℂ) - (u k : ArithmeticFunction ℂ)) :=
          partialSum_le_avgENorm _ x.2
      _ ≤ hybridENorm ((u j : ArithmeticFunction ℂ) - (u k : ArithmeticFunction ℂ)) :=
          le_add_self.trans_eq (hybridENorm_def _).symm
      _ ≤ ENNReal.ofReal (ε / 2) := hball j hj
  calc
    hybridENorm (g - (u k : ArithmeticFunction ℂ))
      = hilbertENorm (g - (u k : ArithmeticFunction ℂ)) +
          avgENorm (g - (u k : ArithmeticFunction ℂ)) := hybridENorm_def _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hhilbert havg
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf

/-- Completeness of `HybridSpaceU` (Abstract of En-naoui): every Cauchy sequence in `HybridSpaceU`
converges in `HybridSpaceU`. -/
noncomputable instance instCompleteSpaceHybridSpaceU : CompleteSpace HybridSpaceU := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord_cauchy : ∀ n : ℕ, CauchySeq (fun k ↦ (u k) n) := by
    intro n
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    let w : ℝ := (n : ℝ) ^ (2 : ℝ) * Real.log (2 + (n : ℝ))
    have hw_nonneg : 0 ≤ w := hilbertWeight_nonneg 2 n
    obtain ⟨N, hN⟩ := hu (ε / (w + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    calc
      dist ((u j) n) ((u k) n) = ‖(u j - u k) n‖ := dist_eq_norm _ _
      _ ≤ ‖u j - u k‖ * w := (u j - u k).norm_apply_le_norm n
      _ = dist (u j) (u k) * w := by rw [dist_eq_norm]
      _ ≤ (ε / (w + 1)) * w := mul_le_mul_of_nonneg_right (hN j hj k hk).le hw_nonneg
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  choose g₀ hg₀ using fun n ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy n)
  have hg₀_zero : g₀ 0 = 0 := by
    have hconst : (fun k ↦ (u k) 0) = fun _ ↦ (0 : ℂ) := funext fun k ↦ (u k).map_zero
    have h0 : Tendsto (fun k ↦ (u k) 0) atTop (nhds (g₀ 0)) := hg₀ 0
    rw [hconst] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  let g : ArithmeticFunction ℂ := ⟨g₀, hg₀_zero⟩
  have hg_mem : hybridENorm g < ⊤ := by
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨K₀, hK₀⟩ := hu (1 / 2) (by norm_num)
    have hsub := hybridENorm_sub_le_of_cauchy (g := g) hg₀ zero_lt_one hK₀ K₀ le_rfl
    have hdecomp : g = (g - (u K₀ : ArithmeticFunction ℂ)) + (u K₀ : ArithmeticFunction ℂ) := by
      ext n
      simp
    rw [hdecomp]
    exact lt_of_le_of_lt (hybridENorm_add_le _ _)
      (ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt hsub ENNReal.ofReal_lt_top, (u K₀).mem'⟩)
  let gU : HybridSpaceU := ⟨g, hg_mem⟩
  refine ⟨gU, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨K, hK⟩ := hu ((ε / 2) / 2) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hsub := hybridENorm_sub_le_of_cauchy (g := g) hg₀ (half_pos hε) hK k hk
  have hnorm_le : ‖u k - gU‖ ≤ ε / 2 := by
    rw [HybridSpaceU.norm_def, HybridSpaceU.coe_sub, ← hybridENorm_neg, neg_sub]
    calc
      (hybridENorm (g - (u k : ArithmeticFunction ℂ))).toReal
        ≤ (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub
      _ = ε / 2 := ENNReal.toReal_ofReal (by positivity)
  rw [dist_eq_norm]
  linarith

end Papers.arxiv_2510_00008

