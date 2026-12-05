module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed,
   "Improved and Refined Bohr-Type Inequalities for Slice Regular Functions over Octonions",
   arXiv:2507.01981v1, https://arxiv.org/abs/2507.01981v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Octonion.SliceRegular.PowerSeries

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Shared Definitions and Core Estimates for `arXiv:2507.01981v1`

Core Bohr-type functionals, radii, peak constants, elementary real-power concavity estimates,
and majorant series bounds for slice regular functions over the real division octonions
$\mathbb{O} = \mathrm{CayleyDickson}(\mathbb{H})$.

## Main declarations

- `Papers.arxiv_2507_01981.unitBall`, `Papers.arxiv_2507_01981.halfSpacePi`:
  the open unit ball $\mathbb{B}$ and real half-space $\Pi = \{x \in \mathbb{O} : \mathrm{Re}(x)
  \le 1\}$.
- `Papers.arxiv_2507_01981.bohrRadiusM`, `Papers.arxiv_2507_01981.areaScaleM`,
  `Papers.arxiv_2507_01981.areaPeakConst`, `Papers.arxiv_2507_01981.areaCoeffBound`,
  `Papers.arxiv_2507_01981.halfSpaceRadius`:
  the constants $R_m = m/(2+m)$, $M_m = m(2+m)/(4m+4)$, $c_k$, $L(d_1, \dots, d_N)$, and
  $R(a_0) = 1/(5 - 2a_0)$.
- `Papers.arxiv_2507_01981.bohrFunctionalA`, `Papers.arxiv_2507_01981.bohrFunctionalB`,
  `Papers.arxiv_2507_01981.bohrFunctionalC`, `Papers.arxiv_2507_01981.areaWeightedSum`,
  `Papers.arxiv_2507_01981.areaPoly`, `Papers.arxiv_2507_01981.bohrFunctionalD`,
  `Papers.arxiv_2507_01981.bohrFunctionalE`, `Papers.arxiv_2507_01981.bohrFunctionalF`:
  the paper's Bohr-type functionals $\mathcal{A}_f$, $\mathcal{B}_f$, $\mathcal{C}_f$, $S_x^*$,
  $Q_N$, $\mathcal{D}_f$, $\mathcal{E}_f$, and $\mathcal{F}_f$.
- `Papers.arxiv_2507_01981.rpow_le_one_sub_mul_of_mem_Ioc`,
  `Papers.arxiv_2507_01981.rpow_le_one_sub_half_mul_sq_of_mem_Ioc`,
  `Papers.arxiv_2507_01981.tsum_nat_mul_geom_sq_succ_eq`,
  `Papers.arxiv_2507_01981.areaWeightedSum_le_ball`,
  `Papers.arxiv_2507_01981.areaWeightedSum_le_halfSpace`:
  shared concavity and majorant series estimates used across the main theorems.

## Source correspondence

Corresponds to `P1-Octonion-Slice_-Aha-Aha-24-06-2025.tex`
(`arXiv:2507.01981v1`), Sections 1 and 3:
- Definitions of $\mathbb{B}$, $\Pi$, $R_m$, $\mathcal{A}_f$, $\mathcal{B}_f$, $\mathcal{C}_f$,
  $S_x^*$, $Q_N$, $\mathcal{D}_f$, $L(d_1, \dots, d_N)$, $M_m$, $c_k$, $\mathcal{E}_f$,
  $\mathcal{F}_f$, $R(a_0)$.
- Elementary inequalities `\label{Eq-2.55}`, and `\label{Eq-1.5}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for half-space statement notes.
-/

@[expose] public section

namespace Papers.arxiv_2507_01981

open Filter Metric Set Topology
open TauCeti (DivisionOctonionReal)
open TauCeti.DivisionOctonionReal

/-! ### 1. Domains, constants, and Bohr-type functionals -/

section Definitions

/-- The open unit ball $\mathbb{B} = \{x \in \mathbb{O} : \|x\| < 1\}$ of the real octonions. -/
noncomputable def unitBall : Set DivisionOctonionReal :=
  Metric.ball (0 : DivisionOctonionReal) 1

/-- Definitional unfolding of `unitBall`. -/
theorem unitBall_def : unitBall = Metric.ball (0 : DivisionOctonionReal) 1 :=
  rfl

/-- Membership characterization of `unitBall`. -/
@[simp, grind =]
theorem mem_unitBall_iff {x : DivisionOctonionReal} : x ∈ unitBall ↔ ‖x‖ < 1 := by
  rw [unitBall_def, mem_ball_zero_iff]

/-- The real half-space $\Pi = \{x \in \mathbb{O} : \mathrm{Re}(x) \le 1\}$. -/
def halfSpacePi : Set DivisionOctonionReal :=
  {x : DivisionOctonionReal | x.fst.re ≤ 1}

/-- Definitional unfolding of `halfSpacePi`. -/
theorem halfSpacePi_def : halfSpacePi = {x : DivisionOctonionReal | x.fst.re ≤ 1} :=
  rfl

/-- Membership characterization of `halfSpacePi`. -/
@[simp, grind =]
theorem mem_halfSpacePi_iff {x : DivisionOctonionReal} : x ∈ halfSpacePi ↔ x.fst.re ≤ 1 :=
  Iff.rfl

/-- The generalized Bohr radius $R_m := \frac{m}{2 + m}$. -/
noncomputable def bohrRadiusM (m : ℝ) : ℝ :=
  m / (2 + m)

/-- Definitional unfolding of `bohrRadiusM`. -/
theorem bohrRadiusM_def (m : ℝ) : bohrRadiusM m = m / (2 + m) :=
  rfl

/-- At $m = 1$, $R_1 = 1/3$. -/
@[simp]
theorem bohrRadiusM_one : bohrRadiusM 1 = 1 / 3 := by
  rw [bohrRadiusM_def]
  norm_num

/-- Positivity of $R_m$ for $m > 0$. -/
theorem bohrRadiusM_pos {m : ℝ} (hm : 0 < m) : 0 < bohrRadiusM m := by
  rw [bohrRadiusM_def]
  positivity

/-- For $m > 0$, $R_m < 1$. -/
theorem bohrRadiusM_lt_one {m : ℝ} (hm : 0 < m) : bohrRadiusM m < 1 := by
  rw [bohrRadiusM_def, div_lt_one (by linarith)]
  linarith

/-- For $m \in (0, 1]$, $R_m \le 1/3$. -/
theorem bohrRadiusM_le_one_third {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) :
    bohrRadiusM m ≤ 1 / 3 := by
  rw [bohrRadiusM_def, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- For $m > 0$, $R_m / (1 - R_m) = m / 2$. -/
theorem bohrRadiusM_div_one_sub {m : ℝ} (hm : 0 < m) :
    bohrRadiusM m / (1 - bohrRadiusM m) = m / 2 := by
  rw [bohrRadiusM_def]
  have h1 : 1 - m / (2 + m) = 2 / (2 + m) := by
    field_simp [(by linarith : 2 + m ≠ 0)]
    ring
  rw [h1]
  field_simp [(by linarith : 2 + m ≠ 0)]

/-- The generalized Bohr majorant functional
$\mathcal{A}_f(x) := \|a_0\|^m + \sum_{k=1}^\infty \|x^k a_k\|$. -/
noncomputable def bohrFunctionalA (m : ℝ)
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) : ℝ :=
  ‖sliceMaclaurinCoeff f 0‖ ^ m +
    ∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖

/-- Definitional unfolding of `bohrFunctionalA`. -/
theorem bohrFunctionalA_def (m : ℝ)
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) :
    bohrFunctionalA m f x =
      ‖sliceMaclaurinCoeff f 0‖ ^ m +
        ∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖ :=
  rfl

/-- At $m = 1$, $\mathcal{A}_f(x)$ agrees with the full majorant series
$\sum_{k=0}^\infty \|x^k a_k\|$ for any slice regular function $f$ on $\mathbb{B}$ and
$x \in \mathbb{B}$. -/
theorem bohrFunctionalA_one_eq_tsum
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall) {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    bohrFunctionalA 1 f x = ∑' k : ℕ, ‖pow x k * sliceMaclaurinCoeff f k‖ := by
  rw [bohrFunctionalA_def, Real.rpow_one,
    (summable_norm_pow_mul_sliceMaclaurinCoeff hf hx).tsum_eq_zero_add]
  simp only [pow_zero, one_mul]

/-- The refined Bohr functional with remainder term
$\mathcal{B}_f(x) := \mathcal{A}_f(x) + \lambda \|f(x) - a_0\|^q$. -/
noncomputable def bohrFunctionalB (m lam q : ℝ)
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) : ℝ :=
  bohrFunctionalA m f x + lam * ‖f x - sliceMaclaurinCoeff f 0‖ ^ q

/-- Definitional unfolding of `bohrFunctionalB`. -/
theorem bohrFunctionalB_def (m lam q : ℝ)
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) :
    bohrFunctionalB m lam q f x =
      bohrFunctionalA m f x + lam * ‖f x - sliceMaclaurinCoeff f 0‖ ^ q :=
  rfl

/-- Rewriting `bohrFunctionalB` using $a_0 = f(0)$. -/
theorem bohrFunctionalB_eq_sub_zero (m lam q : ℝ)
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) :
    bohrFunctionalB m lam q f x = bohrFunctionalA m f x + lam * ‖f x - f 0‖ ^ q := by
  rw [bohrFunctionalB_def, sliceMaclaurinCoeff_zero]

/-- The refined Bohr functional with quadratic tail term
$\mathcal{C}_f(x) := \mathcal{A}_f(x) + \left(\frac{1}{1 + \|a_0\|} + \frac{\|x\|}{1 - \|x\|}\right)
\sum_{k=1}^\infty \|x^k a_k\|^2$. -/
noncomputable def bohrFunctionalC (m : ℝ)
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) : ℝ :=
  bohrFunctionalA m f x +
    (1 / (1 + ‖sliceMaclaurinCoeff f 0‖) + ‖x‖ / (1 - ‖x‖)) *
      ∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖ ^ 2

/-- Definitional unfolding of `bohrFunctionalC`. -/
theorem bohrFunctionalC_def (m : ℝ)
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) :
    bohrFunctionalC m f x =
      bohrFunctionalA m f x +
        (1 / (1 + ‖sliceMaclaurinCoeff f 0‖) + ‖x‖ / (1 - ‖x‖)) *
          ∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖ ^ 2 :=
  rfl

/-- The octonionic planar-area analogue
$S_x^* := \sum_{k=1}^\infty k \|x^k a_k\|^2$. -/
noncomputable def areaWeightedSum
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖ ^ 2

/-- Definitional unfolding of `areaWeightedSum`. -/
theorem areaWeightedSum_def
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) :
    areaWeightedSum f x =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖ ^ 2 :=
  rfl

/-- Nonnegativity of `areaWeightedSum`. -/
theorem areaWeightedSum_nonneg
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) :
    0 ≤ areaWeightedSum f x :=
  tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg (k + 1)) (sq_nonneg _)

/-- Reindexing `areaWeightedSum` to start at $k = 0$ (whose term vanishes). -/
theorem areaWeightedSum_eq_tsum_nat
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall) {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    areaWeightedSum f x =
      ∑' k : ℕ, (k : ℝ) * ‖pow x k * sliceMaclaurinCoeff f k‖ ^ 2 := by
  rw [areaWeightedSum_def,
    (summable_nat_mul_norm_pow_mul_sq_sliceMaclaurinCoeff hf hx).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]

/-- The polynomial $Q_N(w) := \sum_{i=1}^N d_i w^i$ (with 0-indexed coefficients `d : Fin N → ℝ`).
-/
def areaPoly (N : ℕ) (d : Fin N → ℝ) (w : ℝ) : ℝ :=
  ∑ i : Fin N, d i * w ^ (i.1 + 1)

/-- Definitional unfolding of `areaPoly`. -/
theorem areaPoly_def (N : ℕ) (d : Fin N → ℝ) (w : ℝ) :
    areaPoly N d w = ∑ i : Fin N, d i * w ^ (i.1 + 1) :=
  rfl

/-- Nonnegativity of $Q_N(w)$ when $d_i \ge 0$ and $w \ge 0$. -/
theorem areaPoly_nonneg {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ areaPoly N d w :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (pow_nonneg hw _)

/-- Monotonicity of $Q_N$ on $[0, \infty)$ when $d_i \ge 0$. -/
theorem areaPoly_mono {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i)
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    areaPoly N d w₁ ≤ areaPoly N d w₂ :=
  Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw₁ hw _) (hd i)

/-- The improved Bohr functional with planar-area polynomial
$\mathcal{D}_f(x) := \mathcal{A}_f(x) + Q_N(S_x^*)$. -/
noncomputable def bohrFunctionalD (m : ℝ) (N : ℕ) (d : Fin N → ℝ)
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) : ℝ :=
  bohrFunctionalA m f x + areaPoly N d (areaWeightedSum f x)

/-- Definitional unfolding of `bohrFunctionalD`. -/
theorem bohrFunctionalD_def (m : ℝ) (N : ℕ) (d : Fin N → ℝ)
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) :
    bohrFunctionalD m N d f x = bohrFunctionalA m f x + areaPoly N d (areaWeightedSum f x) :=
  rfl

/-- The scale factor $M_m := \frac{m(2 + m)}{4m + 4} = \frac{R_m}{1 - R_m^2}$. -/
noncomputable def areaScaleM (m : ℝ) : ℝ :=
  m * (2 + m) / (4 * m + 4)

/-- Definitional unfolding of `areaScaleM`. -/
theorem areaScaleM_def (m : ℝ) : areaScaleM m = m * (2 + m) / (4 * m + 4) :=
  rfl

/-- Positivity of $M_m$ for $m > 0$. -/
theorem areaScaleM_pos {m : ℝ} (hm : 0 < m) : 0 < areaScaleM m := by
  rw [areaScaleM_def]
  positivity

/-- Identity $R_m / (1 - R_m^2) = M_m$ for $m > 0$. -/
theorem bohrRadiusM_div_one_sub_sq {m : ℝ} (hm : 0 < m) :
    bohrRadiusM m / (1 - bohrRadiusM m ^ 2) = areaScaleM m := by
  rw [bohrRadiusM_def, areaScaleM_def]
  have h1 : 1 - (m / (2 + m)) ^ 2 = (4 * m + 4) / (2 + m) ^ 2 := by
    field_simp [(by linarith : 2 + m ≠ 0)]
    ring
  rw [h1]
  field_simp [(by linarith : 2 + m ≠ 0), (by linarith : 4 * m + 4 ≠ 0)]

/-- The peak constant $c_k := \max_{t \in [0, 1]} t(1 + t)^2(1 - t^2)^{2k - 2}$ (for $k \ge 1$,
with $c_1 = 4$). -/
noncomputable def areaPeakConst (k : ℕ) : ℝ :=
  sSup ((fun t : ℝ ↦ t * (1 + t) ^ 2 * (1 - t ^ 2) ^ (2 * k - 2)) '' Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `areaPeakConst`. -/
theorem areaPeakConst_def (k : ℕ) :
    areaPeakConst k =
      sSup ((fun t : ℝ ↦ t * (1 + t) ^ 2 * (1 - t ^ 2) ^ (2 * k - 2)) '' Set.Icc (0 : ℝ) 1) :=
  rfl

/-- Attainment of the maximum `areaPeakConst k` on $[0, 1]$. -/
theorem exists_mem_Icc_eq_areaPeakConst (k : ℕ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      t * (1 + t) ^ 2 * (1 - t ^ 2) ^ (2 * k - 2) = areaPeakConst k := by
  set φ : ℝ → ℝ := fun t ↦ t * (1 + t) ^ 2 * (1 - t ^ 2) ^ (2 * k - 2)
  have hcont : Continuous φ := by fun_prop
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  refine ⟨t₀, ht₀, ?_⟩
  rw [areaPeakConst_def]
  have hgr : IsGreatest (φ '' Set.Icc (0 : ℝ) 1) (φ t₀) :=
    ⟨⟨t₀, ht₀, rfl⟩, by
      rintro y ⟨t, ht, rfl⟩
      exact hmax ht⟩
  exact hgr.csSup_eq.symm

/-- Upper-bound characterization of `areaPeakConst k` on $[0, 1]$. -/
theorem le_areaPeakConst (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * (1 + t) ^ 2 * (1 - t ^ 2) ^ (2 * k - 2) ≤ areaPeakConst k := by
  set φ : ℝ → ℝ := fun s ↦ s * (1 + s) ^ 2 * (1 - s ^ 2) ^ (2 * k - 2)
  have hcont : Continuous φ := by fun_prop
  have hbdd : BddAbove (φ '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image hcont).bddAbove
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- At $k = 1$, $c_1 = \max_{t \in [0, 1]} t(1 + t)^2 = 4$. -/
@[simp]
theorem areaPeakConst_one : areaPeakConst 1 = 4 := by
  apply le_antisymm
  · obtain ⟨t, ht, heq⟩ := exists_mem_Icc_eq_areaPeakConst 1
    rw [← heq]
    simp only [Nat.sub_self, _root_.pow_zero, mul_one]
    have h1 : 1 + t ≤ 2 := by linarith [ht.2]
    have h2 : (1 + t) ^ 2 ≤ 4 := by nlinarith [ht.1]
    nlinarith [ht.1, ht.2]
  · have h := le_areaPeakConst 1 (t := 1) ⟨by norm_num, le_rfl⟩
    norm_num at h
    exact h

/-- The coefficient-constraint functional
$L(d_1, \dots, d_N) := 8 d_1 M_m^2 + 6 c_2 d_2 M_m^4 + \dots + 2(2N - 1) c_N d_N M_m^{2N}$
written uniformly via $c_1 = 4$ as
$\sum_{k=1}^N 2(2k - 1) c_k d_k M_m^{2k}$. -/
noncomputable def areaCoeffBound (m : ℝ) (N : ℕ) (d : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N,
    (2 * (2 * (i.1 + 1) - 1) : ℝ) * areaPeakConst (i.1 + 1) * d i *
      areaScaleM m ^ (2 * (i.1 + 1))

/-- Definitional unfolding of `areaCoeffBound`. -/
theorem areaCoeffBound_def (m : ℝ) (N : ℕ) (d : Fin N → ℝ) :
    areaCoeffBound m N d =
      ∑ i : Fin N,
        (2 * (2 * (i.1 + 1) - 1) : ℝ) * areaPeakConst (i.1 + 1) * d i *
          areaScaleM m ^ (2 * (i.1 + 1)) :=
  rfl

/-- Splitting off the $k = 1$ term $8 d_1 M_m^2$ of `areaCoeffBound` for $N \ge 1$. -/
theorem areaCoeffBound_succ (m : ℝ) (N : ℕ) (d : Fin (N + 1) → ℝ) :
    areaCoeffBound m (N + 1) d =
      8 * d 0 * areaScaleM m ^ 2 +
        ∑ i : Fin N,
          (2 * (2 * (i.1 + 2) - 1) : ℝ) * areaPeakConst (i.1 + 2) * d i.succ *
            areaScaleM m ^ (2 * (i.1 + 2)) := by
  rw [areaCoeffBound_def, Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, zero_add, areaPeakConst_one]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_succ, Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl]
    push_cast
    ring

/-- The refined half-space Bohr functional
$\mathcal{E}_f(x) := \sum_{k=0}^\infty \|x^k a_k\| +
\left(\frac{1}{1 + \mathrm{Re}(a_0)} + \frac{\|x\|}{1 - \|x\|}\right)
\sum_{k=1}^\infty \|x^k a_k\|^2$
(which equals the paper's expression when $a_0 \in \mathbb{R} \cdot 1$). -/
noncomputable def bohrFunctionalE
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) : ℝ :=
  (∑' k : ℕ, ‖pow x k * sliceMaclaurinCoeff f k‖) +
    (1 / (1 + (sliceMaclaurinCoeff f 0).fst.re) + ‖x‖ / (1 - ‖x‖)) *
      ∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖ ^ 2

/-- Definitional unfolding of `bohrFunctionalE`. -/
theorem bohrFunctionalE_def
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) :
    bohrFunctionalE f x =
      (∑' k : ℕ, ‖pow x k * sliceMaclaurinCoeff f k‖) +
        (1 / (1 + (sliceMaclaurinCoeff f 0).fst.re) + ‖x‖ / (1 - ‖x‖)) *
          ∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖ ^ 2 :=
  rfl

/-- The improved half-space Bohr functional with planar-area term
$\mathcal{F}_{\beta, f}(x) := \mathcal{E}_f(x) + \beta S_x^*$. -/
noncomputable def bohrFunctionalF (beta : ℝ)
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) : ℝ :=
  bohrFunctionalE f x + beta * areaWeightedSum f x

/-- Definitional unfolding of `bohrFunctionalF`. -/
theorem bohrFunctionalF_def (beta : ℝ)
    (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal) :
    bohrFunctionalF beta f x = bohrFunctionalE f x + beta * areaWeightedSum f x :=
  rfl

/-- The half-space radius $R(a_0) := \frac{1}{5 - 2a_0}$. -/
noncomputable def halfSpaceRadius (a₀ : ℝ) : ℝ :=
  1 / (5 - 2 * a₀)

/-- Definitional unfolding of `halfSpaceRadius`. -/
theorem halfSpaceRadius_def (a₀ : ℝ) : halfSpaceRadius a₀ = 1 / (5 - 2 * a₀) :=
  rfl

/-- For $a_0 \le 1$, $0 < R(a_0)$. -/
theorem halfSpaceRadius_pos {a₀ : ℝ} (ha : a₀ ≤ 1) : 0 < halfSpaceRadius a₀ := by
  rw [halfSpaceRadius_def]
  have hden : 0 < 5 - 2 * a₀ := by linarith
  positivity

/-- For $a_0 \le 1$, $R(a_0) \le 1/3 < 1$. -/
theorem halfSpaceRadius_le_one_third {a₀ : ℝ} (ha : a₀ ≤ 1) : halfSpaceRadius a₀ ≤ 1 / 3 := by
  rw [halfSpaceRadius_def, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end Definitions

/-! ### 2. Real-power concavity inequalities -/

section PowerConcavity

/-- For $m \in (0, 1]$ and $t \in [0, 1]$, $t^m \le 1 - m(1 - t)$. -/
theorem rpow_le_one_sub_mul_of_mem_Ioc {m t : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t ^ m ≤ 1 - m * (1 - t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [Real.zero_rpow hm.1.ne']
    linarith [hm.2]
  · set φ : ℝ → ℝ := fun s ↦ 1 - m * (1 - s) - s ^ m
    have hcont : ContinuousOn φ (Set.Icc t 1) := by
      refine ContinuousOn.sub (by fun_prop) ?_
      exact ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (lt_of_lt_of_le ht0 hs.1).ne'
    have hderiv : ∀ s ∈ Set.Ioo t 1, HasDerivAt φ (m * (1 - s ^ (m - 1))) s := by
      intro s hs
      have hs0 : 0 < s := lt_trans ht0 hs.1
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - m * (1 - u)) m s := by
        convert (hasDerivAt_const s (1 - m)).add ((hasDerivAt_id s).const_mul m) using 1
        · ext u
          simp only [Pi.add_apply, id_eq]
          ring
        · ring
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ m) (m * s ^ (m - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs0.ne')
      convert h1.sub h2 using 1
      ring
    have hanti : AntitoneOn φ (Set.Icc t 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t 1) hcont
        (fun s hs ↦
          (hderiv s (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      have hs' : s ∈ Set.Ioo t 1 := by simpa [interior_Icc] using hs
      rw [(hderiv s hs').deriv]
      have hs0 : 0 < s := lt_trans ht0 hs'.1
      have hpow : (1 : ℝ) ≤ s ^ (m - 1) := by
        have hneg : m - 1 ≤ 0 := by linarith [hm.2]
        have h1 : (1 : ℝ) ^ (m - 1) ≤ s ^ (m - 1) :=
          Real.rpow_le_rpow_of_nonpos hs0 hs'.2.le hneg
        simpa using h1
      nlinarith [hm.1]
    have hle : φ 1 ≤ φ t := hanti ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
    have hφ1 : φ 1 = 0 := by simp [φ]
    dsimp [φ] at hle hφ1
    linarith

/-- Inequality (2.5) of the paper: for $m \in (0, 1]$ and $t \in [0, 1)$,
$\frac{1 - t^m}{1 - t} \ge m$. -/
theorem mul_le_one_sub_rpow_div_one_sub {m t : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    m ≤ (1 - t ^ m) / (1 - t) := by
  rw [le_div_iff₀ (by linarith [ht.2])]
  linarith [rpow_le_one_sub_mul_of_mem_Ioc hm ⟨ht.1, ht.2.le⟩]

/-- Squared-argument concavity for $m \in (0, 2]$ and $t \in [0, 1]$:
$t^m \le 1 - \frac{m}{2}(1 - t^2)$. -/
theorem rpow_le_one_sub_half_mul_sq_of_mem_Ioc {m t : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 2)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t ^ m ≤ 1 - (m / 2) * (1 - t ^ 2) := by
  have hm' : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have ht2 : t ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
  have h := rpow_le_one_sub_mul_of_mem_Ioc hm' ht2
  have heq : (t ^ 2) ^ (m / 2) = t ^ m := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1]
    congr 1
    push_cast
    ring
  rwa [heq] at h

/-- Inequality (2.55) of the paper: for $m \in (0, 2]$ and $t \in [0, 1)$,
$\frac{1 - t^m}{1 - t} \ge \frac{m}{2}$. -/
theorem half_mul_le_one_sub_rpow_div_one_sub {m t : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 2)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    m / 2 ≤ (1 - t ^ m) / (1 - t) := by
  rw [le_div_iff₀ (by linarith [ht.2])]
  have h := rpow_le_one_sub_half_mul_sq_of_mem_Ioc hm ⟨ht.1, ht.2.le⟩
  have hsq : 1 - t ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  nlinarith [hm.1]

end PowerConcavity

/-! ### 3. Geometric, arithmetico-geometric, and majorant series bounds -/

section SeriesBounds

/-- Shifted geometric series $\sum_{k=0}^\infty r^{k+1} = \frac{r}{1 - r}$ for $r \in [0, 1)$. -/
theorem tsum_geom_succ_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, r ^ (k + 1)) = r / (1 - r) := by
  have heq : (fun k : ℕ ↦ r ^ (k + 1)) = fun k : ℕ ↦ r * r ^ k := by
    ext k
    rw [_root_.pow_succ']
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- Shifted squared geometric series $\sum_{k=0}^\infty r^{2(k+1)} = \frac{r^2}{1 - r^2}$
for $r \in [0, 1)$. -/
theorem tsum_geom_sq_succ_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, r ^ (2 * (k + 1))) = r ^ 2 / (1 - r ^ 2) := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have heq : (fun k : ℕ ↦ r ^ (2 * (k + 1))) = fun k : ℕ ↦ (r ^ 2) ^ (k + 1) := by
    ext k
    rw [_root_.pow_mul]
  rw [heq, tsum_geom_succ_eq hr2_0 hr2_1]

/-- Arithmetico-geometric identity $\sum_{k=0}^\infty (k + 1) u^{k + 1} = \frac{u}{(1 - u)^2}$
for $u \in [0, 1)$. -/
theorem tsum_succ_mul_geom_succ_eq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * u ^ (k + 1)) = u / (1 - u) ^ 2 := by
  have hu_norm : ‖u‖ < 1 := by
    rw [Real.norm_of_nonneg hu0]
    exact hu1
  have hsum_k : Summable fun k : ℕ ↦ (k : ℝ) * u ^ k := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hu_norm
  have hsum_geom : Summable fun k : ℕ ↦ u ^ k := summable_geometric_of_lt_one hu0 hu1
  have hshift : (∑' k : ℕ, (k : ℝ) * u ^ k) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * u ^ (k + 1) := by
    rw [hsum_k.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
  have hS : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * u ^ (k + 1)) =
      u * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * u ^ (k + 1)) + u * (∑' k : ℕ, u ^ k) := by
    have hsplit : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * u ^ (k + 1)) =
        fun k : ℕ ↦ u * ((k : ℝ) * u ^ k) + u * u ^ k := by
      ext k
      push_cast
      rw [_root_.pow_succ']
      ring
    conv_lhs => rw [hsplit]
    rw [(hsum_k.mul_left u).tsum_add (hsum_geom.mul_left u), tsum_mul_left, tsum_mul_left,
      hshift]
  rw [tsum_geometric_of_lt_one hu0 hu1] at hS
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
  have hmul : (1 - u) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * u ^ (k + 1)) = u * (1 - u)⁻¹ := by
    linarith
  calc (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * u ^ (k + 1))
      = (1 - u)⁻¹ * ((1 - u) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * u ^ (k + 1))) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1u, one_mul]
    _ = (1 - u)⁻¹ * (u * (1 - u)⁻¹) := by rw [hmul]
    _ = u / (1 - u) ^ 2 := by
        field_simp [h1u]

/-- Squared arithmetico-geometric identity
$\sum_{k=0}^\infty (k + 1) r^{2(k + 1)} = \frac{r^2}{(1 - r^2)^2}$ for $r \in [0, 1)$. -/
theorem tsum_nat_mul_geom_sq_succ_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ (2 * (k + 1))) = r ^ 2 / (1 - r ^ 2) ^ 2 := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have heq : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ (2 * (k + 1))) =
      fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (r ^ 2) ^ (k + 1) := by
    ext k
    rw [_root_.pow_mul]
  rw [heq, tsum_succ_mul_geom_succ_eq hr2_0 hr2_1]

/-- Majorant bound on $\sum_{k=1}^\infty \|x^k a_k\|$ from a uniform coefficient bound
$\|a_k\| \le C$ ($k \ge 1$). -/
theorem tsum_norm_pow_mul_tail_le_of_coeff_le
    {f : DivisionOctonionReal → DivisionOctonionReal} {C : ℝ}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hcoeff : ∀ k : ℕ, 1 ≤ k → ‖sliceMaclaurinCoeff f k‖ ≤ C)
    {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    (∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖) ≤
      C * (‖x‖ / (1 - ‖x‖)) := by
  have hx1 : ‖x‖ < 1 := mem_unitBall_iff.mp hx
  have hsum := (summable_nat_add_iff 1).mpr (summable_norm_pow_mul_sliceMaclaurinCoeff hf hx)
  have hgeom : Summable fun k : ℕ ↦ C * ‖x‖ ^ (k + 1) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg x) hx1)).mul_left C
  refine (hsum.tsum_le_tsum (fun k ↦ ?_) hgeom).trans_eq ?_
  · rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hcoeff (k + 1) (Nat.le_add_left 1 k))
      (pow_nonneg (norm_nonneg x) _)
  · rw [tsum_mul_left, tsum_geom_succ_eq (norm_nonneg x) hx1]

/-- Majorant bound on $\sum_{k=1}^\infty \|x^k a_k\|^2$ from a uniform coefficient bound
$\|a_k\| \le C$ ($k \ge 1$). -/
theorem tsum_norm_pow_mul_sq_tail_le_of_coeff_le
    {f : DivisionOctonionReal → DivisionOctonionReal} {C : ℝ}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hcoeff : ∀ k : ℕ, 1 ≤ k → ‖sliceMaclaurinCoeff f k‖ ≤ C)
    {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    (∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖ ^ 2) ≤
      C ^ 2 * (‖x‖ ^ 2 / (1 - ‖x‖ ^ 2)) := by
  have hx1 : ‖x‖ < 1 := mem_unitBall_iff.mp hx
  have hr2_0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
  have hr2_1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hsum := (summable_nat_add_iff 1).mpr (summable_norm_pow_mul_sq_sliceMaclaurinCoeff hf hx)
  have hgeom : Summable fun k : ℕ ↦ C ^ 2 * ‖x‖ ^ (2 * (k + 1)) := by
    have h0 : Summable fun k : ℕ ↦ (‖x‖ ^ 2) ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr2_0 hr2_1)
    exact (h0.congr fun k ↦ by rw [_root_.pow_mul]).mul_left (C ^ 2)
  refine (hsum.tsum_le_tsum (fun k ↦ ?_) hgeom).trans_eq ?_
  · rw [norm_mul, norm_pow, mul_pow, mul_comm, ← _root_.pow_mul, mul_comm (k + 1) 2]
    have hc2 : ‖sliceMaclaurinCoeff f (k + 1)‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hcoeff (k + 1) (Nat.le_add_left 1 k)) 2
    exact mul_le_mul_of_nonneg_right hc2 (pow_nonneg (norm_nonneg x) _)
  · rw [tsum_mul_left, tsum_geom_sq_succ_eq (norm_nonneg x) hx1]

/-- Majorant bound on $S_x^* = \sum_{k=1}^\infty k \|x^k a_k\|^2$ from a uniform coefficient
bound $\|a_k\| \le C$ ($k \ge 1$). -/
theorem areaWeightedSum_le_of_coeff_le
    {f : DivisionOctonionReal → DivisionOctonionReal} {C : ℝ}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hcoeff : ∀ k : ℕ, 1 ≤ k → ‖sliceMaclaurinCoeff f k‖ ≤ C)
    {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    areaWeightedSum f x ≤ C ^ 2 * (‖x‖ ^ 2 / (1 - ‖x‖ ^ 2) ^ 2) := by
  have hx1 : ‖x‖ < 1 := mem_unitBall_iff.mp hx
  have hr2_0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
  have hr2_1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hr2_norm : ‖‖x‖ ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg hr2_0]
    exact hr2_1
  have hsum := (summable_nat_add_iff 1).mpr
    (summable_nat_mul_norm_pow_mul_sq_sliceMaclaurinCoeff hf hx)
  have hgeom : Summable fun k : ℕ ↦ C ^ 2 * (((k + 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * (k + 1))) := by
    have h0 : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (‖x‖ ^ 2) ^ (k + 1) := by
      have h1 : Summable fun k : ℕ ↦ (k : ℝ) * (‖x‖ ^ 2) ^ k := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr2_norm
      exact (summable_nat_add_iff 1).mpr h1
    exact (h0.congr fun k ↦ by rw [_root_.pow_mul]).mul_left (C ^ 2)
  rw [areaWeightedSum_def]
  refine (hsum.tsum_le_tsum (fun k ↦ ?_) hgeom).trans_eq ?_
  · rw [norm_mul, norm_pow, mul_pow, ← _root_.pow_mul, mul_comm (k + 1) 2]
    have hc2 : ‖sliceMaclaurinCoeff f (k + 1)‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hcoeff (k + 1) (Nat.le_add_left 1 k)) 2
    have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * (k + 1)) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg x) _)
    calc ((k + 1 : ℕ) : ℝ) * (‖x‖ ^ (2 * (k + 1)) * ‖sliceMaclaurinCoeff f (k + 1)‖ ^ 2)
        = ‖sliceMaclaurinCoeff f (k + 1)‖ ^ 2 * (((k + 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * (k + 1))) := by
          ring
      _ ≤ C ^ 2 * (((k + 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * (k + 1))) :=
          mul_le_mul_of_nonneg_right hc2 hnn
  · rw [tsum_mul_left, tsum_nat_mul_geom_sq_succ_eq (norm_nonneg x) hx1]

/-- Tail remainder bound $\|f(x) - f(0)\| \le \sum_{k=1}^\infty \|x^k a_k\|$ for slice regular $f$
on $\mathbb{B}$. -/
theorem norm_sub_zero_le_tsum_tail
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall) {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    ‖f x - sliceMaclaurinCoeff f 0‖ ≤
      ∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖ := by
  have hsum_norm := (summable_nat_add_iff 1).mpr (summable_norm_pow_mul_sliceMaclaurinCoeff hf hx)
  have hhas := hasSum_pow_mul_sliceMaclaurinCoeff hf hx
  have htail : HasSum (fun k : ℕ ↦ pow x (k + 1) * sliceMaclaurinCoeff f (k + 1))
      (f x - sliceMaclaurinCoeff f 0) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr hhas
    simpa [Finset.sum_range_one, pow_zero, one_mul] using h0
  rw [← htail.tsum_eq]
  exact norm_tsum_le_tsum_norm hsum_norm

/-- Planar-area bound (1.5) for unit-ball-bounded slice regular functions:
$S_x^* \le (1 - \|a_0\|^2)^2 \frac{\|x\|^2}{(1 - \|x\|^2)^2}$. -/
theorem areaWeightedSum_le_ball
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hbound : ∀ x ∈ unitBall, ‖f x‖ ≤ 1)
    {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    areaWeightedSum f x ≤
      (1 - ‖sliceMaclaurinCoeff f 0‖ ^ 2) ^ 2 * (‖x‖ ^ 2 / (1 - ‖x‖ ^ 2) ^ 2) :=
  areaWeightedSum_le_of_coeff_le hf (fun _ hk ↦ norm_sliceMaclaurinCoeff_le hf hbound hk) hx

/-- Planar-area bound for half-space-valued slice regular functions:
$S_x^* \le 4(1 - \mathrm{Re}(a_0))^2 \frac{\|x\|^2}{(1 - \|x\|^2)^2}$. -/
theorem areaWeightedSum_le_halfSpace
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hre : ∀ x ∈ unitBall, f x ∈ halfSpacePi)
    {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    areaWeightedSum f x ≤
      (2 * (1 - (sliceMaclaurinCoeff f 0).fst.re)) ^ 2 * (‖x‖ ^ 2 / (1 - ‖x‖ ^ 2) ^ 2) :=
  areaWeightedSum_le_of_coeff_le hf (fun _ hk ↦ norm_sliceMaclaurinCoeff_le_of_re_le hf hre hk) hx

end SeriesBounds

end Papers.arxiv_2507_01981
