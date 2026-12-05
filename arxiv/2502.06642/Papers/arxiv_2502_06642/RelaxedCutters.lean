module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cegielski, Simeon Reich, Rafał
   Zalas, "Regularity of the Product of Two Relaxed Cutters with Relaxation Parameters Beyond
   Two", arXiv:2502.06642, https://arxiv.org/abs/2502.06642v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import PaperLib.Optimization.Nonconvex.DirectionalStationarity
import PaperLib.Optimization.VariationalAnalysis.DirectionalStationarity
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Relaxed Cutters, Demicontractions, and Classical Examples

This module develops the Hilbert-space theory of cutters, $\lambda$-relaxed cutters,
quasi-nonexpansive operators, and $\rho$-demicontractive operators, together with their
characterizations and standard optimization examples.

## Main declarations

- Relaxation calculus complements: `krasnoselskiiAvg_inv_krasnoselskiiAvg`,
  `sub_self_eq_smul_krasnoselskiiAvg_inv`, `krasnoselskiiAvg_eq_add_smul_sub`.
- Operator classes: `IsCutter`, `isCutter_def`, `isCutter_iff`, `IsCutter.fixedPoints_nonempty`,
  `IsCutter.inner_le_zero`, `IsRelaxedCutter`, `isRelaxedCutter_def`, `isRelaxedCutter_iff`,
  `IsCutter.isRelaxedCutter_one`, `IsRelaxedCutter.fixedPoints_nonempty`,
  `IsQuasiNonexpansive`, `isQuasiNonexpansive_def`, `isQuasiNonexpansive_iff`,
  `IsQuasiNonexpansive.fixedPoints_nonempty`, `IsQuasiNonexpansive.mono_monotoneOperator`,
  `IsDemicontractive`, `isDemicontractive_def`, `isDemicontractive_iff`,
  `IsDemicontractive.fixedPoints_nonempty`.
- Characterizations and equivalences: `IsRelaxedCutter.norm_sub_sq_le_mul_inner`, `prop_condA`,
  `prop_demicontractive`, `IsRelaxedCutter.isDemicontractive`,
  `isDemicontractive_iff_isRelaxedCutter`, `isDemicontractive_iff_condA`,
  `isCutter_iff_isDemicontractive_neg_one`,
  `isDemicontractive_iff_isStronglyQuasiNonexpansive`,
  `IsDemicontractive.isRelaxedCutter_of_neg`, `isStronglyQuasiNonexpansive_isRelaxedCutter`.
- Examples: `exists_isQuasiNonexpansive_and_isRelaxedCutter_of_isAveraged`,
  `isAveraged_one_half_of_isFirmlyNonexpansive`, `isCutter_of_isFirmlyNonexpansive`,
  `isAveraged_of_strictContraction`, `isRelaxedCutter_of_strictContraction`,
  `isFirmlyNonexpansive_metricProj`, `fixedPoints_metricProj`, `isCutter_metricProj`,
  `continuous_of_lowerSemicontinuous_convexOn`,
  `nonempty_subdifferential_of_lowerSemicontinuous_convexOn`, `subgradProj`, `subgradProj_def`,
  `subgradProj_of_pos`, `subgradProj_of_nonpos`, `fixedPoints_subgradProj`,
  `isCutter_subgradProj`, `exists_subgradProj_isCutter`, `isFirmlyNonexpansive_proximalOp`,
  `fixedPoints_proximalOp`, `isCutter_proximalOp`.

## Source correspondence

Anchored to `CRZ20250206.tex` (`arXiv:2502.06642v1`):
- `\label{sec:preliminaries}` (preamble): `krasnoselskiiAvg_inv_krasnoselskiiAvg`,
  `sub_self_eq_smul_krasnoselskiiAvg_inv`, `krasnoselskiiAvg_eq_add_smul_sub`.
- `\label{sec:RelCutters}`, `\label{def:cutter}`: `IsCutter`, `IsRelaxedCutter`,
  `IsCutter.isRelaxedCutter_one`, `IsRelaxedCutter.fixedPoints_nonempty`.
- `\label{d-QNE}`: `IsQuasiNonexpansive`, `IsQuasiNonexpansive.mono_monotoneOperator`,
  `IsDemicontractive`.
- `\label{prop:demicontractive}` and Remark on condition `(A)`: `prop_demicontractive`,
  `IsRelaxedCutter.isDemicontractive`, `isDemicontractive_iff_isRelaxedCutter`,
  `isDemicontractive_iff_condA`, `isCutter_iff_isDemicontractive_neg_one`.
- Remark on strongly quasi-nonexpansive operators:
  `isDemicontractive_iff_isStronglyQuasiNonexpansive`,
  `IsDemicontractive.isRelaxedCutter_of_neg`, `isStronglyQuasiNonexpansive_isRelaxedCutter`.
- Examples of averaged operators, firmly nonexpansive operators,
  metric projection, and `\label{ex:proximalOp}`:
  `exists_isQuasiNonexpansive_and_isRelaxedCutter_of_isAveraged`,
  `isAveraged_one_half_of_isFirmlyNonexpansive`, `isCutter_of_isFirmlyNonexpansive`,
  `isAveraged_of_strictContraction`, `isRelaxedCutter_of_strictContraction`,
  `isFirmlyNonexpansive_metricProj`, `fixedPoints_metricProj`, `isCutter_metricProj`,
  `continuous_of_lowerSemicontinuous_convexOn`,
  `nonempty_subdifferential_of_lowerSemicontinuous_convexOn`, `subgradProj`,
  `fixedPoints_subgradProj`, `isCutter_subgradProj`, `exists_subgradProj_isCutter`,
  `isFirmlyNonexpansive_proximalOp`, `fixedPoints_proximalOp`, `isCutter_proximalOp`.
- `\label{prop:condA}`: `IsRelaxedCutter.norm_sub_sq_le_mul_inner`, `prop_condA`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2502_06642

/-! ### Relaxation Calculus Complements -/

section RelaxationCalculus

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Applying a $\lambda$-relaxation to the $\lambda^{-1}$-relaxation of $T$ recovers $T$ when
$\lambda \ne 0$. -/
theorem krasnoselskiiAvg_inv_krasnoselskiiAvg {lam : ℝ} (hlam : lam ≠ 0) (T : H → H) :
    krasnoselskiiAvg lam (krasnoselskiiAvg lam⁻¹ T) = T := by
  rw [krasnoselskiiAvg_krasnoselskiiAvg, mul_inv_cancel₀ hlam, krasnoselskiiAvg_one]

/-- Displacement identity $T(x) - x = \lambda (T_{\lambda^{-1}}(x) - x)$ for $\lambda \ne 0$. -/
theorem sub_self_eq_smul_krasnoselskiiAvg_inv {lam : ℝ} (hlam : lam ≠ 0) (T : H → H) (x : H) :
    T x - x = lam • (krasnoselskiiAvg lam⁻¹ T x - x) := by
  rw [krasnoselskiiAvg_sub_self, smul_smul, mul_inv_cancel₀ hlam, one_smul]

/-- Explicit relaxation step formula $T_\lambda(x) = x + \lambda (T(x) - x)$. -/
theorem krasnoselskiiAvg_eq_add_smul_sub (lam : ℝ) (T : H → H) (x : H) :
    krasnoselskiiAvg lam T x = x + lam • (T x - x) := by
  rw [← krasnoselskiiAvg_sub_self, add_sub_cancel]

end RelaxationCalculus

/-! ### Cutters, Relaxed Cutters, Quasi-Nonexpansive, and Demicontractive Operators -/

section CutterDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator $T : H \to H$ with $\mathrm{Fix}(T) \ne \emptyset$ is a *cutter* if
$\langle z - T(x), x - T(x) \rangle \le 0$ for all $x \in H$ and all $z \in \mathrm{Fix}(T)$. -/
def IsCutter (T : H → H) : Prop :=
  (Function.fixedPoints T).Nonempty ∧
    ∀ x : H, ∀ z ∈ Function.fixedPoints T, ⟪z - T x, x - T x⟫_ℝ ≤ 0

/-- Definitional equality for `IsCutter`. -/
theorem isCutter_def (T : H → H) :
    IsCutter T = ((Function.fixedPoints T).Nonempty ∧
      ∀ x : H, ∀ z ∈ Function.fixedPoints T, ⟪z - T x, x - T x⟫_ℝ ≤ 0) :=
  rfl

/-- Characterization of `IsCutter`. -/
@[simp, grind =]
theorem isCutter_iff {T : H → H} :
    IsCutter T ↔ (Function.fixedPoints T).Nonempty ∧
      ∀ x : H, ∀ z ∈ Function.fixedPoints T, ⟪z - T x, x - T x⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- Every cutter has a nonempty fixed-point set. -/
theorem IsCutter.fixedPoints_nonempty {T : H → H} (hT : IsCutter T) :
    (Function.fixedPoints T).Nonempty :=
  hT.1

/-- Inner product inequality characterizing a cutter. -/
theorem IsCutter.inner_le_zero {T : H → H} (hT : IsCutter T) (x : H) {z : H}
    (hz : z ∈ Function.fixedPoints T) : ⟪z - T x, x - T x⟫_ℝ ≤ 0 :=
  hT.2 x z hz

/-- An operator $T : H \to H$ is a *$\lambda$-relaxed cutter* for $\lambda \ge 0$ if
$T = U_\lambda$ for some cutter $U : H \to H$. -/
def IsRelaxedCutter (lam : ℝ) (T : H → H) : Prop :=
  0 ≤ lam ∧ ∃ U : H → H, IsCutter U ∧ T = krasnoselskiiAvg lam U

/-- Definitional equality for `IsRelaxedCutter`. -/
theorem isRelaxedCutter_def (lam : ℝ) (T : H → H) :
    IsRelaxedCutter lam T = (0 ≤ lam ∧ ∃ U : H → H, IsCutter U ∧ T = krasnoselskiiAvg lam U) :=
  rfl

/-- Characterization of `IsRelaxedCutter`. -/
@[simp, grind =]
theorem isRelaxedCutter_iff {lam : ℝ} {T : H → H} :
    IsRelaxedCutter lam T ↔ 0 ≤ lam ∧ ∃ U : H → H, IsCutter U ∧ T = krasnoselskiiAvg lam U :=
  Iff.rfl

/-- Every cutter is a $1$-relaxed cutter. -/
theorem IsCutter.isRelaxedCutter_one {T : H → H} (hT : IsCutter T) : IsRelaxedCutter 1 T :=
  ⟨zero_le_one, T, hT, (krasnoselskiiAvg_one T).symm⟩

/-- Every $\lambda$-relaxed cutter has a nonempty fixed-point set. -/
theorem IsRelaxedCutter.fixedPoints_nonempty {lam : ℝ} {T : H → H}
    (hT : IsRelaxedCutter lam T) : (Function.fixedPoints T).Nonempty := by
  obtain ⟨-, U, hU, rfl⟩ := isRelaxedCutter_iff.mp hT
  rcases eq_or_ne lam 0 with rfl | hlam
  · refine ⟨0, ?_⟩
    simp [krasnoselskiiAvg_zero]
  · rw [fixedPoints_krasnoselskiiAvg hlam]
    exact hU.fixedPoints_nonempty

end CutterDefs

section QNEDemicontractiveDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- An operator $T : H \to H$ is *quasi-nonexpansive* if $\mathrm{Fix}(T) \ne \emptyset$ and
$\|T(x) - z\| \le \|x - z\|$ for all $x \in H$ and $z \in \mathrm{Fix}(T)$. -/
def IsQuasiNonexpansive (T : H → H) : Prop := IsQuasiNonexpansiveOn Set.univ T

/-- Definitional equality for `IsQuasiNonexpansive`. -/
theorem isQuasiNonexpansive_def (T : H → H) :
    IsQuasiNonexpansive T = IsQuasiNonexpansiveOn Set.univ T :=
  rfl

/-- Pointwise norm characterization of `IsQuasiNonexpansive`. -/
@[simp, grind =]
theorem isQuasiNonexpansive_iff {T : H → H} :
    IsQuasiNonexpansive T ↔ (Function.fixedPoints T).Nonempty ∧
      ∀ x : H, ∀ z ∈ Function.fixedPoints T, ‖T x - z‖ ≤ ‖x - z‖ := by
  rw [isQuasiNonexpansive_def, isQuasiNonexpansiveOn_iff, fixedPointsOn_univ]
  exact and_congr_right fun _ ↦
    ⟨fun h x z hz ↦ h (Set.mem_univ x) hz, fun h x _ z hz ↦ h x z hz⟩

/-- Every quasi-nonexpansive operator has a nonempty fixed-point set. -/
theorem IsQuasiNonexpansive.fixedPoints_nonempty {T : H → H} (hT : IsQuasiNonexpansive T) :
    (Function.fixedPoints T).Nonempty :=
  (isQuasiNonexpansive_iff.mp hT).1

/-- Bridge from `IsQuasiNonexpansive` to `MonotoneOperator.IsQuasiNonexpansive`. -/
theorem IsQuasiNonexpansive.mono_monotoneOperator {T : H → H} (hT : IsQuasiNonexpansive T) :
    MonotoneOperator.IsQuasiNonexpansive T :=
  MonotoneOperator.isQuasiNonexpansive_iff.mpr (isQuasiNonexpansive_iff.mp hT).2

/-- For $\rho < 1$, an operator $T : H \to H$ is *$\rho$-demicontractive* if
$\mathrm{Fix}(T) \ne \emptyset$ and $\|T(x) - z\|^2 \le \|x - z\|^2 + \rho \|T(x) - x\|^2$
for all $x \in H$ and $z \in \mathrm{Fix}(T)$. -/
def IsDemicontractive (ρ : ℝ) (T : H → H) : Prop := IsDemicontractiveOn Set.univ ρ T

/-- Definitional equality for `IsDemicontractive`. -/
theorem isDemicontractive_def (ρ : ℝ) (T : H → H) :
    IsDemicontractive ρ T = IsDemicontractiveOn Set.univ ρ T :=
  rfl

/-- Pointwise squared-norm characterization of `IsDemicontractive`. -/
@[simp, grind =]
theorem isDemicontractive_iff {ρ : ℝ} {T : H → H} :
    IsDemicontractive ρ T ↔ (Function.fixedPoints T).Nonempty ∧ ρ < 1 ∧
      ∀ x : H, ∀ z ∈ Function.fixedPoints T,
        ‖T x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 + ρ * ‖T x - x‖ ^ 2 := by
  rw [isDemicontractive_def, isDemicontractiveOn_iff, fixedPointsOn_univ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h x z hz ↦ ?_, fun h x _ z hz ↦ ?_⟩
  · simpa only [norm_sub_rev (T x) x] using h (Set.mem_univ x) hz
  · simpa only [norm_sub_rev x (T x)] using h x z hz

/-- Every $\rho$-demicontractive operator has a nonempty fixed-point set. -/
theorem IsDemicontractive.fixedPoints_nonempty {ρ : ℝ} {T : H → H}
    (hT : IsDemicontractive ρ T) : (Function.fixedPoints T).Nonempty :=
  (isDemicontractive_iff.mp hT).1

end QNEDemicontractiveDefs

/-! ### Condition (A), Demicontractive Equivalence, and Strong Quasi-Nonexpansiveness -/

section Characterizations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma mul_inner_sub_norm_sq_eq (lam : ℝ) (U : H → H) (x z : H) :
    lam * ⟪z - x, krasnoselskiiAvg lam U x - x⟫_ℝ - ‖krasnoselskiiAvg lam U x - x‖ ^ 2 =
      -(lam ^ 2 * ⟪z - U x, x - U x⟫_ℝ) := by
  rw [krasnoselskiiAvg_sub_self, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  have hdiff : ⟪z - x, U x - x⟫_ℝ - ‖U x - x‖ ^ 2 = -⟪z - U x, x - U x⟫_ℝ := by
    have h1 : ⟪z - x, U x - x⟫_ℝ - ‖U x - x‖ ^ 2 = ⟪(z - x) - (U x - x), U x - x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq (U x - x), ← inner_sub_left]
    have h2 : (z - x) - (U x - x) = z - U x := by abel
    have h3 : U x - x = -(x - U x) := by abel
    rw [h1, h2, h3, inner_neg_right]
  calc
    lam * (lam * ⟪z - x, U x - x⟫_ℝ) - lam ^ 2 * ‖U x - x‖ ^ 2
        = lam ^ 2 * (⟪z - x, U x - x⟫_ℝ - ‖U x - x‖ ^ 2) := by ring
    _ = -(lam ^ 2 * ⟪z - U x, x - U x⟫_ℝ) := by rw [hdiff]; ring

private lemma norm_sub_sq_demicontractive_iff {lam : ℝ} (hlam : 0 < lam) {T : H → H}
    (x z : H) :
    ‖T x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 + ((lam - 2) / lam) * ‖T x - x‖ ^ 2 ↔
      ‖T x - x‖ ^ 2 ≤ lam * ⟪z - x, T x - x⟫_ℝ := by
  have hpol : ‖T x - z‖ ^ 2 = ‖x - z‖ ^ 2 + ‖T x - x‖ ^ 2 - 2 * ⟪z - x, T x - x⟫_ℝ := by
    rw [show T x - z = (T x - x) - (z - x) by abel, norm_sub_sq_real (T x - x) (z - x),
      real_inner_comm, norm_sub_rev z x]
    ring
  rw [hpol]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hdiv : (lam - 2) / lam = 1 - 2 / lam := by field_simp [hlam_ne]
  rw [hdiv]
  constructor <;> intro h
  · have h1 : (2 / lam) * ‖T x - x‖ ^ 2 ≤ 2 * ⟪z - x, T x - x⟫_ℝ := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hlam.le zero_le_two)
    have hlhs : (lam / 2) * ((2 / lam) * ‖T x - x‖ ^ 2) = ‖T x - x‖ ^ 2 := by
      field_simp [hlam_ne]
    have hrhs : (lam / 2) * (2 * ⟪z - x, T x - x⟫_ℝ) = lam * ⟪z - x, T x - x⟫_ℝ := by ring
    linarith
  · have h1 := mul_le_mul_of_nonneg_left h (div_nonneg zero_le_two hlam.le)
    have hrhs : (2 / lam) * (lam * ⟪z - x, T x - x⟫_ℝ) = 2 * ⟪z - x, T x - x⟫_ℝ := by
      field_simp [hlam_ne]
    linarith

/-- Any $\lambda$-relaxed cutter with $\lambda > 0$ satisfies condition (A):
$\|T(x) - x\|^2 \le \lambda \langle z - x, T(x) - x \rangle$ for all $x \in H$ and
$z \in \mathrm{Fix}(T)$. -/
theorem IsRelaxedCutter.norm_sub_sq_le_mul_inner {lam : ℝ} {T : H → H}
    (hT : IsRelaxedCutter lam T) (hlam : 0 < lam) :
    ∀ x : H, ∀ z ∈ Function.fixedPoints T, ‖T x - x‖ ^ 2 ≤ lam * ⟪z - x, T x - x⟫_ℝ := by
  obtain ⟨-, U, hU, rfl⟩ := isRelaxedCutter_iff.mp hT
  intro x z hz
  rw [fixedPoints_krasnoselskiiAvg hlam.ne'] at hz
  have hid := mul_inner_sub_norm_sq_eq lam U x z
  have hnonpos : lam ^ 2 * ⟪z - U x, x - U x⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg lam) (hU.inner_le_zero x hz)
  linarith

/-- Characterization of $\lambda$-relaxed cutters ($\lambda > 0$) by condition (A). -/
theorem prop_condA {lam : ℝ} {T : H → H} (hfix : (Function.fixedPoints T).Nonempty)
    (hlam : 0 < lam) :
    IsRelaxedCutter lam T ↔
      ∀ x : H, ∀ z ∈ Function.fixedPoints T, ‖T x - x‖ ^ 2 ≤ lam * ⟪z - x, T x - x⟫_ℝ := by
  refine ⟨fun hT ↦ hT.norm_sub_sq_le_mul_inner hlam, fun h ↦ ?_⟩
  refine isRelaxedCutter_iff.mpr ⟨hlam.le, krasnoselskiiAvg lam⁻¹ T, ?_,
    (krasnoselskiiAvg_inv_krasnoselskiiAvg hlam.ne' T).symm⟩
  refine isCutter_iff.mpr ⟨?_, fun x z hz ↦ ?_⟩
  · rw [fixedPoints_krasnoselskiiAvg (inv_ne_zero hlam.ne')]
    exact hfix
  · rw [fixedPoints_krasnoselskiiAvg (inv_ne_zero hlam.ne')] at hz
    have hid := mul_inner_sub_norm_sq_eq lam (krasnoselskiiAvg lam⁻¹ T) x z
    rw [krasnoselskiiAvg_inv_krasnoselskiiAvg hlam.ne' T] at hid
    have hnonneg : 0 ≤ -(lam ^ 2 * ⟪z - krasnoselskiiAvg lam⁻¹ T x,
        x - krasnoselskiiAvg lam⁻¹ T x⟫_ℝ) := by
      linarith [h x z hz]
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    nlinarith

/-- Equivalence between $\lambda$-relaxed cutters ($\lambda > 0$), $(\lambda / 2)$-relaxations
of quasi-nonexpansive operators, and $\frac{\lambda - 2}{\lambda}$-demicontractive operators. -/
theorem prop_demicontractive {lam : ℝ} {T : H → H} (hfix : (Function.fixedPoints T).Nonempty)
    (hlam : 0 < lam) :
    List.TFAE [
      IsRelaxedCutter lam T,
      ∃ N : H → H, IsQuasiNonexpansive N ∧ T = krasnoselskiiAvg (lam / 2) N,
      IsDemicontractive ((lam - 2) / lam) T] := by
  have hrho : (lam - 2) / lam < 1 := by
    have hdiv : (lam - 2) / lam = 1 - 2 / lam := by field_simp [hlam.ne']
    rw [hdiv]
    linarith [div_pos zero_lt_two hlam]
  have h13 : IsRelaxedCutter lam T ↔ IsDemicontractive ((lam - 2) / lam) T := by
    rw [prop_condA hfix hlam, isDemicontractive_iff]
    refine ⟨fun h ↦ ⟨hfix, hrho, fun x z hz ↦ ?_⟩, fun ⟨_, _, h⟩ x z hz ↦ ?_⟩
    · exact (norm_sub_sq_demicontractive_iff hlam x z).mpr (h x z hz)
    · exact (norm_sub_sq_demicontractive_iff hlam x z).mp (h x z hz)
  have h23 :
      (∃ N : H → H, IsQuasiNonexpansive N ∧ T = krasnoselskiiAvg (lam / 2) N) ↔
        IsDemicontractive ((lam - 2) / lam) T := by
    have hone : 1 - (lam - 2) / lam = (lam / 2)⁻¹ := by field_simp [hlam.ne']; ring
    rw [isDemicontractive_def,
      isDemicontractiveOn_iff_isQuasiNonexpansiveOn_krasnoselskiiAvg hrho, hone,
      ← isQuasiNonexpansive_def]
    refine ⟨?_, fun h ↦ ⟨krasnoselskiiAvg (lam / 2)⁻¹ T, h,
      (krasnoselskiiAvg_inv_krasnoselskiiAvg (half_pos hlam).ne' T).symm⟩⟩
    rintro ⟨N, hN, rfl⟩
    rwa [krasnoselskiiAvg_krasnoselskiiAvg, inv_mul_cancel₀ (half_pos hlam).ne',
      krasnoselskiiAvg_one]
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Every $\lambda$-relaxed cutter with $\lambda > 0$ is
$\frac{\lambda - 2}{\lambda}$-demicontractive. -/
theorem IsRelaxedCutter.isDemicontractive {lam : ℝ} {T : H → H}
    (hT : IsRelaxedCutter lam T) (hlam : 0 < lam) :
    IsDemicontractive ((lam - 2) / lam) T :=
  ((prop_demicontractive hT.fixedPoints_nonempty hlam).out 1 3).mp hT

/-- For $\rho < 1$, an operator $T$ is $\rho$-demicontractive if and only if $T$ is a
$\frac{2}{1 - \rho}$-relaxed cutter. -/
theorem isDemicontractive_iff_isRelaxedCutter {ρ : ℝ} (hρ : ρ < 1) {T : H → H} :
    IsDemicontractive ρ T ↔ IsRelaxedCutter (2 / (1 - ρ)) T := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hlam : 0 < 2 / (1 - ρ) := div_pos zero_lt_two h1ρ
  have hparam : (2 / (1 - ρ) - 2) / (2 / (1 - ρ)) = ρ := by
    field_simp [h1ρ.ne']
    ring
  refine ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
  · have h := ((prop_demicontractive hT.fixedPoints_nonempty hlam).out 3 1).mp
    rw [hparam] at h
    exact h hT
  · have h := hT.isDemicontractive hlam
    rwa [hparam] at h

/-- For $\rho < 1$, an operator $T$ with $\mathrm{Fix}(T) \ne \emptyset$ is $\rho$-demicontractive
if and only if it satisfies condition (A) with parameter $\frac{2}{1 - \rho}$. -/
theorem isDemicontractive_iff_condA {ρ : ℝ} (hρ : ρ < 1) {T : H → H}
    (hfix : (Function.fixedPoints T).Nonempty) :
    IsDemicontractive ρ T ↔
      ∀ x : H, ∀ z ∈ Function.fixedPoints T,
        ‖T x - x‖ ^ 2 ≤ (2 / (1 - ρ)) * ⟪z - x, T x - x⟫_ℝ :=
  (isDemicontractive_iff_isRelaxedCutter hρ).trans
    (prop_condA hfix (div_pos zero_lt_two (sub_pos.mpr hρ)))

/-- An operator $T$ is a cutter if and only if $T$ is $(-1)$-demicontractive. -/
theorem isCutter_iff_isDemicontractive_neg_one {T : H → H} :
    IsCutter T ↔ IsDemicontractive (-1) T := by
  have hneg : (-1 : ℝ) = (1 - 2) / 1 := by norm_num
  refine ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
  · rw [hneg]
    exact hT.isRelaxedCutter_one.isDemicontractive zero_lt_one
  · rw [hneg] at hT
    have hrc := ((prop_demicontractive hT.fixedPoints_nonempty zero_lt_one).out 3 1).mp hT
    obtain ⟨-, U, hU, hTU⟩ := isRelaxedCutter_iff.mp hrc
    rw [krasnoselskiiAvg_one] at hTU
    rwa [hTU]

end Characterizations

section StronglyQuasiNonexpansiveRemark

/-- For $\rho < 0$, $\rho$-demicontractivity is equivalent to having a nonempty fixed-point set
and being $(-\rho)$-strongly quasi-nonexpansive. -/
theorem isDemicontractive_iff_isStronglyQuasiNonexpansive {H : Type*} [NormedAddCommGroup H]
    {ρ : ℝ} (hρ : ρ < 0) {T : H → H} :
    IsDemicontractive ρ T ↔
      (Function.fixedPoints T).Nonempty ∧ MonotoneOperator.IsStronglyQuasiNonexpansive (-ρ) T := by
  rw [isDemicontractive_iff, MonotoneOperator.isStronglyQuasiNonexpansive_iff]
  have hρ1 : ρ < 1 := hρ.trans zero_lt_one
  simp only [hρ1, true_and]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ forall₂_congr fun z _ ↦ ?_
  rw [norm_sub_rev x (T x)]
  constructor <;> intro h <;> linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every $\rho$-demicontractive operator with $\rho < 0$ is a $\lambda$-relaxed cutter for
$\lambda = \frac{2}{1 - \rho} \in (0, 2)$ and a $\theta$-relaxation of a quasi-nonexpansive
operator for $\theta = \frac{1}{1 - \rho}$. -/
theorem IsDemicontractive.isRelaxedCutter_of_neg {ρ : ℝ} (hρ : ρ < 0) {T : H → H}
    (hT : IsDemicontractive ρ T) :
    2 / (1 - ρ) ∈ Set.Ioo (0 : ℝ) 2 ∧ IsRelaxedCutter (2 / (1 - ρ)) T ∧
      ∃ N : H → H, IsQuasiNonexpansive N ∧ T = krasnoselskiiAvg (1 / (1 - ρ)) N := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hlam_pos : 0 < 2 / (1 - ρ) := div_pos zero_lt_two h1ρ
  have hlam_lt : 2 / (1 - ρ) < 2 := (div_lt_iff₀ h1ρ).mpr (by linarith)
  have hrc : IsRelaxedCutter (2 / (1 - ρ)) T :=
    (isDemicontractive_iff_isRelaxedCutter (hρ.trans zero_lt_one)).mp hT
  have hqne := ((prop_demicontractive hT.fixedPoints_nonempty hlam_pos).out 1 2).mp hrc
  have hhalf : (2 / (1 - ρ)) / 2 = 1 / (1 - ρ) := by ring
  rw [hhalf] at hqne
  exact ⟨⟨hlam_pos, hlam_lt⟩, hrc, hqne⟩

/-- Every $\alpha$-strongly quasi-nonexpansive operator with $\alpha > 0$ and nonempty fixed-point
set is a $\frac{2}{1 + \alpha}$-relaxed cutter with $\frac{2}{1 + \alpha} \in (0, 2)$. -/
theorem isStronglyQuasiNonexpansive_isRelaxedCutter {α : ℝ} (hα : 0 < α) {T : H → H}
    (hfix : (Function.fixedPoints T).Nonempty)
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive α T) :
    2 / (1 + α) ∈ Set.Ioo (0 : ℝ) 2 ∧ IsRelaxedCutter (2 / (1 + α)) T ∧
      ∃ N : H → H, IsQuasiNonexpansive N ∧ T = krasnoselskiiAvg (1 / (1 + α)) N := by
  have hdc : IsDemicontractive (-α) T :=
    (isDemicontractive_iff_isStronglyQuasiNonexpansive (neg_lt_zero.mpr hα)).mpr
      ⟨hfix, by simpa only [neg_neg] using hT⟩
  simpa only [sub_neg_eq_add] using hdc.isRelaxedCutter_of_neg (neg_lt_zero.mpr hα)

end StronglyQuasiNonexpansiveRemark

/-! ### Classical Examples of Cutters and Relaxed Cutters -/

section Examples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $T$ is $\theta$-averaged with $\mathrm{Fix}(T) \ne \emptyset$, then $T$ is a
$\theta$-relaxation of a quasi-nonexpansive operator and a $(2\theta)$-relaxed cutter. -/
theorem exists_isQuasiNonexpansive_and_isRelaxedCutter_of_isAveraged {θ : ℝ} {T : H → H}
    (hT : IsAveraged θ T) (hfix : (Function.fixedPoints T).Nonempty) :
    (∃ N : H → H, IsQuasiNonexpansive N ∧ T = krasnoselskiiAvg θ N) ∧
      IsRelaxedCutter (2 * θ) T := by
  obtain ⟨⟨hθ0, -⟩, N, hN_lip, hTN⟩ := isAveraged_iff.mp hT
  have hT_eq : T = krasnoselskiiAvg θ N := by
    ext x
    rw [krasnoselskiiAvg_apply]
    exact hTN x
  have hfixN : (Function.fixedPoints N).Nonempty := by
    rwa [hT_eq, fixedPoints_krasnoselskiiAvg hθ0.ne'] at hfix
  have hN_qne : IsQuasiNonexpansive N := by
    refine isQuasiNonexpansive_iff.mpr ⟨hfixN, fun x z hz ↦ ?_⟩
    exact MonotoneOperator.isQuasiNonexpansive_iff.mp hN_lip.isQuasiNonexpansive x z hz
  have hhalf : 2 * θ / 2 = θ := by ring
  have hqne : ∃ M : H → H, IsQuasiNonexpansive M ∧ T = krasnoselskiiAvg ((2 * θ) / 2) M :=
    ⟨N, hN_qne, by rw [hhalf]; exact hT_eq⟩
  have hrc : IsRelaxedCutter (2 * θ) T :=
    ((prop_demicontractive hfix (mul_pos zero_lt_two hθ0)).out 2 1).mp hqne
  exact ⟨⟨N, hN_qne, hT_eq⟩, hrc⟩

/-- Every firmly nonexpansive operator is $(1 / 2)$-averaged. -/
theorem isAveraged_one_half_of_isFirmlyNonexpansive {T : H → H} (hT : IsFirmlyNonexpansive T) :
    IsAveraged (1 / 2) T :=
  isFirmlyNonexpansive_iff_isAveraged_one_half.mp hT

/-- Every firmly nonexpansive operator with a fixed point is a cutter. -/
theorem isCutter_of_isFirmlyNonexpansive {T : H → H} (hT : IsFirmlyNonexpansive T)
    (hfix : (Function.fixedPoints T).Nonempty) : IsCutter T := by
  have hrc := (exists_isQuasiNonexpansive_and_isRelaxedCutter_of_isAveraged
    (isAveraged_one_half_of_isFirmlyNonexpansive hT) hfix).2
  rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num] at hrc
  obtain ⟨-, U, hU, hTU⟩ := isRelaxedCutter_iff.mp hrc
  rw [krasnoselskiiAvg_one] at hTU
  rwa [hTU]

/-- Every $\alpha$-strict contraction with $\alpha \in (0, 1)$ is
$\frac{\alpha + 1}{2}$-averaged. -/
theorem isAveraged_of_strictContraction {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ≤ α * ‖x - y‖) :
    IsAveraged ((α + 1) / 2) T := by
  set θ : ℝ := (α + 1) / 2
  have hθ0 : 0 < θ := div_pos (add_pos hα0 zero_lt_one) zero_lt_two
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  set N : H → H := krasnoselskiiAvg θ⁻¹ T
  have hTN : ∀ x : H, T x = (1 - θ) • x + θ • N x := fun x ↦ by
    have heq := congrArg (fun f : H → H ↦ f x) (krasnoselskiiAvg_inv_krasnoselskiiAvg hθ0.ne' T)
    rw [krasnoselskiiAvg_apply] at heq
    exact heq.symm
  have hN_lip : LipschitzWith 1 N := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hmul : θ • (N x - N y) = (T x - T y) - (1 - θ) • (x - y) := by
      have hx : θ • N x = T x - (1 - θ) • x := eq_sub_of_add_eq' (hTN x).symm
      have hy : θ • N y = T y - (1 - θ) • y := eq_sub_of_add_eq' (hTN y).symm
      rw [smul_sub, hx, hy, smul_sub]
      abel
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1.le
    have hnorm : θ * ‖N x - N y‖ ≤ θ * ‖x - y‖ := by
      calc
        θ * ‖N x - N y‖ = ‖θ • (N x - N y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hθ0.le]
        _ = ‖(T x - T y) - (1 - θ) • (x - y)‖ := by rw [hmul]
        _ ≤ ‖T x - T y‖ + ‖(1 - θ) • (x - y)‖ := norm_sub_le _ _
        _ ≤ α * ‖x - y‖ + (1 - θ) * ‖x - y‖ := by
          gcongr
          · exact hT x y
          · rw [norm_smul, Real.norm_of_nonneg h1θ]
        _ = θ * ‖x - y‖ := by dsimp [θ]; ring
    exact le_of_mul_le_mul_left hnorm hθ0
  exact isAveraged_iff.mpr ⟨⟨hθ0, hθ1⟩, N, hN_lip, hTN⟩

/-- In a Hilbert space, every $\alpha$-strict contraction with $\alpha \in (0, 1)$ is an
$(\alpha + 1)$-relaxed cutter. -/
theorem isRelaxedCutter_of_strictContraction [CompleteSpace H] {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {T : H → H} (hT : ∀ x y : H, ‖T x - T y‖ ≤ α * ‖x - y‖) :
    IsRelaxedCutter (α + 1) T := by
  let K : ℝ≥0 := ⟨α, hα0.le⟩
  have hcontr : ContractingWith K T := by
    refine ⟨by exact_mod_cast hα1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact hT x y
  have hfix : (Function.fixedPoints T).Nonempty :=
    ⟨hcontr.fixedPoint T, hcontr.fixedPoint_isFixedPt⟩
  have havg := exists_isQuasiNonexpansive_and_isRelaxedCutter_of_isAveraged
    (isAveraged_of_strictContraction hα0 hα1 hT) hfix
  simpa only [show 2 * ((α + 1) / 2) = α + 1 by ring] using havg.2

/-- The metric projection onto any subset $C \subseteq H$ of a Hilbert space is firmly
nonexpansive. -/
theorem isFirmlyNonexpansive_metricProj [CompleteSpace H] (C : Set H) :
    IsFirmlyNonexpansive (Optimization.metricProj C) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro x y
  rw [one_mul, real_inner_comm]
  exact Optimization.norm_metricProj_sub_sq_le_inner C x y

/-- The fixed-point set of the metric projection onto a nonempty closed convex subset
$C \subseteq H$ is $C$. -/
theorem fixedPoints_metricProj [CompleteSpace H] {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    Function.fixedPoints (Optimization.metricProj C) = C := by
  ext x
  exact Optimization.metricProj_eq_self_iff hne hclosed hconv

/-- The metric projection onto a nonempty closed convex subset $C \subseteq H$ of a Hilbert space
is a cutter. -/
theorem isCutter_metricProj [CompleteSpace H] {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    IsCutter (Optimization.metricProj C) :=
  isCutter_of_isFirmlyNonexpansive (isFirmlyNonexpansive_metricProj C)
    (by rw [fixedPoints_metricProj hne hclosed hconv]; exact hne)

/-- Every lower semicontinuous global convex real-valued function on a Hilbert space is
continuous. -/
theorem continuous_of_lowerSemicontinuous_convexOn [CompleteSpace H] {f : H → ℝ}
    (hlsc : LowerSemicontinuous f) (hconv : ConvexOn ℝ Set.univ f) :
    Continuous f := by
  let S : ℕ → Set H := fun n ↦ f ⁻¹' Set.Iic (n : ℝ)
  have hclosed : ∀ n : ℕ, IsClosed (S n) := fun n ↦ hlsc.isClosed_preimage (n : ℝ)
  have huniv : ⋃ n : ℕ, S n = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true, S]
    exact exists_nat_ge (f x)
  have hdense := dense_iUnion_interior_of_closed hclosed huniv
  obtain ⟨x₀, hx₀⟩ := hdense.nonempty
  obtain ⟨n, hx₀n⟩ := Set.mem_iUnion.mp hx₀
  have hbdd : (𝓝 x₀).IsBoundedUnder (· ≤ ·) f :=
    ⟨(n : ℝ), Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx₀n) fun _ hx ↦ hx⟩
  have himp := (hconv.continuousOn_tfae isOpen_univ Set.univ_nonempty).out 4 2
  exact continuousOn_univ.mp (himp.mp ⟨x₀, Set.mem_univ x₀, hbdd⟩)

/-- Every lower semicontinuous global convex real-valued function on a Hilbert space has nonempty
subdifferential at every point. -/
theorem nonempty_subdifferential_of_lowerSemicontinuous_convexOn [CompleteSpace H] {f : H → ℝ}
    (hlsc : LowerSemicontinuous f) (hconv : ConvexOn ℝ Set.univ f) :
    ∀ x : H, (TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x).Nonempty := by
  have hcont := continuous_of_lowerSemicontinuous_convexOn hlsc hconv
  intro x
  let s : Set (H × ℝ) := {q : H × ℝ | f q.1 < q.2}
  have hs_conv : Convex ℝ s := by
    rintro ⟨y₁, r₁⟩ hy₁ ⟨y₂, r₂⟩ hy₂ a b ha hb hab
    simp only [s, Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      smul_eq_mul] at hy₁ hy₂ ⊢
    have hcomb := hconv.2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
    simp only [smul_eq_mul] at hcomb
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy₂
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [add_zero] at hab; subst hab; simpa using hy₁
      · linarith [mul_lt_mul_of_pos_left hy₁ ha_pos, mul_lt_mul_of_pos_left hy₂ hb_pos]
  have hdisj : Disjoint s {(x, f x)} :=
    Set.disjoint_singleton_right.mpr (by simp [s])
  obtain ⟨φ, u, hφs, hφt⟩ := geometric_hahn_banach_open hs_conv
    (isOpen_lt (hcont.comp continuous_fst) continuous_snd) (convex_singleton (x, f x)) hdisj
  let a0 : ℝ := φ (0, 1)
  let w : H := (InnerProductSpace.toDual ℝ H).symm (φ.comp (ContinuousLinearMap.inl ℝ H ℝ))
  have hφ_eval (y : H) (r : ℝ) : φ (y, r) = ⟪w, y⟫_ℝ + r * a0 := by
    rw [show (y, r) = (y, 0) + r • ((0 : H), (1 : ℝ)) by simp, map_add, map_smul, smul_eq_mul]
    have hw : ⟪w, y⟫_ℝ = φ (y, 0) :=
      InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H)
        (y := φ.comp (ContinuousLinearMap.inl ℝ H ℝ)) (x := y)
    rw [← hw]
  have ha0_neg : a0 < 0 := by
    have h1 := hφt (x, f x) rfl
    have h2 := hφs (x, f x + 1) (by simp [s])
    rw [hφ_eval x (f x)] at h1
    rw [hφ_eval x (f x + 1)] at h2
    linarith
  have hma_pos : 0 < -a0 := neg_pos.mpr ha0_neg
  let w' : H := (-a0)⁻¹ • w
  refine ⟨w', (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).mpr fun z ↦ ?_⟩
  rw [innerₗ_apply_apply]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 : u ≤ φ (x, f x) := hφt (x, f x) rfl
  have h2 : φ (z, f z + ε) < u := hφs (z, f z + ε) (by simp [s, hε])
  rw [hφ_eval x (f x)] at h1
  rw [hφ_eval z (f z + ε)] at h2
  have hmul := mul_lt_mul_of_pos_left (h2.trans_le h1) (inv_pos.mpr hma_pos)
  have hlhs : (-a0)⁻¹ * (⟪w, z⟫_ℝ + (f z + ε) * a0) = ⟪w', z⟫_ℝ - (f z + ε) := by
    rw [real_inner_smul_left]; field_simp [ha0_neg.ne]; ring
  have hrhs : (-a0)⁻¹ * (⟪w, x⟫_ℝ + f x * a0) = ⟪w', x⟫_ℝ - f x := by
    rw [real_inner_smul_left]; field_simp [ha0_neg.ne]; ring
  rw [hlhs, hrhs] at hmul
  rw [real_inner_comm, inner_sub_right]
  linarith

/-- Given $f : H \to \mathbb{R}$ and a subgradient selector $g : H \to H$, the subgradient
projection is $P_f(x) = x - \frac{f(x)}{\|g(x)\|^2} g(x)$ when $f(x) > 0$, and $P_f(x) = x$
otherwise. -/
noncomputable def subgradProj (f : H → ℝ) (g : H → H) (x : H) : H :=
  if 0 < f x then x - (f x / ‖g x‖ ^ 2) • g x else x

/-- Definitional equality for `subgradProj`. -/
theorem subgradProj_def (f : H → ℝ) (g : H → H) (x : H) :
    subgradProj f g x = if 0 < f x then x - (f x / ‖g x‖ ^ 2) • g x else x :=
  rfl

/-- Evaluation of `subgradProj` when $f(x) > 0$. -/
@[simp, grind =]
theorem subgradProj_of_pos {f : H → ℝ} {g : H → H} {x : H} (hx : 0 < f x) :
    subgradProj f g x = x - (f x / ‖g x‖ ^ 2) • g x := by
  rw [subgradProj_def, ite_eq_left hx]

/-- Evaluation of `subgradProj` when $f(x) \le 0$. -/
@[simp, grind =]
theorem subgradProj_of_nonpos {f : H → ℝ} {g : H → H} {x : H} (hx : f x ≤ 0) :
    subgradProj f g x = x := by
  rw [subgradProj_def, ite_eq_right (not_lt.mpr hx)]

private lemma norm_subgrad_pos_of_pos {f : H → ℝ} {g : H → H}
    (hne : {x : H | f x ≤ 0}.Nonempty)
    (hg : ∀ x : H, g x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    {x : H} (hx : 0 < f x) :
    0 < ‖g x‖ := by
  obtain ⟨z, hz⟩ := hne
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).mp (hg x) z
  rw [innerₗ_apply_apply] at hsub
  have hle : f x ≤ ⟪g x, x - z⟫_ℝ := by
    have hz_le : f z ≤ 0 := hz
    have heq : ⟪z - x, g x⟫_ℝ = -⟪g x, x - z⟫_ℝ := by
      rw [real_inner_comm, show z - x = -(x - z) by abel, inner_neg_right]
    linarith
  have hcs : f x ≤ ‖g x‖ * ‖x - z‖ := hle.trans (real_inner_le_norm (g x) (x - z))
  by_contra h0
  push Not at h0
  have hnorm0 : ‖g x‖ = 0 := le_antisymm h0 (norm_nonneg _)
  rw [hnorm0, zero_mul] at hcs
  linarith

/-- The fixed-point set of the subgradient projection coincides with the sublevel set
$\{x \in H \mid f(x) \le 0\}$. -/
theorem fixedPoints_subgradProj {f : H → ℝ} {g : H → H}
    (hne : {x : H | f x ≤ 0}.Nonempty)
    (hg : ∀ x : H, g x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) :
    Function.fixedPoints (subgradProj f g) = {x : H | f x ≤ 0} := by
  ext x
  rw [Function.mem_fixedPoints_iff, Set.mem_ofPred_eq]
  refine ⟨fun hfix ↦ ?_, fun hx ↦ subgradProj_of_nonpos hx⟩
  by_contra hlt
  push Not at hlt
  rw [subgradProj_of_pos hlt] at hfix
  have hsmul : (f x / ‖g x‖ ^ 2) • g x = 0 := by
    have hsub := sub_eq_zero.mpr hfix
    rw [sub_sub_cancel_left, neg_eq_zero] at hsub
    exact hsub
  have hgnorm := norm_subgrad_pos_of_pos hne hg hlt
  have hcoef : f x / ‖g x‖ ^ 2 ≠ 0 := (div_pos hlt (sq_pos_of_pos hgnorm)).ne'
  have hg0 : g x = 0 := (smul_eq_zero.mp hsmul).resolve_left hcoef
  rw [hg0, norm_zero] at hgnorm
  exact lt_irrefl 0 hgnorm

/-- The subgradient projection associated with any subgradient selector is a cutter when the
$0$-sublevel set is nonempty. -/
theorem isCutter_subgradProj {f : H → ℝ} {g : H → H}
    (hne : {x : H | f x ≤ 0}.Nonempty)
    (hg : ∀ x : H, g x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) :
    IsCutter (subgradProj f g) := by
  refine isCutter_iff.mpr ⟨?_, fun x z hz ↦ ?_⟩
  · rw [fixedPoints_subgradProj hne hg]
    exact hne
  · rw [fixedPoints_subgradProj hne hg, Set.mem_ofPred_eq] at hz
    rcases le_or_gt (f x) 0 with hx | hx
    · rw [subgradProj_of_nonpos hx, sub_self, inner_zero_right]
    · rw [subgradProj_of_pos hx]
      set t : ℝ := f x / ‖g x‖ ^ 2
      have hgnorm : 0 < ‖g x‖ := norm_subgrad_pos_of_pos hne hg hx
      have hg2 : ‖g x‖ ^ 2 ≠ 0 := (sq_pos_of_pos hgnorm).ne'
      have ht_nonneg : 0 ≤ t := div_nonneg hx.le (sq_nonneg _)
      have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).mp (hg x) z
      rw [innerₗ_apply_apply, real_inner_comm] at hsub
      have hin : ⟪g x, z - x⟫_ℝ ≤ -f x := by linarith
      have hmul : t * ⟪g x, z - x⟫_ℝ ≤ t * (-f x) :=
        mul_le_mul_of_nonneg_left hin ht_nonneg
      have hcalc : ⟪z - (x - t • g x), x - (x - t • g x)⟫_ℝ =
          t * ⟪g x, z - x⟫_ℝ + t ^ 2 * ‖g x‖ ^ 2 := by
        rw [show x - (x - t • g x) = t • g x by abel,
          show z - (x - t • g x) = (z - x) + t • g x by abel,
          inner_add_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_comm (z - x) (g x)]
        ring
      have ht2 : t ^ 2 * ‖g x‖ ^ 2 = t * f x := by
        dsimp [t]
        field_simp [hg2]
      linarith

/-- Any lower semicontinuous global convex real-valued function on a Hilbert space with nonempty
sublevel set $\{x \in H \mid f(x) \le 0\}$ admits a subgradient selector $g$ whose subgradient
projection $P_f$ is a cutter with $\mathrm{Fix}(P_f) = \{x \mid f(x) \le 0\}$. -/
theorem exists_subgradProj_isCutter [CompleteSpace H] {f : H → ℝ}
    (hlsc : LowerSemicontinuous f) (hconv : ConvexOn ℝ Set.univ f)
    (hne : {x : H | f x ≤ 0}.Nonempty) :
    ∃ g : H → H,
      (∀ x : H, g x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) ∧
      Function.fixedPoints (subgradProj f g) = {x : H | f x ≤ 0} ∧
      IsCutter (subgradProj f g) := by
  classical
  have hne_sub := nonempty_subdifferential_of_lowerSemicontinuous_convexOn hlsc hconv
  let g : H → H := fun x ↦ (hne_sub x).choose
  have hg : ∀ x : H, g x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x :=
    fun x ↦ (hne_sub x).choose_spec
  exact ⟨g, hg, fixedPoints_subgradProj hne hg, isCutter_subgradProj hne hg⟩

/-- The proximal operator of a proper lower semicontinuous convex potential on a Hilbert space is
firmly nonexpansive. -/
theorem isFirmlyNonexpansive_proximalOp [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsFirmlyNonexpansive (VariationalAnalysis.proximalOp φ τ) :=
  VariationalAnalysis.isFirmlyNonexpansive_proximalOp hφ hconv hlsc hτ

/-- The fixed-point set of the proximal operator coincides with the set of global minimizers of
$\varphi$. -/
theorem fixedPoints_proximalOp [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    Function.fixedPoints (VariationalAnalysis.proximalOp φ τ) =
      {x : H | IsMinOn φ Set.univ x} :=
  VariationalAnalysis.fixedPoints_proximalOp hφ hconv hlsc hτ

/-- If a proper lower semicontinuous convex potential on a Hilbert space attains its global
minimum, then its proximal operator is a cutter. -/
theorem isCutter_proximalOp [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (hmin : ∃ x : H, IsMinOn φ Set.univ x) :
    IsCutter (VariationalAnalysis.proximalOp φ τ) :=
  isCutter_of_isFirmlyNonexpansive (isFirmlyNonexpansive_proximalOp hφ hconv hlsc hτ)
    (by rw [fixedPoints_proximalOp hφ hconv hlsc hτ]; exact hmin)

end Examples

end Papers.arxiv_2502_06642
