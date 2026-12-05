module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhui Zhang, Patrick Jaillet,
   "Multi-Timescale Primal Dual Hybrid Gradient with Application to Distributed Optimization",
   arXiv:2506.15387, https://arxiv.org/abs/2506.15387. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NaturalGradient.FenchelMirror
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# General Norms, Dual Norms, and Distance Generating Functions

Definite seminorms, finite-dimensional norm equivalence, dual norms `‖g‖_* = sup_{p x ≤ 1} ⟪x, g⟫`,
biduality `‖x‖_{**} = p x`, dual adjoint operator norms `κ̃_s = sup_{pF y ≤ 1} ‖K^* y‖_{pE, *}`,
distance generating functions with modulus `ν > 0`, Bregman quadratic lower and upper bounds,
Euclidean half-squared-norm generator, and block-separable potentials on `PiLp 2 Y`.

## Main declarations

* `Papers.arxiv_2506_15387.bregmanDivergence`: Fréchet Bregman divergence instantiated from
  `Optimization.bregmanDiv` (`PaperLib.Optimization.NaturalGradient.FenchelMirror`).
* `Papers.arxiv_2506_15387.IsDefiniteSeminorm`, `Papers.arxiv_2506_15387.innerDualNorm`,
  `Papers.arxiv_2506_15387.innerDualSeminorm`, `Papers.arxiv_2506_15387.dualAdjointOpNorm`:
  definite seminorms, dual norms, biduality, and dual adjoint operator norms.
* `Papers.arxiv_2506_15387.IsDistanceGeneratingFun`,
  `Papers.arxiv_2506_15387.IsBregmanQuadBounded`, `Papers.arxiv_2506_15387.halfNormSq`,
  `Papers.arxiv_2506_15387.piSumPotential`: distance generating functions, Bregman quadratic
  bounds, Euclidean half-squared-norm generator, and block-separable potentials.

## Source correspondence

Read against `arXiv:2506.15387v2` (`main_v2.tex`), Section 2:
* `\label{sec:setup}` (lines 212–223, Footnote 2): `IsDefiniteSeminorm`, `innerDualNorm`,
  `innerDualSeminorm`, `innerDualNorm_innerDualSeminorm`,
  `IsDistanceGeneratingFun`, `isDistanceGeneratingFun_iff_gradient`,
  `IsDistanceGeneratingFun.bregmanDivergence_ge`, `IsBregmanQuadBounded`, `halfNormSq`,
  `piSumPotential`, `bregmanDivergence_piSumPotential`, `isDistanceGeneratingFun_piSumPotential`.
* `\label{thm:main}` (line 426): `dualAdjointOpNorm`, `innerDualNorm_adjoint_le_dualAdjointOpNorm`,
  `inner_apply_le_dualAdjointOpNorm`, `abs_inner_apply_le_dualAdjointOpNorm`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2506_15387

/-! ### 0. Fréchet Bregman divergence via `Optimization.bregmanDiv` -/

/-- Fréchet Bregman divergence `D_w(x, z) = w x - w z - fderiv ℝ w z (x - z)` on a real normed
space, instantiated from canonical `Optimization.bregmanDiv`. -/
abbrev bregmanDivergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E → ℝ) (x z : E) : ℝ :=
  Optimization.bregmanDiv (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).flip w (fderiv ℝ w) x z

/-- Defining formula of `bregmanDivergence`. -/
theorem bregmanDivergence_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E → ℝ) (x z : E) :
    bregmanDivergence w x z = w x - w z - fderiv ℝ w z (x - z) := rfl

/-- Three-point identity for `bregmanDivergence`. -/
theorem bregmanDivergence_three_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E → ℝ) (x y z : E) :
    bregmanDivergence w x y + bregmanDivergence w y z - bregmanDivergence w x z =
      (fderiv ℝ w z - fderiv ℝ w y) (x - y) := by
  simp only [bregmanDivergence_def, sub_apply, map_sub]; ring

/-- Evaluation of `bregmanDivergence` at a known Fréchet derivative `HasFDerivAt w w' z`. -/
theorem bregmanDivergence_eq_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {w' : E →L[ℝ] ℝ} {z : E} (hw : HasFDerivAt w w' z) (x : E) :
    bregmanDivergence w x z = w x - w z - w' (x - z) := by
  rw [bregmanDivergence_def, hw.fderiv]

/-! ### 1. General norms, dual norms, and dual adjoint operator norms -/

section DefiniteSeminorm
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- A real seminorm `p : Seminorm ℝ E` is *definite* if `p x = 0 → x = 0` for every `x : E`. -/
def IsDefiniteSeminorm (p : Seminorm ℝ E) : Prop := ∀ x : E, p x = 0 → x = 0
/-- Defining formula of `IsDefiniteSeminorm`. -/
theorem isDefiniteSeminorm_def (p : Seminorm ℝ E) :
    IsDefiniteSeminorm p ↔ ∀ x : E, p x = 0 → x = 0 := Iff.rfl
/-- A definite seminorm vanishes at `x` if and only if `x = 0`. -/
@[simp, grind =]
theorem map_eq_zero_iff_of_isDefiniteSeminorm {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p)
    {x : E} : p x = 0 ↔ x = 0 := ⟨hp x, fun h ↦ by simp [h]⟩
/-- A definite seminorm is strictly positive on every nonzero vector. -/
theorem pos_of_ne_zero {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p) {x : E} (hx : x ≠ 0) :
    0 < p x :=
  lt_of_le_of_ne (apply_nonneg p x) (Ne.symm ((map_eq_zero_iff_of_isDefiniteSeminorm hp).not.2 hx))
/-- Epigraph convexity for a real seminorm lifted to `EReal`. -/
theorem convex_epigraph_seminorm (p : Seminorm ℝ E) :
    Convex ℝ {q : E × ℝ | (p q.1 : EReal) ≤ q.2} := by
  intro q₁ h₁ q₂ h₂ a b ha hb _; simp only [mem_ofPred_eq, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
  calc p (a • q₁.1 + b • q₂.1) ≤ p (a • q₁.1) + p (b • q₂.1) := map_add_le_add p _ _
    _ = a * p q₁.1 + b * p q₂.1 := by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * q₁.2 + b * q₂.2 := by nlinarith
end DefiniteSeminorm

section NormSeminorm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The canonical norm seminorm `normSeminorm ℝ E` on a real normed space is definite. -/
theorem isDefiniteSeminorm_normSeminorm : IsDefiniteSeminorm (normSeminorm ℝ E) := fun _ hx ↦
  norm_eq_zero.1 (by simpa using hx)
end NormSeminorm

section InnerDualNorm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Dual norm `‖g‖_* = sup_{p x ≤ 1} ⟪x, g⟫_ℝ` on a real inner product space `E`. -/
def innerDualNorm (p : Seminorm ℝ E) (g : E) : ℝ :=
  sSup ((fun x : E ↦ ⟪x, g⟫_ℝ) '' {x : E | p x ≤ 1})
/-- Defining formula of `innerDualNorm`. -/
theorem innerDualNorm_def (p : Seminorm ℝ E) (g : E) :
    innerDualNorm p g = sSup ((fun x : E ↦ ⟪x, g⟫_ℝ) '' {x : E | p x ≤ 1}) := rfl
/-- The closed unit ball `{x : E | p x ≤ 1}` of any seminorm contains `0` and is nonempty. -/
theorem nonempty_unitBall_seminorm (p : Seminorm ℝ E) : {x : E | p x ≤ 1}.Nonempty :=
  ⟨0, by simp⟩
/-- At `g = 0`, `innerDualNorm p 0 = 0` for any seminorm `p`. -/
@[simp, grind =]
theorem innerDualNorm_zero (p : Seminorm ℝ E) : innerDualNorm p (0 : E) = 0 := by
  have himg : ((fun x : E ↦ ⟪x, (0 : E)⟫_ℝ) '' {x : E | p x ≤ 1}) = {0} := by
    ext r; simp only [mem_image, mem_ofPred_eq, inner_zero_right, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, by simp, hr.symm⟩⟩
  rw [innerDualNorm_def, himg, csSup_singleton]
/-- For the ambient Hilbert norm `normSeminorm ℝ E`, `innerDualNorm` recovers `‖g‖`. -/
@[simp, grind =]
theorem innerDualNorm_normSeminorm (g : E) : innerDualNorm (normSeminorm ℝ E) g = ‖g‖ := by
  rw [innerDualNorm_def]
  have hle_pt : ∀ r ∈ (fun x : E ↦ ⟪x, g⟫_ℝ) '' {x : E | normSeminorm ℝ E x ≤ 1}, r ≤ ‖g‖ := by
    rintro _ ⟨x, hx, rfl⟩
    exact (real_inner_le_norm x g).trans (mul_le_of_le_one_left (norm_nonneg g) (by simpa using hx))
  refine le_antisymm (csSup_le ((nonempty_unitBall_seminorm _).image _) hle_pt) ?_
  by_cases hg : g = 0
  · subst hg; exact le_csSup ⟨‖(0 : E)‖, hle_pt⟩ ⟨0, by simp, by simp⟩
  · refine le_csSup ⟨‖g‖, hle_pt⟩ ⟨‖g‖⁻¹ • g, ?_, ?_⟩
    · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hg)]
    · dsimp only
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hg), one_mul]

section FiniteDimensional
variable [FiniteDimensional ℝ E]
/-- Every seminorm on a finite-dimensional real inner product space is bounded by `C * ‖x‖`. -/
theorem exists_seminorm_le_mul_norm (p : Seminorm ℝ E) : ∃ C > 0, ∀ x : E, p x ≤ C * ‖x‖ := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : 0 ≤ ∑ i, p (b i) := Finset.sum_nonneg fun i _ ↦ apply_nonneg p (b i)
  refine ⟨(∑ i, p (b i)) + 1, by linarith, fun x ↦ ?_⟩
  calc p x = p (∑ i, ⟪b i, x⟫_ℝ • b i) := by rw [b.sum_repr' x]
    _ ≤ ∑ i, p (⟪b i, x⟫_ℝ • b i) :=
      Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) Finset.univ _
    _ = ∑ i, |⟪b i, x⟫_ℝ| * p (b i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i, ‖x‖ * p (b i) := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      ((abs_real_inner_le_norm (b i) x).trans_eq (by rw [b.orthonormal.1 i, one_mul]))
      (apply_nonneg p _)
    _ ≤ ((∑ i, p (b i)) + 1) * ‖x‖ := by rw [← Finset.mul_sum]; nlinarith [norm_nonneg x]
/-- Every seminorm on a finite-dimensional real inner product space is continuous. -/
theorem continuous_seminorm_of_finiteDimensional (p : Seminorm ℝ E) : Continuous p := by
  obtain ⟨C, hC, hbound⟩ := exists_seminorm_le_mul_norm p
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC.le]
  exact (abs_sub_map_le_sub p x y).trans (hbound (x - y))
/-- Every definite seminorm on a finite-dimensional real inner product space dominates `c * ‖x‖`. -/
theorem exists_mul_norm_le_of_isDefiniteSeminorm {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p) :
    ∃ c > 0, ∀ x : E, c * ‖x‖ ≤ p x := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact ⟨1, zero_lt_one, fun x ↦ by rw [Subsingleton.elim x 0, norm_zero, mul_zero, map_zero]⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one)
      (continuous_seminorm_of_finiteDimensional p).continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ by simp [h] at hx₀
    refine ⟨p x₀, pos_of_ne_zero hp hx₀_ne, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hle : p x₀ ≤ p (‖x‖⁻¹ • x) :=
        hmin (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)])
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg x))] at hle
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      calc p x₀ * ‖x‖ ≤ (‖x‖⁻¹ * p x) * ‖x‖ := mul_le_mul_of_nonneg_right hle hx_pos.le
        _ = p x := by rw [mul_right_comm, inv_mul_cancel₀ hx_pos.ne', one_mul]
/-- Sublevel sets `{x : E | p x ≤ r}` of a definite seminorm are compact. -/
theorem isCompact_closedBall_of_isDefiniteSeminorm {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p)
    (r : ℝ) : IsCompact {x : E | p x ≤ r} := by
  obtain ⟨c, hc, hlow⟩ := exists_mul_norm_le_of_isDefiniteSeminorm hp
  refine (isCompact_closedBall (0 : E) (r / c)).of_isClosed_subset
    (isClosed_le (continuous_seminorm_of_finiteDimensional p) continuous_const) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc, mul_comm]; exact (hlow x).trans hx
/-- The unit ball `{x : E | p x ≤ 1}` of a definite seminorm is compact. -/
theorem isCompact_unitBall_of_isDefiniteSeminorm {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p) :
    IsCompact {x : E | p x ≤ 1} := isCompact_closedBall_of_isDefiniteSeminorm hp 1
/-- The image of `{x : E | p x ≤ 1}` under `x ↦ ⟪x, g⟫_ℝ` is bounded above. -/
theorem bddAbove_image_inner_unitBall {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p) (g : E) :
    BddAbove ((fun x : E ↦ ⟪x, g⟫_ℝ) '' {x : E | p x ≤ 1}) :=
  ((isCompact_unitBall_of_isDefiniteSeminorm hp).image
    (continuous_id.inner (𝕜 := ℝ) continuous_const)).bddAbove
/-- `innerDualNorm p g` is attained at a point of `{x : E | p x ≤ 1}`. -/
theorem exists_mem_unitBall_inner_eq_innerDualNorm {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p)
    (g : E) : ∃ x : E, p x ≤ 1 ∧ ⟪x, g⟫_ℝ = innerDualNorm p g := by
  obtain ⟨x, hx, heq⟩ := ((isCompact_unitBall_of_isDefiniteSeminorm hp).image
    (continuous_id.inner (𝕜 := ℝ) continuous_const)).sSup_mem
    ((nonempty_unitBall_seminorm p).image _)
  exact ⟨x, hx, heq⟩
/-- Nonnegativity of `innerDualNorm p g`. -/
theorem innerDualNorm_nonneg {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p) (g : E) :
    0 ≤ innerDualNorm p g := le_csSup (bddAbove_image_inner_unitBall hp g) ⟨0, by simp, by simp⟩
/-- Generalized Cauchy–Schwarz / Hölder inequality `⟪x, g⟫_ℝ ≤ p x * innerDualNorm p g`. -/
theorem inner_le_mul_innerDualNorm {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p) (x g : E) :
    ⟪x, g⟫_ℝ ≤ p x * innerDualNorm p g := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpx : 0 < p x := pos_of_ne_zero hp hx
    have hmem : (p x)⁻¹ • x ∈ {z : E | p z ≤ 1} := by
      rw [mem_ofPred_eq, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hpx.le),
        inv_mul_cancel₀ hpx.ne']
    have hle := le_csSup (bddAbove_image_inner_unitBall hp g) ⟨(p x)⁻¹ • x, hmem, rfl⟩
    dsimp only at hle; rw [inner_smul_left, RCLike.conj_to_real] at hle
    calc ⟪x, g⟫_ℝ = p x * ((p x)⁻¹ * ⟪x, g⟫_ℝ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpx.ne', one_mul]
      _ ≤ p x * innerDualNorm p g := mul_le_mul_of_nonneg_left hle hpx.le
/-- Two-sided generalized Cauchy–Schwarz inequality `|⟪x, g⟫_ℝ| ≤ p x * innerDualNorm p g`. -/
theorem abs_inner_le_mul_innerDualNorm {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p) (x g : E) :
    |⟪x, g⟫_ℝ| ≤ p x * innerDualNorm p g := by
  refine abs_le.2 ⟨?_, inner_le_mul_innerDualNorm hp x g⟩
  have hneg := inner_le_mul_innerDualNorm hp (-x) g
  rw [inner_neg_left, map_neg_eq_map] at hneg; linarith
/-- Absolute homogeneity of `innerDualNorm p`. -/
theorem innerDualNorm_smul {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p) (a : ℝ) (g : E) :
    innerDualNorm p (a • g) = |a| * innerDualNorm p g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, heq⟩ := exists_mem_unitBall_inner_eq_innerDualNorm hp (a • g)
    rw [← heq, inner_smul_right]
    have hcs := abs_inner_le_mul_innerDualNorm hp x g
    have hnn := innerDualNorm_nonneg hp g
    calc a * ⟪x, g⟫_ℝ ≤ |a| * |⟪x, g⟫_ℝ| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |a| * (p x * innerDualNorm p g) := mul_le_mul_of_nonneg_left hcs (abs_nonneg a)
      _ ≤ |a| * innerDualNorm p g := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg a)
  · obtain ⟨x, hx, heq⟩ := exists_mem_unitBall_inner_eq_innerDualNorm hp g
    by_cases ha : 0 ≤ a
    · rw [abs_of_nonneg ha, ← heq]
      refine le_trans ?_ (le_csSup (bddAbove_image_inner_unitBall hp (a • g)) ⟨x, hx, rfl⟩)
      dsimp only; rw [inner_smul_right]
    · push Not at ha; rw [abs_of_neg ha, ← heq]
      have hnx : -x ∈ {z : E | p z ≤ 1} := by simpa [map_neg_eq_map] using hx
      refine le_trans ?_ (le_csSup (bddAbove_image_inner_unitBall hp (a • g)) ⟨-x, hnx, rfl⟩)
      dsimp only; rw [inner_neg_left, inner_smul_right]; linarith
/-- Negation invariance of `innerDualNorm p`. -/
@[simp, grind =]
theorem innerDualNorm_neg {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p) (g : E) :
    innerDualNorm p (-g) = innerDualNorm p g := by simpa using innerDualNorm_smul hp (-1) g
/-- Subadditivity of `innerDualNorm p`. -/
theorem innerDualNorm_add_le {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p) (g₁ g₂ : E) :
    innerDualNorm p (g₁ + g₂) ≤ innerDualNorm p g₁ + innerDualNorm p g₂ := by
  obtain ⟨x, hx, heq⟩ := exists_mem_unitBall_inner_eq_innerDualNorm hp (g₁ + g₂)
  rw [← heq, inner_add_right]
  nlinarith [inner_le_mul_innerDualNorm hp x g₁, inner_le_mul_innerDualNorm hp x g₂,
    innerDualNorm_nonneg hp g₁, innerDualNorm_nonneg hp g₂]
/-- Bundled dual `Seminorm ℝ E` associated to a definite seminorm `p`. -/
def innerDualSeminorm (p : Seminorm ℝ E) (hp : IsDefiniteSeminorm p) : Seminorm ℝ E where
  toFun := innerDualNorm p
  map_zero' := innerDualNorm_zero p
  add_le' := innerDualNorm_add_le hp
  neg' := innerDualNorm_neg hp
  smul' a g := by rw [Real.norm_eq_abs]; exact innerDualNorm_smul hp a g
@[simp, grind =]
theorem innerDualSeminorm_apply (p : Seminorm ℝ E) (hp : IsDefiniteSeminorm p) (g : E) :
    innerDualSeminorm p hp g = innerDualNorm p g := rfl
/-- The dual seminorm `innerDualSeminorm p hp` is itself definite. -/
theorem isDefiniteSeminorm_innerDualSeminorm {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p) :
    IsDefiniteSeminorm (innerDualSeminorm p hp) := by
  intro g hg; rw [innerDualSeminorm_apply] at hg; by_contra hne
  obtain ⟨C, hC, hbound⟩ := exists_seminorm_le_mul_norm p
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hne
  set x : E := (C * ‖g‖)⁻¹ • g
  have hx : p x ≤ 1 := (hbound x).trans_eq <| by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; field_simp [hC.ne', hg_pos.ne']
  have hle : ⟪x, g⟫_ℝ ≤ innerDualNorm p g :=
    le_csSup (bddAbove_image_inner_unitBall hp g) ⟨x, hx, rfl⟩
  rw [hg, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hle
  linarith [show 0 < (C * ‖g‖)⁻¹ * ‖g‖ ^ 2 by positivity]
private lemma fenchelConjugate_coe_seminorm {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p) (g : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun z : E ↦ (p z : EReal)) g =
      if innerDualNorm p g ≤ 1 then 0 else ⊤ := by
  split_ifs with hle
  · refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun z ↦ ?_) ?_
    · rw [innerₗ_apply_apply, ← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.2
        (by nlinarith [inner_le_mul_innerDualNorm hp z g, apply_nonneg p z])
    · simpa [map_zero] using
        TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun z : E ↦ (p z : EReal)) 0 g
  · push Not at hle
    obtain ⟨x, hx, heq⟩ := exists_mem_unitBall_inner_eq_innerDualNorm hp g
    have hdiff : 0 < ⟪x, g⟫_ℝ - p x := by linarith
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun r _ ↦ ?_)
    set t : ℝ := max 0 (r / (⟪x, g⟫_ℝ - p x))
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun z : E ↦ (p z : EReal)) (t • x) g
    rw [innerₗ_apply_apply, inner_smul_left, RCLike.conj_to_real, map_smul_eq_mul,
      Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), ← EReal.coe_sub] at hsub
    have hmul : r ≤ t * (⟪x, g⟫_ℝ - p x) := (div_le_iff₀ hdiff).1 (le_max_right _ _)
    exact le_trans (EReal.coe_le_coe_iff.2 (by linarith)) hsub
/-- **Biduality of `innerDualNorm`** on a finite-dimensional real inner product space. -/
@[simp, grind =]
theorem innerDualNorm_innerDualSeminorm {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p) (x : E) :
    innerDualNorm (innerDualSeminorm p hp) x = p x := by
  have hlsc : LowerSemicontinuous (fun z : E ↦ (p z : EReal)) :=
    (continuous_coe_real_ereal.comp
      (continuous_seminorm_of_finiteDimensional p)).lowerSemicontinuous
  have hbiconj := congr_fun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_seminorm p) hlsc (fun _ ↦ EReal.coe_ne_bot _)) x
  rw [TauCeti.fenchelConjugate_apply] at hbiconj
  have hle : innerDualNorm (innerDualSeminorm p hp) x ≤ p x := by
    obtain ⟨g, hg, heq⟩ := exists_mem_unitBall_inner_eq_innerDualNorm
      (isDefiniteSeminorm_innerDualSeminorm hp) x
    rw [← heq, real_inner_comm]; rw [innerDualSeminorm_apply] at hg
    nlinarith [inner_le_mul_innerDualNorm hp x g, apply_nonneg p x]
  refine le_antisymm hle ?_
  rw [← EReal.coe_le_coe_iff, ← hbiconj]; refine iSup_le fun g ↦ ?_
  rw [fenchelConjugate_coe_seminorm hp g, innerₗ_apply_apply]
  split_ifs with hg
  · rw [sub_zero, EReal.coe_le_coe_iff]
    exact le_csSup (bddAbove_image_inner_unitBall (isDefiniteSeminorm_innerDualSeminorm hp) x)
      ⟨g, by simpa using hg, rfl⟩
  · rw [EReal.sub_top]; exact bot_le
end FiniteDimensional
end InnerDualNorm

section DualAdjointOpNorm
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Dual adjoint operator norm `κ̃ = sup_{pF y ≤ 1} ‖K† y‖_{pE, *}` of `K : E →L[ℝ] F`. -/
def dualAdjointOpNorm (pE : Seminorm ℝ E) (pF : Seminorm ℝ F) (K : E →L[ℝ] F) : ℝ :=
  sSup ((fun y : F ↦ innerDualNorm pE (K.adjoint y)) '' {y : F | pF y ≤ 1})
/-- Defining formula of `dualAdjointOpNorm`. -/
theorem dualAdjointOpNorm_def (pE : Seminorm ℝ E) (pF : Seminorm ℝ F) (K : E →L[ℝ] F) :
    dualAdjointOpNorm pE pF K =
      sSup ((fun y : F ↦ innerDualNorm pE (K.adjoint y)) '' {y : F | pF y ≤ 1}) := rfl
/-- With the ambient Hilbert norms on `E` and `F`, `dualAdjointOpNorm` recovers `‖K‖`. -/
@[simp, grind =]
theorem dualAdjointOpNorm_normSeminorm (K : E →L[ℝ] F) :
    dualAdjointOpNorm (normSeminorm ℝ E) (normSeminorm ℝ F) K = ‖K‖ := by
  rw [dualAdjointOpNorm_def, ← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint K]
  have hpt : ∀ r ∈ (fun y : F ↦ innerDualNorm (normSeminorm ℝ E) (K.adjoint y)) ''
      {y : F | normSeminorm ℝ F y ≤ 1}, r ≤ ‖K.adjoint‖ := by
    rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [innerDualNorm_normSeminorm]
    exact (K.adjoint.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg _) (by simpa using hy))
  refine le_antisymm (csSup_le ((nonempty_unitBall_seminorm _).image _) hpt) ?_
  refine ContinuousLinearMap.opNorm_le_bound K.adjoint
    (le_trans (norm_nonneg (K.adjoint 0)) (le_csSup ⟨‖K.adjoint‖, hpt⟩ ⟨0, by simp, by simp⟩))
    fun y ↦ ?_
  by_cases hy : y = 0
  · simp [hy]
  · have hmem : ‖y‖⁻¹ • y ∈ {z : F | normSeminorm ℝ F z ≤ 1} := by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
    have hle := le_csSup ⟨‖K.adjoint‖, hpt⟩ ⟨‖y‖⁻¹ • y, hmem, rfl⟩; dsimp only at hle
    rw [innerDualNorm_normSeminorm, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (norm_nonneg y))] at hle
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
    calc ‖K.adjoint y‖ = (‖y‖⁻¹ * ‖K.adjoint y‖) * ‖y‖ := by
          rw [mul_right_comm, inv_mul_cancel₀ hy_pos.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hle hy_pos.le
end DualAdjointOpNorm

section FiniteDimDualAdjointOpNorm
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
private lemma bddAbove_dualAdjointOpNorm {pE : Seminorm ℝ E} {pF : Seminorm ℝ F}
    (hpE : IsDefiniteSeminorm pE) (hpF : IsDefiniteSeminorm pF) (K : E →L[ℝ] F) :
    BddAbove ((fun y : F ↦ innerDualNorm pE (K.adjoint y)) '' {y : F | pF y ≤ 1}) :=
  ((isCompact_unitBall_of_isDefiniteSeminorm hpF).image
    ((continuous_seminorm_of_finiteDimensional (innerDualSeminorm pE hpE)).comp
      K.adjoint.continuous)).bddAbove
/-- Nonnegativity of `dualAdjointOpNorm pE pF K`. -/
theorem dualAdjointOpNorm_nonneg {pE : Seminorm ℝ E} {pF : Seminorm ℝ F}
    (hpE : IsDefiniteSeminorm pE) (hpF : IsDefiniteSeminorm pF) (K : E →L[ℝ] F) :
    0 ≤ dualAdjointOpNorm pE pF K :=
  le_csSup (bddAbove_dualAdjointOpNorm hpE hpF K) ⟨0, by simp, by simp⟩
/-- Dual-norm bound `‖K† y‖_{pE, *} ≤ dualAdjointOpNorm pE pF K * pF y`. -/
theorem innerDualNorm_adjoint_le_dualAdjointOpNorm {pE : Seminorm ℝ E} {pF : Seminorm ℝ F}
    (hpE : IsDefiniteSeminorm pE) (hpF : IsDefiniteSeminorm pF) (K : E →L[ℝ] F) (y : F) :
    innerDualNorm pE (K.adjoint y) ≤ dualAdjointOpNorm pE pF K * pF y := by
  by_cases hy : y = 0
  · simp [hy]
  · have hpy : 0 < pF y := pos_of_ne_zero hpF hy
    have hmem : (pF y)⁻¹ • y ∈ {z : F | pF z ≤ 1} := by
      rw [mem_ofPred_eq, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hpy.le),
        inv_mul_cancel₀ hpy.ne']
    have hle : innerDualNorm pE (K.adjoint ((pF y)⁻¹ • y)) ≤ dualAdjointOpNorm pE pF K :=
      le_csSup (bddAbove_dualAdjointOpNorm hpE hpF K) ⟨(pF y)⁻¹ • y, hmem, rfl⟩
    rw [map_smul, innerDualNorm_smul hpE, abs_of_nonneg (inv_nonneg.2 hpy.le)] at hle
    calc innerDualNorm pE (K.adjoint y) = ((pF y)⁻¹ * innerDualNorm pE (K.adjoint y)) * pF y := by
          rw [mul_right_comm, inv_mul_cancel₀ hpy.ne', one_mul]
      _ ≤ dualAdjointOpNorm pE pF K * pF y := mul_le_mul_of_nonneg_right hle hpy.le
/-- Bilinear pairing bound `⟪K x, y⟫_ℝ ≤ dualAdjointOpNorm pE pF K * pE x * pF y`. -/
theorem inner_apply_le_dualAdjointOpNorm {pE : Seminorm ℝ E} {pF : Seminorm ℝ F}
    (hpE : IsDefiniteSeminorm pE) (hpF : IsDefiniteSeminorm pF) (K : E →L[ℝ] F) (x : E) (y : F) :
    ⟪K x, y⟫_ℝ ≤ dualAdjointOpNorm pE pF K * pE x * pF y := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  calc ⟪x, K.adjoint y⟫_ℝ ≤ pE x * innerDualNorm pE (K.adjoint y) :=
        inner_le_mul_innerDualNorm hpE x (K.adjoint y)
    _ ≤ pE x * (dualAdjointOpNorm pE pF K * pF y) :=
      mul_le_mul_of_nonneg_left (innerDualNorm_adjoint_le_dualAdjointOpNorm hpE hpF K y)
        (apply_nonneg pE x)
    _ = dualAdjointOpNorm pE pF K * pE x * pF y := by ring
/-- Two-sided bilinear pairing bound `|⟪K x, y⟫_ℝ| ≤ dualAdjointOpNorm pE pF K * pE x * pF y`. -/
theorem abs_inner_apply_le_dualAdjointOpNorm {pE : Seminorm ℝ E} {pF : Seminorm ℝ F}
    (hpE : IsDefiniteSeminorm pE) (hpF : IsDefiniteSeminorm pF) (K : E →L[ℝ] F) (x : E) (y : F) :
    |⟪K x, y⟫_ℝ| ≤ dualAdjointOpNorm pE pF K * pE x * pF y := by
  refine abs_le.2 ⟨?_, inner_apply_le_dualAdjointOpNorm hpE hpF K x y⟩
  have hneg := inner_apply_le_dualAdjointOpNorm hpE hpF K (-x) y
  rw [map_neg, inner_neg_left, map_neg_eq_map] at hneg; linarith
end FiniteDimDualAdjointOpNorm

/-! ### 2. Distance generating functions, Bregman bounds, and block potentials -/

section DistanceGeneratingFun
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A potential `w : E → ℝ` is a *distance generating function* on `𝒮` with modulus `ν > 0` with
respect to `p : Seminorm ℝ E`. -/
def IsDistanceGeneratingFun (𝒮 : Set E) (p : Seminorm ℝ E) (ν : ℝ) (w : E → ℝ) : Prop :=
  Convex ℝ 𝒮 ∧ 0 < ν ∧ (∀ x ∈ 𝒮, DifferentiableAt ℝ w x) ∧ ContinuousOn (fderiv ℝ w) 𝒮 ∧
    ∀ x ∈ 𝒮, ∀ z ∈ 𝒮, ν * (p (x - z)) ^ 2 ≤ (fderiv ℝ w x - fderiv ℝ w z) (x - z)
/-- Defining formula of `IsDistanceGeneratingFun`. -/
theorem isDistanceGeneratingFun_def (𝒮 : Set E) (p : Seminorm ℝ E) (ν : ℝ) (w : E → ℝ) :
    IsDistanceGeneratingFun 𝒮 p ν w ↔
      Convex ℝ 𝒮 ∧ 0 < ν ∧ (∀ x ∈ 𝒮, DifferentiableAt ℝ w x) ∧ ContinuousOn (fderiv ℝ w) 𝒮 ∧
        ∀ x ∈ 𝒮, ∀ z ∈ 𝒮, ν * (p (x - z)) ^ 2 ≤ (fderiv ℝ w x - fderiv ℝ w z) (x - z) := Iff.rfl
/-- Bregman quadratic lower bound `(ν / 2) * (p (x - z)) ^ 2 ≤ bregmanDivergence w x z`. -/
theorem IsDistanceGeneratingFun.bregmanDivergence_ge {𝒮 : Set E} {p : Seminorm ℝ E} {ν : ℝ}
    {w : E → ℝ} (hw : IsDistanceGeneratingFun 𝒮 p ν w) {x z : E} (hx : x ∈ 𝒮) (hz : z ∈ 𝒮) :
    (ν / 2) * (p (x - z)) ^ 2 ≤ bregmanDivergence w x z := by
  obtain ⟨h𝒮, -, hdiff, -, hmono⟩ := hw
  let γ : ℝ → E := AffineMap.lineMap z x
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) 𝒮 := h𝒮.mapsTo_lineMap hz hx
  let q : ℝ → ℝ := fun t ↦ t * fderiv ℝ w z (x - z) + (ν / 2) * (p (x - z)) ^ 2 * t ^ 2
  have hq : ∀ t : ℝ, HasDerivAt q (fderiv ℝ w z (x - z) + ν * t * (p (x - z)) ^ 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ r * fderiv ℝ w z (x - z)) (1 * fderiv ℝ w z (x - z)) t :=
      (hasDerivAt_id t).mul_const _
    have h2 : HasDerivAt (fun r : ℝ ↦ (ν / 2) * (p (x - z)) ^ 2 * r ^ 2)
        ((ν / 2) * (p (x - z)) ^ 2 * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul ((ν / 2) * (p (x - z)) ^ 2)
    convert h1.add h2 using 1; push_cast; ring
  let ψ : ℝ → ℝ := w ∘ γ - q
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ ((fderiv ℝ w (γ t) - fderiv ℝ w z) (x - z) - ν * t * (p (x - z)) ^ 2) t := by
    intro t ht
    have hwγ : HasDerivAt (w ∘ γ) (fderiv ℝ w (γ t) (x - z)) t :=
      (hdiff (γ t) (hmaps ht)).hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
    have hd : HasDerivAt ψ (fderiv ℝ w (γ t) (x - z) -
        (fderiv ℝ w z (x - z) + ν * t * (p (x - z)) ^ 2)) t := hwγ.sub (hq t)
    have hval : fderiv ℝ w (γ t) (x - z) - (fderiv ℝ w z (x - z) + ν * t * (p (x - z)) ^ 2) =
        (fderiv ℝ w (γ t) - fderiv ℝ w z) (x - z) - ν * t * (p (x - z)) ^ 2 := by
      rw [FunLike.coe_sub, Pi.sub_apply]; ring
    exact hval ▸ hd
  have hmono_ψ : MonotoneOn ψ (Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hψ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hψ t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht
        have hsub : γ t - z = t • (x - z) := by
          simp only [γ, AffineMap.lineMap_apply_module]; module
        have hm := hmono (γ t) (hmaps (Ioo_subset_Icc_self ht)) z hz
        rw [hsub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg ht.1.le, mul_pow, map_smul,
          smul_eq_mul] at hm
        have ht_pos : 0 < t := ht.1; nlinarith
  have h01 := hmono_ψ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [ψ, Pi.sub_apply, Function.comp_apply, q, γ, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, bregmanDivergence_def] at h01 ⊢
  linarith
/-- Nonnegativity of `bregmanDivergence w x z` on `𝒮`. -/
theorem IsDistanceGeneratingFun.bregmanDivergence_nonneg {𝒮 : Set E} {p : Seminorm ℝ E} {ν : ℝ}
    {w : E → ℝ} (hw : IsDistanceGeneratingFun 𝒮 p ν w) {x z : E} (hx : x ∈ 𝒮) (hz : z ∈ 𝒮) :
    0 ≤ bregmanDivergence w x z :=
  le_trans (by have := hw.2.1; positivity) (hw.bregmanDivergence_ge hx hz)
/-- Every distance generating function on `𝒮` with modulus `ν > 0` is convex on `𝒮`. -/
theorem IsDistanceGeneratingFun.convexOn {𝒮 : Set E} {p : Seminorm ℝ E} {ν : ℝ}
    {w : E → ℝ} (hw : IsDistanceGeneratingFun 𝒮 p ν w) :
    ConvexOn ℝ 𝒮 w := by
  refine ⟨hw.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hz : z ∈ 𝒮 := hw.1 hx hy ha hb hab
  have hxz : 0 ≤ w x - w z - fderiv ℝ w z (x - z) := by
    simpa [bregmanDivergence_def] using hw.bregmanDivergence_nonneg hx hz
  have hyz : 0 ≤ w y - w z - fderiv ℝ w z (y - z) := by
    simpa [bregmanDivergence_def] using hw.bregmanDivergence_nonneg hy hz
  have hlin : a • (x - z) + b • (y - z) = 0 := by
    dsimp only [z]
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
  have hmap : a * fderiv ℝ w z (x - z) + b * fderiv ℝ w z (y - z) = 0 := by
    have h0 : fderiv ℝ w z (a • (x - z) + b • (y - z)) = 0 := by rw [hlin, map_zero]
    simpa [map_add, map_smul, smul_eq_mul] using h0
  have hsum := add_nonneg (mul_nonneg ha hxz) (mul_nonneg hb hyz)
  have hwz : (a + b) * w z = w z := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  linarith
/-- Quadratic upper bound `D_w(x, z) ≤ (C / 2) * (p (x - z)) ^ 2` with `C > 0` on `𝒮`. -/
def IsBregmanQuadBounded (𝒮 : Set E) (p : Seminorm ℝ E) (C : ℝ) (w : E → ℝ) : Prop :=
  0 < C ∧ ∀ x ∈ 𝒮, ∀ z ∈ 𝒮, bregmanDivergence w x z ≤ (C / 2) * (p (x - z)) ^ 2
/-- Defining formula of `IsBregmanQuadBounded`. -/
theorem isBregmanQuadBounded_def (𝒮 : Set E) (p : Seminorm ℝ E) (C : ℝ) (w : E → ℝ) :
    IsBregmanQuadBounded 𝒮 p C w ↔
      0 < C ∧ ∀ x ∈ 𝒮, ∀ z ∈ 𝒮, bregmanDivergence w x z ≤ (C / 2) * (p (x - z)) ^ 2 := Iff.rfl
/-- Compatibility `1 ≤ C` when `w` is a modulus-`1` DGF and `C`-quadratically bounded on a set `𝒮`
containing two distinct points. -/
theorem one_le_of_isDistanceGeneratingFun_of_isBregmanQuadBounded {𝒮 : Set E} {p : Seminorm ℝ E}
    {C : ℝ} {w : E → ℝ} (hw : IsDistanceGeneratingFun 𝒮 p 1 w) (hC : IsBregmanQuadBounded 𝒮 p C w)
    (hp : IsDefiniteSeminorm p) (hne : ∃ x ∈ 𝒮, ∃ z ∈ 𝒮, x ≠ z) : 1 ≤ C := by
  obtain ⟨x, hx, z, hz, hxz⟩ := hne
  have hsq : 0 < (p (x - z)) ^ 2 := sq_pos_of_pos (pos_of_ne_zero hp (sub_ne_zero.2 hxz))
  nlinarith [(hw.bregmanDivergence_ge hx hz).trans (hC.2 x hx z hz)]
end DistanceGeneratingFun

section GradientDistanceGeneratingFun
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- On a real Hilbert space, `IsDistanceGeneratingFun` is equivalent to continuity and `ν`-strong
monotonicity of `gradient w` on `𝒮`. -/
theorem isDistanceGeneratingFun_iff_gradient {𝒮 : Set E} {p : Seminorm ℝ E} {ν : ℝ} {w : E → ℝ} :
    IsDistanceGeneratingFun 𝒮 p ν w ↔
      Convex ℝ 𝒮 ∧ 0 < ν ∧ (∀ x ∈ 𝒮, DifferentiableAt ℝ w x) ∧ ContinuousOn (gradient w) 𝒮 ∧
        ∀ x ∈ 𝒮, ∀ z ∈ 𝒮, ν * (p (x - z)) ^ 2 ≤ ⟪x - z, gradient w x - gradient w z⟫_ℝ := by
  rw [isDistanceGeneratingFun_def]
  have hcont : ContinuousOn (fderiv ℝ w) 𝒮 ↔ ContinuousOn (gradient w) 𝒮 :=
    ⟨fun hf ↦ (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn hf, fun hg ↦ by
      rw [← toDual_comp_gradient]
      exact (InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn hg⟩
  have hinner : ∀ x z : E,
      (fderiv ℝ w x - fderiv ℝ w z) (x - z) = ⟪x - z, gradient w x - gradient w z⟫_ℝ := fun x z ↦ by
    rw [FunLike.coe_sub, Pi.sub_apply, ← toDual_gradient, ← toDual_gradient,
      InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      ← inner_sub_left, real_inner_comm]
  simp only [hcont, hinner]
end GradientDistanceGeneratingFun

section HalfNormSq
/-- Canonical Euclidean distance generating function `x ↦ (1 / 2) * ‖x‖ ^ 2`. -/
def halfNormSq {E : Type*} [NormedAddCommGroup E] (x : E) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2
/-- Defining formula of `halfNormSq`. -/
theorem halfNormSq_def {E : Type*} [NormedAddCommGroup E] (x : E) :
    halfNormSq x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Fréchet derivative of `halfNormSq` at `z : E`. -/
theorem hasFDerivAt_halfNormSq (z : E) : HasFDerivAt halfNormSq (innerSL ℝ z) z := by
  have h := ((hasFDerivAt_id z).norm_sq).const_mul (1 / 2 : ℝ)
  refine h.congr_fderiv ?_
  ext v; simp [innerSL_apply_apply]
/-- Global Fréchet differentiability of `halfNormSq`. -/
theorem differentiable_halfNormSq : Differentiable ℝ (halfNormSq : E → ℝ) := fun z ↦
  (hasFDerivAt_halfNormSq z).differentiableAt
/-- On a real Hilbert space, `gradient halfNormSq x = x`. -/
@[simp, grind =]
theorem gradient_halfNormSq [CompleteSpace E] (x : E) : gradient halfNormSq x = x :=
  (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_halfNormSq x)).gradient
/-- The Bregman divergence of `halfNormSq` is `(1 / 2) * ‖x - z‖ ^ 2`. -/
@[simp, grind =]
theorem bregmanDivergence_halfNormSq (x z : E) :
    bregmanDivergence halfNormSq x z = (1 / 2 : ℝ) * ‖x - z‖ ^ 2 := by
  rw [bregmanDivergence_eq_of_hasFDerivAt (hasFDerivAt_halfNormSq z), halfNormSq_def,
    halfNormSq_def, innerSL_apply_apply, inner_sub_right, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm]
  ring
/-- On any convex set `𝒮`, `halfNormSq` is a modulus-`1` distance generating function. -/
theorem isDistanceGeneratingFun_halfNormSq {𝒮 : Set E} (h𝒮 : Convex ℝ 𝒮) :
    IsDistanceGeneratingFun 𝒮 (normSeminorm ℝ E) 1 halfNormSq := by
  have hfderiv : fderiv ℝ (halfNormSq : E → ℝ) = innerSL ℝ :=
    funext fun z ↦ (hasFDerivAt_halfNormSq z).fderiv
  refine ⟨h𝒮, zero_lt_one, fun z _ ↦ differentiable_halfNormSq z, ?_, fun x _ z _ ↦ ?_⟩
  · rw [hfderiv]; exact (innerSL ℝ).continuous.continuousOn
  · rw [hfderiv, FunLike.coe_sub, Pi.sub_apply, innerSL_apply_apply, innerSL_apply_apply,
      ← inner_sub_left, real_inner_self_eq_norm_sq]; simp
/-- `halfNormSq` satisfies `IsBregmanQuadBounded 𝒮 (normSeminorm ℝ E) 1 halfNormSq`. -/
theorem isBregmanQuadBounded_halfNormSq (𝒮 : Set E) :
    IsBregmanQuadBounded 𝒮 (normSeminorm ℝ E) 1 halfNormSq :=
  ⟨zero_lt_one, fun _ _ _ _ ↦ by simp⟩
end HalfNormSq

section BlockPotential
variable {S : Type*} [Fintype S] {Y : S → Type*}
/-- Block-separable scalar potential `w_Y(y) = ∑ s, w s (y s)` on `PiLp 2 Y`. -/
def piSumPotential (w : ∀ s, Y s → ℝ) (y : PiLp 2 Y) : ℝ := ∑ s, w s (y s)
/-- Defining formula of `piSumPotential`. -/
theorem piSumPotential_def (w : ∀ s, Y s → ℝ) (y : PiLp 2 Y) :
    piSumPotential w y = ∑ s, w s (y s) := rfl
@[simp, grind =]
theorem piSumPotential_apply (w : ∀ s, Y s → ℝ) (y : PiLp 2 Y) :
    piSumPotential w y = ∑ s, w s (y s) := rfl

section NormedBlockPotential
variable [∀ s, NormedAddCommGroup (Y s)] [∀ s, NormedSpace ℝ (Y s)]
private lemma hasFDerivAt_piSumPotential {w : ∀ s, Y s → ℝ} {z : PiLp 2 Y}
    (hw : ∀ s, DifferentiableAt ℝ (w s) (z s)) :
    HasFDerivAt (piSumPotential w)
      (∑ s, (fderiv ℝ (w s) (z s)).comp (PiLp.proj (𝕜 := ℝ) 2 Y s)) z :=
  (HasFDerivAt.sum fun s (_ : s ∈ Finset.univ) ↦
    (hw s).hasFDerivAt.comp z (PiLp.proj (𝕜 := ℝ) 2 Y s).hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [piSumPotential])
/-- Block additivity `D_{piSumPotential w}(y, z) = ∑ s, D_{w s}(y s, z s)`. -/
theorem bregmanDivergence_piSumPotential {w : ∀ s, Y s → ℝ} {z : PiLp 2 Y}
    (hw : ∀ s, DifferentiableAt ℝ (w s) (z s)) (y : PiLp 2 Y) :
    bregmanDivergence (piSumPotential w) y z = ∑ s, bregmanDivergence (w s) (y s) (z s) := by
  rw [bregmanDivergence_eq_of_hasFDerivAt (hasFDerivAt_piSumPotential hw), piSumPotential_apply,
    piSumPotential_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, PiLp.sub_apply, bregmanDivergence_def,
    Finset.sum_sub_distrib]
/-- `piSumPotential w` is a modulus-`1` distance generating function on `{y | ∀ s, y s ∈ 𝒴 s}`. -/
theorem isDistanceGeneratingFun_piSumPotential {𝒴 : ∀ s, Set (Y s)} {w : ∀ s, Y s → ℝ}
    (hw : ∀ s, IsDistanceGeneratingFun (𝒴 s) (normSeminorm ℝ (Y s)) 1 (w s)) :
    IsDistanceGeneratingFun {y : PiLp 2 Y | ∀ s, y s ∈ 𝒴 s} (normSeminorm ℝ (PiLp 2 Y)) 1
      (piSumPotential w) := by
  set 𝒮 : Set (PiLp 2 Y) := {y : PiLp 2 Y | ∀ s, y s ∈ 𝒴 s}
  have h𝒮_conv : Convex ℝ 𝒮 := fun y₁ hy₁ y₂ hy₂ a b ha hb hab s ↦
    (hw s).1 (hy₁ s) (hy₂ s) ha hb hab
  have hfderiv_eq : ∀ y ∈ 𝒮, fderiv ℝ (piSumPotential w) y =
      ∑ s, (fderiv ℝ (w s) (y s)).comp (PiLp.proj (𝕜 := ℝ) 2 Y s) := fun y hy ↦
    (hasFDerivAt_piSumPotential fun s ↦ (hw s).2.2.1 (y s) (hy s)).fderiv
  refine ⟨h𝒮_conv, zero_lt_one, fun y hy ↦
    (hasFDerivAt_piSumPotential fun s ↦ (hw s).2.2.1 (y s) (hy s)).differentiableAt, ?_,
    fun y hy z hz ↦ ?_⟩
  · have hsum_cont : ContinuousOn
        (∑ s : S, fun y : PiLp 2 Y ↦ (fderiv ℝ (w s) (y s)).comp (PiLp.proj (𝕜 := ℝ) 2 Y s)) 𝒮 :=
      Finset.sum_induction _ (fun g ↦ ContinuousOn g 𝒮) (fun _ _ ↦ ContinuousOn.add)
        continuousOn_const fun s _ ↦ by
          let L := (ContinuousLinearMap.compL ℝ (PiLp 2 Y) (Y s) ℝ).flip (PiLp.proj (𝕜 := ℝ) 2 Y s)
          exact L.continuous.comp_continuousOn <|
            (hw s).2.2.2.1.comp (PiLp.proj (𝕜 := ℝ) 2 Y s).continuous.continuousOn fun y hy ↦ hy s
    exact hsum_cont.congr fun y hy ↦ by rw [hfderiv_eq y hy, Finset.sum_apply]
  · rw [hfderiv_eq y hy, hfderiv_eq z hz, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum,
      FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
    have hnorm : (normSeminorm ℝ (PiLp 2 Y) (y - z)) ^ 2 = ∑ s, ‖y s - z s‖ ^ 2 := by
      simpa using PiLp.norm_sq_eq_of_L2 Y (y - z)
    rw [one_mul, hnorm]
    exact Finset.sum_le_sum fun s _ ↦ by
      simpa [FunLike.coe_sub, Pi.sub_apply] using (hw s).2.2.2.2 (y s) (hy s) (z s) (hz s)
end NormedBlockPotential
end BlockPotential

end Papers.arxiv_2506_15387
