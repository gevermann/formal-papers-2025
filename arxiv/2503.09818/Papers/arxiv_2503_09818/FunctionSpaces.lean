module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import PaperLib.Analysis.Wave.SphericalMean
public import Papers.arxiv_2503_09818.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Weighted Banach Spaces, Zero-Mean Subspaces, and Contraction Domain

This module constructs the weighted Banach spaces `Y` (`WeightedC0Space N p`) and `X`
(`WeightedC1ZeroSpace N p`) on the punctured unit ball `B_1 \ {0}` in `EuclideanSpace ℝ (Fin N)`,
the `L¹`-normed product space `X × X` (`CoupledC1Space N p`) and its closed contraction ball
`ℱ_R` (`contractionBall N p R`), the closed zero-spherical-mean subspaces `Y_1`
(`zeroMeanC0Subspace N p`) and `X_1` (`zeroMeanC1Subspace N p`), the continuous linear
radial-mean decomposition `f = f_0 + f_1` on `Y`, the radial integration bound controlling
weighted `C⁰` norms by weighted gradient norms under zero boundary values on `∂B_1`, and the
extended-radius weighted `C¹` predicate `isWeightedC1ZeroOn` used in kernel uniqueness arguments.

## Main declarations

- `Papers.arxiv_2503_09818.WeightedC0Space`: weighted Banach space `Y` on `puncturedBall N 1`
  with norm `sup_{x ∈ B_1 \ {0}} ‖x‖ ^ (σ + 2) * |f x|` and constructor
  `WeightedC0Space.ofContinuousOn`.
- `Papers.arxiv_2503_09818.WeightedC1ZeroSpace`: weighted Banach space `X` on
  `puncturedBall N 1` with zero boundary trace on `Metric.sphere 0 1`, norm
  `sup_{x ∈ B_1 \ {0}} (‖x‖ ^ σ * |φ x| + ‖x‖ ^ (σ + 1) * ‖∇ φ x‖)`, and constructor
  `WeightedC1ZeroSpace.ofBoundaryZero`.
- `Papers.arxiv_2503_09818.weighted_abs_le_of_weighted_grad_le`,
  `Papers.arxiv_2503_09818.WeightedC1ZeroSpace.norm_le_of_weighted_grad_le`: radial integration
  bounds controlling weighted values from weighted gradients for `1 < p < 2`.
- `Papers.arxiv_2503_09818.CoupledC1Space`, `Papers.arxiv_2503_09818.contractionBall`:
  `L¹` product space `X × X` and complete closed ball `ℱ_R`.
- `Papers.arxiv_2503_09818.hasZeroSphericalMeanOn`,
  `Papers.arxiv_2503_09818.zeroMeanC0Subspace`,
  `Papers.arxiv_2503_09818.zeroMeanC1Subspace`,
  `Papers.arxiv_2503_09818.radialMeanC0`, `Papers.arxiv_2503_09818.zeroMeanPartC0`:
  zero-spherical-mean subspaces `Y_1`, `X_1` and bounded spherical-mean decomposition on `Y`.
- `Papers.arxiv_2503_09818.isWeightedC1ZeroOn`,
  `Papers.arxiv_2503_09818.isWeightedC1ZeroOn_one_of_mem`: extended-radius weighted `C¹`
  zero-boundary predicate on `puncturedDomain N R`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{closed subspace}`, `\label{zero average}`:
  `Papers.arxiv_2503_09818.zeroMeanC0Subspace`,
  `Papers.arxiv_2503_09818.zeroMeanC1Subspace`,
  `Papers.arxiv_2503_09818.mem_zeroMeanC1Subspace_iff_hasZeroSphericalMeanOn`,
  `Papers.arxiv_2503_09818.isClosed_zeroMeanC0Subspace`,
  `Papers.arxiv_2503_09818.isClosed_zeroMeanC1Subspace`.
- `\label{integrated estimatw}`, `\label{integration conclusion}`:
  `Papers.arxiv_2503_09818.weighted_abs_le_of_weighted_grad_le`,
  `Papers.arxiv_2503_09818.WeightedC1ZeroSpace.norm_le_of_weighted_grad_le`.
- `\label{f_0 estimate}`, `\label{f_1 estimate}`:
  `Papers.arxiv_2503_09818.radialMeanC0`, `Papers.arxiv_2503_09818.zeroMeanPartC0`,
  `Papers.arxiv_2503_09818.eq_radialMeanC0_add_zeroMeanPartC0`,
  `Papers.arxiv_2503_09818.norm_radialMeanC0_le`,
  `Papers.arxiv_2503_09818.norm_zeroMeanPartC0_le`.
- `\label{metric of space}`:
  `Papers.arxiv_2503_09818.CoupledC1Space`,
  `Papers.arxiv_2503_09818.norm_coupledC1Space`,
  `Papers.arxiv_2503_09818.contractionBall`,
  `Papers.arxiv_2503_09818.isClosed_contractionBall`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2503_09818

private lemma min_rpow_one_pos {δ : ℝ} (hδ : 0 < δ) (α : ℝ) : 0 < min (δ ^ α) 1 :=
  lt_min (Real.rpow_pos_of_pos hδ α) zero_lt_one

private lemma min_rpow_one_le {δ r : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (hr1 : r ≤ 1) (α : ℝ) :
    min (δ ^ α) 1 ≤ r ^ α := by
  rcases le_total 0 α with hα | hα
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow hδ.le hδr hα)
  · exact (min_le_right _ _).trans
      (by simpa using Real.rpow_le_rpow_of_nonpos (hδ.trans_le hδr) hr1 hα)

private lemma tendstoUniformlyOn_shell_of_weighted_tail {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → EuclideanSpace ℝ (Fin N) → E} {g : EuclideanSpace ℝ (Fin N) → E}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS : S ⊆ puncturedClosedBall N 1) {α : ℝ}
    (htail : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ S, ‖x‖ ^ α * ‖g x - u n x‖ ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    TendstoUniformlyOn u g atTop (S ∩ {x | δ < ‖x‖}) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hc := min_rpow_one_pos hδ α
  obtain ⟨N₀, hN₀⟩ := htail (ε / 2 * min (δ ^ α) 1) (by positivity)
  refine eventually_atTop.mpr ⟨N₀, fun n hn x hxS ↦ ?_⟩
  have hw := min_rpow_one_le hδ hxS.2.le (mem_puncturedClosedBall_iff.mp (hS hxS.1)).1 α
  have hmul := (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans (hN₀ n hn x hxS.1)
  rw [dist_eq_norm]
  exact (le_of_mul_le_mul_left (by simpa [mul_comm] using hmul) hc).trans_lt (half_lt_self hε)

private lemma continuousOn_of_weighted_tail {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → EuclideanSpace ℝ (Fin N) → E} {g : EuclideanSpace ℝ (Fin N) → E}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS : S ⊆ puncturedClosedBall N 1) {α : ℝ}
    (hcont : ∀ n, ContinuousOn (u n) S)
    (htail : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ S, ‖x‖ ^ α * ‖g x - u n x‖ ≤ ε) :
    ContinuousOn g S := fun x₀ hx₀ ↦ by
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr (mem_puncturedClosedBall_iff.mp (hS hx₀)).2
  have hunif := tendstoUniformlyOn_shell_of_weighted_tail hS htail (half_pos hx₀_pos)
  have hcontS := hunif.continuousOn
    (Frequently.of_forall fun n ↦ (hcont n).mono inter_subset_left)
  exact (continuousWithinAt_inter
    ((isOpen_lt continuous_const continuous_norm).mem_nhds (half_lt_self hx₀_pos))).mp
    (hcontS x₀ ⟨hx₀, half_lt_self hx₀_pos⟩)

/-! ### 1. Weighted $C^0$ Banach Space $Y$ (`WeightedC0Space`) -/

/-- The weighted continuous Banach space `Y` on `puncturedBall N 1` in `EuclideanSpace ℝ (Fin N)`
with exponent parameter `p`, extended by `0` outside `puncturedBall N 1` and bounded with weight
`‖x‖ ^ (sigmaParam p + 2)`. -/
structure WeightedC0Space (N : ℕ) (p : ℝ) where
  /-- Underlying function on `EuclideanSpace ℝ (Fin N)`, vanishing outside `puncturedBall N 1`. -/
  toFun : EuclideanSpace ℝ (Fin N) → ℝ
  /-- Continuity on `puncturedBall N 1`. -/
  continuousOn_puncturedBall : ContinuousOn toFun (puncturedBall N 1)
  /-- Zero extension outside `puncturedBall N 1`. -/
  zero_outside : ∀ x ∉ puncturedBall N 1, toFun x = 0
  /-- Existence of a uniform bound for `‖x‖ ^ (sigmaParam p + 2) * |toFun x|` on `B_1 \ {0}`. -/
  bdd_weighted : ∃ C ≥ 0, ∀ x ∈ puncturedBall N 1, ‖x‖ ^ (sigmaParam p + 2) * |toFun x| ≤ C

namespace WeightedC0Space

variable {N : ℕ} {p : ℝ}

/-- Coercion of `WeightedC0Space N p` to functions `EuclideanSpace ℝ (Fin N) → ℝ`. -/
instance instFunLike : FunLike (WeightedC0Space N p) (EuclideanSpace ℝ (Fin N)) ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : WeightedC0Space N p) : f.toFun = f := by rfl
@[simp] theorem mk_apply (f : EuclideanSpace ℝ (Fin N) → ℝ) (hc hz hb) (x) :
    (⟨f, hc, hz, hb⟩ : WeightedC0Space N p) x = f x := by rfl

/-- Function extensionality on `WeightedC0Space N p`. -/
@[ext] theorem ext {f g : WeightedC0Space N p} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

private lemma zero_outside' (f : WeightedC0Space N p) {x} (hx : x ∉ puncturedBall N 1) : f x = 0 :=
  f.zero_outside x hx

private lemma continuousOn' (f : WeightedC0Space N p) : ContinuousOn f (puncturedBall N 1) :=
  f.continuousOn_puncturedBall

/-- Elements of `WeightedC0Space N p` are determined by their values on `puncturedBall N 1`. -/
theorem ext_puncturedBall {f g : WeightedC0Space N p}
    (h : ∀ x ∈ puncturedBall N 1, f x = g x) : f = g := by
  ext x; by_cases hx : x ∈ puncturedBall N 1
  · exact h x hx
  · exact (f.zero_outside' hx).trans (g.zero_outside' hx).symm

/-- Every `f : WeightedC0Space N p` is locally integrable on `puncturedBallOpens N 1`. -/
theorem locallyIntegrableOn_puncturedBall (f : WeightedC0Space N p) :
    LocallyIntegrableOn f (puncturedBallOpens N 1) volume := by
  rw [coe_puncturedBallOpens]
  exact f.continuousOn'.locallyIntegrableOn (isOpen_puncturedBall N 1).measurableSet

/-- Zero element of `WeightedC0Space N p`. -/
noncomputable instance instZero : Zero (WeightedC0Space N p) where
  zero := ⟨0, by exact continuousOn_const, by intro _ _; rfl, by exact ⟨0, le_rfl, by simp⟩⟩

@[simp, grind =] theorem coe_zero : ((0 : WeightedC0Space N p) : _ → ℝ) = 0 := by rfl
@[simp, grind =] theorem zero_apply (x) : (0 : WeightedC0Space N p) x = 0 := by rfl

/-- Pointwise addition on `WeightedC0Space N p`. -/
noncomputable instance instAdd : Add (WeightedC0Space N p) where
  add f g := ⟨(f : _ → ℝ) + g, by exact f.continuousOn'.add g.continuousOn',
    by intro x hx; simp [f.zero_outside' hx, g.zero_outside' hx], by
      obtain ⟨Cf, hCf0, hCf⟩ := f.bdd_weighted; obtain ⟨Cg, hCg0, hCg⟩ := g.bdd_weighted
      refine ⟨Cf + Cg, add_nonneg hCf0 hCg0, fun x hx ↦ ?_⟩
      calc ‖x‖ ^ (sigmaParam p + 2) * |f x + g x|
          ≤ ‖x‖ ^ (sigmaParam p + 2) * (|f x| + |g x|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg (norm_nonneg x) _)
        _ ≤ Cf + Cg := by rw [mul_add]; exact add_le_add (hCf x hx) (hCg x hx)⟩

@[simp, grind =] theorem coe_add (f g : WeightedC0Space N p) : (↑(f + g) : _ → ℝ) = f + g := by rfl
@[simp, grind =] theorem add_apply (f g : WeightedC0Space N p) (x) : (f + g) x = f x + g x := by rfl

/-- Pointwise negation on `WeightedC0Space N p`. -/
noncomputable instance instNeg : Neg (WeightedC0Space N p) where
  neg f := ⟨-(f : _ → ℝ), by exact f.continuousOn'.neg,
    by intro x hx; simp [f.zero_outside' hx], by
      obtain ⟨Cf, hCf0, hCf⟩ := f.bdd_weighted
      exact ⟨Cf, hCf0, fun x hx ↦ by simpa using (show _ ≤ Cf from hCf x hx)⟩⟩

@[simp, grind =] theorem coe_neg (f : WeightedC0Space N p) : (↑(-f) : _ → ℝ) = -f := by rfl
@[simp, grind =] theorem neg_apply (f : WeightedC0Space N p) (x) : (-f) x = -f x := by rfl

/-- Pointwise subtraction on `WeightedC0Space N p`. -/
noncomputable instance instSub : Sub (WeightedC0Space N p) where
  sub f g := ⟨(f : _ → ℝ) - g, by exact f.continuousOn'.sub g.continuousOn',
    by intro x hx; simp [f.zero_outside' hx, g.zero_outside' hx], by
      obtain ⟨C, hC0, hC⟩ := (f + -g).bdd_weighted
      exact ⟨C, hC0, fun x hx ↦ by
        simpa [sub_eq_add_neg] using (show ‖x‖ ^ (sigmaParam p + 2) * |(f + -g) x| ≤ C from
          hC x hx)⟩⟩

@[simp, grind =] theorem coe_sub (f g : WeightedC0Space N p) : (↑(f - g) : _ → ℝ) = f - g := by rfl
@[simp, grind =] theorem sub_apply (f g : WeightedC0Space N p) (x) : (f - g) x = f x - g x := by rfl

/-- Pointwise real scalar multiplication on `WeightedC0Space N p`. -/
noncomputable instance instSMulReal : SMul ℝ (WeightedC0Space N p) where
  smul c f := ⟨c • (f : _ → ℝ), by exact f.continuousOn'.const_smul c,
    by intro x hx; simp [f.zero_outside' hx], by
      obtain ⟨Cf, hCf0, hCf⟩ := f.bdd_weighted
      refine ⟨|c| * Cf, mul_nonneg (abs_nonneg c) hCf0, fun x hx ↦ ?_⟩
      simpa [abs_mul, mul_left_comm] using
        mul_le_mul_of_nonneg_left (show ‖x‖ ^ (sigmaParam p + 2) * |f x| ≤ Cf from hCf x hx)
          (abs_nonneg c)⟩

@[simp, grind =] theorem coe_smul (c : ℝ) (f : WeightedC0Space N p) :
    (↑(c • f) : _ → ℝ) = c • f := by rfl
@[simp, grind =] theorem smul_apply (c : ℝ) (f : WeightedC0Space N p) (x) :
    (c • f) x = c * f x := by rfl

/-- Additive commutative group structure on `WeightedC0Space N p`. -/
noncomputable instance instAddCommGroup : AddCommGroup (WeightedC0Space N p) where
  add_assoc _ _ _ := by ext; simp; ring
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  neg_add_cancel _ := by ext; simp
  add_comm _ _ := by ext; simp; ring
  sub_eq_add_neg _ _ := by ext; simp; ring
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector space structure on `WeightedC0Space N p`. -/
noncomputable instance instModuleReal : Module ℝ (WeightedC0Space N p) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp; ring
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp; ring
  add_smul _ _ _ := by ext; simp; ring
  zero_smul _ := by ext; simp

/-- Weighted supremum norm on `WeightedC0Space N p`. -/
noncomputable instance instNorm : Norm (WeightedC0Space N p) where
  norm f := sSup ({0} ∪
    (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ (sigmaParam p + 2) * |f x|) '' puncturedBall N 1)

/-- Definitional expansion of the norm on `WeightedC0Space N p`. -/
theorem norm_def (f : WeightedC0Space N p) :
    ‖f‖ = sSup ({0} ∪
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ (sigmaParam p + 2) * |f x|) '' puncturedBall N 1) :=
  by rfl

private lemma bddAbove_normSet (f : WeightedC0Space N p) :
    BddAbove ({0} ∪ (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ (sigmaParam p + 2) * |f x|) ''
      puncturedBall N 1) := by
  obtain ⟨C, hC0, hC⟩ := f.bdd_weighted
  exact ⟨C, by rintro y (rfl | ⟨x, hx, rfl⟩); exacts [hC0, hC x hx]⟩

private lemma norm_nonneg_aux (f : WeightedC0Space N p) : 0 ≤ ‖f‖ :=
  le_csSup (bddAbove_normSet f) (Set.mem_union_left _ rfl)

/-- Pointwise weighted bound `‖x‖ ^ (sigmaParam p + 2) * |f x| ≤ ‖f‖` on `puncturedBall N 1`. -/
theorem le_norm_of_mem_puncturedBall (f : WeightedC0Space N p) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N 1) : ‖x‖ ^ (sigmaParam p + 2) * |f x| ≤ ‖f‖ :=
  le_csSup (bddAbove_normSet f) (Set.mem_union_right _ ⟨x, hx, rfl⟩)

/-- Pointwise unweighted bound `|f x| ≤ ‖f‖ / ‖x‖ ^ (sigmaParam p + 2)` on `puncturedBall N 1`. -/
theorem abs_apply_le_of_mem_puncturedBall (f : WeightedC0Space N p) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N 1) : |f x| ≤ ‖f‖ / ‖x‖ ^ (sigmaParam p + 2) :=
  (le_div_iff₀' (Real.rpow_pos_of_pos (norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx).2) _)).mpr
    (le_norm_of_mem_puncturedBall f hx)

/-- Characterization of `‖f‖ ≤ C` for `0 ≤ C` by pointwise bounds on `puncturedBall N 1`. -/
theorem norm_le_iff {f : WeightedC0Space N p} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x ∈ puncturedBall N 1, ‖x‖ ^ (sigmaParam p + 2) * |f x| ≤ C :=
  ⟨fun h x hx ↦ (le_norm_of_mem_puncturedBall f hx).trans h, fun h ↦
    csSup_le ⟨0, Set.mem_union_left _ rfl⟩ <| by
      rintro y (rfl | ⟨x, hx, rfl⟩); exacts [hC, h x hx]⟩

private lemma norm_neg_eq (f : WeightedC0Space N p) : ‖-f‖ = ‖f‖ :=
  le_antisymm ((norm_le_iff (norm_nonneg_aux f)).mpr fun x hx ↦ by
      simpa using le_norm_of_mem_puncturedBall f hx)
    ((norm_le_iff (norm_nonneg_aux (-f))).mpr fun x hx ↦ by
      simpa using le_norm_of_mem_puncturedBall (-f) hx)

private lemma norm_add_le_aux (f g : WeightedC0Space N p) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ :=
  (norm_le_iff (add_nonneg (norm_nonneg_aux f) (norm_nonneg_aux g))).mpr fun x hx ↦ by
    calc ‖x‖ ^ (sigmaParam p + 2) * |f x + g x|
        ≤ ‖x‖ ^ (sigmaParam p + 2) * (|f x| + |g x|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg (norm_nonneg x) _)
      _ ≤ ‖f‖ + ‖g‖ := by
          rw [mul_add]
          exact add_le_add (le_norm_of_mem_puncturedBall f hx) (le_norm_of_mem_puncturedBall g hx)

private lemma eq_zero_of_norm_eq_zero {f : WeightedC0Space N p} (h : ‖f‖ = 0) : f = 0 :=
  ext_puncturedBall fun x hx ↦ by
    have hle := (norm_le_iff le_rfl).mp h.le x hx
    have hpos : 0 < ‖x‖ ^ (sigmaParam p + 2) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx).2) _
    exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hpos) (abs_nonneg _))

/-- Normed additive commutative group structure on `WeightedC0Space N p`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedC0Space N p) where
  dist f g := ‖-f + g‖
  dist_self f := by
    rw [neg_add_cancel]
    exact le_antisymm ((norm_le_iff le_rfl).mpr fun _ _ ↦ by simp) (norm_nonneg_aux 0)
  dist_comm f g := by rw [← norm_neg_eq (-f + g)]; exact congrArg Norm.norm (by abel)
  dist_triangle f g h := by
    have hsum : (-f + g) + (-g + h) = -f + h := by abel
    simpa only [hsum] using norm_add_le_aux (-f + g) (-g + h)
  eq_of_dist_eq_zero h := by exact neg_add_eq_zero.mp (eq_zero_of_norm_eq_zero h)
  dist_eq _ _ := by rfl

/-- Nonnegativity of the norm on `WeightedC0Space N p`. -/
protected theorem norm_nonneg (f : WeightedC0Space N p) : 0 ≤ ‖f‖ := norm_nonneg_aux f

/-- Normed real vector space structure on `WeightedC0Space N p`. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ (WeightedC0Space N p) where
  norm_smul_le c f := by
    rw [Real.norm_eq_abs]
    refine (norm_le_iff (mul_nonneg (abs_nonneg c) (norm_nonneg f))).mpr fun x hx ↦ ?_
    simpa [abs_mul, mul_left_comm] using
      mul_le_mul_of_nonneg_left (le_norm_of_mem_puncturedBall f hx) (abs_nonneg c)

/-- Completeness of `WeightedC0Space N p`. -/
noncomputable instance instCompleteSpace : CompleteSpace (WeightedC0Space N p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ x : EuclideanSpace ℝ (Fin N), CauchySeq (fun n ↦ u n x) := fun x ↦ by
    by_cases hx : x ∈ puncturedBall N 1
    · rw [Metric.cauchySeq_iff]; intro ε hε
      have hw : 0 < ‖x‖ ^ (sigmaParam p + 2) :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx).2) _
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu (ε * ‖x‖ ^ (sigmaParam p + 2)) (mul_pos hε hw)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq, ← sub_apply]
      exact (abs_apply_le_of_mem_puncturedBall (u m - u n) hx).trans_lt
        ((div_lt_div_of_pos_right (by simpa [dist_eq_norm] using hN₀ m hm n hn) hw).trans_eq
          (mul_div_cancel_right₀ ε hw.ne'))
    · simpa only [funext fun n ↦ (u n).zero_outside' hx] using cauchySeq_const (0 : ℝ)
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hpt x)
  have htail : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ puncturedBall N 1,
      ‖x‖ ^ (sigmaParam p + 2) * |g x - u n x| ≤ ε := fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    refine ⟨N₀, fun n hn x hx ↦ le_of_tendsto ((((hg x).sub tendsto_const_nhds).abs).const_mul _)
      (eventually_atTop.mpr ⟨N₀, fun m hm ↦ ?_⟩)⟩
    exact (le_norm_of_mem_puncturedBall (u m - u n) hx).trans
      ((dist_eq_norm (u m) (u n)).symm ▸ (hN₀ m hm n hn).le.trans (half_le_self hε.le))
  have hg_zero : ∀ x ∉ puncturedBall N 1, g x = 0 := fun x hx ↦
    tendsto_nhds_unique (hg x)
      ((tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)).congr fun n ↦ ((u n).zero_outside' hx).symm)
  have hg_cont : ContinuousOn g (puncturedBall N 1) :=
    continuousOn_of_weighted_tail (puncturedBall_subset_puncturedClosedBall N 1)
      (fun n ↦ (u n).continuousOn') fun ε hε ↦ by simpa only [Real.norm_eq_abs] using htail ε hε
  have hg_bdd : ∃ C ≥ 0, ∀ x ∈ puncturedBall N 1, ‖x‖ ^ (sigmaParam p + 2) * |g x| ≤ C := by
    obtain ⟨N₀, hN₀⟩ := htail 1 zero_lt_one
    refine ⟨1 + ‖u N₀‖, by positivity, fun x hx ↦ ?_⟩
    have htri : |g x| ≤ |g x - u N₀ x| + |u N₀ x| := by
      simpa using abs_add_le (g x - u N₀ x) (u N₀ x)
    calc ‖x‖ ^ (sigmaParam p + 2) * |g x|
        ≤ ‖x‖ ^ (sigmaParam p + 2) * (|g x - u N₀ x| + |u N₀ x|) :=
          mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (norm_nonneg x) _)
      _ ≤ 1 + ‖u N₀‖ := by
          rw [mul_add]
          exact add_le_add (hN₀ N₀ le_rfl x hx) (le_norm_of_mem_puncturedBall (u N₀) hx)
  let G : WeightedC0Space N p := ⟨g, hg_cont, hg_zero, hg_bdd⟩
  refine ⟨G, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact ((norm_le_iff (half_pos hε).le).mpr fun x hx ↦ hN₀ n hn x hx).trans_lt (half_lt_self hε)

section OfContinuousOn

variable (f : EuclideanSpace ℝ (Fin N) → ℝ) {C : ℝ}
  (hcont : ContinuousOn f (puncturedBall N 1)) (hC : 0 ≤ C)
  (hbdd : ∀ x ∈ puncturedBall N 1, ‖x‖ ^ (sigmaParam p + 2) * |f x| ≤ C)

/-- Constructor extending a weighted continuous function on `puncturedBall N 1` by `0` outside. -/
noncomputable def ofContinuousOn : WeightedC0Space N p where
  toFun := (puncturedBall N 1).indicator f
  continuousOn_puncturedBall := hcont.congr fun _ hx ↦ Set.indicator_of_mem hx f
  zero_outside _ hx := Set.indicator_of_notMem hx f
  bdd_weighted := ⟨C, hC, fun x hx ↦ by rw [Set.indicator_of_mem hx]; exact hbdd x hx⟩

/-- Definitional expansion of `WeightedC0Space.ofContinuousOn`. -/
theorem ofContinuousOn_def :
    ((ofContinuousOn (p := p) f hcont hC hbdd : WeightedC0Space N p) :
      EuclideanSpace ℝ (Fin N) → ℝ) = (puncturedBall N 1).indicator f := by rfl

@[simp, grind =]
theorem ofContinuousOn_apply_of_mem {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    (ofContinuousOn (p := p) f hcont hC hbdd) x = f x :=
  Set.indicator_of_mem hx f

/-- Norm bound `‖ofContinuousOn f hcont hC hbdd‖ ≤ C`. -/
theorem norm_ofContinuousOn_le :
    ‖(ofContinuousOn (p := p) f hcont hC hbdd : WeightedC0Space N p)‖ ≤ C :=
  (norm_le_iff hC).mpr fun x hx ↦ by simp [hx, hbdd x hx]

end OfContinuousOn

end WeightedC0Space

/-! ### 2. Weighted $C^1_0$ Banach Space $X$ (`WeightedC1ZeroSpace`) & Radial Integration Bound -/

/-- The weighted `C¹` zero-boundary Banach space `X` on `puncturedBall N 1` in
`EuclideanSpace ℝ (Fin N)`, consisting of functions `C¹` on `puncturedBall N 1`, continuous on
`puncturedClosedBall N 1`, vanishing outside `puncturedBall N 1` (hence on `Metric.sphere 0 1`),
and bounded in the weighted `C¹` norm. -/
structure WeightedC1ZeroSpace (N : ℕ) (p : ℝ) where
  /-- Underlying function on `EuclideanSpace ℝ (Fin N)`, vanishing outside `puncturedBall N 1`. -/
  toFun : EuclideanSpace ℝ (Fin N) → ℝ
  /-- Continuous differentiability of order `1` on `puncturedBall N 1`. -/
  contDiffOn_puncturedBall : ContDiffOn ℝ 1 toFun (puncturedBall N 1)
  /-- Continuity up to the unit sphere on `puncturedClosedBall N 1`. -/
  continuousOn_puncturedClosedBall : ContinuousOn toFun (puncturedClosedBall N 1)
  /-- Zero extension outside `puncturedBall N 1`. -/
  zero_outside : ∀ x ∉ puncturedBall N 1, toFun x = 0
  /-- Uniform bound on `‖x‖ ^ σ * |toFun x| + ‖x‖ ^ (σ + 1) * ‖∇ toFun x‖` over `B_1 \ {0}`. -/
  bdd_weighted : ∃ C ≥ 0, ∀ x ∈ puncturedBall N 1,
    ‖x‖ ^ sigmaParam p * |toFun x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ toFun x‖ ≤ C

namespace WeightedC1ZeroSpace

variable {N : ℕ} {p : ℝ}

/-- Coercion of `WeightedC1ZeroSpace N p` to functions `EuclideanSpace ℝ (Fin N) → ℝ`. -/
instance instFunLike : FunLike (WeightedC1ZeroSpace N p) (EuclideanSpace ℝ (Fin N)) ℝ where
  coe := toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[simp] theorem toFun_eq_coe (φ : WeightedC1ZeroSpace N p) : φ.toFun = φ := by rfl
@[simp] theorem mk_apply (φ : EuclideanSpace ℝ (Fin N) → ℝ) (hc1 hc0 hz hb) (x) :
    (⟨φ, hc1, hc0, hz, hb⟩ : WeightedC1ZeroSpace N p) x = φ x := by rfl

/-- Function extensionality on `WeightedC1ZeroSpace N p`. -/
@[ext] theorem ext {φ ψ : WeightedC1ZeroSpace N p} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

private lemma zero_outside' (φ : WeightedC1ZeroSpace N p) {x} (hx : x ∉ puncturedBall N 1) :
    φ x = 0 := φ.zero_outside x hx

private lemma contDiffOn' (φ : WeightedC1ZeroSpace N p) : ContDiffOn ℝ 1 φ (puncturedBall N 1) :=
  φ.contDiffOn_puncturedBall

private lemma continuousOn_closed' (φ : WeightedC1ZeroSpace N p) :
    ContinuousOn φ (puncturedClosedBall N 1) := φ.continuousOn_puncturedClosedBall

/-- Elements of `WeightedC1ZeroSpace N p` are determined by their values on `puncturedBall N 1`. -/
theorem ext_puncturedBall {φ ψ : WeightedC1ZeroSpace N p}
    (h : ∀ x ∈ puncturedBall N 1, φ x = ψ x) : φ = ψ := by
  ext x; by_cases hx : x ∈ puncturedBall N 1
  · exact h x hx
  · exact (φ.zero_outside' hx).trans (ψ.zero_outside' hx).symm

/-- Every element of `WeightedC1ZeroSpace N p` vanishes on `Metric.sphere 0 1`. -/
theorem apply_eq_zero_of_mem_sphere (φ : WeightedC1ZeroSpace N p) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.sphere 0 1) : φ x = 0 :=
  φ.zero_outside' fun hm ↦ (mem_puncturedBall_iff.mp hm).1.ne (by simpa using hx)

/-- Differentiability of `φ : WeightedC1ZeroSpace N p` at `x ∈ puncturedBall N 1`. -/
theorem differentiableAt_of_mem_puncturedBall (φ : WeightedC1ZeroSpace N p)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) : DifferentiableAt ℝ φ x :=
  (φ.contDiffOn'.differentiableOn one_ne_zero).differentiableAt
    ((isOpen_puncturedBall N 1).mem_nhds hx)

/-- Zero element of `WeightedC1ZeroSpace N p`. -/
noncomputable instance instZero : Zero (WeightedC1ZeroSpace N p) where
  zero := ⟨0, by exact contDiffOn_const, by exact continuousOn_const, by intro _ _; rfl,
    by refine ⟨0, le_rfl, fun x _ ↦ ?_⟩; simp [gradient]⟩

@[simp, grind =] theorem coe_zero : ((0 : WeightedC1ZeroSpace N p) : _ → ℝ) = 0 := by rfl
@[simp, grind =] theorem zero_apply (x) : (0 : WeightedC1ZeroSpace N p) x = 0 := by rfl

/-- Pointwise addition on `WeightedC1ZeroSpace N p`. -/
noncomputable instance instAdd : Add (WeightedC1ZeroSpace N p) where
  add φ ψ := ⟨(φ : _ → ℝ) + ψ, by exact φ.contDiffOn'.add ψ.contDiffOn',
    by exact φ.continuousOn_closed'.add ψ.continuousOn_closed',
    by intro x hx; simp [φ.zero_outside' hx, ψ.zero_outside' hx], by
      obtain ⟨Cφ, hCφ0, hCφ⟩ := φ.bdd_weighted; obtain ⟨Cψ, hCψ0, hCψ⟩ := ψ.bdd_weighted
      refine ⟨Cφ + Cψ, add_nonneg hCφ0 hCψ0, fun x hx ↦ ?_⟩
      have hdφ := φ.differentiableAt_of_mem_puncturedBall hx
      have hdψ := ψ.differentiableAt_of_mem_puncturedBall hx
      have hg : ∇ ((φ : _ → ℝ) + (ψ : _ → ℝ)) x = ∇ (φ : _ → ℝ) x + ∇ (ψ : _ → ℝ) x := by
        simp [gradient, fderiv_add hdφ hdψ]
      have h1 : ‖x‖ ^ sigmaParam p * |(φ : _ → ℝ) x + ψ x| ≤
          ‖x‖ ^ sigmaParam p * |φ x| + ‖x‖ ^ sigmaParam p * |ψ x| := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg (norm_nonneg x) _)
      have h2 : ‖x‖ ^ (sigmaParam p + 1) * ‖∇ ((φ : _ → ℝ) + (ψ : _ → ℝ)) x‖ ≤
          ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : _ → ℝ) x‖ +
            ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (ψ : _ → ℝ) x‖ := by
        rw [hg, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (norm_nonneg x) _)
      have hbφ : ‖x‖ ^ sigmaParam p * |φ x| +
          ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : _ → ℝ) x‖ ≤ Cφ := hCφ x hx
      have hbψ : ‖x‖ ^ sigmaParam p * |ψ x| +
          ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (ψ : _ → ℝ) x‖ ≤ Cψ := hCψ x hx
      dsimp only [Pi.add_apply]; linarith⟩

@[simp, grind =] theorem coe_add (φ ψ : WeightedC1ZeroSpace N p) :
    (↑(φ + ψ) : _ → ℝ) = φ + ψ := by rfl
@[simp, grind =] theorem add_apply (φ ψ : WeightedC1ZeroSpace N p) (x) :
    (φ + ψ) x = φ x + ψ x := by rfl

/-- Pointwise negation on `WeightedC1ZeroSpace N p`. -/
noncomputable instance instNeg : Neg (WeightedC1ZeroSpace N p) where
  neg φ := ⟨-(φ : _ → ℝ), by exact φ.contDiffOn'.neg, by exact φ.continuousOn_closed'.neg,
    by intro x hx; simp [φ.zero_outside' hx], by
      obtain ⟨Cφ, hCφ0, hCφ⟩ := φ.bdd_weighted
      refine ⟨Cφ, hCφ0, fun x hx ↦ ?_⟩
      have hbφ : ‖x‖ ^ sigmaParam p * |φ x| +
          ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : _ → ℝ) x‖ ≤ Cφ := hCφ x hx
      simpa [gradient, fderiv_neg] using hbφ⟩

@[simp, grind =] theorem coe_neg (φ : WeightedC1ZeroSpace N p) : (↑(-φ) : _ → ℝ) = -φ := by rfl
@[simp, grind =] theorem neg_apply (φ : WeightedC1ZeroSpace N p) (x) : (-φ) x = -φ x := by rfl

/-- Pointwise subtraction on `WeightedC1ZeroSpace N p`. -/
noncomputable instance instSub : Sub (WeightedC1ZeroSpace N p) where
  sub φ ψ := ⟨(φ : _ → ℝ) - ψ, by exact φ.contDiffOn'.sub ψ.contDiffOn',
    by exact φ.continuousOn_closed'.sub ψ.continuousOn_closed',
    by intro x hx; simp [φ.zero_outside' hx, ψ.zero_outside' hx], by
      obtain ⟨C, hC0, hC⟩ := (φ + -ψ).bdd_weighted
      refine ⟨C, hC0, fun x hx ↦ ?_⟩
      have hb : ‖x‖ ^ sigmaParam p * |(φ + -ψ) x| +
          ‖x‖ ^ (sigmaParam p + 1) * ‖∇ ((φ + -ψ : WeightedC1ZeroSpace N p) : _ → ℝ) x‖ ≤ C :=
        hC x hx
      simpa [sub_eq_add_neg] using hb⟩

@[simp, grind =] theorem coe_sub (φ ψ : WeightedC1ZeroSpace N p) :
    (↑(φ - ψ) : _ → ℝ) = φ - ψ := by rfl
@[simp, grind =] theorem sub_apply (φ ψ : WeightedC1ZeroSpace N p) (x) :
    (φ - ψ) x = φ x - ψ x := by rfl

/-- Pointwise real scalar multiplication on `WeightedC1ZeroSpace N p`. -/
noncomputable instance instSMulReal : SMul ℝ (WeightedC1ZeroSpace N p) where
  smul c φ := ⟨c • (φ : _ → ℝ), by exact φ.contDiffOn'.const_smul c,
    by exact φ.continuousOn_closed'.const_smul c,
    by intro x hx; simp [φ.zero_outside' hx], by
      obtain ⟨Cφ, hCφ0, hCφ⟩ := φ.bdd_weighted
      refine ⟨|c| * Cφ, mul_nonneg (abs_nonneg c) hCφ0, fun x hx ↦ ?_⟩
      have hdφ := φ.differentiableAt_of_mem_puncturedBall hx
      have hg : ∇ (c • (φ : _ → ℝ)) x = c • ∇ (φ : _ → ℝ) x := by
        simp [gradient, fderiv_const_smul hdφ]
      have hbφ : ‖x‖ ^ sigmaParam p * |φ x| +
          ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : _ → ℝ) x‖ ≤ Cφ := hCφ x hx
      calc ‖x‖ ^ sigmaParam p * |c * φ x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (c • (φ : _ → ℝ)) x‖
          = |c| * (‖x‖ ^ sigmaParam p * |φ x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : _ → ℝ) x‖) := by
            rw [hg, abs_mul, norm_smul, Real.norm_eq_abs]; ring
        _ ≤ |c| * Cφ := mul_le_mul_of_nonneg_left hbφ (abs_nonneg c)⟩

@[simp, grind =] theorem coe_smul (c : ℝ) (φ : WeightedC1ZeroSpace N p) :
    (↑(c • φ) : _ → ℝ) = c • φ := by rfl
@[simp, grind =] theorem smul_apply (c : ℝ) (φ : WeightedC1ZeroSpace N p) (x) :
    (c • φ) x = c * φ x := by rfl

/-- Additive commutative group structure on `WeightedC1ZeroSpace N p`. -/
noncomputable instance instAddCommGroup : AddCommGroup (WeightedC1ZeroSpace N p) where
  add_assoc _ _ _ := by ext; simp; ring
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  neg_add_cancel _ := by ext; simp
  add_comm _ _ := by ext; simp; ring
  sub_eq_add_neg _ _ := by ext; simp; ring
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector space structure on `WeightedC1ZeroSpace N p`. -/
noncomputable instance instModuleReal : Module ℝ (WeightedC1ZeroSpace N p) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp; ring
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp; ring
  add_smul _ _ _ := by ext; simp; ring
  zero_smul _ := by ext; simp

/-- Gradient of `φ + ψ` on `puncturedBall N 1`. -/
theorem gradient_add_of_mem_puncturedBall (φ ψ : WeightedC1ZeroSpace N p)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    ∇ ((φ + ψ : WeightedC1ZeroSpace N p) : _ → ℝ) x = ∇ (φ : _ → ℝ) x + ∇ (ψ : _ → ℝ) x := by
  simp [gradient, fderiv_add (φ.differentiableAt_of_mem_puncturedBall hx)
    (ψ.differentiableAt_of_mem_puncturedBall hx)]

/-- Gradient of `φ - ψ` on `puncturedBall N 1`. -/
theorem gradient_sub_of_mem_puncturedBall (φ ψ : WeightedC1ZeroSpace N p)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    ∇ ((φ - ψ : WeightedC1ZeroSpace N p) : _ → ℝ) x = ∇ (φ : _ → ℝ) x - ∇ (ψ : _ → ℝ) x := by
  simp [gradient, fderiv_sub (φ.differentiableAt_of_mem_puncturedBall hx)
    (ψ.differentiableAt_of_mem_puncturedBall hx)]

/-- Gradient of `c • φ` on `puncturedBall N 1`. -/
theorem gradient_smul_of_mem_puncturedBall (c : ℝ) (φ : WeightedC1ZeroSpace N p)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    ∇ ((c • φ : WeightedC1ZeroSpace N p) : _ → ℝ) x = c • ∇ (φ : _ → ℝ) x := by
  simp [gradient, fderiv_const_smul (φ.differentiableAt_of_mem_puncturedBall hx)]

/-- Weighted `C¹` supremum norm on `WeightedC1ZeroSpace N p`. -/
noncomputable instance instNorm : Norm (WeightedC1ZeroSpace N p) where
  norm φ := sSup ({0} ∪
    (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ sigmaParam p * |φ x| +
      ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖) '' puncturedBall N 1)

/-- Definitional expansion of the norm on `WeightedC1ZeroSpace N p`. -/
theorem norm_def (φ : WeightedC1ZeroSpace N p) :
    ‖φ‖ = sSup ({0} ∪
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ sigmaParam p * |φ x| +
        ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖) ''
        puncturedBall N 1) := by rfl

private lemma bddAbove_normSet (φ : WeightedC1ZeroSpace N p) :
    BddAbove ({0} ∪ (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ sigmaParam p * |φ x| +
      ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖) ''
      puncturedBall N 1) := by
  obtain ⟨C, hC0, hC⟩ := φ.bdd_weighted
  exact ⟨C, by rintro y (rfl | ⟨x, hx, rfl⟩); exacts [hC0, hC x hx]⟩

private lemma norm_nonneg_aux (φ : WeightedC1ZeroSpace N p) : 0 ≤ ‖φ‖ :=
  le_csSup (bddAbove_normSet φ) (Set.mem_union_left _ rfl)

/-- Combined pointwise bound `‖x‖ ^ σ * |φ x| + ‖x‖ ^ (σ + 1) * ‖∇ φ x‖ ≤ ‖φ‖` on `B_1 \ {0}`. -/
theorem sum_weighted_le_norm (φ : WeightedC1ZeroSpace N p) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N 1) :
    ‖x‖ ^ sigmaParam p * |φ x| +
      ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ≤ ‖φ‖ :=
  le_csSup (bddAbove_normSet φ) (Set.mem_union_right _ ⟨x, hx, rfl⟩)

/-- Pointwise weighted value bound `‖x‖ ^ sigmaParam p * |φ x| ≤ ‖φ‖` on `puncturedBall N 1`. -/
theorem weighted_abs_le_norm (φ : WeightedC1ZeroSpace N p) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N 1) : ‖x‖ ^ sigmaParam p * |φ x| ≤ ‖φ‖ := by
  have h0 : 0 ≤ ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _)
  linarith [sum_weighted_le_norm φ hx]

/-- Pointwise weighted value bound `‖x‖ ^ sigmaParam p * |φ x| ≤ ‖φ‖` on
`puncturedClosedBall N 1`. -/
theorem weighted_abs_le_norm_of_mem_puncturedClosedBall (φ : WeightedC1ZeroSpace N p)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedClosedBall N 1) :
    ‖x‖ ^ sigmaParam p * |φ x| ≤ ‖φ‖ := by
  obtain ⟨hx_le, hx_ne⟩ := mem_puncturedClosedBall_iff.mp hx
  rcases lt_or_eq_of_le hx_le with hlt | heq
  · exact weighted_abs_le_norm φ (mem_puncturedBall_iff.mpr ⟨hlt, hx_ne⟩)
  · rw [φ.apply_eq_zero_of_mem_sphere (by simpa using heq)]
    simpa using norm_nonneg_aux φ

/-- Pointwise weighted gradient bound `‖x‖ ^ (sigmaParam p + 1) * ‖∇ φ x‖ ≤ ‖φ‖` on `B_1 \ {0}`. -/
theorem weighted_grad_le_norm (φ : WeightedC1ZeroSpace N p) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N 1) :
    ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ≤ ‖φ‖ := by
  have h0 : 0 ≤ ‖x‖ ^ sigmaParam p * |φ x| :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (abs_nonneg _)
  linarith [sum_weighted_le_norm φ hx]

/-- Characterization of `‖φ‖ ≤ C` for `0 ≤ C` by pointwise bounds on `puncturedBall N 1`. -/
theorem norm_le_iff {φ : WeightedC1ZeroSpace N p} {C : ℝ} (hC : 0 ≤ C) :
    ‖φ‖ ≤ C ↔ ∀ x ∈ puncturedBall N 1, ‖x‖ ^ sigmaParam p * |φ x| +
      ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ≤ C :=
  ⟨fun h x hx ↦ (sum_weighted_le_norm φ hx).trans h, fun h ↦
    csSup_le ⟨0, Set.mem_union_left _ rfl⟩ <| by
      rintro y (rfl | ⟨x, hx, rfl⟩); exacts [hC, h x hx]⟩

private lemma norm_neg_eq (φ : WeightedC1ZeroSpace N p) : ‖-φ‖ = ‖φ‖ := by
  have hg (x : EuclideanSpace ℝ (Fin N)) :
      ∇ (-(φ : EuclideanSpace ℝ (Fin N) → ℝ)) x = -∇ (φ : _ → ℝ) x := by
    simp [gradient, fderiv_neg]
  exact le_antisymm
    ((norm_le_iff (norm_nonneg_aux φ)).mpr fun x hx ↦ by
      simpa [coe_neg, hg x] using sum_weighted_le_norm φ hx)
    ((norm_le_iff (norm_nonneg_aux (-φ))).mpr fun x hx ↦ by
      have h := sum_weighted_le_norm (-φ) hx
      simpa [coe_neg, hg x] using h)

private lemma norm_add_le_aux (φ ψ : WeightedC1ZeroSpace N p) : ‖φ + ψ‖ ≤ ‖φ‖ + ‖ψ‖ :=
  (norm_le_iff (add_nonneg (norm_nonneg_aux φ) (norm_nonneg_aux ψ))).mpr fun x hx ↦ by
    rw [gradient_add_of_mem_puncturedBall φ ψ hx, add_apply]
    have h1 : ‖x‖ ^ sigmaParam p * |φ x + ψ x| ≤
        ‖x‖ ^ sigmaParam p * |φ x| + ‖x‖ ^ sigmaParam p * |ψ x| := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg (norm_nonneg x) _)
    have h2 : ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : _ → ℝ) x + ∇ (ψ : _ → ℝ) x‖ ≤
        ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : _ → ℝ) x‖ +
          ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (ψ : _ → ℝ) x‖ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (norm_nonneg x) _)
    linarith [sum_weighted_le_norm φ hx, sum_weighted_le_norm ψ hx]

private lemma eq_zero_of_norm_eq_zero {φ : WeightedC1ZeroSpace N p} (h : ‖φ‖ = 0) : φ = 0 :=
  ext_puncturedBall fun x hx ↦ by
    have hle := (weighted_abs_le_norm φ hx).trans h.le
    have hpos : 0 < ‖x‖ ^ sigmaParam p :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx).2) _
    exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hpos) (abs_nonneg _))

/-- Normed additive commutative group structure on `WeightedC1ZeroSpace N p`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedC1ZeroSpace N p) where
  dist φ ψ := ‖-φ + ψ‖
  dist_self φ := by
    rw [neg_add_cancel]
    exact le_antisymm ((norm_le_iff le_rfl).mpr fun x _ ↦ by simp [gradient]) (norm_nonneg_aux 0)
  dist_comm φ ψ := by rw [← norm_neg_eq (-φ + ψ)]; exact congrArg Norm.norm (by abel)
  dist_triangle φ ψ χ := by
    have hsum : (-φ + ψ) + (-ψ + χ) = -φ + χ := by abel
    simpa only [hsum] using norm_add_le_aux (-φ + ψ) (-ψ + χ)
  eq_of_dist_eq_zero h := by exact neg_add_eq_zero.mp (eq_zero_of_norm_eq_zero h)
  dist_eq _ _ := by rfl

/-- Nonnegativity of the norm on `WeightedC1ZeroSpace N p`. -/
protected theorem norm_nonneg (φ : WeightedC1ZeroSpace N p) : 0 ≤ ‖φ‖ := norm_nonneg_aux φ

/-- Normed real vector space structure on `WeightedC1ZeroSpace N p`. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ (WeightedC1ZeroSpace N p) where
  norm_smul_le c φ := by
    rw [Real.norm_eq_abs]
    refine (norm_le_iff (mul_nonneg (abs_nonneg c) (norm_nonneg φ))).mpr fun x hx ↦ ?_
    have hg := gradient_smul_of_mem_puncturedBall c φ hx
    rw [hg, smul_apply, abs_mul, norm_smul, Real.norm_eq_abs]
    calc ‖x‖ ^ sigmaParam p * (|c| * |φ x|) +
          ‖x‖ ^ (sigmaParam p + 1) * (|c| * ‖∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖)
        = |c| * (‖x‖ ^ sigmaParam p * |φ x| +
            ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖) := by ring
      _ ≤ |c| * ‖φ‖ := mul_le_mul_of_nonneg_left (sum_weighted_le_norm φ hx) (abs_nonneg c)

/-- Completeness of `WeightedC1ZeroSpace N p`. -/
noncomputable instance instCompleteSpace : CompleteSpace (WeightedC1ZeroSpace N p) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hval : ∀ x : EuclideanSpace ℝ (Fin N), CauchySeq (fun n ↦ u n x) := fun x ↦ by
    by_cases hx : x ∈ puncturedBall N 1
    · rw [Metric.cauchySeq_iff]; intro ε hε
      have hw : 0 < ‖x‖ ^ sigmaParam p :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx).2) _
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu (ε * ‖x‖ ^ sigmaParam p) (mul_pos hε hw)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq, ← sub_apply]
      exact ((le_div_iff₀' hw).mpr (weighted_abs_le_norm (u m - u n) hx)).trans_lt
        ((div_lt_div_of_pos_right (by simpa [dist_eq_norm] using hN₀ m hm n hn) hw).trans_eq
          (mul_div_cancel_right₀ ε hw.ne'))
    · simpa only [funext fun n ↦ (u n).zero_outside' hx] using cauchySeq_const (0 : ℝ)
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin N),
      CauchySeq (fun n ↦ if x ∈ puncturedBall N 1
        then ∇ (u n : EuclideanSpace ℝ (Fin N) → ℝ) x else 0) := fun x ↦ by
    split_ifs with hx
    · rw [Metric.cauchySeq_iff]; intro ε hε
      have hw : 0 < ‖x‖ ^ (sigmaParam p + 1) :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx).2) _
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu (ε * ‖x‖ ^ (sigmaParam p + 1)) (mul_pos hε hw)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, ← gradient_sub_of_mem_puncturedBall (u m) (u n) hx]
      exact ((le_div_iff₀' hw).mpr (weighted_grad_le_norm (u m - u n) hx)).trans_lt
        ((div_lt_div_of_pos_right (by simpa [dist_eq_norm] using hN₀ m hm n hn) hw).trans_eq
          (mul_div_cancel_right₀ ε hw.ne'))
    · exact cauchySeq_const (0 : EuclideanSpace ℝ (Fin N))
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hval x)
  choose V hV_raw using fun x ↦ cauchySeq_tendsto_of_complete (hgrad x)
  have hV : ∀ {x}, x ∈ puncturedBall N 1 →
      Tendsto (fun n ↦ ∇ (u n : EuclideanSpace ℝ (Fin N) → ℝ) x) atTop (𝓝 (V x)) := fun {x} hx ↦ by
    have heq : (fun n ↦ if x ∈ puncturedBall N 1
        then ∇ (u n : EuclideanSpace ℝ (Fin N) → ℝ) x else 0) =
        fun n ↦ ∇ (u n : EuclideanSpace ℝ (Fin N) → ℝ) x := funext fun _ ↦ by split_ifs; rfl
    simpa only [heq] using hV_raw x
  have htail_closed : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ puncturedClosedBall N 1,
      ‖x‖ ^ sigmaParam p * |g x - u n x| ≤ ε := fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    refine ⟨N₀, fun n hn x hx ↦ le_of_tendsto ((((hg x).sub tendsto_const_nhds).abs).const_mul _)
      (eventually_atTop.mpr ⟨N₀, fun m hm ↦ ?_⟩)⟩
    exact (weighted_abs_le_norm_of_mem_puncturedClosedBall (u m - u n) hx).trans
      ((dist_eq_norm (u m) (u n)).symm ▸ (hN₀ m hm n hn).le.trans (half_le_self hε.le))
  have htail_sum : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ puncturedBall N 1,
      ‖x‖ ^ sigmaParam p * |g x - u n x| +
        ‖x‖ ^ (sigmaParam p + 1) * ‖V x - ∇ (u n : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ≤ ε := by
    intro ε hε; obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    refine ⟨N₀, fun n hn x hx ↦ le_of_tendsto
      (((((hg x).sub tendsto_const_nhds).abs).const_mul _).add
        ((((hV hx).sub tendsto_const_nhds).norm).const_mul _))
      (eventually_atTop.mpr ⟨N₀, fun m hm ↦ ?_⟩)⟩
    have hsum := sum_weighted_le_norm (u m - u n) hx
    rw [sub_apply, gradient_sub_of_mem_puncturedBall (u m) (u n) hx] at hsum
    exact hsum.trans ((dist_eq_norm (u m) (u n)).symm.trans_le
      ((hN₀ m hm n hn).le.trans (half_le_self hε.le)))
  have hg_zero : ∀ x ∉ puncturedBall N 1, g x = 0 := fun x hx ↦
    tendsto_nhds_unique (hg x)
      ((tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)).congr fun n ↦ ((u n).zero_outside' hx).symm)
  have hg_cont_closed : ContinuousOn g (puncturedClosedBall N 1) :=
    continuousOn_of_weighted_tail Subset.rfl (fun n ↦ (u n).continuousOn_closed') fun ε hε ↦ by
      simpa only [Real.norm_eq_abs] using htail_closed ε hε
  have htail_dual : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ puncturedBall N 1,
      ‖x‖ ^ (sigmaParam p + 1) *
        ‖toDual ℝ (EuclideanSpace ℝ (Fin N)) (V x) - fderiv ℝ (u n) x‖ ≤ ε := fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := htail_sum ε hε
    refine ⟨N₀, fun n hn x hx ↦ ?_⟩
    rw [← toDual_gradient, ← map_sub, LinearIsometryEquiv.norm_map]
    have hpos : 0 ≤ ‖x‖ ^ sigmaParam p * |g x - u n x| :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (abs_nonneg _)
    linarith [hN₀ n hn x hx]
  have hg_hasFDeriv : ∀ x ∈ puncturedBall N 1,
      HasFDerivAt g (toDual ℝ (EuclideanSpace ℝ (Fin N)) (V x)) x := fun x₀ hx₀ ↦ by
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx₀).2
    exact hasFDerivAt_of_tendstoUniformlyOn
      ((isOpen_puncturedBall N 1).inter (isOpen_lt continuous_const continuous_norm))
      (tendstoUniformlyOn_shell_of_weighted_tail (puncturedBall_subset_puncturedClosedBall N 1)
        htail_dual (half_pos hx₀_pos))
      (fun n x hxS ↦ ((u n).differentiableAt_of_mem_puncturedBall hxS.1).hasFDerivAt)
      (fun x _ ↦ hg x) ⟨hx₀, half_lt_self hx₀_pos⟩
  have hg_grad : ∀ x ∈ puncturedBall N 1, ∇ g x = V x := fun x hx ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (hg_hasFDeriv x hx)).gradient
  have hg_fderiv_cont : ContinuousOn (fderiv ℝ g) (puncturedBall N 1) := by
    refine (continuousOn_of_weighted_tail (puncturedBall_subset_puncturedClosedBall N 1)
      (fun n ↦ (u n).contDiffOn'.continuousOn_fderiv_of_isOpen (isOpen_puncturedBall N 1) le_rfl)
      htail_dual).congr fun x hx ↦ (hg_hasFDeriv x hx).fderiv
  have hg_c1 : ContDiffOn ℝ 1 g (puncturedBall N 1) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_puncturedBall N 1)]
    exact ⟨fun x hx ↦ (hg_hasFDeriv x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), contDiffOn_zero.mpr hg_fderiv_cont⟩
  have hg_bdd : ∃ C ≥ 0, ∀ x ∈ puncturedBall N 1,
      ‖x‖ ^ sigmaParam p * |g x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ g x‖ ≤ C := by
    obtain ⟨N₀, hN₀⟩ := htail_sum 1 zero_lt_one
    refine ⟨1 + ‖u N₀‖, by positivity, fun x hx ↦ ?_⟩
    have htri1 : |g x| ≤ |g x - u N₀ x| + |u N₀ x| := by
      simpa using abs_add_le (g x - u N₀ x) (u N₀ x)
    have htri2 : ‖∇ g x‖ ≤ ‖V x - ∇ (u N₀ : _ → ℝ) x‖ + ‖∇ (u N₀ : _ → ℝ) x‖ := by
      rw [hg_grad x hx]; simpa using norm_add_le (V x - ∇ (u N₀ : _ → ℝ) x) (∇ (u N₀ : _ → ℝ) x)
    have h1 := mul_le_mul_of_nonneg_left htri1 (Real.rpow_nonneg (norm_nonneg x) (sigmaParam p))
    have h2 := mul_le_mul_of_nonneg_left htri2
      (Real.rpow_nonneg (norm_nonneg x) (sigmaParam p + 1))
    linarith [hN₀ N₀ le_rfl x hx, sum_weighted_le_norm (u N₀) hx]
  let G : WeightedC1ZeroSpace N p := ⟨g, hg_c1, hg_cont_closed, hg_zero, hg_bdd⟩
  refine ⟨G, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := htail_sum (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine ((norm_le_iff (half_pos hε).le).mpr fun x hx ↦ ?_).trans_lt (half_lt_self hε)
  rw [sub_apply, gradient_sub_of_mem_puncturedBall G (u n) hx]
  change ‖x‖ ^ sigmaParam p * |g x - u n x| +
    ‖x‖ ^ (sigmaParam p + 1) * ‖∇ g x - ∇ (u n : _ → ℝ) x‖ ≤ ε / 2
  rw [hg_grad x hx]
  exact hN₀ n hn x hx

private lemma eqOn_indicator_puncturedClosedBall {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hbdry : ∀ x ∈ Metric.sphere 0 1, φ x = 0) :
    Set.EqOn ((puncturedBall N 1).indicator φ) φ (puncturedClosedBall N 1) := fun x hx ↦ by
  obtain ⟨hx_le, hx_ne⟩ := mem_puncturedClosedBall_iff.mp hx
  rcases lt_or_eq_of_le hx_le with hlt | heq
  · exact Set.indicator_of_mem (mem_puncturedBall_iff.mpr ⟨hlt, hx_ne⟩) φ
  · rw [Set.indicator_of_notMem (fun hm ↦ (mem_puncturedBall_iff.mp hm).1.ne heq),
      hbdry x (by simpa using heq)]

private lemma gradient_indicator_puncturedBall (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    ∇ ((puncturedBall N 1).indicator φ) x = ∇ φ x := by
  refine Filter.EventuallyEq.gradient_eq ?_
  filter_upwards [(isOpen_puncturedBall N 1).mem_nhds hx] with y hy using Set.indicator_of_mem hy φ

section OfBoundaryZero

variable (φ : EuclideanSpace ℝ (Fin N) → ℝ) {C : ℝ}
  (hc1 : ContDiffOn ℝ 1 φ (puncturedBall N 1))
  (hcont : ContinuousOn φ (puncturedClosedBall N 1))
  (hbdry : ∀ x ∈ Metric.sphere 0 1, φ x = 0) (hC : 0 ≤ C)
  (hbdd : ∀ x ∈ puncturedBall N 1,
    ‖x‖ ^ sigmaParam p * |φ x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ φ x‖ ≤ C)

/-- Constructor for `WeightedC1ZeroSpace N p` from a `C¹` function on `puncturedBall N 1`
continuous up to `Metric.sphere 0 1` with zero boundary trace. -/
noncomputable def ofBoundaryZero : WeightedC1ZeroSpace N p where
  toFun := (puncturedBall N 1).indicator φ
  contDiffOn_puncturedBall := hc1.congr fun _ hx ↦ Set.indicator_of_mem hx φ
  continuousOn_puncturedClosedBall := hcont.congr (eqOn_indicator_puncturedClosedBall hbdry)
  zero_outside _ hx := Set.indicator_of_notMem hx φ
  bdd_weighted := ⟨C, hC, fun x hx ↦ by
    rw [Set.indicator_of_mem hx, gradient_indicator_puncturedBall φ hx]; exact hbdd x hx⟩

/-- Definitional expansion of `WeightedC1ZeroSpace.ofBoundaryZero`. -/
theorem ofBoundaryZero_def :
    ((ofBoundaryZero (p := p) φ hc1 hcont hbdry hC hbdd : WeightedC1ZeroSpace N p) :
      EuclideanSpace ℝ (Fin N) → ℝ) = (puncturedBall N 1).indicator φ := by rfl

@[simp, grind =]
theorem ofBoundaryZero_apply_of_mem_puncturedBall {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N 1) :
    (ofBoundaryZero (p := p) φ hc1 hcont hbdry hC hbdd) x = φ x :=
  Set.indicator_of_mem hx φ

/-- `ofBoundaryZero φ` agrees with `φ` on all of `puncturedClosedBall N 1`. -/
theorem ofBoundaryZero_apply_of_mem_puncturedClosedBall {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedClosedBall N 1) :
    (ofBoundaryZero (p := p) φ hc1 hcont hbdry hC hbdd) x = φ x :=
  eqOn_indicator_puncturedClosedBall hbdry hx

/-- On `puncturedBall N 1`, the gradient of `ofBoundaryZero φ` agrees with `∇ φ`. -/
theorem gradient_ofBoundaryZero_of_mem_puncturedBall {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N 1) :
    ∇ ((ofBoundaryZero (p := p) φ hc1 hcont hbdry hC hbdd : WeightedC1ZeroSpace N p) :
      EuclideanSpace ℝ (Fin N) → ℝ) x = ∇ φ x :=
  gradient_indicator_puncturedBall φ hx

/-- Norm bound `‖ofBoundaryZero φ hc1 hcont hbdry hC hbdd‖ ≤ C`. -/
theorem norm_ofBoundaryZero_le :
    ‖(ofBoundaryZero (p := p) φ hc1 hcont hbdry hC hbdd : WeightedC1ZeroSpace N p)‖ ≤ C :=
  (norm_le_iff hC).mpr fun x hx ↦ by
    rw [ofBoundaryZero_apply_of_mem_puncturedBall _ hc1 hcont hbdry hC hbdd hx,
      gradient_ofBoundaryZero_of_mem_puncturedBall _ hc1 hcont hbdry hC hbdd hx]
    exact hbdd x hx

end OfBoundaryZero

end WeightedC1ZeroSpace

/-- **Radial integration bound (standalone unbundled form).** For `1 < p < 2`, `0 ≤ M`, and any
`φ` that is `C¹` on `puncturedBall N 1`, continuous on `puncturedClosedBall N 1`, zero on
`Metric.sphere 0 1`, and satisfies `‖x‖ ^ (sigmaParam p + 1) * ‖∇ φ x‖ ≤ M` on `puncturedBall N 1`,
radial integration from `∂B_1` gives `‖x‖ ^ sigmaParam p * |φ x| ≤ M / sigmaParam p`. -/
theorem weighted_abs_le_of_weighted_grad_le {N : ℕ} {p M : ℝ} (hp_lo : 1 < p) (hp_hi : p < 2)
    (hM : 0 ≤ M) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : ContDiffOn ℝ 1 φ (puncturedBall N 1))
    (hcont : ContinuousOn φ (puncturedClosedBall N 1))
    (hbdry : ∀ x ∈ Metric.sphere 0 1, φ x = 0)
    (hgrad : ∀ x ∈ puncturedBall N 1, ‖x‖ ^ (sigmaParam p + 1) * ‖∇ φ x‖ ≤ M) :
    ∀ x ∈ puncturedBall N 1, ‖x‖ ^ sigmaParam p * |φ x| ≤ M / sigmaParam p := by
  intro x hx
  obtain ⟨hr1, hx_ne⟩ := mem_puncturedBall_iff.mp hx
  set r : ℝ := ‖x‖; have hr0 : 0 < r := norm_pos_iff.mpr hx_ne
  set σ : ℝ := sigmaParam p; have hσ : 0 < σ := sigmaParam_pos hp_lo hp_hi
  set θ : EuclideanSpace ℝ (Fin N) := r⁻¹ • x
  have hθ_norm : ‖θ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_cancel₀ hr0.ne']
  set g : ℝ → ℝ := fun s ↦ φ (s • θ)
  set B : ℝ → ℝ := fun s ↦ (M / σ) * (s ^ (-σ) - 1)
  have hg_cont : ContinuousOn g (Icc r 1) :=
    hcont.comp (continuous_id.smul continuous_const).continuousOn fun s hs ↦ by
      have hs0 : 0 < s := hr0.trans_le hs.1
      have hsn : ‖s • θ‖ = s := by rw [norm_smul, hθ_norm, mul_one, Real.norm_of_nonneg hs0.le]
      exact mem_puncturedClosedBall_iff.mpr ⟨hsn.trans_le hs.2, norm_ne_zero_iff.mp (by linarith)⟩
  have hB_cont : ContinuousOn B (Icc r 1) :=
    continuousOn_const.mul (((continuousOn_id' (Icc r 1)).rpow_const
      fun s hs ↦ Or.inl (hr0.trans_le hs.1).ne').sub continuousOn_const)
  have hray : ∀ s ∈ Ioo r 1, HasDerivAt g ⟪∇ φ (s • θ), θ⟫_ℝ s ∧
      HasDerivAt B (-M * s ^ (-(σ + 1))) s ∧ |⟪∇ φ (s • θ), θ⟫_ℝ| ≤ M * s ^ (-(σ + 1)) := by
    intro s hs; have hs0 : 0 < s := hr0.trans hs.1
    have hsn : ‖s • θ‖ = s := by rw [norm_smul, hθ_norm, mul_one, Real.norm_of_nonneg hs0.le]
    have hsm : s • θ ∈ puncturedBall N 1 :=
      mem_puncturedBall_iff.mpr ⟨hsn.trans_lt hs.2, norm_ne_zero_iff.mp (by linarith)⟩
    have hdφ : DifferentiableAt ℝ φ (s • θ) :=
      (hc1.differentiableOn one_ne_zero).differentiableAt ((isOpen_puncturedBall N 1).mem_nhds hsm)
    have hdg : HasDerivAt g ⟪∇ φ (s • θ), θ⟫_ℝ s := by
      rw [inner_gradient_left]
      exact hdφ.hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_id s).smul_const θ).congr_deriv (one_smul ℝ θ))
    have hdB : HasDerivAt B (-M * s ^ (-(σ + 1))) s := by
      refine (((Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hs0.ne')).sub_const 1).const_mul
        (M / σ)).congr_deriv ?_
      rw [show -σ - 1 = -(σ + 1) by ring]; field_simp [hσ.ne']
    have h2 : s ^ (σ + 1) * ‖∇ φ (s • θ)‖ ≤ M := by simpa [hsn] using hgrad (s • θ) hsm
    have hcs : |⟪∇ φ (s • θ), θ⟫_ℝ| ≤ M * s ^ (-(σ + 1)) :=
      calc |⟪∇ φ (s • θ), θ⟫_ℝ|
          ≤ ‖∇ φ (s • θ)‖ := by simpa [hθ_norm] using abs_real_inner_le_norm (∇ φ (s • θ)) θ
        _ ≤ M / s ^ (σ + 1) := (le_div_iff₀' (Real.rpow_pos_of_pos hs0 _)).mpr h2
        _ = M * s ^ (-(σ + 1)) := by rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le]
    exact ⟨hdg, hdB, hcs⟩
  have hmono_pos : MonotoneOn (fun s ↦ g s - B s) (Icc r 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r 1) (hg_cont.sub hB_cont)
      (f' := fun s ↦ ⟪∇ φ (s • θ), θ⟫_ℝ - (-M * s ^ (-(σ + 1)))) ?_ ?_
    · rw [interior_Icc]; exact fun s hs ↦ ((hray s hs).1.sub (hray s hs).2.1).hasDerivWithinAt
    · rw [interior_Icc]; intro s hs; linarith [(abs_le.mp (hray s hs).2.2).1]
  have hmono_neg : MonotoneOn (fun s ↦ -g s - B s) (Icc r 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r 1) (hg_cont.neg.sub hB_cont)
      (f' := fun s ↦ -⟪∇ φ (s • θ), θ⟫_ℝ - (-M * s ^ (-(σ + 1)))) ?_ ?_
    · rw [interior_Icc]; exact fun s hs ↦ ((hray s hs).1.neg.sub (hray s hs).2.1).hasDerivWithinAt
    · rw [interior_Icc]; intro s hs; linarith [(abs_le.mp (hray s hs).2.2).2]
  have hg1 : g 1 = 0 := by simpa [g] using hbdry θ (by simpa using hθ_norm)
  have hB1 : B 1 = 0 := by simp [B]
  have hup := hmono_pos ⟨le_rfl, hr1.le⟩ ⟨hr1.le, le_rfl⟩ hr1.le
  have hlo := hmono_neg ⟨le_rfl, hr1.le⟩ ⟨hr1.le, le_rfl⟩ hr1.le
  have hgr : g r = φ x := by simp [g, θ, smul_inv_smul₀ hr0.ne' x]
  have hMσ : 0 ≤ M / σ := div_nonneg hM hσ.le
  have habs : |φ x| ≤ (M / σ) * r ^ (-σ) :=
    abs_le.mpr ⟨by dsimp [B] at hlo; linarith, by dsimp [B] at hup; linarith⟩
  calc r ^ σ * |φ x|
      ≤ r ^ σ * ((M / σ) * r ^ (-σ)) :=
        mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg hr0.le _)
    _ = M / σ := by
        rw [mul_left_comm, ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, mul_one]

/-- **Radial integration bound on `WeightedC1ZeroSpace N p`.** For `1 < p < 2`, `0 ≤ M`, and any
`φ : WeightedC1ZeroSpace N p` with `‖x‖ ^ (sigmaParam p + 1) * ‖∇ φ x‖ ≤ M` on `puncturedBall N 1`,
one has `‖φ‖ ≤ (1 + 1 / sigmaParam p) * M`. -/
theorem WeightedC1ZeroSpace.norm_le_of_weighted_grad_le {N : ℕ} {p M : ℝ}
    (hp_lo : 1 < p) (hp_hi : p < 2) (hM : 0 ≤ M) (φ : WeightedC1ZeroSpace N p)
    (hgrad : ∀ x ∈ puncturedBall N 1,
      ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ≤ M) :
    ‖φ‖ ≤ (1 + 1 / sigmaParam p) * M := by
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp_lo hp_hi
  have habs := weighted_abs_le_of_weighted_grad_le hp_lo hp_hi hM
    φ.contDiffOn' φ.continuousOn_closed'
    (fun x hx ↦ φ.apply_eq_zero_of_mem_sphere hx) hgrad
  refine (WeightedC1ZeroSpace.norm_le_iff (by positivity)).mpr fun x hx ↦ ?_
  calc ‖x‖ ^ sigmaParam p * |φ x| +
        ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖
      ≤ M / sigmaParam p + M := add_le_add (habs x hx) (hgrad x hx)
    _ = (1 + 1 / sigmaParam p) * M := by ring

/-! ### 3. Product Space $X \times X$ & Complete Contraction Ball $\mathcal{F}_R$ -/

/-- The `L¹`-normed product Banach space `X × X` (`‖(φ, ψ)‖ = ‖φ‖ + ‖ψ‖`). -/
abbrev CoupledC1Space (N : ℕ) (p : ℝ) : Type :=
  WithLp 1 (WeightedC1ZeroSpace N p × WeightedC1ZeroSpace N p)

/-- On `CoupledC1Space N p`, `‖z‖ = ‖z.ofLp.1‖ + ‖z.ofLp.2‖`. -/
theorem norm_coupledC1Space {N : ℕ} {p : ℝ} (z : CoupledC1Space N p) :
    ‖z‖ = ‖z.ofLp.1‖ + ‖z.ofLp.2‖ :=
  WithLp.prod_norm_eq_of_L1 z

/-- The contraction domain `ℱ_R = {z ∈ X × X | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R}` inside
`CoupledC1Space N p`. -/
def contractionBall (N : ℕ) (p R : ℝ) : Set (CoupledC1Space N p) :=
  {z | ‖z.ofLp.1‖ ≤ R ∧ ‖z.ofLp.2‖ ≤ R}

/-- Definitional expansion of `contractionBall`. -/
theorem contractionBall_def (N : ℕ) (p R : ℝ) :
    contractionBall N p R = {z : CoupledC1Space N p | ‖z.ofLp.1‖ ≤ R ∧ ‖z.ofLp.2‖ ≤ R} := by rfl

@[simp, grind =]
theorem mem_contractionBall_iff {N : ℕ} {p R : ℝ} {z : CoupledC1Space N p} :
    z ∈ contractionBall N p R ↔ ‖z.ofLp.1‖ ≤ R ∧ ‖z.ofLp.2‖ ≤ R := by rfl

/-- For `0 ≤ R`, `(0, 0)` belongs to `contractionBall N p R`. -/
theorem zero_mem_contractionBall {N : ℕ} {p R : ℝ} (hR : 0 ≤ R) :
    (0 : CoupledC1Space N p) ∈ contractionBall N p R := by simp [hR]

/-- Any pair `z : CoupledC1Space N p` with `‖z‖ ≤ R` belongs to `contractionBall N p R`. -/
theorem mem_contractionBall_of_norm_le {N : ℕ} {p R : ℝ} {z : CoupledC1Space N p}
    (hz : ‖z‖ ≤ R) : z ∈ contractionBall N p R := by
  rw [norm_coupledC1Space] at hz
  exact ⟨by linarith [norm_nonneg z.ofLp.2], by linarith [norm_nonneg z.ofLp.1]⟩

/-- The contraction domain `contractionBall N p R` is closed in `CoupledC1Space N p`. -/
theorem isClosed_contractionBall (N : ℕ) (p R : ℝ) : IsClosed (contractionBall N p R) :=
  (isClosed_le (continuous_norm.comp (WithLp.continuous_fst 1 _ _)) continuous_const).inter
    (isClosed_le (continuous_norm.comp (WithLp.continuous_snd 1 _ _)) continuous_const)

/-- Completeness of `contractionBall N p R` as a closed subset of `CoupledC1Space N p`. -/
noncomputable instance instCompleteSpaceContractionBall (N : ℕ) (p R : ℝ) :
    CompleteSpace (contractionBall N p R) :=
  (isClosed_contractionBall N p R).completeSpace_coe

/-! ### 4. Spherical Mean Vanishing, Closed Subspaces $Y_1$ & $X_1$, and Radial Decomposition -/

/-- Vanishing of `∫_{S^{N-1}} f (r • θ) dσ(θ) = 0` for all `0 < r` with `ENNReal.ofReal r < R`. -/
def hasZeroSphericalMeanOn (N : ℕ) (R : ℝ≥0∞) (f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ENNReal.ofReal r < R →
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, f (r • (θ : EuclideanSpace ℝ (Fin N)))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere = 0

/-- Definitional characterization of `hasZeroSphericalMeanOn`. -/
theorem hasZeroSphericalMeanOn_def (N : ℕ) (R : ℝ≥0∞) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    hasZeroSphericalMeanOn N R f ↔ ∀ r : ℝ, 0 < r → ENNReal.ofReal r < R →
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        f (r • (θ : EuclideanSpace ℝ (Fin N)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere = 0 := by rfl

private lemma smul_sphere_mem_puncturedBall {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    r • (θ : EuclideanSpace ℝ (Fin N)) ∈ puncturedBall N 1 := by
  have hnorm : ‖r • (θ : EuclideanSpace ℝ (Fin N))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
  exact mem_puncturedBall_iff.mpr ⟨hnorm.trans_lt hr1, norm_ne_zero_iff.mp (by linarith)⟩

private lemma smul_sphere_mem_puncturedClosedBall {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    r • (θ : EuclideanSpace ℝ (Fin N)) ∈ puncturedClosedBall N 1 := by
  have hnorm : ‖r • (θ : EuclideanSpace ℝ (Fin N))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
  exact mem_puncturedClosedBall_iff.mpr ⟨hnorm.trans_le hr1, norm_ne_zero_iff.mp (by linarith)⟩

private lemma integrable_sphere_weightedC0 {N : ℕ} {p : ℝ} (f : WeightedC0Space N p)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      f (r • (θ : EuclideanSpace ℝ (Fin N))))
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  have hcont : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      f (r • (θ : EuclideanSpace ℝ (Fin N)))) :=
    f.continuousOn'.comp_continuous (continuous_subtype_val.const_smul r)
      (smul_sphere_mem_puncturedBall hr0 hr1)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_sphere_weightedC1 {N : ℕ} {p : ℝ} (φ : WeightedC1ZeroSpace N p)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      φ (r • (θ : EuclideanSpace ℝ (Fin N))))
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  have hcont : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      φ (r • (θ : EuclideanSpace ℝ (Fin N)))) :=
    φ.continuousOn_closed'.comp_continuous (continuous_subtype_val.const_smul r)
      (smul_sphere_mem_puncturedClosedBall hr0 hr1)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The zero-spherical-mean subspace `Y_1` of `WeightedC0Space N p`. -/
noncomputable def zeroMeanC0Subspace (N : ℕ) (p : ℝ) : Submodule ℝ (WeightedC0Space N p) where
  carrier := {f | hasZeroSphericalMeanOn N 1 f}
  zero_mem' _ _ _ := by simp
  add_mem' {f g} hf hg r hr0 hr1 := by
    have hr_lt : r < 1 :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa [ENNReal.ofReal_one] using hr1)
    simp_rw [WeightedC0Space.add_apply]
    rw [integral_add (integrable_sphere_weightedC0 f hr0 hr_lt)
      (integrable_sphere_weightedC0 g hr0 hr_lt), hf r hr0 hr1, hg r hr0 hr1, add_zero]
  smul_mem' c {f} hf r hr0 hr1 := by
    simp_rw [WeightedC0Space.smul_apply, integral_const_mul, hf r hr0 hr1, mul_zero]

/-- Definitional characterization of `zeroMeanC0Subspace`. -/
theorem zeroMeanC0Subspace_def (N : ℕ) (p : ℝ) :
    (zeroMeanC0Subspace N p : Set (WeightedC0Space N p)) =
      {f : WeightedC0Space N p | hasZeroSphericalMeanOn N 1 f} := by rfl

@[simp, grind =]
theorem mem_zeroMeanC0Subspace_iff {N : ℕ} {p : ℝ} {f : WeightedC0Space N p} :
    f ∈ zeroMeanC0Subspace N p ↔ hasZeroSphericalMeanOn N 1 f := by rfl

/-- The zero-spherical-mean subspace `X_1` of `WeightedC1ZeroSpace N p`. -/
noncomputable def zeroMeanC1Subspace (N : ℕ) (p : ℝ) : Submodule ℝ (WeightedC1ZeroSpace N p) where
  carrier := {φ | ∀ r ∈ Set.Ioc (0 : ℝ) 1,
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      φ (r • (θ : EuclideanSpace ℝ (Fin N)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere = 0}
  zero_mem' _ _ := by simp
  add_mem' {φ ψ} hφ hψ r hr := by
    simp_rw [WeightedC1ZeroSpace.add_apply]
    rw [integral_add (integrable_sphere_weightedC1 φ hr.1 hr.2)
      (integrable_sphere_weightedC1 ψ hr.1 hr.2), hφ r hr, hψ r hr, add_zero]
  smul_mem' c {φ} hφ r hr := by
    simp_rw [WeightedC1ZeroSpace.smul_apply, integral_const_mul, hφ r hr, mul_zero]

/-- Definitional characterization of `zeroMeanC1Subspace`. -/
theorem zeroMeanC1Subspace_def (N : ℕ) (p : ℝ) :
    (zeroMeanC1Subspace N p : Set (WeightedC1ZeroSpace N p)) =
      {φ : WeightedC1ZeroSpace N p | ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          φ (r • (θ : EuclideanSpace ℝ (Fin N)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere = 0} := by rfl

@[simp, grind =]
theorem mem_zeroMeanC1Subspace_iff {N : ℕ} {p : ℝ} {φ : WeightedC1ZeroSpace N p} :
    φ ∈ zeroMeanC1Subspace N p ↔ ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        φ (r • (θ : EuclideanSpace ℝ (Fin N)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere = 0 := by rfl

/-- Equivalence of `φ ∈ zeroMeanC1Subspace N p` (`0 < r ≤ 1`) and `hasZeroSphericalMeanOn N 1 φ`
(`0 < r < 1`) using `φ = 0` on `Metric.sphere 0 1`. -/
theorem mem_zeroMeanC1Subspace_iff_hasZeroSphericalMeanOn {N : ℕ} {p : ℝ}
    {φ : WeightedC1ZeroSpace N p} :
    φ ∈ zeroMeanC1Subspace N p ↔ hasZeroSphericalMeanOn N 1 φ := by
  rw [mem_zeroMeanC1Subspace_iff, hasZeroSphericalMeanOn_def]
  refine ⟨fun h r hr0 hr1 ↦ h r ⟨hr0, ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
    (by simpa [ENNReal.ofReal_one] using hr1)).le⟩, fun h r ⟨hr0, hr1⟩ ↦ ?_⟩
  rcases lt_or_eq_of_le hr1 with hlt | rfl
  · exact h r hr0 (by simpa [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt)
  · simp [one_smul, φ.apply_eq_zero_of_mem_sphere]

private lemma continuous_sphereIntegral_of_bound {N : ℕ} {E : Type*} [PseudoMetricSpace E]
    (Φ : E → EuclideanSpace ℝ (Fin N) → ℝ) {r c : ℝ} (hc : 0 ≤ c)
    (hint : ∀ u : E, Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      Φ u (r • (θ : EuclideanSpace ℝ (Fin N))))
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere)
    (hbdd : ∀ (u v : E) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1),
      |Φ u (r • (θ : EuclideanSpace ℝ (Fin N))) -
        Φ v (r • (θ : EuclideanSpace ℝ (Fin N)))| ≤ c * dist u v) :
    Continuous (fun u : E ↦
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        Φ u (r • (θ : EuclideanSpace ℝ (Fin N)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere
  have hK : 0 ≤ μ.real Set.univ * c := mul_nonneg measureReal_nonneg hc
  refine (LipschitzWith.of_dist_le_mul (K := ⟨μ.real Set.univ * c, hK⟩) fun u v ↦ ?_).continuous
  change dist _ _ ≤ (μ.real Set.univ * c) * dist u v
  rw [Real.dist_eq, ← integral_sub (hint u) (hint v)]
  calc |∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          (Φ u (r • (θ : EuclideanSpace ℝ (Fin N))) -
            Φ v (r • (θ : EuclideanSpace ℝ (Fin N)))) ∂μ|
      ≤ ∫ _θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, (c * dist u v) ∂μ :=
        norm_integral_le_of_norm_le (integrable_const (c * dist u v))
          (ae_of_all _ fun θ ↦ (Real.norm_eq_abs _).trans_le (hbdd u v θ))
    _ = (μ.real Set.univ * c) * dist u v := by rw [integral_const, smul_eq_mul, mul_assoc]

/-- **Closedness of `Y_1` (`zeroMeanC0Subspace N p`) in `WeightedC0Space N p`.** -/
theorem isClosed_zeroMeanC0Subspace (N : ℕ) (p : ℝ) :
    IsClosed (zeroMeanC0Subspace N p : Set (WeightedC0Space N p)) := by
  have heq : (zeroMeanC0Subspace N p : Set (WeightedC0Space N p)) =
      ⋂ (r : ℝ) (_ : 0 < r) (_ : ENNReal.ofReal r < 1),
        (fun f : WeightedC0Space N p ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          f (r • (θ : EuclideanSpace ℝ (Fin N)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere) ⁻¹' {0} := by
    ext f; simp [mem_zeroMeanC0Subspace_iff, hasZeroSphericalMeanOn_def]
  rw [heq]
  refine isClosed_iInter fun r ↦ isClosed_iInter fun hr0 ↦ isClosed_iInter fun hr1 ↦ ?_
  have hr_lt :=
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa [ENNReal.ofReal_one] using hr1)
  refine isClosed_singleton.preimage
    (continuous_sphereIntegral_of_bound (fun f : WeightedC0Space N p ↦ (f : _ → ℝ))
      (inv_nonneg.mpr (Real.rpow_nonneg hr0.le (sigmaParam p + 2)))
      (fun f ↦ integrable_sphere_weightedC0 f hr0 hr_lt) fun f g θ ↦ ?_)
  have hnorm : ‖r • (θ : EuclideanSpace ℝ (Fin N))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
  have hle := (f - g).abs_apply_le_of_mem_puncturedBall (smul_sphere_mem_puncturedBall hr0 hr_lt θ)
  rw [hnorm, WeightedC0Space.sub_apply, ← dist_eq_norm, div_eq_inv_mul] at hle
  exact hle

/-- **Closedness of `X_1` (`zeroMeanC1Subspace N p`) in `WeightedC1ZeroSpace N p`.** -/
theorem isClosed_zeroMeanC1Subspace (N : ℕ) (p : ℝ) :
    IsClosed (zeroMeanC1Subspace N p : Set (WeightedC1ZeroSpace N p)) := by
  have heq : (zeroMeanC1Subspace N p : Set (WeightedC1ZeroSpace N p)) =
      ⋂ (r : ℝ) (_ : r ∈ Set.Ioc (0 : ℝ) 1),
        (fun φ : WeightedC1ZeroSpace N p ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          φ (r • (θ : EuclideanSpace ℝ (Fin N)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere) ⁻¹' {0} := by
    ext φ; simp [mem_zeroMeanC1Subspace_iff]
  rw [heq]
  refine isClosed_iInter fun r ↦ isClosed_iInter fun hr ↦ ?_
  refine isClosed_singleton.preimage
    (continuous_sphereIntegral_of_bound (fun φ : WeightedC1ZeroSpace N p ↦ (φ : _ → ℝ))
      (inv_nonneg.mpr (Real.rpow_nonneg hr.1.le (sigmaParam p)))
      (fun φ ↦ integrable_sphere_weightedC1 φ hr.1 hr.2) fun φ ψ θ ↦ ?_)
  have hnorm : ‖r • (θ : EuclideanSpace ℝ (Fin N))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.1.le]
  have hw : 0 < r ^ sigmaParam p := Real.rpow_pos_of_pos hr.1 _
  have hle := (φ - ψ).weighted_abs_le_norm_of_mem_puncturedClosedBall
    (smul_sphere_mem_puncturedClosedBall hr.1 hr.2 θ)
  rw [hnorm, WeightedC1ZeroSpace.sub_apply, ← dist_eq_norm] at hle
  simpa only [div_eq_inv_mul] using (le_div_iff₀' hw).mpr hle

/-- Completeness of `zeroMeanC0Subspace N p`. -/
noncomputable instance instCompleteSpaceZeroMeanC0Subspace (N : ℕ) (p : ℝ) :
    CompleteSpace (zeroMeanC0Subspace N p) :=
  (isClosed_zeroMeanC0Subspace N p).completeSpace_coe

/-- Completeness of `zeroMeanC1Subspace N p`. -/
noncomputable instance instCompleteSpaceZeroMeanC1Subspace (N : ℕ) (p : ℝ) :
    CompleteSpace (zeroMeanC1Subspace N p) :=
  (isClosed_zeroMeanC1Subspace N p).completeSpace_coe

private lemma continuousOn_sphericalMean_weightedC0 {N : ℕ} {p : ℝ} (f : WeightedC0Space N p) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ TauCeti.sphericalMean f ‖x‖ 0)
      (puncturedBall N 1) := by
  have hrad : ContinuousOn (fun r : ℝ ↦ TauCeti.sphericalMean f r 0) (Ioo 0 1) := fun r₀ hr₀ ↦ by
    let ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N) := Subtype.val
    let W : Set (ℝ × EuclideanSpace ℝ (Fin N)) :=
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ q.1 • q.2) ⁻¹' puncturedBall N 1
    have hW : IsOpen W := (isOpen_puncturedBall N 1).preimage (continuous_fst.smul continuous_snd)
    have hF : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ f (q.1 • q.2)) W :=
      f.continuousOn'.comp (continuous_fst.smul continuous_snd).continuousOn fun _ h ↦ h
    have hint := TauCeti.continuousAt_integral_smul_of_continuousOn
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere)
      (g := fun _ ↦ (1 : ℝ)) (ι := ι) (W := W)
      (integrable_const (1 : ℝ)) continuous_subtype_val hW hF (x₀ := r₀)
      (fun θ ↦ smul_sphere_mem_puncturedBall hr₀.1 hr₀.2 θ)
    refine ((hint.const_smul
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ)⁻¹).congr
      (Eventually.of_forall fun r ↦ ?_)).continuousWithinAt
    simp [TauCeti.sphericalMean_eq_integral, ι]
  exact hrad.comp continuous_norm.continuousOn fun x hx ↦
    ⟨norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx).2, (mem_puncturedBall_iff.mp hx).1⟩

private lemma weighted_sphericalMean_le_norm {N : ℕ} {p : ℝ} (f : WeightedC0Space N p)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    ‖x‖ ^ (sigmaParam p + 2) * |TauCeti.sphericalMean f ‖x‖ 0| ≤ ‖f‖ := by
  obtain ⟨hr1, hx_ne⟩ := mem_puncturedBall_iff.mp hx
  have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere
  have hint : |∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      f (‖x‖ • (θ : EuclideanSpace ℝ (Fin N))) ∂μ| ≤
      μ.real Set.univ * (‖f‖ / ‖x‖ ^ (sigmaParam p + 2)) := by
    calc |∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
            f (‖x‖ • (θ : EuclideanSpace ℝ (Fin N))) ∂μ|
        ≤ ∫ _θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
            (‖f‖ / ‖x‖ ^ (sigmaParam p + 2)) ∂μ := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le
            (integrable_const (μ := μ) (‖f‖ / ‖x‖ ^ (sigmaParam p + 2)))
            (ae_of_all _ fun θ ↦ ?_)
          have hnorm : ‖‖x‖ • (θ : EuclideanSpace ℝ (Fin N))‖ = ‖x‖ := by
            rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
          simpa [Real.norm_eq_abs, hnorm] using
            f.abs_apply_le_of_mem_puncturedBall (smul_sphere_mem_puncturedBall hr0 hr1 θ)
      _ = μ.real Set.univ * (‖f‖ / ‖x‖ ^ (sigmaParam p + 2)) := by rw [integral_const, smul_eq_mul]
  have hmean : |TauCeti.sphericalMean f ‖x‖ 0| ≤ ‖f‖ / ‖x‖ ^ (sigmaParam p + 2) := by
    rw [TauCeti.sphericalMean_eq_integral]
    change |(μ.real Set.univ)⁻¹ • ∫ θ, f (0 + ‖x‖ • (θ : _)) ∂μ| ≤ _
    simp only [zero_add, smul_eq_mul, abs_mul, abs_inv]
    rw [abs_of_nonneg measureReal_nonneg]
    calc (μ.real Set.univ)⁻¹ * |∫ θ, f (‖x‖ • (θ : EuclideanSpace ℝ (Fin N))) ∂μ|
        ≤ ((μ.real Set.univ)⁻¹ * μ.real Set.univ) * (‖f‖ / ‖x‖ ^ (sigmaParam p + 2)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr measureReal_nonneg)
      _ ≤ 1 * (‖f‖ / ‖x‖ ^ (sigmaParam p + 2)) := by
          refine mul_le_mul_of_nonneg_right ?_
            (div_nonneg (norm_nonneg f) (Real.rpow_nonneg hr0.le _))
          by_cases hμ : μ.real Set.univ = 0
          · simp [hμ]
          · rw [inv_mul_cancel₀ hμ]
      _ = ‖f‖ / ‖x‖ ^ (sigmaParam p + 2) := one_mul _
  exact (le_div_iff₀' (Real.rpow_pos_of_pos hr0 _)).mp hmean

private noncomputable def radialMeanC0Linear (N : ℕ) (p : ℝ) :
    WeightedC0Space N p →ₗ[ℝ] WeightedC0Space N p where
  toFun f := WeightedC0Space.ofContinuousOn (fun x ↦ TauCeti.sphericalMean f ‖x‖ 0)
    (continuousOn_sphericalMean_weightedC0 f) (norm_nonneg f)
    fun _ hx ↦ weighted_sphericalMean_le_norm f hx
  map_add' f g := WeightedC0Space.ext_puncturedBall fun x hx ↦ by
    obtain ⟨hr1, hx_ne⟩ := mem_puncturedBall_iff.mp hx
    have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    simp only [WeightedC0Space.add_apply, WeightedC0Space.ofContinuousOn_apply_of_mem _ _ _ _ hx]
    simpa [zero_add] using TauCeti.sphericalMean_add (x := (0 : EuclideanSpace ℝ (Fin N)))
      (by simpa [zero_add] using integrable_sphere_weightedC0 f hr0 hr1)
      (by simpa [zero_add] using integrable_sphere_weightedC0 g hr0 hr1)
  map_smul' c f := WeightedC0Space.ext_puncturedBall fun x hx ↦ by
    simp only [RingHom.id_apply, WeightedC0Space.smul_apply,
      WeightedC0Space.ofContinuousOn_apply_of_mem _ _ _ _ hx]
    simpa [smul_eq_mul] using TauCeti.sphericalMean_smul c (f : _ → ℝ) ‖x‖ 0

/-- Continuous linear operator `f ↦ f_0` on `WeightedC0Space N p` sending `f` to its radial
spherical mean `x ↦ TauCeti.sphericalMean f ‖x‖ 0` on `puncturedBall N 1`. -/
noncomputable def radialMeanC0 {N : ℕ} {p : ℝ} :
    WeightedC0Space N p →L[ℝ] WeightedC0Space N p :=
  (radialMeanC0Linear N p).mkContinuous 1 fun f ↦ by
    rw [one_mul]
    exact WeightedC0Space.norm_ofContinuousOn_le (fun x ↦ TauCeti.sphericalMean f ‖x‖ 0)
      (continuousOn_sphericalMean_weightedC0 f) (norm_nonneg f)
      fun _ hx ↦ weighted_sphericalMean_le_norm f hx

/-- Definitional expansion of `radialMeanC0`. -/
theorem radialMeanC0_def {N : ℕ} {p : ℝ} (f : WeightedC0Space N p) :
    ((radialMeanC0 f : WeightedC0Space N p) : EuclideanSpace ℝ (Fin N) → ℝ) =
      (puncturedBall N 1).indicator (fun x ↦ TauCeti.sphericalMean f ‖x‖ 0) := by rfl

@[simp, grind =]
theorem radialMeanC0_apply_of_mem_puncturedBall {N : ℕ} {p : ℝ} (f : WeightedC0Space N p)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    radialMeanC0 f x = TauCeti.sphericalMean f ‖x‖ 0 := by
  rw [radialMeanC0_def]
  exact Set.indicator_of_mem hx _

/-- **Radial mean norm estimate (`f_0` bound).** `‖radialMeanC0 f‖ ≤ ‖f‖`. -/
theorem norm_radialMeanC0_le {N : ℕ} {p : ℝ} (f : WeightedC0Space N p) :
    ‖radialMeanC0 f‖ ≤ ‖f‖ :=
  WeightedC0Space.norm_ofContinuousOn_le (fun x ↦ TauCeti.sphericalMean f ‖x‖ 0)
    (continuousOn_sphericalMean_weightedC0 f) (norm_nonneg f)
    fun _ hx ↦ weighted_sphericalMean_le_norm f hx

/-- Subtracting the radial spherical mean `radialMeanC0 f` places `f - radialMeanC0 f` in
`zeroMeanC0Subspace N p`. -/
theorem sub_radialMeanC0_mem_zeroMeanC0Subspace {N : ℕ} {p : ℝ} (f : WeightedC0Space N p) :
    f - radialMeanC0 f ∈ zeroMeanC0Subspace N p := by
  rw [mem_zeroMeanC0Subspace_iff, hasZeroSphericalMeanOn_def]; intro r hr0 hr1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun θ ↦ by simpa [Subsingleton.elim (θ : EuclideanSpace ℝ (Fin 0)) 0] using
        norm_eq_of_mem_sphere θ⟩
    exact integral_of_isEmpty
  · have hr_lt :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa [ENNReal.ofReal_one] using hr1)
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have : Nontrivial (EuclideanSpace ℝ (Fin N)) := inferInstance
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere
    have : NeZero μ := ⟨(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere_ne_zero⟩
    have heval : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        (f - radialMeanC0 f) (r • (θ : EuclideanSpace ℝ (Fin N))) =
          f (r • (θ : EuclideanSpace ℝ (Fin N))) - TauCeti.sphericalMean f r 0 := fun θ ↦ by
      have hnorm : ‖r • (θ : EuclideanSpace ℝ (Fin N))‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
      rw [WeightedC0Space.sub_apply, radialMeanC0_apply_of_mem_puncturedBall f
        (smul_sphere_mem_puncturedBall hr0 hr_lt θ), hnorm]
    simp_rw [heval]
    rw [integral_sub (integrable_sphere_weightedC0 f hr0 hr_lt) (integrable_const _),
      integral_const, TauCeti.sphericalMean_eq_integral]
    simp only [zero_add, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ measureReal_univ_ne_zero, one_mul, sub_self]

/-- Continuous linear projection `f ↦ f - radialMeanC0 f` onto `zeroMeanC0Subspace N p`. -/
noncomputable def zeroMeanPartC0 {N : ℕ} {p : ℝ} :
    WeightedC0Space N p →L[ℝ] zeroMeanC0Subspace N p :=
  ContinuousLinearMap.codRestrict (ContinuousLinearMap.id ℝ (WeightedC0Space N p) - radialMeanC0)
    (zeroMeanC0Subspace N p) sub_radialMeanC0_mem_zeroMeanC0Subspace

/-- Definitional expansion of `zeroMeanPartC0`. -/
theorem zeroMeanPartC0_def {N : ℕ} {p : ℝ} :
    (zeroMeanPartC0 : WeightedC0Space N p →L[ℝ] zeroMeanC0Subspace N p) =
      ContinuousLinearMap.codRestrict
        (ContinuousLinearMap.id ℝ (WeightedC0Space N p) - radialMeanC0)
        (zeroMeanC0Subspace N p) sub_radialMeanC0_mem_zeroMeanC0Subspace := by rfl

@[simp, grind =]
theorem coe_zeroMeanPartC0 {N : ℕ} {p : ℝ} (f : WeightedC0Space N p) :
    (zeroMeanPartC0 f : WeightedC0Space N p) = f - radialMeanC0 f := by rfl

/-- **Radial-mean decomposition on `WeightedC0Space N p`.**
`f = radialMeanC0 f + (zeroMeanPartC0 f : WeightedC0Space N p)`. -/
theorem eq_radialMeanC0_add_zeroMeanPartC0 {N : ℕ} {p : ℝ} (f : WeightedC0Space N p) :
    f = radialMeanC0 f + (zeroMeanPartC0 f : WeightedC0Space N p) := by
  rw [coe_zeroMeanPartC0, add_sub_cancel]

/-- **Zero-mean remainder norm estimate (`f_1` bound).**
`‖(zeroMeanPartC0 f : WeightedC0Space N p)‖ ≤ 2 * ‖f‖`. -/
theorem norm_zeroMeanPartC0_le {N : ℕ} {p : ℝ} (f : WeightedC0Space N p) :
    ‖(zeroMeanPartC0 f : WeightedC0Space N p)‖ ≤ 2 * ‖f‖ := by
  rw [coe_zeroMeanPartC0]
  calc ‖f - radialMeanC0 f‖
      ≤ ‖f‖ + ‖radialMeanC0 f‖ := norm_sub_le f (radialMeanC0 f)
    _ ≤ ‖f‖ + ‖f‖ := add_le_add_right (norm_radialMeanC0_le f) ‖f‖
    _ = 2 * ‖f‖ := (two_mul ‖f‖).symm

/-! ### 5. Extended-Radius Weighted $C^1_0$ Predicate (`isWeightedC1ZeroOn`) -/

/-- Extended-radius weighted `C¹` zero-boundary predicate on `puncturedDomain N R` (`R ∈ ℝ≥0∞`). -/
def isWeightedC1ZeroOn (N : ℕ) (p : ℝ) (R : ℝ≥0∞) (φ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiffOn ℝ 1 φ (puncturedDomain N R) ∧
  (∀ r : ℝ, 0 < r → R = ENNReal.ofReal r →
    ContinuousOn φ (puncturedClosedBall N r) ∧ ∀ x ∈ Metric.sphere 0 r, φ x = 0) ∧
  (∃ C ≥ 0, ∀ x ∈ puncturedDomain N R,
    ‖x‖ ^ sigmaParam p * |φ x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ φ x‖ ≤ C)

/-- Definitional characterization of `isWeightedC1ZeroOn`. -/
theorem isWeightedC1ZeroOn_def (N : ℕ) (p : ℝ) (R : ℝ≥0∞) (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    isWeightedC1ZeroOn N p R φ ↔
      ContDiffOn ℝ 1 φ (puncturedDomain N R) ∧
      (∀ r : ℝ, 0 < r → R = ENNReal.ofReal r →
        ContinuousOn φ (puncturedClosedBall N r) ∧ ∀ x ∈ Metric.sphere 0 r, φ x = 0) ∧
      (∃ C ≥ 0, ∀ x ∈ puncturedDomain N R,
        ‖x‖ ^ sigmaParam p * |φ x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ φ x‖ ≤ C) := by rfl

/-- Every element `φ : WeightedC1ZeroSpace N p` satisfies `isWeightedC1ZeroOn N p 1 φ`. -/
theorem isWeightedC1ZeroOn_one_of_mem {N : ℕ} {p : ℝ} (φ : WeightedC1ZeroSpace N p) :
    isWeightedC1ZeroOn N p 1 φ := by
  rw [isWeightedC1ZeroOn_def, puncturedDomain_one, coe_puncturedBallOpens]
  refine ⟨φ.contDiffOn', fun r hr0 hr1 ↦ ?_, ?_⟩
  · have hr_eq : r = 1 := by
      simpa [ENNReal.toReal_ofReal hr0.le] using (congrArg ENNReal.toReal hr1).symm
    subst hr_eq
    exact ⟨φ.continuousOn_closed', fun x hx ↦ φ.apply_eq_zero_of_mem_sphere hx⟩
  · obtain ⟨C, hC0, hC⟩ := φ.bdd_weighted
    exact ⟨C, hC0, fun x hx ↦ hC x (mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hx))⟩

end Papers.arxiv_2503_09818
