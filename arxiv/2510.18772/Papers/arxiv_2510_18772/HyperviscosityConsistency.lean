module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miha Rot, Žiga Vaupotič, Andrej
   Kolar-Požun, Gregor Kosec, "Adaptive hyperviscosity stabilisation for the RBF-FD method in
   solving advection-dominated transport equations", arXiv:2510.18772,
   https://arxiv.org/abs/2510.18772, DOI: https://doi.org/10.1016/j.jcp.2026.114828. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.ErrorBounds
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2510_18772.SpatialDiscretization

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuous Hyperviscosity Consistency and Voronoi $L^\infty$-to-$L^2_h$ Norm Conversion

Continuous consistency analysis of artificial hyperviscosity
$(-1)^{\alpha + 1} \gamma \Delta^\alpha$, Fourier-mode vanishing-hyperviscosity convergence as
$h \to 0$, discrete $L^2_h$-to-$L^\infty(\Omega)$ norm conversion, and Lebesgue nullity of Voronoi
cell boundaries under standard Lean axioms for Miha Rot, Žiga Vaupotič, Andrej Kolar-Požun, and
Gregor Kosec, *Adaptive hyperviscosity stabilisation for the RBF-FD method in solving
advection-dominated transport equations* (`arXiv:2510.18772`, Section 3 and Subsection 3.2).
Discrete RBF-FD $h^{-2\alpha}$ inverse scaling, condition-number growth, and end-to-end
stabilisation consistency live in `Papers.«arxiv-2510.18772».DiscreteInverseScaling` and
`Papers.«arxiv-2510.18772».StabilisationConsistency`.

## Main declarations
- `hyperviscosityTerm`, `hyperviscosity_pde_defect_eq`, `abs_hyperviscosity_pde_defect_le`,
  `hyperviscousAdvectionMode`, `satisfiesHyperviscousAdvection_hyperviscousAdvectionMode`,
  `abs_hyperviscousAdvectionMode_sub_cos_le`, `tendsto_hyperviscousAdvectionMode_cos`.
- `discreteL2Norm_sq_le_vol_mul_sup'_sq`, `discreteL2Norm_le_sqrt_vol_mul`,
  `discreteL2Norm_le_sqrt_vol_mul_of_abs_le`, `abs_le_toReal_eLpNorm_top_of_continuousOn`,
  `discreteL2Norm_le_sqrt_vol_mul_eLpNorm_top`.
- `volume_bisectorHyperplane_eq_zero`, `volume_compl_iUnion_openVoronoiCell_eq_zero`,
  `volume_frontier_voronoiCell_eq_zero`, `eLpNorm_top_eq_iSup_openVoronoiCell`,
  `eLpNorm_top_eq_iSup_voronoiCell`,
  `discreteL2Norm_le_sqrt_vol_mul_eLpNorm_top_of_openVoronoiCell`.

## Source correspondence
- `adaptiveHyperviscosity.tex` (`arXiv:2510.18772`):
  `\label{eq:hipscheme}` (lines 242–245), `\label{sec:consistency}` (lines 393–398),
  `\label{eq:normConversion}` and Voronoi boundary nullity (lines 407–413).
-/

public section

namespace Papers.arxiv_2510_18772

open Filter Function InnerProductSpace Laplacian MeasureTheory RadialBasis Set
open scoped ContDiff ENNReal Gradient Matrix Pointwise RealInnerProductSpace Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Continuous Hyperviscosity Operator and Vanishing-Hyperviscosity Mode Convergence -/

/-- Continuous artificial hyperviscosity operator $(-1)^{\alpha + 1} \gamma \Delta^\alpha u(x)$. -/
noncomputable def hyperviscosityTerm {d : ℕ} (α : ℕ) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hyperviscositySign α * γ * iteratedLaplacian α u x
theorem hyperviscosityTerm_def {d : ℕ} (α : ℕ) (γ : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    hyperviscosityTerm α γ u = fun x ↦ hyperviscositySign α * γ * iteratedLaplacian α u x := by rfl
@[simp, grind =] theorem hyperviscosityTerm_apply {d : ℕ} (α : ℕ) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hyperviscosityTerm α γ u x = hyperviscositySign α * γ * iteratedLaplacian α u x := by rfl
@[simp] theorem hyperviscosityTerm_zero_gamma {d : ℕ} (α : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    hyperviscosityTerm α 0 u = 0 := by ext x; simp

private lemma even_pow_nonneg (a : ℝ) (α : ℕ) : 0 ≤ a ^ (2 * α) := by
  rw [pow_mul]; exact pow_nonneg (sq_nonneg a) α
private lemma abs_hyperviscositySign (α : ℕ) : |hyperviscositySign α| = 1 := by
  rw [hyperviscositySign_def, abs_pow, abs_neg, abs_one, one_pow]
/-- **Continuous PDE consistency defect** under $\gamma(c) = c h^{2\alpha}$. -/
theorem hyperviscosity_pde_defect_eq {d : ℕ} (α : ℕ) (c h : ℝ)
    {N_op : (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hsol : deriv (u x) t + N_op u x t = 0) :
    deriv (u x) t + N_op u x t -
        hyperviscosityTerm α (hyperviscosityGamma α c h) (fun y ↦ u y t) x =
      -hyperviscositySign α * (c * h ^ (2 * α)) * iteratedLaplacian α (fun y ↦ u y t) x := by
  rw [hsol, zero_sub, hyperviscosityTerm_apply, hyperviscosityGamma_def]; ring
/-- **$O(h^{2\alpha})$ continuous PDE defect bound** for $\partial_t u + \mathcal{N}(u) = 0$. -/
theorem abs_hyperviscosity_pde_defect_le {d : ℕ} (α : ℕ) (c h : ℝ)
    {N_op : (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hsol : deriv (u x) t + N_op u x t = 0) :
    |deriv (u x) t + N_op u x t -
        hyperviscosityTerm α (hyperviscosityGamma α c h) (fun y ↦ u y t) x| ≤
      |c| * |iteratedLaplacian α (fun y ↦ u y t) x| * h ^ (2 * α) := by
  rw [hyperviscosity_pde_defect_eq α c h hsol, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_hyperviscositySign, one_mul, abs_of_nonneg (even_pow_nonneg h α)]; exact le_of_eq (by ring)
/-- Exact hyperviscous linear advection mode solution on $\mathbb{R}^d$. -/
noncomputable def hyperviscousAdvectionMode {d : ℕ} (α : ℕ) (γ : ℝ)
    (β ξ x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  Real.exp (-γ * ‖ξ‖ ^ (2 * α) * t) * Real.cos ⟪ξ, x - t • β⟫_ℝ
theorem hyperviscousAdvectionMode_def {d : ℕ} (α : ℕ) (γ : ℝ)
    (β ξ x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : hyperviscousAdvectionMode α γ β ξ x t =
      Real.exp (-γ * ‖ξ‖ ^ (2 * α) * t) * Real.cos ⟪ξ, x - t • β⟫_ℝ := by rfl
@[simp, grind =] theorem hyperviscousAdvectionMode_zero_gamma {d : ℕ} (α : ℕ)
    (β ξ x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    hyperviscousAdvectionMode α 0 β ξ x t = Real.cos ⟪ξ, x - t • β⟫_ℝ := by
  simp [hyperviscousAdvectionMode_def]
private lemma contDiff_cos_inner {d : ℕ} (ξ a : Euc d) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y : Euc d ↦ Real.cos ⟪ξ, y - a⟫_ℝ) :=
  Real.contDiff_cos.comp ((innerSL ℝ ξ).contDiff.comp (contDiff_id.sub contDiff_const))
private lemma hasFDerivAt_phase {d : ℕ} (ξ a x : Euc d) :
    HasFDerivAt (fun y : Euc d ↦ ⟪ξ, y - a⟫_ℝ) (innerSL ℝ ξ) x :=
  ((innerSL ℝ ξ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)).congr_fderiv
    (ContinuousLinearMap.comp_id _)
private lemma hasFDerivAt_cos_inner {d : ℕ} (ξ a x : Euc d) :
    HasFDerivAt (fun y : Euc d ↦ Real.cos ⟪ξ, y - a⟫_ℝ)
      ((-Real.sin ⟪ξ, x - a⟫_ℝ) • innerSL ℝ ξ) x := (hasFDerivAt_phase ξ a x).cos
private lemma laplacian_cos_inner {d : ℕ} (ξ a : Euc d) :
    Δ (fun y : Euc d ↦ Real.cos ⟪ξ, y - a⟫_ℝ) = fun x ↦ -(‖ξ‖ ^ 2) * Real.cos ⟪ξ, x - a⟫_ℝ := by
  ext x; let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hfd : fderiv ℝ (fun y ↦ Real.cos ⟪ξ, y - a⟫_ℝ) =
      fun y ↦ (-Real.sin ⟪ξ, y - a⟫_ℝ) • innerSL ℝ ξ :=
    funext fun y ↦ (hasFDerivAt_cos_inner ξ a y).fderiv
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ Real.cos ⟪ξ, y - a⟫_ℝ)) x := by
    rw [hfd]; exact (((hasFDerivAt_phase ξ a x).sin.neg).smul_const (innerSL ℝ ξ)).differentiableAt
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff2, hfd]
  have hterm : ∀ i : Fin d, fderiv ℝ (fun y ↦ ((-Real.sin ⟪ξ, y - a⟫_ℝ) • innerSL ℝ ξ) (b i))
      x (b i) = -Real.cos ⟪ξ, x - a⟫_ℝ * (ξ i) ^ 2 := fun i ↦ by
    have hd : HasFDerivAt (fun y ↦ -Real.sin ⟪ξ, y - a⟫_ℝ * ⟪ξ, b i⟫_ℝ) _ x :=
      ((hasFDerivAt_phase ξ a x).sin.neg).mul_const ⟪ξ, b i⟫_ℝ
    have hfn : (fun y ↦ ((-Real.sin ⟪ξ, y - a⟫_ℝ) • innerSL ℝ ξ) (b i)) =
        fun y ↦ -Real.sin ⟪ξ, y - a⟫_ℝ * ⟪ξ, b i⟫_ℝ := funext fun _ ↦ by simp [innerSL_apply_apply]
    have hbi : ⟪ξ, b i⟫_ℝ = ξ i := by simp [b, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
    rw [hfn, hd.fderiv]; simp [innerSL_apply_apply, hbi]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hnorm : (∑ i : Fin d, (ξ i) ^ 2) = ‖ξ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]; ring
private lemma iteratedLaplacian_cos_inner {d : ℕ} (α : ℕ) (ξ a : Euc d) :
    iteratedLaplacian α (fun y : Euc d ↦ Real.cos ⟪ξ, y - a⟫_ℝ) =
      fun x ↦ (-(‖ξ‖ ^ 2)) ^ α * Real.cos ⟪ξ, x - a⟫_ℝ := by
  induction α with
  | zero => ext x; simp
  | succ m ih =>
    ext x; rw [iteratedLaplacian_succ', laplacian_cos_inner]
    change iteratedLaplacian m ((-(‖ξ‖ ^ 2)) • fun y ↦ Real.cos ⟪ξ, y - a⟫_ℝ) x = _
    rw [(iteratedLaplacian_smul_nhds (-(‖ξ‖ ^ 2)) (contDiff_cos_inner ξ a).contDiffAt).eq_of_nhds,
      Pi.smul_apply, ih, smul_eq_mul, pow_succ]; ring
/-- **Exact hyperviscous linear advection solution** for `hyperviscousAdvectionMode α γ β ξ`. -/
theorem satisfiesHyperviscousAdvection_hyperviscousAdvectionMode {d : ℕ} (α : ℕ) (γ : ℝ)
    (β ξ x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (hyperviscousAdvectionMode α γ β ξ x) t +
        ⟪β, ∇ (fun y ↦ hyperviscousAdvectionMode α γ β ξ y t) x⟫_ℝ =
      hyperviscosityTerm α γ (fun y ↦ hyperviscousAdvectionMode α γ β ξ y t) x := by
  let E : ℝ → ℝ := fun s ↦ Real.exp (-γ * ‖ξ‖ ^ (2 * α) * s)
  have hE : HasDerivAt E ((-γ * ‖ξ‖ ^ (2 * α)) * E t) t :=
    (((hasDerivAt_id t).const_mul (-γ * ‖ξ‖ ^ (2 * α))).exp).congr_deriv (by dsimp [E]; ring)
  have hshift : HasDerivAt (fun s : ℝ ↦ x - s • β) (-β) t :=
    (((hasDerivAt_id t).smul_const β).congr_deriv (one_smul ℝ β)).const_sub x
  have hphase_t : HasDerivAt (fun s : ℝ ↦ ⟪ξ, x - s • β⟫_ℝ) (-⟪ξ, β⟫_ℝ) t :=
    ((innerSL ℝ ξ).hasFDerivAt.comp_hasDerivAt t hshift).congr_deriv
      (by simp [innerSL_apply_apply, inner_neg_right])
  have hcos_t : HasDerivAt (fun s : ℝ ↦ Real.cos ⟪ξ, x - s • β⟫_ℝ)
      (Real.sin ⟪ξ, x - t • β⟫_ℝ * ⟪ξ, β⟫_ℝ) t := hphase_t.cos.congr_deriv (by ring)
  have ht : deriv (hyperviscousAdvectionMode α γ β ξ x) t =
      (-γ * ‖ξ‖ ^ (2 * α)) * E t * Real.cos ⟪ξ, x - t • β⟫_ℝ +
        E t * (Real.sin ⟪ξ, x - t • β⟫_ℝ * ⟪ξ, β⟫_ℝ) := by
    rw [funext (hyperviscousAdvectionMode_def α γ β ξ x)]
    exact (hE.mul hcos_t).deriv.trans (by ring)
  have hfn_x : (fun y ↦ hyperviscousAdvectionMode α γ β ξ y t) =
      E t • fun y ↦ Real.cos ⟪ξ, y - t • β⟫_ℝ :=
    funext fun y ↦ hyperviscousAdvectionMode_def α γ β ξ y t
  have hx_grad : ⟪β, ∇ (fun y ↦ hyperviscousAdvectionMode α γ β ξ y t) x⟫_ℝ =
      -E t * (Real.sin ⟪ξ, x - t • β⟫_ℝ * ⟪ξ, β⟫_ℝ) := by
    have hfd : HasFDerivAt (fun y ↦ hyperviscousAdvectionMode α γ β ξ y t)
        (E t • ((-Real.sin ⟪ξ, x - t • β⟫_ℝ) • innerSL ℝ ξ)) x := by
      rw [hfn_x]; exact (hasFDerivAt_cos_inner ξ (t • β) x).const_mul (E t)
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv]
    simp [innerSL_apply_apply]
  have hlap : iteratedLaplacian α (fun y ↦ hyperviscousAdvectionMode α γ β ξ y t) x =
      E t * ((-(‖ξ‖ ^ 2)) ^ α * Real.cos ⟪ξ, x - t • β⟫_ℝ) := by
    rw [hfn_x, (iteratedLaplacian_smul_nhds (E t)
      (contDiff_cos_inner ξ (t • β)).contDiffAt).eq_of_nhds, Pi.smul_apply,
      iteratedLaplacian_cos_inner, smul_eq_mul]
  rw [ht, hx_grad, hyperviscosityTerm_apply, hlap]
  linear_combination E t * Real.cos ⟪ξ, x - t • β⟫_ℝ *
    (hyperviscositySign_fourier_symbol α γ ‖ξ‖).symm
/-- **Uniform $O(h^{2\alpha})$ vanishing-hyperviscosity convergence bound** ($c, t \ge 0$). -/
theorem abs_hyperviscousAdvectionMode_sub_cos_le {d : ℕ} (α : ℕ) {c t : ℝ} (hc : 0 ≤ c)
    (ht : 0 ≤ t) (h : ℝ) (β ξ x : EuclideanSpace ℝ (Fin d)) :
    |hyperviscousAdvectionMode α (hyperviscosityGamma α c h) β ξ x t -
        Real.cos ⟪ξ, x - t • β⟫_ℝ| ≤ c * t * ‖ξ‖ ^ (2 * α) * h ^ (2 * α) := by
  let s : ℝ := c * t * ‖ξ‖ ^ (2 * α) * h ^ (2 * α)
  have hs : 0 ≤ s :=
    mul_nonneg (mul_nonneg (mul_nonneg hc ht) (even_pow_nonneg ‖ξ‖ α)) (even_pow_nonneg h α)
  rw [hyperviscousAdvectionMode_def, show -hyperviscosityGamma α c h * ‖ξ‖ ^ (2 * α) * t = -s by
    rw [hyperviscosityGamma_def]; ring,
    show Real.exp (-s) * Real.cos ⟪ξ, x - t • β⟫_ℝ - Real.cos ⟪ξ, x - t • β⟫_ℝ =
      (Real.exp (-s) - 1) * Real.cos ⟪ξ, x - t • β⟫_ℝ by ring, abs_mul]
  have habs_exp : |Real.exp (-s) - 1| ≤ s := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))), neg_sub]
    linarith [Real.add_one_le_exp (-s)]
  exact (mul_le_mul habs_exp (Real.abs_cos_le_one _) (abs_nonneg _) hs).trans_eq (mul_one s)
/-- **Vanishing-hyperviscosity limit ($h \to 0$)** when $1 \le \alpha$. -/
theorem tendsto_hyperviscousAdvectionMode_cos {d : ℕ} {α : ℕ} (hα : 1 ≤ α) (c : ℝ)
    (β ξ x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Tendsto (fun h ↦ hyperviscousAdvectionMode α (hyperviscosityGamma α c h) β ξ x t -
        Real.cos ⟪ξ, x - t • β⟫_ℝ) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous fun h : ℝ ↦
      hyperviscousAdvectionMode α (hyperviscosityGamma α c h) β ξ x t -
        Real.cos ⟪ξ, x - t • β⟫_ℝ := by
    simp only [hyperviscousAdvectionMode_def, hyperviscosityGamma_def]; fun_prop
  have h0 : hyperviscousAdvectionMode α (hyperviscosityGamma α c 0) β ξ x t -
      Real.cos ⟪ξ, x - t • β⟫_ℝ = 0 := by
    rw [hyperviscosityGamma_def, zero_pow (by omega), mul_zero,
      hyperviscousAdvectionMode_zero_gamma, sub_self]
  simpa [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto

/-! ### 2. $L^\infty$-to-$L^2_h$ Norm Conversion and Null-Measure Voronoi Boundaries -/
/-- **Nodal maximum bound**: $\|w\|_h^2 \le |\Omega| \max_{i \in \nu} w(X_i)^2$. -/
theorem discreteL2Norm_sq_le_vol_mul_sup'_sq {d : ℕ} {ν : Type*} [Fintype ν] [Nonempty ν]
    {volΩ : ℝ} (hvol : 0 ≤ volΩ) (X : ν → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteL2Norm volΩ (fun i ↦ w (X i)) ^ 2 ≤
      volΩ * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w (X i) ^ 2) := by
  let M2 : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w (X i) ^ 2)
  have hcard : (0 : ℝ) < Fintype.card ν := Nat.cast_pos.mpr Fintype.card_pos
  rw [discreteL2Norm_sq hvol]
  have hsum : (∑ i : ν, w (X i) ^ 2) ≤ (Fintype.card ν : ℝ) * M2 := by
    simpa [M2] using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ w (X i) ^ 2) M2
      fun i hi ↦ Finset.le_sup' (fun j ↦ w (X j) ^ 2) hi
  exact (mul_le_mul_of_nonneg_left hsum (div_nonneg hvol hcard.le)).trans_eq
    (by dsimp [M2]; field_simp [hcard.ne'])
/-- **Pointwise vector bound**: $|u_i| \le M \implies \|u\|_h \le \sqrt{|\Omega|} M$. -/
theorem discreteL2Norm_le_sqrt_vol_mul {ν : Type*} [Fintype ν]
    {volΩ M : ℝ} (hvol : 0 ≤ volΩ) (hM : 0 ≤ M) {u : ν → ℝ} (hu : ∀ i, |u i| ≤ M) :
    discreteL2Norm volΩ u ≤ Real.sqrt volΩ * M := by
  rcases isEmpty_or_nonempty ν with _ | _
  · rw [Subsingleton.elim u 0, discreteL2Norm_zero]; exact mul_nonneg (Real.sqrt_nonneg _) hM
  · have hcard : (0 : ℝ) < Fintype.card ν := Nat.cast_pos.mpr Fintype.card_pos
    have hsq_sum : (∑ i : ν, (u i) ^ 2) ≤ (Fintype.card ν : ℝ) * M ^ 2 := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ (u i) ^ 2) (M ^ 2) fun i _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
    have hsq : discreteL2Norm volΩ u ^ 2 ≤ (Real.sqrt volΩ * M) ^ 2 := by
      rw [discreteL2Norm_sq hvol, mul_pow, Real.sq_sqrt hvol]
      exact (mul_le_mul_of_nonneg_left hsq_sum (div_nonneg hvol hcard.le)).trans_eq
        (by field_simp [hcard.ne'])
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hM)
/-- **Pointwise nodal bound**: $|w(X_i)| \le M \implies \|w\|_h \le \sqrt{|\Omega|} M$. -/
theorem discreteL2Norm_le_sqrt_vol_mul_of_abs_le {d : ℕ} {ν : Type*} [Fintype ν]
    {volΩ M : ℝ} (hvol : 0 ≤ volΩ) (hM : 0 ≤ M) (X : ν → EuclideanSpace ℝ (Fin d))
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ i, |w (X i)| ≤ M) :
    discreteL2Norm volΩ (fun i ↦ w (X i)) ≤ Real.sqrt volΩ * M :=
  discreteL2Norm_le_sqrt_vol_mul hvol hM hw
/-- **Pointwise $L^\infty(\Omega)$ control for continuous functions on open domains**. -/
theorem abs_le_toReal_eLpNorm_top_of_continuousOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContinuousOn w Ω)
    (hfin : eLpNorm w ⊤ (volume.restrict Ω) ≠ ⊤) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    |w x| ≤ (eLpNorm w ⊤ (volume.restrict Ω)).toReal := by
  let E := eLpNorm w ⊤ (volume.restrict Ω)
  by_contra hlt; push Not at hlt
  have hcont_at : ContinuousAt (fun y ↦ |w y|) x :=
    (continuous_abs.comp_continuousOn hw).continuousAt (hΩ.mem_nhds hx)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.inter_mem (hΩ.mem_nhds hx) (hcont_at.eventually (isOpen_Ioi.mem_nhds hlt)))
  have hae : ∀ᵐ y ∂volume.restrict Ω, ‖w y‖ₑ ≤ E := by
    change ∀ᵐ y ∂volume.restrict Ω, ‖w y‖ₑ ≤ eLpNorm w ⊤ (volume.restrict Ω)
    rw [eLpNorm_exponent_top (aestronglyMeasurable_of_eLpNorm_ne_top hfin)]
    exact ae_le_eLpNormEssSup
  have hsub : Metric.ball x r ⊆ {y | ¬ ‖w y‖ₑ ≤ E} := fun y hy hle ↦ by
    have hE_eq : ENNReal.ofReal E.toReal = E := ENNReal.ofReal_toReal hfin
    have hwy_eq : ENNReal.ofReal |w y| = ‖w y‖ₑ := (Real.eNorm_eq_ofReal_abs (w y)).symm
    exact not_lt_of_ge
      ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (by rwa [hwy_eq, hE_eq]))
      (hball y hy).2
  have hzero : (volume.restrict Ω) (Metric.ball x r) = 0 := measure_mono_null hsub (ae_iff.mp hae)
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    inter_eq_self_of_subset_left (fun y hy ↦ (hball y hy).1)] at hzero
  exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne' hzero
/-- **Discrete $L^2_h$-to-$L^\infty(\Omega)$ norm conversion** on open $\Omega$. -/
theorem discreteL2Norm_le_sqrt_vol_mul_eLpNorm_top {d : ℕ} {ν : Type*} [Fintype ν]
    {volΩ : ℝ} (hvol : 0 ≤ volΩ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContinuousOn w Ω)
    (hfin : eLpNorm w ⊤ (volume.restrict Ω) ≠ ⊤)
    {X : ν → EuclideanSpace ℝ (Fin d)} (hXΩ : ∀ i, X i ∈ Ω) :
    discreteL2Norm volΩ (fun i ↦ w (X i)) ≤
      Real.sqrt volΩ * (eLpNorm w ⊤ (volume.restrict Ω)).toReal :=
  discreteL2Norm_le_sqrt_vol_mul_of_abs_le hvol ENNReal.toReal_nonneg X fun i ↦
    abs_le_toReal_eLpNorm_top_of_continuousOn hΩ hw hfin (hXΩ i)
/-- **Lebesgue nullity of bisector hyperplanes** for $x \ne z$ in $\mathbb{R}^d$. -/
theorem volume_bisectorHyperplane_eq_zero {d : ℕ}
    {x z : EuclideanSpace ℝ (Fin d)} (hxz : x ≠ z) :
    volume {y : EuclideanSpace ℝ (Fin d) | dist y x = dist y z} = 0 := by
  let v : Euc d := z - x
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hxz.symm
  let m : Euc d := ((‖z‖ ^ 2 - ‖x‖ ^ 2) / (2 * ‖v‖ ^ 2)) • v
  let K : Submodule ℝ (Euc d) := LinearMap.ker (innerSL ℝ v).toLinearMap
  let H : AffineSubspace ℝ (Euc d) := AffineSubspace.mk' m K
  have hK_ne : K ≠ ⊤ := fun htop ↦
    hv_ne (by simpa [K, innerSL_apply_apply] using (htop ▸ Submodule.mem_top : v ∈ K))
  have hH_ne : H ≠ ⊤ := fun hH ↦ hK_ne <| by
    simpa [H, AffineSubspace.direction_mk', AffineSubspace.direction_top] using
      congrArg AffineSubspace.direction hH
  have hm_eq : 2 * ⟪m, v⟫_ℝ = ‖z‖ ^ 2 - ‖x‖ ^ 2 := by
    have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
    rw [inner_smul_left, real_inner_self_eq_norm_sq]; simp; field_simp [hv2]
  have hsub : {y : Euc d | dist y x = dist y z} ⊆ (H : Set _) := fun y hy ↦ by
    have h1 := Metric.mem_bisectorHalfSpace_iff.mp
      (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.mp hy.le)
    have h2 := Metric.mem_bisectorHalfSpace_iff.mp
      (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.mp hy.symm.le)
    have hneg : ⟪y, x - z⟫_ℝ = -⟪y, v⟫_ℝ := by rw [show x - z = -v by simp [v], inner_neg_right]
    rw [SetLike.mem_coe, AffineSubspace.mem_mk']
    change ⟪v, y -ᵥ m⟫_ℝ = 0; rw [vsub_eq_sub, real_inner_comm, inner_sub_left]; linarith
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume H hH_ne)
/-- **Lebesgue nullity of the Voronoi skeleton**. -/
theorem volume_compl_iUnion_openVoronoiCell_eq_zero {d : ℕ} {ν : Type*} [Finite ν] [Nonempty ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) :
    volume ((⋃ i : ν, Metric.openVoronoiCell (Set.range X) (X i))ᶜ) = 0 := by
  cases nonempty_fintype ν
  let B : ν × ν → Set (Euc d) := fun p ↦
    if X p.1 = X p.2 then ∅ else {y | dist y (X p.1) = dist y (X p.2)}
  have hsub : (⋃ i : ν, Metric.openVoronoiCell (Set.range X) (X i))ᶜ ⊆ ⋃ p : ν × ν, B p := by
    intro y hy; let i := nearestNode X y
    have hnot : y ∉ Metric.openVoronoiCell (Set.range X) (X i) := fun ho ↦
      hy (mem_iUnion.mpr ⟨i, ho⟩)
    rw [Metric.openVoronoiCell_eq_biInter_openBisectorHalfSpace] at hnot
    simp only [mem_iInter, not_forall] at hnot; obtain ⟨_, ⟨⟨j, rfl⟩, hj_ne⟩, hnot_lt⟩ := hnot
    have hij_ne : X i ≠ X j := fun heq ↦ hj_ne (mem_singleton_iff.mpr heq.symm)
    have hle : dist y (X i) ≤ dist y (X j) := by
      simpa [dist_eq_norm] using norm_sub_nearestNode_le X y j
    have heq : dist y (X i) = dist y (X j) := le_antisymm hle <| not_lt.mp <|
      (Metric.dist_lt_dist_iff_mem_openBisectorHalfSpace (x := X i) (z := X j) (y := y)).not.mpr
        hnot_lt
    exact mem_iUnion.mpr ⟨(i, j), by simp [B, hij_ne, heq]⟩
  refine measure_mono_null hsub (measure_iUnion_null fun p ↦ ?_)
  dsimp only [B]; split_ifs with hp
  · exact measure_empty
  · exact volume_bisectorHyperplane_eq_zero hp
/-- **Lebesgue nullity of Voronoi cell boundaries** $\partial K_i$. -/
theorem volume_frontier_voronoiCell_eq_zero {d : ℕ} {ν : Type*} [Finite ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (i : ν) :
    volume (frontier (Metric.voronoiCell (Set.range X) (X i))) = 0 := by
  have : Nonempty ν := ⟨i⟩
  have hsub : frontier (Metric.voronoiCell (Set.range X) (X i)) ⊆
      (⋃ j : ν, Metric.openVoronoiCell (Set.range X) (X j))ᶜ := by
    intro y ⟨hy_cl, hy_not_int⟩ hj_un
    rw [(Metric.isClosed_voronoiCell (Set.range X) (X i)).closure_eq] at hy_cl
    obtain ⟨j, hj⟩ := mem_iUnion.mp hj_un
    by_cases hij : X j = X i
    · rw [hij] at hj
      have hopen := Metric.isOpen_openVoronoiCell_of_finite (Set.finite_range X) (X i)
      have hcell : Metric.openVoronoiCell (Set.range X) (X i) ⊆
          Metric.voronoiCell (Set.range X) (X i) := fun z hz ↦ by
        rw [Metric.mem_voronoiCell_iff]; rintro _ ⟨k, rfl⟩
        by_cases hki : X k = X i
        · rw [hki]
        · rw [Metric.openVoronoiCell_eq_biInter_openBisectorHalfSpace] at hz
          exact (Metric.dist_lt_dist_iff_mem_openBisectorHalfSpace.mpr
            (mem_iInter₂.mp hz (X k) ⟨⟨k, rfl⟩, hki⟩)).le
      exact hy_not_int (interior_maximal hcell hopen hj)
    · rw [Metric.openVoronoiCell_eq_biInter_openBisectorHalfSpace] at hj
      exact (not_lt_of_ge (Metric.mem_voronoiCell_iff.mp hy_cl (X j) ⟨j, rfl⟩))
        (Metric.dist_lt_dist_iff_mem_openBisectorHalfSpace.mpr
          (mem_iInter₂.mp hj (X i) ⟨⟨i, rfl⟩, Ne.symm hij⟩))
  exact measure_mono_null hsub (volume_compl_iUnion_openVoronoiCell_eq_zero X)

/-- **Voronoi-interior $L^\infty(\Omega)$ decomposition** (`arXiv:2510.18772`, line 412): because
the Voronoi bisector skeleton has Lebesgue measure zero, $\|w\|_{L^\infty(\Omega)}$ equals the
maximum essential supremum across the open Voronoi cells $\Omega \cap K_i^\circ$. -/
theorem eLpNorm_top_eq_iSup_openVoronoiCell {d : ℕ} {ν : Type*} [Finite ν] [Nonempty ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    eLpNorm w ⊤ (volume.restrict Ω) =
      ⨆ i : ν,
        eLpNorm w ⊤ (volume.restrict (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i))) := by
  classical
  cases nonempty_fintype ν
  refine le_antisymm ?_ (iSup_le fun i ↦ eLpNorm_mono_measure w
    (Measure.restrict_mono Set.inter_subset_left le_rfl))
  let f : ν → ℝ≥0∞ := fun i ↦
    eLpNorm w ⊤ (volume.restrict (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i)))
  by_cases htop : (⨆ i : ν, f i) = ⊤
  · change _ ≤ ⨆ i : ν, f i; rw [htop]; exact le_top
  have hfi : ∀ i : ν, f i ≠ ⊤ := fun i hi ↦ htop <| top_le_iff.mp <| hi ▸ le_iSup f i
  have haesm_i : ∀ i : ν,
      AEStronglyMeasurable w (volume.restrict (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i))) :=
    fun i ↦ aestronglyMeasurable_of_eLpNorm_ne_top (hfi i)
  let U : Set (Euc d) := ⋃ i : ν, Metric.openVoronoiCell (Set.range X) (X i)
  have hU0 : volume (Uᶜ) = 0 := volume_compl_iUnion_openVoronoiCell_eq_zero X
  have hle_sum : volume.restrict Ω ≤
      Measure.sum fun i : ν ↦
        volume.restrict (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i)) := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [Measure.sum_apply _ hs, Measure.restrict_apply hs]
    calc volume (s ∩ Ω)
        ≤ volume ((s ∩ Ω ∩ U) ∪ Uᶜ) := measure_mono fun x hx ↦ by
            by_cases hxU : x ∈ U <;> simp [hxU, hx]
      _ ≤ volume (s ∩ Ω ∩ U) + volume (Uᶜ) := measure_union_le _ _
      _ = volume (⋃ i : ν, s ∩ (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i))) := by
            rw [hU0, add_zero]; congr 1; ext x; simp [U, and_assoc, exists_and_left]
      _ ≤ ∑' i : ν, volume (s ∩ (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i))) :=
            measure_iUnion_le _
      _ = ∑' i : ν, (volume.restrict (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i))) s := by
            congr 1; ext i; rw [Measure.restrict_apply hs]
  have haesm : AEStronglyMeasurable w (volume.restrict Ω) :=
    (aestronglyMeasurable_sum_measure_iff.mpr haesm_i).mono_measure hle_sum
  rw [eLpNorm_exponent_top haesm, eLpNormEssSup_eq_essSup_eNorm]
  refine essSup_le_of_ae_le (⨆ i : ν, f i) ?_
  have hae_i : ∀ i : ν,
      ∀ᵐ x ∂volume.restrict (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i)),
        ‖w x‖ₑ ≤ ⨆ j : ν, f j := fun i ↦ by
    have hle_fi : ∀ᵐ x ∂volume.restrict (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i)),
        ‖w x‖ₑ ≤ f i := by
      change ∀ᵐ x ∂volume.restrict (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i)),
        ‖w x‖ₑ ≤ eLpNorm w ⊤ (volume.restrict (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i)))
      rw [eLpNorm_exponent_top (haesm_i i)]
      exact ae_le_eLpNormEssSup
    filter_upwards [hle_fi] with x hx
    exact hx.trans (le_iSup f i)
  exact ae_mono hle_sum (Measure.ae_sum_iff.mpr hae_i)

/-- **Voronoi-cell $L^\infty(\Omega)$ decomposition** (`arXiv:2510.18772`, line 412):
$\|w\|_{L^\infty(\Omega)} = \max_i \|w\|_{L^\infty(\Omega \cap \overline{K_i})}$. -/
theorem eLpNorm_top_eq_iSup_voronoiCell {d : ℕ} {ν : Type*} [Finite ν] [Nonempty ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    eLpNorm w ⊤ (volume.restrict Ω) =
      ⨆ i : ν,
        eLpNorm w ⊤ (volume.restrict (Ω ∩ Metric.voronoiCell (Set.range X) (X i))) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ eLpNorm_mono_measure w
    (Measure.restrict_mono Set.inter_subset_left le_rfl))
  rw [eLpNorm_top_eq_iSup_openVoronoiCell X Ω w]
  refine iSup_mono fun i ↦ eLpNorm_mono_measure w
    (Measure.restrict_mono (Set.inter_subset_inter_right Ω fun z hz ↦ ?_) le_rfl)
  rw [Metric.mem_voronoiCell_iff]
  rintro _ ⟨j, rfl⟩
  by_cases hji : X j = X i
  · rw [hji]
  · rw [Metric.openVoronoiCell_eq_biInter_openBisectorHalfSpace] at hz
    exact (Metric.dist_lt_dist_iff_mem_openBisectorHalfSpace.mpr
      (mem_iInter₂.mp hz (X j) ⟨⟨j, rfl⟩, hji⟩)).le

/-- **Piecewise-Voronoi discrete-$L^2_h$-to-$L^\infty(\Omega)$ norm conversion**
(`arXiv:2510.18772`, lines 407–413): if $w$ is continuous on each open Voronoi region
$\Omega \cap K_i^\circ$ (such as $w = \Delta^\alpha(I_h u - u)$ across Voronoi boundaries) and
$X_i \in \Omega$ for all $i \in \nu$, then
$\|w\|_h \le \sqrt{|\Omega|} \, \|w\|_{L^\infty(\Omega)}$. -/
theorem discreteL2Norm_le_sqrt_vol_mul_eLpNorm_top_of_openVoronoiCell {d : ℕ} {ν : Type*}
    [Fintype ν] {volΩ : ℝ} (hvol : 0 ≤ volΩ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {X : ν → EuclideanSpace ℝ (Fin d)} (hXΩ : ∀ i, X i ∈ Ω)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ i, ContinuousOn w (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i)))
    (hfin : eLpNorm w ⊤ (volume.restrict Ω) ≠ ⊤) :
    discreteL2Norm volΩ (fun i ↦ w (X i)) ≤
      Real.sqrt volΩ * (eLpNorm w ⊤ (volume.restrict Ω)).toReal := by
  refine discreteL2Norm_le_sqrt_vol_mul_of_abs_le hvol ENNReal.toReal_nonneg X fun i ↦ ?_
  have hopen_i : IsOpen (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i)) :=
    hΩ.inter (Metric.isOpen_openVoronoiCell_of_finite (Set.finite_range X) (X i))
  have hXi : X i ∈ Ω ∩ Metric.openVoronoiCell (Set.range X) (X i) :=
    ⟨hXΩ i, Metric.self_mem_openVoronoiCell (Set.range X) (X i)⟩
  have hle_i :
      eLpNorm w ⊤ (volume.restrict (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i))) ≤
        eLpNorm w ⊤ (volume.restrict Ω) :=
    eLpNorm_mono_measure w (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have hfin_i :
      eLpNorm w ⊤ (volume.restrict (Ω ∩ Metric.openVoronoiCell (Set.range X) (X i))) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hle_i
  exact (abs_le_toReal_eLpNorm_top_of_continuousOn hopen_i (hw i) hfin_i hXi).trans
    (ENNReal.toReal_mono hfin hle_i)

end Papers.arxiv_2510_18772
