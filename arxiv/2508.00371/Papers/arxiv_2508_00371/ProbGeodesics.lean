module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bauer, Alice Le Brigant, Cy Maor,
   "A Riemannian viewpoint on the Amari-Cencov α-connections and Proudman-Johnson equations",
   arXiv:2508.00371 (v1), https://arxiv.org/abs/2508.00371v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import PaperLib.Geometry.Manifold.FisherRao
public import Papers.arxiv_2508_00371.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geometry of the $\alpha$-Connections on $\mathrm{Prob}(M)$ and $S_\alpha$ (`arXiv:2508.00371`)

Formalization of the spherical chart $\Phi_\alpha : \mathrm{Prob}(M) \to S_\alpha$, radial
projection $\pi^\alpha$, spherical connection $\tilde{\nabla}^\alpha$, and pullback connection
identity in Section 4.2 (`\label{sec:geometry_alpha}`, lines 853–908) of Bauer, Le Brigant, and
Maor (`arXiv:2508.00371v1`), proved under standard Lean axioms (see
`Papers.arxiv_2508_00371.ProbGeodesicsComplete` for the `AddCircle (1 : ℝ)` counterexample,
geodesic equivalence, closed-form projected-line solutions, quadrature/Wronskian uniqueness,
Corollary 4.10 for all $\alpha \in \mathbb{R}$, and Remark 4.11):

1. **Spherical submanifold $S_\alpha = \Phi_\alpha(\mathrm{Prob}(M))$ and tangent space**:
   `probPhiAlpha`, `ProbSphereAlpha`, range characterization `range_probPhiAlpha_eq`, inverse
   `probPhiAlphaInv` and equivalence `probPhiAlphaEquiv`, tangent space predicate
   `IsProbSphereTangent` (`probSphereTangentSubmodule`), differential `probPhiAlphaDeriv` and
   inverse `probPhiAlphaDerivInv` (`probPhiAlphaDerivLinearEquiv`), curve chain rules, and tangent
   space isomorphism `probPhiAlphaTangentEquiv`.
2. **Radial projection $\pi^\alpha_f$ and connection $\tilde{\nabla}^\alpha$ on $S_\alpha$**:
   `probRadialProj`, idempotence, linearity, direct-sum splitting
   $C^\infty(M) = T_f S_\alpha \oplus \mathbb{R} \cdot f$
   (`isCompl_probSphereTangentSubmodule_span`), intrinsic directional differentiation
   `probSphereDirDeriv` along `probSphereRay`, and `probSphereConn`.
3. **Pullback of $\tilde{\nabla}^\alpha$ to $\mathrm{Prob}(M)$ (Proposition 4.8)**:
   pushforward vector field `probPhiAlphaPushforwardVec`, pushforward connection identity
   `probSphereConn_pushforward` on $S_\alpha$, pullback connection `probPullbackSphereConn` and
   exact equality `probPullbackSphereConn_eq_probAlphaConn` (see
   `Papers.arxiv_2508_00371.ProbGeodesicsComplete` for the `AddCircle (1 : ℝ)` counterexample
   to the uncancelled footpoint prefactor, geodesic equivalence, Theorem 4.9, Corollary 4.10,
   and Remark 4.11).

## Main declarations

- `Papers.arxiv_2508_00371.probPhiAlpha`, `Papers.arxiv_2508_00371.ProbSphereAlpha`,
  `Papers.arxiv_2508_00371.range_probPhiAlpha_eq`, `Papers.arxiv_2508_00371.probPhiAlphaInv`,
  `Papers.arxiv_2508_00371.probPhiAlphaEquiv`, `Papers.arxiv_2508_00371.IsProbSphereTangent`,
  `Papers.arxiv_2508_00371.probPhiAlphaDeriv`, `Papers.arxiv_2508_00371.probPhiAlphaDerivInv`.
- `Papers.arxiv_2508_00371.probRadialProj`,
  `Papers.arxiv_2508_00371.isCompl_probSphereTangentSubmodule_span`,
  `Papers.arxiv_2508_00371.probSphereRay`, `Papers.arxiv_2508_00371.probSphereDirDeriv`,
  `Papers.arxiv_2508_00371.probSphereConn`.
- `Papers.arxiv_2508_00371.probPhiAlphaPushforwardVec`,
  `Papers.arxiv_2508_00371.probSphereConn_pushforward`,
  `Papers.arxiv_2508_00371.probPullbackSphereConn`,
  `Papers.arxiv_2508_00371.probPullbackSphereConn_eq_probAlphaConn`.

## Source correspondence

- `arXiv:2508.00371v1` (`alpha_v2.tex`, lines 853–908):
  - Lemma 4.6 (lines 858–878): `probPhiAlpha`, `ProbSphereAlpha`, `range_probPhiAlpha_eq`,
    `probPhiAlphaInv`, `probPhiAlphaEquiv`, `IsProbSphereTangent`, `probPhiAlphaDeriv`,
    `probPhiAlphaDerivInv`, `probPhiAlphaTangentEquiv`.
  - Definition 4.7 (lines 881–893): `probRadialProj`, `isProbSphereTangent_probRadialProj`,
    `probRadialProj_idem`, `isCompl_probSphereTangentSubmodule_span`, `probSphereConn`.
  - Proposition 4.8 (lines 898–908): `probPhiAlphaPushforwardVec`, `probSphereConn_pushforward`,
    `probPullbackSphereConn`, `probPullbackSphereConn_eq_probAlphaConn`.

## Formalization Notes

- In Proposition 4.8 (`alpha_v2.tex`, lines 898–903, eq. (901)) of `arXiv:2508.00371v1`, the
  displayed relation
  $\Phi_\alpha^* \tilde{\nabla}^\alpha|_\mu =
    \mathrm{sgn}(1-\alpha)(\mu/\lambda)^{-(1+\alpha)/2}\overline{\nabla}^{(\alpha)}|_\mu$
  records the covariant derivative on $S_\alpha$ prior to applying $(d\Phi_\alpha)_\mu^{-1}$:
  for smooth probability tangent vector fields $a, b$, one has on $S_\alpha$
  $(\tilde{\nabla}^\alpha_{d\Phi_\alpha(a)} d\Phi_\alpha(b))_{\Phi_\alpha(\mu)} =
    (d\Phi_\alpha)_\mu(\overline{\nabla}^{(\alpha)}_a b|_\mu)$
  (`probSphereConn_pushforward`), so applying $(d\Phi_\alpha)_\mu^{-1}$ to form the pullback
  connection $(\Phi_\alpha^* \tilde{\nabla}^\alpha)_a b|_\mu$ cancels the footpoint prefactor and
  yields $(\Phi_\alpha^* \tilde{\nabla}^\alpha)_a b|_\mu = \overline{\nabla}^{(\alpha)}_a b|_\mu$
  (`probPullbackSphereConn_eq_probAlphaConn`). For non-constant $\mu$, multiplying
  $\overline{\nabla}^{(\alpha)}_a b|_\mu$ by $(\mu/\lambda)^{-(1+\alpha)/2}$ need not preserve
  the zero-integral tangent space $T_\mu\mathrm{Prob}(M)$ and differs from the pullback connection,
  as shown on `AddCircle (1 : ℝ)` at $\alpha = 0$
  (`probPullbackSphereConn_ne_prefactor_addCircle`). The geodesic equivalence conclusion holds
  without change.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section RealHelpers

private lemma one_sub_ne_zero {α : ℝ} (hα : α ≠ 1) : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm

private lemma abs_one_sub_pos {α : ℝ} (hα : α ≠ 1) : 0 < |1 - α| :=
  abs_pos.mpr (one_sub_ne_zero hα)

private lemma two_div_abs_pos {α : ℝ} (hα : α ≠ 1) : 0 < 2 / |1 - α| :=
  div_pos two_pos (abs_one_sub_pos hα)

private lemma abs_div_two_pos {α : ℝ} (hα : α ≠ 1) : 0 < |1 - α| / 2 :=
  div_pos (abs_one_sub_pos hα) two_pos

private lemma sign_one_sub_sq {α : ℝ} (hα : α ≠ 1) :
    Real.sign (1 - α) * Real.sign (1 - α) = 1 := by
  rcases lt_or_gt_of_ne (one_sub_ne_zero hα) with hlt | hgt
  · rw [Real.sign_of_neg hlt]; norm_num
  · rw [Real.sign_of_pos hgt]; norm_num

private lemma sign_one_sub_ne_zero {α : ℝ} (hα : α ≠ 1) : Real.sign (1 - α) ≠ 0 := by
  intro h; have h1 := sign_one_sub_sq hα; rw [h, zero_mul] at h1; exact zero_ne_one h1

private lemma two_div_abs_mul_half {α : ℝ} (hα : α ≠ 1) :
    (2 / |1 - α|) * ((1 - α) / 2) = Real.sign (1 - α) := by
  rcases lt_or_gt_of_ne (one_sub_ne_zero hα) with hlt | hgt
  · rw [abs_of_neg hlt, Real.sign_of_neg hlt]
    have hne : 1 - α ≠ 0 := hlt.ne
    field_simp
  · rw [abs_of_pos hgt, Real.sign_of_pos hgt]
    have hne : 1 - α ≠ 0 := hgt.ne'
    field_simp

private lemma abs_div_two_mul_two_div {α : ℝ} (hα : α ≠ 1) :
    (2 / (1 - α)) * (|1 - α| / 2) = Real.sign (1 - α) := by
  rcases lt_or_gt_of_ne (one_sub_ne_zero hα) with hlt | hgt
  · rw [abs_of_neg hlt, Real.sign_of_neg hlt]
    have hne : 1 - α ≠ 0 := hlt.ne
    field_simp
  · rw [abs_of_pos hgt, Real.sign_of_pos hgt]
    have hne : 1 - α ≠ 0 := hgt.ne'
    field_simp

private lemma abs_div_two_rpow_mul_two_div_rpow {α : ℝ} (hα : α ≠ 1) (r : ℝ) :
    (|1 - α| / 2) ^ r * (2 / |1 - α|) ^ r = 1 := by
  rw [← Real.mul_rpow (abs_div_two_pos hα).le (two_div_abs_pos hα).le]
  have h1 : (|1 - α| / 2) * (2 / |1 - α|) = 1 := by
    have hne := (abs_one_sub_pos hα).ne'
    field_simp
  rw [h1, Real.one_rpow]

end RealHelpers

section SubmanifoldAndTangentSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_apply (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (SmoothForm.funSMulₗ f μ).1 x v = f x * μ.1 x v := by
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_smul_left (c : ℝ) (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) :
    SmoothForm.funSMulₗ (c • f) μ = c • SmoothForm.funSMulₗ f μ := by
  ext x v
  change (SmoothForm.funSMulₗ (c • f) μ).1 x v = c * (SmoothForm.funSMulₗ f μ).1 x v
  rw [funSMulₗ_apply, funSMulₗ_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-! ### Spherical submanifold $S_\alpha = \Phi_\alpha(\mathrm{Prob}(M))$ and tangent space -/

/-- The power-chart map $\Phi_\alpha : \mathrm{Prob}(M) \to C^\infty(M, \mathbb{R})$ for
$\alpha \neq 1$:
$\Phi_\alpha(\mu) = \frac{2}{|1 - \alpha|} (\mu / \lambda)^{(1 - \alpha) / 2}$. -/
def probPhiAlpha [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam : PositiveDensity o) (μ : ProbabilityDensity o) : C^∞⟮I, M; ℝ⟯ :=
  (2 / |1 - α|) • smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
    (smoothTopFormRatio_pos o μ.toPositiveDensity lam) ((1 - α) / 2)

theorem probPhiAlpha_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam : PositiveDensity o) (μ : ProbabilityDensity o) :
    probPhiAlpha o α lam μ =
      (2 / |1 - α|) • smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
        (smoothTopFormRatio_pos o μ.toPositiveDensity lam) ((1 - α) / 2) := (rfl)

@[simp, grind =]
theorem probPhiAlpha_apply [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam : PositiveDensity o) (μ : ProbabilityDensity o) (x : M) :
    probPhiAlpha o α lam μ x =
      (2 / |1 - α|) * (smoothTopFormRatio o μ.toSmoothForm lam x) ^ ((1 - α) / 2) := by
  rw [probPhiAlpha_def, ContMDiffMap.coe_smul, Pi.smul_apply, smoothRpow_apply, smul_eq_mul]

/-- Pointwise strict positivity of $\Phi_\alpha(\mu)$ when $\alpha \neq 1$. -/
theorem probPhiAlpha_pos [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam : PositiveDensity o) (μ : ProbabilityDensity o) (x : M) :
    0 < probPhiAlpha o α lam μ x := by
  rw [probPhiAlpha_apply]
  exact mul_pos (two_div_abs_pos hα)
    (Real.rpow_pos_of_pos (smoothTopFormRatio_pos o μ.toPositiveDensity lam x) _)

/-- Spherical integral normalization of $\Phi_\alpha(\mu)$ when $\alpha \neq 1$. -/
theorem integral_rpow_probPhiAlpha [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam : PositiveDensity o) (μ : ProbabilityDensity o) :
    integralTopForm o
      (SmoothForm.funSMulₗ
        (smoothRpow (probPhiAlpha o α lam μ) (probPhiAlpha_pos o hα lam μ) (2 / (1 - α)))
        lam.toSmoothForm).1 = (2 / |1 - α|) ^ (2 / (1 - α)) := by
  have hfun : smoothRpow (probPhiAlpha o α lam μ) (probPhiAlpha_pos o hα lam μ) (2 / (1 - α)) =
      ((2 / |1 - α|) ^ (2 / (1 - α))) • smoothTopFormRatio o μ.toSmoothForm lam := by
    ext x
    have hr : 0 < smoothTopFormRatio o μ.toSmoothForm lam x :=
      smoothTopFormRatio_pos o μ.toPositiveDensity lam x
    simp only [smoothRpow_apply, probPhiAlpha_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [Real.mul_rpow (two_div_abs_pos hα).le (Real.rpow_pos_of_pos hr _).le,
      ← Real.rpow_mul hr.le]
    have hexp : (1 - α) / 2 * (2 / (1 - α)) = 1 := by
      have hne := one_sub_ne_zero hα; field_simp
    rw [hexp, Real.rpow_one]
  rw [hfun, integralTopForm_funSMulₗ_smul, funSMulₗ_smoothTopFormRatio, μ.integral_eq_one, mul_one]

/-- The spherical submanifold $S_\alpha = \Phi_\alpha(\mathrm{Prob}(M)) \subset
C^\infty(M, \mathbb{R})$ consisting of strictly positive smooth functions satisfying
$\int_M f^{2 / (1 - \alpha)}\,\lambda = (2 / |1 - α|)^{2 / (1 - \alpha)}$. -/
@[ext]
structure ProbSphereAlpha [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) where
  /-- The underlying smooth real-valued function on `M`. -/
  toSmoothFun : C^∞⟮I, M; ℝ⟯
  /-- Strict pointwise positivity everywhere on `M`. -/
  pos : ∀ x : M, 0 < toSmoothFun x
  /-- Spherical integral constraint
  $\int_M f^{2/(1-\alpha)}\,\lambda = (2/|1-\alpha|)^{2/(1-\alpha)}$. -/
  integral_rpow :
    integralTopForm o
      (SmoothForm.funSMulₗ (smoothRpow toSmoothFun pos (2 / (1 - α))) lam.toSmoothForm).1 =
      (2 / |1 - α|) ^ (2 / (1 - α))

private lemma nonempty_of_probSphereAlpha [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {α : ℝ} (hα : α ≠ 1)
    {lam : PositiveDensity o} (f : ProbSphereAlpha o α lam) : Nonempty M := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hzero : (SmoothForm.funSMulₗ (smoothRpow f.toSmoothFun f.pos (2 / (1 - α)))
      lam.toSmoothForm).1 = 0 := by ext x; exact hemp.elim x
  have hint := f.integral_rpow
  rw [hzero, integralTopForm_zero] at hint
  exact (Real.rpow_pos_of_pos (two_div_abs_pos hα) (2 / (1 - α))).ne hint

private lemma nonempty_of_probabilityDensity
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (μ : ProbabilityDensity o) : Nonempty M := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hzero : μ.toSmoothForm.1 = 0 := by ext x; exact hemp.elim x
  have hint := μ.integral_eq_one
  rw [hzero, integralTopForm_zero] at hint
  exact zero_ne_one hint

/-- Inverse map $\Phi_\alpha^{-1} : S_\alpha \to \mathrm{Prob}(M)$ for $\alpha \neq 1$:
$\Phi_\alpha^{-1}(f) = \left(\frac{|1 - \alpha|}{2} f\right)^{\frac{2}{1 - \alpha}} \lambda$. -/
def probPhiAlphaInv [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (hα : α ≠ 1) (lam : PositiveDensity o)
    (f : ProbSphereAlpha o α lam) : ProbabilityDensity o :=
  let gPos : ∀ x, 0 < ((|1 - α| / 2) • f.toSmoothFun) x := fun x ↦
    mul_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hα.symm)) two_pos) (f.pos x)
  let w := smoothRpow ((|1 - α| / 2) • f.toSmoothFun) gPos (2 / (1 - α))
  { toSmoothForm := SmoothForm.funSMulₗ w lam.toSmoothForm
    isPositive := lam.isPositive.funSMulₗ (smoothRpow_pos _ gPos _)
    integral_eq_one := by
      have hw : w = ((|1 - α| / 2) ^ (2 / (1 - α))) •
          smoothRpow f.toSmoothFun f.pos (2 / (1 - α)) := by
        ext x
        simp only [w, smoothRpow_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact Real.mul_rpow (abs_div_two_pos hα).le (f.pos x).le
      rw [hw, integralTopForm_funSMulₗ_smul, f.integral_rpow]
      exact abs_div_two_rpow_mul_two_div_rpow hα (2 / (1 - α)) }

theorem probPhiAlphaInv_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (hα : α ≠ 1) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) :
    (probPhiAlphaInv o α hα lam f).toSmoothForm =
      SmoothForm.funSMulₗ
        (smoothRpow ((|1 - α| / 2) • f.toSmoothFun)
          (fun x ↦ mul_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hα.symm)) two_pos) (f.pos x))
          (2 / (1 - α)))
        lam.toSmoothForm := (rfl)

/-- Pointwise Radon–Nikodym formula for $\Phi_\alpha^{-1}(f)$ against $\lambda$:
$(\Phi_\alpha^{-1}(f) / \lambda)(x) = ((|1 - \alpha| / 2) f(x))^{2 / (1 - \alpha)}$. -/
@[simp, grind =]
theorem smoothTopFormRatio_probPhiAlphaInv_apply [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (x : M) :
    smoothTopFormRatio o (probPhiAlphaInv o α hα lam f).toSmoothForm lam x =
      ((|1 - α| / 2) * f.toSmoothFun x) ^ (2 / (1 - α)) := by
  rw [probPhiAlphaInv_def, smoothTopFormRatio_funSMulₗ, smoothRpow_apply]
  rfl

/-- Right-inverse law $\Phi_\alpha(\Phi_\alpha^{-1}(f)) = f$ for $\alpha \neq 1$. -/
@[simp, grind =]
theorem probPhiAlpha_probPhiAlphaInv [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) :
    probPhiAlpha o α lam (probPhiAlphaInv o α hα lam f) = f.toSmoothFun := by
  ext x
  rw [probPhiAlpha_apply, smoothTopFormRatio_probPhiAlphaInv_apply]
  have hfx : 0 < (|1 - α| / 2) * f.toSmoothFun x := mul_pos (abs_div_two_pos hα) (f.pos x)
  rw [← Real.rpow_mul hfx.le]
  have hexp : 2 / (1 - α) * ((1 - α) / 2) = 1 := by
    have hne := one_sub_ne_zero hα; field_simp
  rw [hexp, Real.rpow_one]
  have hne := (abs_one_sub_pos hα).ne'
  field_simp

/-- Exact range characterization of $\Phi_\alpha$ on $\mathrm{Prob}(M)$ for $\alpha \neq 1$:
$\Phi_\alpha(\mathrm{Prob}(M)) = S_\alpha$. -/
theorem range_probPhiAlpha_eq [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (hα : α ≠ 1) (lam : PositiveDensity o) :
    Set.range (probPhiAlpha o α lam) =
      {f : C^∞⟮I, M; ℝ⟯ | ∃ hpos : ∀ x, 0 < f x,
        integralTopForm o (SmoothForm.funSMulₗ (smoothRpow f hpos (2 / (1 - α)))
          lam.toSmoothForm).1 = (2 / |1 - α|) ^ (2 / (1 - α))} := by
  ext f
  constructor
  · rintro ⟨μ, rfl⟩
    exact ⟨probPhiAlpha_pos o hα lam μ, integral_rpow_probPhiAlpha o hα lam μ⟩
  · rintro ⟨hpos, hint⟩
    exact ⟨probPhiAlphaInv o α hα lam ⟨f, hpos, hint⟩,
      probPhiAlpha_probPhiAlphaInv o α hα lam ⟨f, hpos, hint⟩⟩

/-- Bijection $\Phi_\alpha : \mathrm{Prob}(M) \simeq S_\alpha$ for $\alpha \neq 1$. -/
def probPhiAlphaEquiv [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (hα : α ≠ 1) (lam : PositiveDensity o) :
    ProbabilityDensity o ≃ ProbSphereAlpha o α lam where
  toFun μ := ⟨probPhiAlpha o α lam μ, probPhiAlpha_pos o hα lam μ,
    integral_rpow_probPhiAlpha o hα lam μ⟩
  invFun := probPhiAlphaInv o α hα lam
  left_inv μ := by
    apply ProbabilityDensity.ext
    rw [← funSMulₗ_smoothTopFormRatio o (probPhiAlphaInv o α hα lam _).toSmoothForm lam,
      ← funSMulₗ_smoothTopFormRatio o μ.toSmoothForm lam]
    refine congrArg (fun f ↦ SmoothForm.funSMulₗ f lam.toSmoothForm) ?_
    ext x
    rw [smoothTopFormRatio_probPhiAlphaInv_apply]
    change ((|1 - α| / 2) * probPhiAlpha o α lam μ x) ^ (2 / (1 - α)) = _
    rw [probPhiAlpha_apply]
    have hr : 0 < smoothTopFormRatio o μ.toSmoothForm lam x :=
      smoothTopFormRatio_pos o μ.toPositiveDensity lam x
    have hc : (|1 - α| / 2) * ((2 / |1 - α|) *
        (smoothTopFormRatio o μ.toSmoothForm lam x) ^ ((1 - α) / 2)) =
        (smoothTopFormRatio o μ.toSmoothForm lam x) ^ ((1 - α) / 2) := by
      have hne := (abs_one_sub_pos hα).ne'; field_simp
    rw [hc, ← Real.rpow_mul hr.le]
    have hexp : (1 - α) / 2 * (2 / (1 - α)) = 1 := by
      have hne := one_sub_ne_zero hα; field_simp
    rw [hexp, Real.rpow_one]
  right_inv f := ProbSphereAlpha.ext (probPhiAlpha_probPhiAlphaInv o α hα lam f)

@[simp, grind =]
theorem probPhiAlphaEquiv_toSmoothFun [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (μ : ProbabilityDensity o) :
    (probPhiAlphaEquiv o α hα lam μ).toSmoothFun = probPhiAlpha o α lam μ := (rfl)

@[simp, grind =]
theorem probPhiAlphaEquiv_symm_apply [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) :
    (probPhiAlphaEquiv o α hα lam).symm f = probPhiAlphaInv o α hα lam f := (rfl)

/-- Tangent space predicate $T_f S_\alpha = \{\xi \in C^\infty(M) :
\int_M f^{(1+\alpha)/(1-\alpha)} \xi\,\lambda = 0\}$. -/
def IsProbSphereTangent [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam)
    (ξ : C^∞⟮I, M; ℝ⟯) : Prop :=
  integralTopForm o
    (SmoothForm.funSMulₗ
      (smoothRpow f.toSmoothFun f.pos ((1 + α) / (1 - α)) * ξ)
      lam.toSmoothForm).1 = 0

theorem isProbSphereTangent_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    IsProbSphereTangent o α lam f ξ =
      (integralTopForm o
        (SmoothForm.funSMulₗ
          (smoothRpow f.toSmoothFun f.pos ((1 + α) / (1 - α)) * ξ)
          lam.toSmoothForm).1 = 0) := (rfl)

@[simp, grind =]
theorem isProbSphereTangent_iff [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    IsProbSphereTangent o α lam f ξ ↔
      integralTopForm o
        (SmoothForm.funSMulₗ
          (smoothRpow f.toSmoothFun f.pos ((1 + α) / (1 - α)) * ξ)
          lam.toSmoothForm).1 = 0 := Iff.rfl

/-- The linear subspace $T_f S_\alpha \le C^\infty(M, \mathbb{R})$ on a compact oriented
manifold. -/
def probSphereTangentSubmodule [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    (f : ProbSphereAlpha o α lam) : Submodule ℝ C^∞⟮I, M; ℝ⟯ where
  carrier := {ξ | IsProbSphereTangent o α lam f ξ}
  zero_mem' := by
    rw [mem_ofPred_eq, isProbSphereTangent_iff, mul_zero]
    have hz : SmoothForm.funSMulₗ (0 : C^∞⟮I, M; ℝ⟯) lam.toSmoothForm = 0 := by
      ext x v; rw [funSMulₗ_apply]; simp
    rw [hz]; exact integralTopForm_zero o
  add_mem' {ξ₁ ξ₂} h₁ h₂ := by
    rw [mem_ofPred_eq, isProbSphereTangent_iff] at h₁ h₂ ⊢
    rw [mul_add, integralTopForm_funSMulₗ_add, h₁, h₂, add_zero]
  smul_mem' c {ξ} h := by
    rw [mem_ofPred_eq, isProbSphereTangent_iff] at h ⊢
    rw [mul_smul_comm, integralTopForm_funSMulₗ_smul, h, mul_zero]

@[simp, grind =]
theorem mem_probSphereTangentSubmodule [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    ξ ∈ probSphereTangentSubmodule o α lam f ↔ IsProbSphereTangent o α lam f ξ := Iff.rfl

/-- Differential $(d\Phi_\alpha)_\mu(a) = \mathrm{sgn}(1 - \alpha) (\mu / \lambda)^{-(1+\alpha)/2}
(a / \lambda) \in C^\infty(M, \mathbb{R})$. -/
def probPhiAlphaDeriv [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) : C^∞⟮I, M; ℝ⟯ :=
  Real.sign (1 - α) •
    (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
      (smoothTopFormRatio_pos o μ lam) (-(1 + α) / 2) * smoothTopFormRatio o a lam)

theorem probPhiAlphaDeriv_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    probPhiAlphaDeriv o α lam μ a =
      Real.sign (1 - α) •
        (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
          (smoothTopFormRatio_pos o μ lam) (-(1 + α) / 2) * smoothTopFormRatio o a lam) := (rfl)

@[simp, grind =]
theorem probPhiAlphaDeriv_apply [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) (x : M) :
    probPhiAlphaDeriv o α lam μ a x =
      Real.sign (1 - α) *
        ((smoothTopFormRatio o μ.toSmoothForm lam x) ^ (-(1 + α) / 2) *
          smoothTopFormRatio o a lam x) := by
  rw [probPhiAlphaDeriv_def, ContMDiffMap.coe_smul, Pi.smul_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply, smoothRpow_apply, smul_eq_mul]

/-- Inverse differential $(d\Phi_\alpha)_\mu^{-1}(\xi) = \mathrm{sgn}(1 - \alpha)
(\mu / \lambda)^{(1+\alpha)/2} \xi\,\lambda \in \Omega^k(M)$. -/
def probPhiAlphaDerivInv [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam μ : PositiveDensity o) (ξ : C^∞⟮I, M; ℝ⟯) : SmoothForm I M ℝ k :=
  SmoothForm.funSMulₗ
    (Real.sign (1 - α) •
      (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
        (smoothTopFormRatio_pos o μ lam) ((1 + α) / 2) * ξ))
    lam.toSmoothForm

theorem probPhiAlphaDerivInv_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam μ : PositiveDensity o) (ξ : C^∞⟮I, M; ℝ⟯) :
    probPhiAlphaDerivInv o α lam μ ξ =
      SmoothForm.funSMulₗ
        (Real.sign (1 - α) •
          (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
            (smoothTopFormRatio_pos o μ lam) ((1 + α) / 2) * ξ))
        lam.toSmoothForm := (rfl)

@[simp, grind =]
theorem smoothTopFormRatio_probPhiAlphaDerivInv [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o)
    (ξ : C^∞⟮I, M; ℝ⟯) (x : M) :
    smoothTopFormRatio o (probPhiAlphaDerivInv o α lam μ ξ) lam x =
      Real.sign (1 - α) *
        ((smoothTopFormRatio o μ.toSmoothForm lam x) ^ ((1 + α) / 2) * ξ x) := by
  rw [probPhiAlphaDerivInv_def, smoothTopFormRatio_funSMulₗ, ContMDiffMap.coe_smul,
    Pi.smul_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply, smul_eq_mul]

@[simp, grind =]
theorem probPhiAlphaDeriv_probPhiAlphaDerivInv [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam μ : PositiveDensity o) (ξ : C^∞⟮I, M; ℝ⟯) :
    probPhiAlphaDeriv o α lam μ (probPhiAlphaDerivInv o α lam μ ξ) = ξ := by
  ext x
  rw [probPhiAlphaDeriv_apply, smoothTopFormRatio_probPhiAlphaDerivInv]
  set r := smoothTopFormRatio o μ.toSmoothForm lam x
  have hr : 0 < r := smoothTopFormRatio_pos o μ lam x
  have hrpow : r ^ (-(1 + α) / 2) * r ^ ((1 + α) / 2) = 1 := by
    rw [← Real.rpow_add hr]
    have h0 : -(1 + α) / 2 + (1 + α) / 2 = 0 := by ring
    rw [h0, Real.rpow_zero]
  calc Real.sign (1 - α) * (r ^ (-(1 + α) / 2) *
        (Real.sign (1 - α) * (r ^ ((1 + α) / 2) * ξ x)))
    _ = (Real.sign (1 - α) * Real.sign (1 - α)) *
        (r ^ (-(1 + α) / 2) * r ^ ((1 + α) / 2)) * ξ x := by ring
    _ = ξ x := by rw [sign_one_sub_sq hα, hrpow, one_mul, one_mul]

@[simp, grind =]
theorem probPhiAlphaDerivInv_probPhiAlphaDeriv [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    probPhiAlphaDerivInv o α lam μ (probPhiAlphaDeriv o α lam μ a) = a := by
  rw [← funSMulₗ_smoothTopFormRatio o (probPhiAlphaDerivInv o α lam μ _) lam]
  nth_rw 2 [← funSMulₗ_smoothTopFormRatio o a lam]
  refine congrArg (fun f ↦ SmoothForm.funSMulₗ f lam.toSmoothForm) ?_
  ext x
  rw [smoothTopFormRatio_probPhiAlphaDerivInv, probPhiAlphaDeriv_apply]
  set r := smoothTopFormRatio o μ.toSmoothForm lam x
  have hr : 0 < r := smoothTopFormRatio_pos o μ lam x
  have hrpow : r ^ ((1 + α) / 2) * r ^ (-(1 + α) / 2) = 1 := by
    rw [← Real.rpow_add hr]
    have h0 : (1 + α) / 2 + -(1 + α) / 2 = 0 := by ring
    rw [h0, Real.rpow_zero]
  calc Real.sign (1 - α) * (r ^ ((1 + α) / 2) *
        (Real.sign (1 - α) * (r ^ (-(1 + α) / 2) * smoothTopFormRatio o a lam x)))
    _ = (Real.sign (1 - α) * Real.sign (1 - α)) *
        (r ^ ((1 + α) / 2) * r ^ (-(1 + α) / 2)) *
        smoothTopFormRatio o a lam x := by ring
    _ = smoothTopFormRatio o a lam x := by rw [sign_one_sub_sq hα, hrpow, one_mul, one_mul]

/-- Linear isomorphism $\Omega^k(M) \simeq_{\mathbb{R}} C^\infty(M, \mathbb{R})$ given by
$(d\Phi_\alpha)_\mu$ for $\alpha \neq 1$. -/
def probPhiAlphaDerivLinearEquiv [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam μ : PositiveDensity o) : SmoothForm I M ℝ k ≃ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun := probPhiAlphaDeriv o α lam μ
  map_add' a b := by
    ext x
    simp only [probPhiAlphaDeriv_apply, smoothTopFormRatio_add, ContMDiffMap.coe_add,
      Pi.add_apply]
    ring
  map_smul' c a := by
    ext x
    simp only [probPhiAlphaDeriv_apply, smoothTopFormRatio_smul, ContMDiffMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  invFun := probPhiAlphaDerivInv o α lam μ
  left_inv := probPhiAlphaDerivInv_probPhiAlphaDeriv o hα lam μ
  right_inv := probPhiAlphaDeriv_probPhiAlphaDerivInv o hα lam μ

/-- Key integral identity relating pairing against $f^{(1+\alpha)/(1-\alpha)}$ on $S_\alpha$ to
total top-form integration on $\Omega^k(M)$. -/
theorem integral_rpow_mul_probPhiAlphaDeriv [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (μ : ProbabilityDensity o) (a : SmoothForm I M ℝ k) :
    integralTopForm o
      (SmoothForm.funSMulₗ
        (smoothRpow (probPhiAlphaEquiv o α hα lam μ).toSmoothFun
          (probPhiAlphaEquiv o α hα lam μ).pos ((1 + α) / (1 - α)) *
          probPhiAlphaDeriv o α lam μ.toPositiveDensity a)
        lam.toSmoothForm).1 =
      Real.sign (1 - α) * (2 / |1 - α|) ^ ((1 + α) / (1 - α)) * integralTopForm o a.1 := by
  have hfun : smoothRpow (probPhiAlphaEquiv o α hα lam μ).toSmoothFun
      (probPhiAlphaEquiv o α hα lam μ).pos ((1 + α) / (1 - α)) *
      probPhiAlphaDeriv o α lam μ.toPositiveDensity a =
      (Real.sign (1 - α) * (2 / |1 - α|) ^ ((1 + α) / (1 - α))) •
        smoothTopFormRatio o a lam := by
    ext x
    have hr : 0 < smoothTopFormRatio o μ.toSmoothForm lam x :=
      smoothTopFormRatio_pos o μ.toPositiveDensity lam x
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply,
      probPhiAlphaEquiv_toSmoothFun, probPhiAlpha_apply, probPhiAlphaDeriv_apply,
      ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Real.mul_rpow (two_div_abs_pos hα).le (Real.rpow_pos_of_pos hr _).le,
      ← Real.rpow_mul hr.le]
    set r := smoothTopFormRatio o μ.toSmoothForm lam x
    set c := (2 / |1 - α|) ^ ((1 + α) / (1 - α))
    have hexp : (1 - α) / 2 * ((1 + α) / (1 - α)) = (1 + α) / 2 := by
      have hne := one_sub_ne_zero hα; field_simp
    have hrpow : r ^ ((1 + α) / 2) * r ^ (-(1 + α) / 2) = 1 := by
      rw [← Real.rpow_add hr]
      have h0 : (1 + α) / 2 + -(1 + α) / 2 = 0 := by ring
      rw [h0, Real.rpow_zero]
    rw [hexp]
    calc c * r ^ ((1 + α) / 2) * (Real.sign (1 - α) * (r ^ (-(1 + α) / 2) *
          smoothTopFormRatio o a lam x))
      _ = (Real.sign (1 - α) * c) * (r ^ ((1 + α) / 2) * r ^ (-(1 + α) / 2)) *
          smoothTopFormRatio o a lam x := by ring
      _ = (Real.sign (1 - α) * c) * smoothTopFormRatio o a lam x := by rw [hrpow, mul_one]
  rw [hfun, integralTopForm_funSMulₗ_smul, funSMulₗ_smoothTopFormRatio]

/-- $(d\Phi_\alpha)_\mu(a)$ lies in $T_{\Phi_\alpha(\mu)} S_\alpha$ if and only if
$a \in T_\mu\mathrm{Prob}(M)$. -/
theorem isProbSphereTangent_probPhiAlphaDeriv_iff [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (μ : ProbabilityDensity o) (a : SmoothForm I M ℝ k) :
    IsProbSphereTangent o α lam (probPhiAlphaEquiv o α hα lam μ)
      (probPhiAlphaDeriv o α lam μ.toPositiveDensity a) ↔ IsProbTangent o a := by
  rw [isProbSphereTangent_iff, isProbTangent_iff, integral_rpow_mul_probPhiAlphaDeriv o hα lam μ a]
  have hc : Real.sign (1 - α) * (2 / |1 - α|) ^ ((1 + α) / (1 - α)) ≠ 0 :=
    mul_ne_zero (sign_one_sub_ne_zero hα)
      (Real.rpow_pos_of_pos (two_div_abs_pos hα) _).ne'
  exact mul_eq_zero_iff_left hc

/-- $(d\Phi_\alpha)_{\Phi_\alpha^{-1}(f)}^{-1}(\xi)$ lies in
$T_{\Phi_\alpha^{-1}(f)}\mathrm{Prob}(M)$ if and only if $\xi \in T_f S_\alpha$. -/
theorem isProbTangent_probPhiAlphaDerivInv_iff [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    IsProbTangent o
      (probPhiAlphaDerivInv o α lam (probPhiAlphaInv o α hα lam f).toPositiveDensity ξ) ↔
      IsProbSphereTangent o α lam f ξ := by
  have heq : probPhiAlphaEquiv o α hα lam (probPhiAlphaInv o α hα lam f) = f :=
    (probPhiAlphaEquiv o α hα lam).apply_symm_apply f
  rw [← isProbSphereTangent_probPhiAlphaDeriv_iff o hα lam (probPhiAlphaInv o α hα lam f),
    probPhiAlphaDeriv_probPhiAlphaDerivInv o hα, heq]

/-- Linear isomorphism $T_\mu\mathrm{Prob}(M) \simeq_{\mathbb{R}} T_{\Phi_\alpha(\mu)} S_\alpha$
induced by $(d\Phi_\alpha)_\mu$ on a compact oriented manifold for $\alpha \neq 1$. -/
def probPhiAlphaTangentEquiv [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (μ : ProbabilityDensity o) :
    probTangentSubmodule o ≃ₗ[ℝ]
      probSphereTangentSubmodule o α lam (probPhiAlphaEquiv o α hα lam μ) where
  toFun a := ⟨probPhiAlphaDeriv o α lam μ.toPositiveDensity a.1,
    (isProbSphereTangent_probPhiAlphaDeriv_iff o hα lam μ a.1).mpr
      ((mem_probTangentSubmodule o a.1).mp a.2)⟩
  map_add' a b := Subtype.ext
    ((probPhiAlphaDerivLinearEquiv o α hα lam μ.toPositiveDensity).map_add a.1 b.1)
  map_smul' c a := Subtype.ext
    ((probPhiAlphaDerivLinearEquiv o α hα lam μ.toPositiveDensity).map_smul c a.1)
  invFun ξ := ⟨probPhiAlphaDerivInv o α lam μ.toPositiveDensity ξ.1, by
    rw [mem_probTangentSubmodule, ← isProbSphereTangent_probPhiAlphaDeriv_iff o hα lam μ,
      probPhiAlphaDeriv_probPhiAlphaDerivInv o hα]
    exact ξ.2⟩
  left_inv a := Subtype.ext (probPhiAlphaDerivInv_probPhiAlphaDeriv o hα lam _ a.1)
  right_inv ξ := Subtype.ext (probPhiAlphaDeriv_probPhiAlphaDerivInv o hα lam _ ξ.1)

/-- Chain rule for $\Phi_\alpha$ along any differentiable curve in $\mathrm{Prob}(M)$. -/
theorem hasDerivAt_probPhiAlpha_comp [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) {μ : ℝ → ProbabilityDensity o}
    {a : SmoothForm I M ℝ k} {t₀ : ℝ}
    (hμ : HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) a t₀) (x : M) :
    HasDerivAt (fun t ↦ probPhiAlpha o α lam (μ t) x)
      (probPhiAlphaDeriv o α lam (μ t₀).toPositiveDensity a x) t₀ := by
  simp_rw [probPhiAlpha_apply]
  have hr : HasDerivAt (fun t ↦ smoothTopFormRatio o (μ t).toSmoothForm lam x)
      (smoothTopFormRatio o a lam x) t₀ :=
    (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ a t₀).mp hμ x
  have hpos : 0 < smoothTopFormRatio o (μ t₀).toSmoothForm lam x :=
    smoothTopFormRatio_pos o (μ t₀).toPositiveDensity lam x
  have hd := (HasDerivAt.rpow_const (p := (1 - α) / 2) hr (Or.inl hpos.ne')).const_mul
    (2 / |1 - α|)
  refine hd.congr_deriv ?_
  have hexp : (1 - α) / 2 - 1 = -(1 + α) / 2 := by ring
  rw [hexp, probPhiAlphaDeriv_apply]
  calc (2 / |1 - α|) * (smoothTopFormRatio o a lam x * ((1 - α) / 2) *
          (smoothTopFormRatio o (μ t₀).toSmoothForm lam x) ^ (-(1 + α) / 2))
    _ = ((2 / |1 - α|) * ((1 - α) / 2)) *
        ((smoothTopFormRatio o (μ t₀).toSmoothForm lam x) ^ (-(1 + α) / 2) *
          smoothTopFormRatio o a lam x) := by ring
    _ = _ := by rw [two_div_abs_mul_half hα]

/-- Every $C^1$ curve on $S_\alpha$ has velocity lying in $T_{\gamma(t_0)} S_\alpha$. -/
theorem isProbSphereTangent_of_curve_deriv [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) {γ : ℝ → ProbSphereAlpha o α lam}
    {γ' : ℝ → C^∞⟮I, M; ℝ⟯} {U : Set ℝ} {t₀ : ℝ} (hU : U ∈ 𝓝 t₀)
    (hderiv : ∀ t ∈ U, ∀ x, HasDerivAt (fun s ↦ (γ s).toSmoothFun x) (γ' t x) t)
    (hcont₀ : ContinuousOn (fun p : ℝ × M ↦ (γ p.1).toSmoothFun p.2) (U ×ˢ Set.univ))
    (hcont₁ : ContinuousOn (fun p : ℝ × M ↦ γ' p.1 p.2) (U ×ˢ Set.univ)) :
    IsProbSphereTangent o α lam (γ t₀) (γ' t₀) := by
  let F : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦ smoothRpow (γ t).toSmoothFun (γ t).pos (2 / (1 - α))
  let F' : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦
    (2 / (1 - α)) • (smoothRpow (γ t).toSmoothFun (γ t).pos ((1 + α) / (1 - α)) * γ' t)
  have hF_deriv : ∀ t ∈ U, ∀ x, HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    intro t ht x
    simp_rw [F, smoothRpow_apply]
    have hd := HasDerivAt.rpow_const (p := 2 / (1 - α)) (hderiv t ht x)
      (Or.inl ((γ t).pos x).ne')
    refine hd.congr_deriv ?_
    have hexp : 2 / (1 - α) - 1 = (1 + α) / (1 - α) := by
      have hne := one_sub_ne_zero hα; field_simp; ring
    simp only [F', hexp, ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.smul_apply,
      Pi.mul_apply, smoothRpow_apply, smul_eq_mul]
    ring
  have hF'_cont : ContinuousOn (fun p : ℝ × M ↦ F' p.1 p.2) (U ×ˢ Set.univ) := by
    have hrpow_cont : ContinuousOn
        (fun p : ℝ × M ↦ ((γ p.1).toSmoothFun p.2) ^ ((1 + α) / (1 - α))) (U ×ˢ Set.univ) :=
      hcont₀.rpow_const fun p _ ↦ Or.inl ((γ p.1).pos p.2).ne'
    have hmul := continuousOn_const (c := 2 / (1 - α)).mul (hrpow_cont.mul hcont₁)
    exact hmul.congr fun p _ ↦ by
      simp [F', smoothRpow_apply, smul_eq_mul]
  have hint_deriv := hasDerivAt_integralTopForm_funSMulₗ o lam hU hF_deriv hF'_cont
  have hconst : HasDerivAt (fun t ↦ integralTopForm o (SmoothForm.funSMulₗ (F t)
      lam.toSmoothForm).1) 0 t₀ := by
    have heq : (fun t ↦ integralTopForm o (SmoothForm.funSMulₗ (F t) lam.toSmoothForm).1) =
        fun _ ↦ (2 / |1 - α|) ^ (2 / (1 - α)) := funext fun t ↦ (γ t).integral_rpow
    rw [heq]; exact hasDerivAt_const t₀ _
  have hzero := hint_deriv.unique hconst
  rw [integralTopForm_funSMulₗ_smul] at hzero
  have h2ne : (2 : ℝ) / (1 - α) ≠ 0 := div_ne_zero two_ne_zero (one_sub_ne_zero hα)
  exact (isProbSphereTangent_iff o α lam (γ t₀) (γ' t₀)).mpr
    ((mul_eq_zero.mp hzero).resolve_left h2ne)

/-! ### Radial projection $\pi^\alpha_f$, splitting, and connection $\tilde{\nabla}^\alpha$ -/

/-- Radial $\alpha$-projection $\pi^\alpha_f : C^\infty(M) \to C^\infty(M)$ onto $T_f S_\alpha$
along $\mathbb{R} \cdot f$:
$\pi^\alpha_f(\xi) = \xi - \left(\frac{|1-\alpha|}{2}\right)^{\frac{2}{1-\alpha}}
  \left(\int_M f^{\frac{1+\alpha}{1-\alpha}} \xi\,\lambda\right) f$. -/
def probRadialProj [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam)
    (ξ : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ξ - ((|1 - α| / 2) ^ (2 / (1 - α)) *
    integralTopForm o
      (SmoothForm.funSMulₗ
        (smoothRpow f.toSmoothFun f.pos ((1 + α) / (1 - α)) * ξ)
        lam.toSmoothForm).1) • f.toSmoothFun

theorem probRadialProj_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam)
    (ξ : C^∞⟮I, M; ℝ⟯) :
    probRadialProj o α lam f ξ =
      ξ - ((|1 - α| / 2) ^ (2 / (1 - α)) *
        integralTopForm o
          (SmoothForm.funSMulₗ
            (smoothRpow f.toSmoothFun f.pos ((1 + α) / (1 - α)) * ξ)
            lam.toSmoothForm).1) • f.toSmoothFun := (rfl)

@[simp, grind =]
theorem probRadialProj_apply [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam)
    (ξ : C^∞⟮I, M; ℝ⟯) (x : M) :
    probRadialProj o α lam f ξ x =
      ξ x - ((|1 - α| / 2) ^ (2 / (1 - α)) *
        integralTopForm o
          (SmoothForm.funSMulₗ
            (smoothRpow f.toSmoothFun f.pos ((1 + α) / (1 - α)) * ξ)
            lam.toSmoothForm).1) * f.toSmoothFun x := (rfl)

private lemma smoothRpow_mul_self_sphere [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) :
    smoothRpow f.toSmoothFun f.pos ((1 + α) / (1 - α)) * f.toSmoothFun =
      smoothRpow f.toSmoothFun f.pos (2 / (1 - α)) := by
  ext x
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply]
  nth_rw 2 [← Real.rpow_one (f.toSmoothFun x)]
  rw [← Real.rpow_add (f.pos x)]
  have hexp : (1 + α) / (1 - α) + 1 = 2 / (1 - α) := by
    have hne := one_sub_ne_zero hα; field_simp; ring
  rw [hexp]

/-- $\pi^\alpha_f(\xi)$ always lies in $T_f S_\alpha$ when $\alpha \neq 1$. -/
theorem isProbSphereTangent_probRadialProj [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    IsProbSphereTangent o α lam f (probRadialProj o α lam f ξ) := by
  rw [isProbSphereTangent_iff, probRadialProj_def, mul_sub, integralTopForm_funSMulₗ_sub,
    mul_smul_comm, integralTopForm_funSMulₗ_smul, smoothRpow_mul_self_sphere o hα lam f,
    f.integral_rpow]
  set J := integralTopForm o
    (SmoothForm.funSMulₗ (smoothRpow f.toSmoothFun f.pos ((1 + α) / (1 - α)) * ξ)
      lam.toSmoothForm).1
  have h1 : ((|1 - α| / 2) ^ (2 / (1 - α)) * J) * (2 / |1 - α|) ^ (2 / (1 - α)) =
      ((|1 - α| / 2) ^ (2 / (1 - α)) * (2 / |1 - α|) ^ (2 / (1 - α))) * J := by ring
  rw [h1, abs_div_two_rpow_mul_two_div_rpow hα, one_mul, sub_self]

/-- $\pi^\alpha_f(f) = 0$ when $\alpha \neq 1$. -/
@[simp, grind =]
theorem probRadialProj_self [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) :
    probRadialProj o α lam f f.toSmoothFun = 0 := by
  rw [probRadialProj_def, smoothRpow_mul_self_sphere o hα lam f, f.integral_rpow,
    abs_div_two_rpow_mul_two_div_rpow hα, one_smul, sub_self]

/-- $\pi^\alpha_f(\xi) = \xi$ if and only if $\xi \in T_f S_\alpha$. -/
theorem probRadialProj_eq_self_iff [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    probRadialProj o α lam f ξ = ξ ↔ IsProbSphereTangent o α lam f ξ := by
  refine ⟨fun h ↦ h ▸ isProbSphereTangent_probRadialProj o hα lam f ξ, fun h ↦ ?_⟩
  rw [probRadialProj_def, (isProbSphereTangent_iff o α lam f ξ).mp h, mul_zero, zero_smul,
    sub_zero]

/-- Idempotence $\pi^\alpha_f(\pi^\alpha_f(\xi)) = \pi^\alpha_f(\xi)$ for $\alpha \neq 1$. -/
@[simp, grind =]
theorem probRadialProj_idem [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    probRadialProj o α lam f (probRadialProj o α lam f ξ) = probRadialProj o α lam f ξ :=
  (probRadialProj_eq_self_iff o hα lam f _).mpr (isProbSphereTangent_probRadialProj o hα lam f ξ)

theorem probRadialProj_add [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    (f : ProbSphereAlpha o α lam) (ξ₁ ξ₂ : C^∞⟮I, M; ℝ⟯) :
    probRadialProj o α lam f (ξ₁ + ξ₂) =
      probRadialProj o α lam f ξ₁ + probRadialProj o α lam f ξ₂ := by
  rw [probRadialProj_def, probRadialProj_def, probRadialProj_def, mul_add,
    integralTopForm_funSMulₗ_add, mul_add, add_smul]
  abel

theorem probRadialProj_smul [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (c : ℝ)
    (ξ : C^∞⟮I, M; ℝ⟯) :
    probRadialProj o α lam f (c • ξ) = c • probRadialProj o α lam f ξ := by
  rw [probRadialProj_def, probRadialProj_def, mul_smul_comm, integralTopForm_funSMulₗ_smul,
    smul_sub, smul_smul]
  congr 2; ring

theorem probRadialProj_sub [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    (f : ProbSphereAlpha o α lam) (ξ₁ ξ₂ : C^∞⟮I, M; ℝ⟯) :
    probRadialProj o α lam f (ξ₁ - ξ₂) =
      probRadialProj o α lam f ξ₁ - probRadialProj o α lam f ξ₂ := by
  rw [sub_eq_add_neg, probRadialProj_add, ← neg_one_smul ℝ ξ₂, probRadialProj_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- $\pi^\alpha_f(\eta) = 0$ if and only if $\eta \in \mathbb{R} \cdot f$. -/
theorem probRadialProj_eq_zero_iff_mem_span [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (η : C^∞⟮I, M; ℝ⟯) :
    probRadialProj o α lam f η = 0 ↔ ∃ c : ℝ, η = c • f.toSmoothFun := by
  constructor
  · intro h
    rw [probRadialProj_def, sub_eq_zero] at h
    exact ⟨_, h⟩
  · rintro ⟨c, rfl⟩
    rw [probRadialProj_smul, probRadialProj_self o hα lam f, smul_zero]

/-- Direct-sum decomposition $C^\infty(M) = T_f S_\alpha \oplus \mathbb{R} \cdot f$ for
$\alpha \neq 1$. -/
theorem isCompl_probSphereTangentSubmodule_span [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) :
    IsCompl (probSphereTangentSubmodule o α lam f) (Submodule.span ℝ {f.toSmoothFun}) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    ext ξ
    simp only [Submodule.mem_inf, mem_probSphereTangentSubmodule, Submodule.mem_span_singleton,
      Submodule.mem_bot]
    refine ⟨fun ⟨htan, c, hc⟩ ↦ ?_, fun h ↦ ?_⟩
    · subst hc
      rw [isProbSphereTangent_iff, mul_smul_comm, integralTopForm_funSMulₗ_smul,
        smoothRpow_mul_self_sphere o hα lam f, f.integral_rpow] at htan
      have hc0 : c = 0 := (mul_eq_zero.mp htan).resolve_right
        (Real.rpow_pos_of_pos (two_div_abs_pos hα) _).ne'
      rw [hc0, zero_smul]
    · subst h
      exact ⟨(probSphereTangentSubmodule o α lam f).zero_mem, 0, zero_smul _ _⟩
  · rw [codisjoint_iff]
    ext ξ
    simp only [Submodule.mem_sup, mem_probSphereTangentSubmodule, Submodule.mem_span_singleton,
      Submodule.mem_top, iff_true]
    set c : ℝ := (|1 - α| / 2) ^ (2 / (1 - α)) * integralTopForm o
      (SmoothForm.funSMulₗ (smoothRpow f.toSmoothFun f.pos ((1 + α) / (1 - α)) * ξ)
        lam.toSmoothForm).1
    refine ⟨probRadialProj o α lam f ξ, isProbSphereTangent_probRadialProj o hα lam f ξ,
      c • f.toSmoothFun, ⟨c, rfl⟩, ?_⟩
    rw [probRadialProj_def, sub_add_cancel]

/-- Canonical curve `t ↦ Φ_α(probRay(Φ_α⁻¹(f), dΦ_α⁻¹(ξ), t))` on `ProbSphereAlpha` realizing
any tangent vector `ξ ∈ T_f S_α` at `t = 0`. -/
def probSphereRay [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (hξ : IsProbSphereTangent o α lam f ξ) (t : ℝ) : ProbSphereAlpha o α lam :=
  probPhiAlphaEquiv o α hα lam
    (probRay o (probPhiAlphaInv o α hα lam f)
      (probPhiAlphaDerivInv o α lam (probPhiAlphaInv o α hα lam f).toPositiveDensity ξ)
      ((isProbTangent_probPhiAlphaDerivInv_iff o hα lam f ξ).mpr hξ) t)

@[simp, grind =]
theorem probSphereRay_zero [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (hξ : IsProbSphereTangent o α lam f ξ) :
    probSphereRay o α hα lam f ξ hξ 0 = f := by
  simp only [probSphereRay, probRay_zero]
  exact (probPhiAlphaEquiv o α hα lam).apply_symm_apply f

/-- Every tangent vector `ξ ∈ T_f S_α` is realized as the initial velocity at `t = 0` of
`probSphereRay o α hα lam f ξ hξ`. -/
theorem hasDerivAt_probSphereRay [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (hξ : IsProbSphereTangent o α lam f ξ) (x : M) :
    HasDerivAt (fun t ↦ (probSphereRay o α hα lam f ξ hξ t).toSmoothFun x) (ξ x) 0 := by
  let μ := probPhiAlphaInv o α hα lam f
  let a := probPhiAlphaDerivInv o α lam μ.toPositiveDensity ξ
  have ha : IsProbTangent o a := (isProbTangent_probPhiAlphaDerivInv_iff o hα lam f ξ).mpr hξ
  have hsf : HasSmoothFormDerivAt (fun t ↦ (probRay o μ a ha t).toSmoothForm) a 0 :=
    (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ a 0).mpr
      ((hasProbDirDerivAt_iff_smoothTopFormRatio o lam _ μ a ha a).mp
        (hasProbDirDerivAt_toSmoothForm o μ a ha))
  have hd := hasDerivAt_probPhiAlpha_comp o hα lam (μ := probRay o μ a ha) hsf x
  dsimp only [probSphereRay]
  simpa only [probPhiAlphaEquiv_toSmoothFun, probRay_zero, μ, a,
    probPhiAlphaDeriv_probPhiAlphaDerivInv o hα] using hd

end SubmanifoldAndTangentSpace

section SphereCurveDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Pointwise time-derivative predicate for a curve `F : ℝ → C^∞(M, ℝ)` at `t₀`. -/
def HasProbSphereCurveDerivAt (F : ℝ → C^∞⟮I, M; ℝ⟯) (w : C^∞⟮I, M; ℝ⟯) (t₀ : ℝ) : Prop :=
  ∀ x : M, HasDerivAt (fun t ↦ F t x) (w x) t₀

theorem hasProbSphereCurveDerivAt_def (F : ℝ → C^∞⟮I, M; ℝ⟯) (w : C^∞⟮I, M; ℝ⟯) (t₀ : ℝ) :
    HasProbSphereCurveDerivAt F w t₀ ↔ ∀ x : M, HasDerivAt (fun t ↦ F t x) (w x) t₀ := Iff.rfl

theorem HasProbSphereCurveDerivAt.unique {F : ℝ → C^∞⟮I, M; ℝ⟯} {w₁ w₂ : C^∞⟮I, M; ℝ⟯} {t₀ : ℝ}
    (h₁ : HasProbSphereCurveDerivAt F w₁ t₀) (h₂ : HasProbSphereCurveDerivAt F w₂ t₀) :
    w₁ = w₂ := by
  ext x; exact (h₁ x).unique (h₂ x)

/-- Time derivative of a curve `F : ℝ → C^∞(M, ℝ)` at `t₀`, defaulting to `0` when not smoothly
differentiable. -/
def probSphereCurveDeriv (F : ℝ → C^∞⟮I, M; ℝ⟯) (t₀ : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  @dite _ (∃ w, HasProbSphereCurveDerivAt F w t₀) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

theorem probSphereCurveDeriv_def (F : ℝ → C^∞⟮I, M; ℝ⟯) (t₀ : ℝ) :
    probSphereCurveDeriv F t₀ =
      @dite _ (∃ w, HasProbSphereCurveDerivAt F w t₀) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := (rfl)

theorem HasProbSphereCurveDerivAt.probSphereCurveDeriv_eq {F : ℝ → C^∞⟮I, M; ℝ⟯}
    {w : C^∞⟮I, M; ℝ⟯} {t₀ : ℝ} (h : HasProbSphereCurveDerivAt F w t₀) :
    probSphereCurveDeriv F t₀ = w := by
  have hex : ∃ u, HasProbSphereCurveDerivAt F u t₀ := ⟨w, h⟩
  classical rw [probSphereCurveDeriv_def]; simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.unique h

end SphereCurveDeriv

section SphereConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- Intrinsic directional derivative predicate on $S_\alpha$ along `probSphereRay`. -/
def HasProbSphereDirDerivAt [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (η : ProbSphereAlpha o α lam → C^∞⟮I, M; ℝ⟯)
    (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (hξ : IsProbSphereTangent o α lam f ξ) (w : C^∞⟮I, M; ℝ⟯) : Prop :=
  HasProbSphereCurveDerivAt (fun t ↦ η (probSphereRay o α hα lam f ξ hξ t)) w 0

theorem hasProbSphereDirDerivAt_def [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (η : ProbSphereAlpha o α lam → C^∞⟮I, M; ℝ⟯)
    (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (hξ : IsProbSphereTangent o α lam f ξ) (w : C^∞⟮I, M; ℝ⟯) :
    HasProbSphereDirDerivAt o α hα lam η f ξ hξ w ↔
      HasProbSphereCurveDerivAt (fun t ↦ η (probSphereRay o α hα lam f ξ hξ t)) w 0 := Iff.rfl

/-- Intrinsic directional derivative $D\eta_f(\xi)$ of $\eta : S_\alpha \to C^\infty(M)$ at $f$
in direction $\xi \in T_f S_\alpha$. -/
def probSphereDirDeriv [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (η : ProbSphereAlpha o α lam → C^∞⟮I, M; ℝ⟯)
    (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (hξ : IsProbSphereTangent o α lam f ξ) : C^∞⟮I, M; ℝ⟯ :=
  probSphereCurveDeriv (fun t ↦ η (probSphereRay o α hα lam f ξ hξ t)) 0

theorem probSphereDirDeriv_def [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (η : ProbSphereAlpha o α lam → C^∞⟮I, M; ℝ⟯)
    (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (hξ : IsProbSphereTangent o α lam f ξ) :
    probSphereDirDeriv o α hα lam η f ξ hξ =
      probSphereCurveDeriv (fun t ↦ η (probSphereRay o α hα lam f ξ hξ t)) 0 := (rfl)

theorem HasProbSphereDirDerivAt.probSphereDirDeriv_eq [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {α : ℝ} {hα : α ≠ 1}
    {lam : PositiveDensity o} {η : ProbSphereAlpha o α lam → C^∞⟮I, M; ℝ⟯}
    {f : ProbSphereAlpha o α lam} {ξ w : C^∞⟮I, M; ℝ⟯}
    {hξ : IsProbSphereTangent o α lam f ξ}
    (h : HasProbSphereDirDerivAt o α hα lam η f ξ hξ w) :
    probSphereDirDeriv o α hα lam η f ξ hξ = w :=
  HasProbSphereCurveDerivAt.probSphereCurveDeriv_eq h

/-- The $\alpha$-connection $\tilde{\nabla}^\alpha$ on $S_\alpha$ defined by radial projection of
the ambient directional derivative:
$(\tilde{\nabla}^\alpha_\xi \eta)_f = \pi^\alpha_f(D\eta_f(\xi_f))$. -/
def probSphereConn [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o)
    (ξ η : ProbSphereAlpha o α lam → C^∞⟮I, M; ℝ⟯)
    (hξ : ∀ f, IsProbSphereTangent o α lam f (ξ f))
    (f : ProbSphereAlpha o α lam) : C^∞⟮I, M; ℝ⟯ :=
  probRadialProj o α lam f (probSphereDirDeriv o α hα lam η f (ξ f) (hξ f))

theorem probSphereConn_def [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o)
    (ξ η : ProbSphereAlpha o α lam → C^∞⟮I, M; ℝ⟯)
    (hξ : ∀ f, IsProbSphereTangent o α lam f (ξ f))
    (f : ProbSphereAlpha o α lam) :
    probSphereConn o α hα lam ξ η hξ f =
      probRadialProj o α lam f (probSphereDirDeriv o α hα lam η f (ξ f) (hξ f)) := (rfl)

/-- Values of $\tilde{\nabla}^\alpha_\xi \eta|_f$ lie in $T_f S_\alpha$. -/
theorem isProbSphereTangent_probSphereConn [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o)
    (ξ η : ProbSphereAlpha o α lam → C^∞⟮I, M; ℝ⟯)
    (hξ : ∀ f, IsProbSphereTangent o α lam f (ξ f))
    (f : ProbSphereAlpha o α lam) :
    IsProbSphereTangent o α lam f (probSphereConn o α hα lam ξ η hξ f) :=
  isProbSphereTangent_probRadialProj o hα lam f _

end SphereConnection

section SphereConnectionPushforward

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

private lemma probVecField_hasProbDirDerivAt [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : ProbabilityDensity o → SmoothForm I M ℝ k} (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o) (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) :
    HasProbDirDerivAt o b μ a ha (probDirDeriv o b μ a ha) := by
  let B : PositiveDensity o → SmoothForm I M ℝ k := fun ν ↦ b ν.normalize
  have hB : IsSmoothDensVecField o B := hb.smooth_normalize
  have hB_eq : (fun ν : ProbabilityDensity o ↦ B ν.toPositiveDensity) = b := by
    funext ν
    exact congrArg b ν.normalize_toPositiveDensity
  have hd : HasProbDirDerivAt o (fun ν ↦ B ν.toPositiveDensity) μ a ha
      (densDirDeriv o B μ.toPositiveDensity a) :=
    (hB.hasDensDirDerivAt μ.toPositiveDensity a).hasProbDirDerivAt ha
  rw [hB_eq] at hd
  rwa [hd.probDirDeriv_eq]

private lemma isProbTangent_probDirDeriv [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : ProbabilityDensity o → SmoothForm I M ℝ k) (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o) (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) :
    IsProbTangent o (probDirDeriv o b μ a ha) := by
  let B : PositiveDensity o → SmoothForm I M ℝ k := fun ν ↦ b ν.normalize
  have hB : IsSmoothDensVecField o B := hb.smooth_normalize
  have hB_pt : ∀ ν : ProbabilityDensity o, B ν.toPositiveDensity = b ν :=
    fun ν ↦ congrArg b ν.normalize_toPositiveDensity
  let γ : ℝ → ProbabilityDensity o := probRay o μ a ha
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0_U₀⟩ :=
    _root_.mem_nhds_iff.mp (eventually_toSmoothForm_probRay o μ a ha)
  have hγ_fam : ∀ t₀ ∈ U₀, IsSmoothDensFamilyAt o (fun s ↦ (γ s).toPositiveDensity) t₀ := by
    intro t₀ ht₀
    rw [isSmoothDensFamilyAt_def, isSmoothFormFamilyAt_def]
    intro n
    refine ⟨μ.toPositiveDensity, U₀ ×ˢ Set.univ,
      fun p : ℝ × M ↦ 1 + p.1 * smoothTopFormRatio o a μ.toPositiveDensity p.2,
      hU₀_open.prod isOpen_univ,
      Set.prod_mono (Set.singleton_subset_iff.mpr ht₀) Subset.rfl, ?_, ?_⟩
    · exact ((contMDiff_const.add
        (contMDiff_fst.mul
          ((smoothTopFormRatio o a μ.toPositiveDensity).contMDiff.comp contMDiff_snd))).of_le
        (by simp)).contMDiffOn
    · intro s x hsx
      have hs : (γ s).toSmoothForm = μ.toSmoothForm + s • a := hU₀_sub hsx.1
      rw [hs, smoothTopFormRatio_add, smoothTopFormRatio_smul, smoothTopFormRatio_self]
      simp [smul_eq_mul]
  have hγ_deriv : ∀ t₀ ∈ U₀, HasSmoothFormDerivAt (fun s ↦ (γ s).toSmoothForm) a t₀ := by
    intro t₀ ht₀
    rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ.toPositiveDensity _ a t₀]
    intro x
    have hd : HasDerivAt (fun s : ℝ ↦ 1 + s * smoothTopFormRatio o a μ.toPositiveDensity x)
        (smoothTopFormRatio o a μ.toPositiveDensity x) t₀ := by
      simpa using ((hasDerivAt_id t₀).mul_const
        (smoothTopFormRatio o a μ.toPositiveDensity x)).const_add 1
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hU₀_open.mem_nhds ht₀] with s hs
    have hγs : (γ s).toSmoothForm = μ.toSmoothForm + s • a := hU₀_sub hs
    rw [hγs, smoothTopFormRatio_add, smoothTopFormRatio_smul, smoothTopFormRatio_self]
    simp [smul_eq_mul]
  let w : ℝ → SmoothForm I M ℝ k := fun t ↦ densDirDeriv o B (γ t).toPositiveDensity a
  have hw_deriv : ∀ t₀ ∈ U₀, HasSmoothFormDerivAt (fun s ↦ b (γ s)) (w t₀) t₀ := by
    intro t₀ ht₀
    have hc :=
      hB.chain_rule (fun s ↦ (γ s).toPositiveDensity) a t₀ (hγ_fam t₀ ht₀) (hγ_deriv t₀ ht₀)
    simp_rw [hB_pt] at hc
    exact hc
  have hcomp : IsSmoothFormFamilyAt o (fun s ↦ b (γ s)) 0 := by
    have hc := hB.smooth_comp (fun s ↦ (γ s).toPositiveDensity) 0 (hγ_fam 0 h0_U₀)
    simp_rw [hB_pt] at hc
    exact hc
  obtain ⟨lam₀, Ω, G, hΩ_open, hΩ_sub, hG_cd, hG_eq⟩ := (isSmoothFormFamilyAt_def o _ 0).mp hcomp 1
  obtain ⟨U₁, V₁, hU₁_open, _, h0_U₁, hV₁_univ, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hΩ_open hΩ_sub
  let U : Set ℝ := U₀ ∩ U₁
  have hU_open : IsOpen U := hU₀_open.inter hU₁_open
  have h0_U : (0 : ℝ) ∈ U := ⟨h0_U₀, h0_U₁ rfl⟩
  have hU_Ω : U ×ˢ Set.univ ⊆ Ω := fun p hp ↦ hUV_sub ⟨hp.1.2, hV₁_univ hp.2⟩
  let F : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦ smoothTopFormRatio o (b (γ t)) lam₀
  let F' : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦ smoothTopFormRatio o (w t) lam₀
  have hF_deriv : ∀ t ∈ U, ∀ x, HasDerivAt (fun s ↦ F s x) (F' t x) t := fun t ht x ↦
    (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam₀ _ (w t) t).mp (hw_deriv t ht.1) x
  have hG_deriv : ∀ p ∈ U ×ˢ Set.univ, deriv (fun s ↦ G (s, p.2)) p.1 = F' p.1 p.2 := by
    intro p hp
    have hd : HasDerivAt (fun s ↦ G (s, p.2)) (F' p.1 p.2) p.1 := by
      refine (hF_deriv p.1 hp.1 p.2).congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hp.1] with s hs
      exact (hG_eq s p.2 (hU_Ω ⟨hs, Set.mem_univ _⟩)).symm
    exact hd.deriv
  have hG_cont : ContinuousOn (fun p : ℝ × M ↦ deriv (fun s ↦ G (s, p.2)) p.1) (U ×ˢ Set.univ) := by
    intro p₀ hp₀
    have hmf := ContMDiffWithinAt.mfderivWithin_apply (m := 0) (n := 1)
      (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) (J' := 𝓘(ℝ).prod I)
      (f := fun (p : ℝ × M) (s : ℝ) ↦ G (s, p.2))
      (g := Prod.fst) (g₁ := id) (g₂ := fun _ ↦ (1 : ℝ))
      (t := U ×ˢ Set.univ) (u := U) (v := U ×ˢ Set.univ) (x₀ := p₀)
      ((hG_cd (p₀.1, p₀.2) (hU_Ω hp₀)).comp (p₀, p₀.1)
        (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)).contMDiffAt.contMDiffWithinAt
        (fun q hq ↦ hU_Ω ⟨hq.2, Set.mem_univ _⟩))
      contMDiff_fst.contMDiffAt.contMDiffWithinAt
      contMDiff_id.contMDiffAt.contMDiffWithinAt
      contMDiff_const.contMDiffAt.contMDiffWithinAt
      (by simp) (Set.mapsTo_id _) hp₀ (fun _ h ↦ h.1) hU_open.uniqueMDiffOn
    refine hmf.continuousWithinAt.congr (fun p hp ↦ ?_) ?_
    · simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
        mfderivWithin_of_isOpen hU_open hp.1, mfderiv_eq_fderiv]
      rfl
    · simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
        mfderivWithin_of_isOpen hU_open hp₀.1, mfderiv_eq_fderiv]
      rfl
  have hF'_cont : ContinuousOn (fun p : ℝ × M ↦ F' p.1 p.2) (U ×ˢ Set.univ) :=
    hG_cont.congr fun p hp ↦ (hG_deriv p hp).symm
  have hint := hasDerivAt_integralTopForm_funSMulₗ o lam₀ (hU_open.mem_nhds h0_U) hF_deriv hF'_cont
  have hzero_fn : (fun t ↦ integralTopForm o (SmoothForm.funSMulₗ (F t) lam₀.toSmoothForm).1) =
      fun _ ↦ 0 := by
    funext t
    simp only [F, funSMulₗ_smoothTopFormRatio]
    exact (isProbTangent_iff o (b (γ t))).mp (hb.isProbTangent (γ t))
  rw [hzero_fn] at hint
  have h0_eq := hint.unique (hasDerivAt_const 0 (0 : ℝ))
  simp only [F', funSMulₗ_smoothTopFormRatio] at h0_eq
  have hdir_eq : probDirDeriv o b μ a ha = w 0 := by
    have h1 := probDirDeriv_comp_toPositiveDensity o B μ a ha
    have hB_eq : (fun ν : ProbabilityDensity o ↦ B ν.toPositiveDensity) = b := funext hB_pt
    simpa only [hB_eq, w, γ, probRay_zero] using h1
  rw [isProbTangent_iff, hdir_eq]
  exact h0_eq

/-- Pushforward $(d\Phi_\alpha)_{\Phi_\alpha^{-1}(f)}(a(\Phi_\alpha^{-1}(f)))$ of a probability
vector field $a : \mathrm{Prob}(M) \to \Omega^k(M)$ along $\Phi_\alpha : \mathrm{Prob}(M) \simeq
S_\alpha$. -/
def probPhiAlphaPushforwardVec [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (hα : α ≠ 1) (lam : PositiveDensity o)
    (a : ProbabilityDensity o → SmoothForm I M ℝ k)
    (f : ProbSphereAlpha o α lam) : C^∞⟮I, M; ℝ⟯ :=
  probPhiAlphaDeriv o α lam (probPhiAlphaInv o α hα lam f).toPositiveDensity
    (a (probPhiAlphaInv o α hα lam f))

theorem probPhiAlphaPushforwardVec_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (hα : α ≠ 1) (lam : PositiveDensity o)
    (a : ProbabilityDensity o → SmoothForm I M ℝ k)
    (f : ProbSphereAlpha o α lam) :
    probPhiAlphaPushforwardVec o α hα lam a f =
      probPhiAlphaDeriv o α lam (probPhiAlphaInv o α hα lam f).toPositiveDensity
        (a (probPhiAlphaInv o α hα lam f)) := (rfl)

@[simp, grind =]
theorem probPhiAlphaPushforwardVec_apply_equiv [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (a : ProbabilityDensity o → SmoothForm I M ℝ k)
    (μ : ProbabilityDensity o) :
    probPhiAlphaPushforwardVec o α hα lam a (probPhiAlphaEquiv o α hα lam μ) =
      probPhiAlphaDeriv o α lam μ.toPositiveDensity (a μ) := by
  have hinv : probPhiAlphaInv o α hα lam (probPhiAlphaEquiv o α hα lam μ) = μ :=
    (probPhiAlphaEquiv o α hα lam).left_inv μ
  simp only [probPhiAlphaPushforwardVec_def, hinv]

theorem isProbSphereTangent_probPhiAlphaPushforwardVec [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (a : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ ν, IsProbTangent o (a ν)) (f : ProbSphereAlpha o α lam) :
    IsProbSphereTangent o α lam f (probPhiAlphaPushforwardVec o α hα lam a f) := by
  have heq : probPhiAlphaEquiv o α hα lam (probPhiAlphaInv o α hα lam f) = f :=
    (probPhiAlphaEquiv o α hα lam).apply_symm_apply f
  rw [← heq, probPhiAlphaPushforwardVec_apply_equiv]
  exact (isProbSphereTangent_probPhiAlphaDeriv_iff o hα lam _ _).mpr (ha _)

private lemma probRay_congr [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {μ₁ μ₂ : ProbabilityDensity o}
    (hμ : μ₁ = μ₂) {a₁ a₂ : SmoothForm I M ℝ k} (ha : a₁ = a₂)
    (ha₁ : IsProbTangent o a₁) (ha₂ : IsProbTangent o a₂) (t : ℝ) :
    probRay o μ₁ a₁ ha₁ t = probRay o μ₂ a₂ ha₂ t := by
  subst hμ; subst ha; rfl

/-- **Pushforward connection identity (Proposition 4.8).** For $\alpha \neq 1$ and smooth
probability tangent vector fields $a, b$, the $\alpha$-connection $\tilde{\nabla}^\alpha$ on
$S_\alpha$ satisfies
$(\tilde{\nabla}^\alpha_{\tilde{a}} \tilde{b})_{\Phi_\alpha(\mu)} =
(d\Phi_\alpha)_\mu(\overline{\nabla}^{(\alpha)}_a b|_\mu) =
\mathrm{sgn}(1-\alpha)(\mu/\lambda)^{-(1+\alpha)/2}
((\overline{\nabla}^{(\alpha)}_a b|_\mu)/\lambda)$. -/
theorem probSphereConn_pushforward [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o)
    (a b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ ν, IsProbTangent o (a ν)) (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o) :
    probSphereConn o α hα lam
      (probPhiAlphaPushforwardVec o α hα lam a)
      (probPhiAlphaPushforwardVec o α hα lam b)
      (isProbSphereTangent_probPhiAlphaPushforwardVec o hα lam a ha)
      (probPhiAlphaEquiv o α hα lam μ) =
    probPhiAlphaDeriv o α lam μ.toPositiveDensity (probAlphaConn o α a b ha μ) := by
  let f₀ := probPhiAlphaEquiv o α hα lam μ
  let ξ₀ := probPhiAlphaPushforwardVec o α hα lam a f₀
  have hξ₀ : IsProbSphereTangent o α lam f₀ ξ₀ :=
    isProbSphereTangent_probPhiAlphaPushforwardVec o hα lam a ha f₀
  let γ : ℝ → ProbabilityDensity o := probRay o μ (a μ) (ha μ)
  have hray : ∀ t : ℝ,
      probSphereRay o α hα lam f₀ ξ₀ hξ₀ t = probPhiAlphaEquiv o α hα lam (γ t) := by
    intro t
    have hinv : probPhiAlphaInv o α hα lam f₀ = μ :=
      (probPhiAlphaEquiv o α hα lam).left_inv μ
    have hdir :
        probPhiAlphaDerivInv o α lam (probPhiAlphaInv o α hα lam f₀).toPositiveDensity ξ₀ =
          a μ := by
      rw [hinv]
      simp only [ξ₀, f₀, probPhiAlphaPushforwardVec_apply_equiv,
        probPhiAlphaDerivInv_probPhiAlphaDeriv o hα]
    dsimp only [probSphereRay]
    exact congrArg (probPhiAlphaEquiv o α hα lam) (probRay_congr o hinv hdir _ (ha μ) t)
  let db := probDirDeriv o b μ (a μ) (ha μ)
  let corr := SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ.toPositiveDensity) (b μ)
  let raw := db - ((1 + α) / 2) • corr
  have hdb : HasProbDirDerivAt o b μ (a μ) (ha μ) db :=
    probVecField_hasProbDirDerivAt hb μ (a μ) (ha μ)
  have hμ_deriv : HasSmoothFormDerivAt (fun t ↦ (γ t).toSmoothForm) (a μ) 0 :=
    (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ (a μ) 0).mpr
      ((hasProbDirDerivAt_iff_smoothTopFormRatio o lam _ μ (a μ) (ha μ) (a μ)).mp
        (hasProbDirDerivAt_toSmoothForm o μ (a μ) (ha μ)))
  have hdir_deriv : HasProbSphereDirDerivAt o α hα lam
      (probPhiAlphaPushforwardVec o α hα lam b) f₀ ξ₀ hξ₀
      (probPhiAlphaDeriv o α lam μ.toPositiveDensity raw) := by
    intro x
    have hcurve : (fun t ↦ (probPhiAlphaPushforwardVec o α hα lam b
        (probSphereRay o α hα lam f₀ ξ₀ hξ₀ t)) x) =
        fun t ↦ Real.sign (1 - α) *
          ((smoothTopFormRatio o (γ t).toSmoothForm lam x) ^ (-(1 + α) / 2) *
            smoothTopFormRatio o (b (γ t)) lam x) := by
      funext t
      rw [hray t, probPhiAlphaPushforwardVec_apply_equiv, probPhiAlphaDeriv_apply]
    rw [hcurve]
    have hr1 : HasDerivAt (fun t ↦ smoothTopFormRatio o (γ t).toSmoothForm lam x)
        (smoothTopFormRatio o (a μ) lam x) 0 :=
      (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ (a μ) 0).mp hμ_deriv x
    have hr2 : HasDerivAt (fun t ↦ smoothTopFormRatio o (b (γ t)) lam x)
        (smoothTopFormRatio o db lam x) 0 :=
      (hasProbDirDerivAt_iff_smoothTopFormRatio o lam b μ (a μ) (ha μ) db).mp hdb x
    have hpos : 0 < smoothTopFormRatio o (γ 0).toSmoothForm lam x :=
      smoothTopFormRatio_pos o (γ 0).toPositiveDensity lam x
    have hrpow := HasDerivAt.rpow_const (p := -(1 + α) / 2) hr1 (Or.inl hpos.ne')
    have hmul := (hrpow.mul hr2).const_mul (Real.sign (1 - α))
    refine hmul.congr_deriv ?_
    simp only [γ, probRay_zero, probPhiAlphaDeriv_apply, raw, smoothTopFormRatio_sub,
      smoothTopFormRatio_smul, corr, smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul]
    set r0 := smoothTopFormRatio o μ.toSmoothForm lam x
    have hr0 : 0 < r0 := smoothTopFormRatio_pos o μ.toPositiveDensity lam x
    have hratio : smoothTopFormRatio o (a μ) μ.toPositiveDensity x =
        smoothTopFormRatio o (a μ) lam x / r0 :=
      smoothTopFormRatio_eq_div o (a μ) μ.toPositiveDensity lam x
    have hexp : r0 ^ (-(1 + α) / 2 - 1) = r0 ^ (-(1 + α) / 2) * r0⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_neg_one]
    rw [hratio, hexp]
    ring
  rw [probSphereConn_def, hdir_deriv.probSphereDirDeriv_eq]
  have hint_db : integralTopForm o db.1 = 0 :=
    (isProbTangent_iff o db).mp (isProbTangent_probDirDeriv o b hb μ (a μ) (ha μ))
  have hint_corr : integralTopForm o corr.1 =
      fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ) := by
    rw [fisherRaoMetric_def]
    congr 2
    ext x v
    simp only [corr, funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
    have hratio := smoothTopFormRatio_smul_apply o (b μ) μ.toPositiveDensity x
    have hval := DFunLike.congr_fun hratio v
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hval ⊢
    rw [← hval]
    ring
  have hint_raw : integralTopForm o raw.1 =
      -((1 + α) / 2) * fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ) := by
    have hraw_eq : raw = SmoothForm.funSMulₗ
        (smoothTopFormRatio o db lam - ((1 + α) / 2) • smoothTopFormRatio o corr lam)
        lam.toSmoothForm := by
      ext x v
      change db.1 x v - ((1 + α) / 2) * corr.1 x v =
        (SmoothForm.funSMulₗ
          (smoothTopFormRatio o db lam - ((1 + α) / 2) • smoothTopFormRatio o corr lam)
          lam.toSmoothForm).1 x v
      simp only [funSMulₗ_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o db lam x) v
      have h2 := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o corr lam x) v
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1 h2
      rw [← h1, ← h2]
      ring
    rw [hraw_eq, integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_smul,
      funSMulₗ_smoothTopFormRatio, funSMulₗ_smoothTopFormRatio, hint_db, hint_corr]
    ring
  have hint_sphere : integralTopForm o
      (SmoothForm.funSMulₗ
        (smoothRpow f₀.toSmoothFun f₀.pos ((1 + α) / (1 - α)) *
          probPhiAlphaDeriv o α lam μ.toPositiveDensity raw)
        lam.toSmoothForm).1 =
      Real.sign (1 - α) * (2 / |1 - α|) ^ ((1 + α) / (1 - α)) *
        (-((1 + α) / 2) * fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ)) := by
    rw [integral_rpow_mul_probPhiAlphaDeriv o hα lam μ raw, hint_raw]
  have hf₀_self : probPhiAlphaDeriv o α lam μ.toPositiveDensity μ.toSmoothForm =
      ((1 - α) / 2) • f₀.toSmoothFun := by
    ext x
    simp only [probPhiAlphaDeriv_apply, f₀, probPhiAlphaEquiv_toSmoothFun, probPhiAlpha_apply,
      ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    set r0 := smoothTopFormRatio o μ.toSmoothForm lam x
    have hr0 : 0 < r0 := smoothTopFormRatio_pos o μ.toPositiveDensity lam x
    have hexp : r0 ^ ((1 - α) / 2) = r0 ^ (-(1 + α) / 2) * r0 := by
      have h1 : (1 - α) / 2 = -(1 + α) / 2 + 1 := by ring
      rw [h1, Real.rpow_add hr0, Real.rpow_one]
    have hsign : Real.sign (1 - α) = ((1 - α) / 2) * (2 / |1 - α|) := by
      rw [mul_comm, two_div_abs_mul_half hα]
    rw [hexp, hsign]
    ring
  have hf₀_eq : f₀.toSmoothFun =
      (2 / (1 - α)) • probPhiAlphaDeriv o α lam μ.toPositiveDensity μ.toSmoothForm := by
    rw [hf₀_self, smul_smul]
    have hne := one_sub_ne_zero hα
    have h1 : (2 / (1 - α)) * ((1 - α) / 2) = 1 := by field_simp
    rw [h1, one_smul]
  have hsign_div : Real.sign (1 - α) * (2 / (1 - α)) = 2 / |1 - α| := by
    rcases lt_or_gt_of_ne (one_sub_ne_zero hα) with hlt | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]
      have hne : 1 - α ≠ 0 := hlt.ne
      field_simp
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]
  have hcoeff : ((|1 - α| / 2) ^ (2 / (1 - α)) *
      (Real.sign (1 - α) * (2 / |1 - α|) ^ ((1 + α) / (1 - α)) *
        (-((1 + α) / 2) * fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ)))) *
      (2 / (1 - α)) =
      -((1 + α) / 2) * fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ) := by
    have hrpow : (2 / |1 - α|) ^ ((1 + α) / (1 - α)) * (2 / |1 - α|) =
        (2 / |1 - α|) ^ (2 / (1 - α)) := by
      have h1 : 2 / (1 - α) = (1 + α) / (1 - α) + 1 := by
        have hne := one_sub_ne_zero hα; field_simp; ring
      rw [h1, Real.rpow_add (two_div_abs_pos hα), Real.rpow_one]
    calc ((|1 - α| / 2) ^ (2 / (1 - α)) *
          (Real.sign (1 - α) * (2 / |1 - α|) ^ ((1 + α) / (1 - α)) *
            (-((1 + α) / 2) * fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ)))) *
          (2 / (1 - α))
      _ = ((|1 - α| / 2) ^ (2 / (1 - α)) *
            ((2 / |1 - α|) ^ ((1 + α) / (1 - α)) * (Real.sign (1 - α) * (2 / (1 - α))))) *
            (-((1 + α) / 2) * fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ)) := by ring
      _ = ((|1 - α| / 2) ^ (2 / (1 - α)) * (2 / |1 - α|) ^ (2 / (1 - α))) *
            (-((1 + α) / 2) * fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ)) := by
          rw [hsign_div, hrpow]
      _ = -((1 + α) / 2) * fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ) := by
          rw [abs_div_two_rpow_mul_two_div_rpow hα, one_mul]
  let L := probPhiAlphaDerivLinearEquiv o α hα lam μ.toPositiveDensity
  rw [probRadialProj_def, hint_sphere, hf₀_eq, smul_smul, hcoeff]
  change L raw - (-((1 + α) / 2) * fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ)) •
    L μ.toSmoothForm = L (probAlphaConn o α a b ha μ)
  rw [← map_smul L, ← map_sub L]
  congr 1
  rw [probAlphaConn_def]
  dsimp only [raw, db, corr]
  rw [smul_sub, neg_mul, neg_smul, sub_neg_eq_add, mul_smul]
  abel

/-- Pullback connection $(\Phi_\alpha^* \tilde{\nabla}^\alpha)_a b|_\mu :=
(d\Phi_\alpha)_\mu^{-1}(\tilde{\nabla}^\alpha_{\tilde{a}}\tilde{b}|_{\Phi_\alpha(\mu)})$ on
$\mathrm{Prob}(M)$ for $\alpha \neq 1$. -/
def probPullbackSphereConn [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o)
    (a b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ ν, IsProbTangent o (a ν)) (μ : ProbabilityDensity o) : SmoothForm I M ℝ k :=
  probPhiAlphaDerivInv o α lam μ.toPositiveDensity
    (probSphereConn o α hα lam
      (probPhiAlphaPushforwardVec o α hα lam a)
      (probPhiAlphaPushforwardVec o α hα lam b)
      (isProbSphereTangent_probPhiAlphaPushforwardVec o hα lam a ha)
      (probPhiAlphaEquiv o α hα lam μ))

theorem probPullbackSphereConn_def [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o)
    (a b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ ν, IsProbTangent o (a ν)) (μ : ProbabilityDensity o) :
    probPullbackSphereConn o α hα lam a b ha μ =
      probPhiAlphaDerivInv o α lam μ.toPositiveDensity
        (probSphereConn o α hα lam
          (probPhiAlphaPushforwardVec o α hα lam a)
          (probPhiAlphaPushforwardVec o α hα lam b)
          (isProbSphereTangent_probPhiAlphaPushforwardVec o hα lam a ha)
          (probPhiAlphaEquiv o α hα lam μ)) := (rfl)

/-- **Repaired pullback connection identity (Proposition 4.8).** For $\alpha \neq 1$, pulling
back $\tilde{\nabla}^\alpha$ via $(d\Phi_\alpha)_\mu^{-1}$ cancels the footpoint prefactor and
recovers the Amari–Čencov $\alpha$-connection $\overline{\nabla}^{(\alpha)}$ on $\mathrm{Prob}(M)$:
$(\Phi_\alpha^* \tilde{\nabla}^\alpha)_a b|_\mu = \overline{\nabla}^{(\alpha)}_a b|_\mu$. -/
theorem probPullbackSphereConn_eq_probAlphaConn [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o)
    (a b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ ν, IsProbTangent o (a ν)) (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o) :
    probPullbackSphereConn o α hα lam a b ha μ = probAlphaConn o α a b ha μ := by
  rw [probPullbackSphereConn_def, probSphereConn_pushforward o hα lam a b ha hb μ,
    probPhiAlphaDerivInv_probPhiAlphaDeriv o hα]

end SphereConnectionPushforward

end Papers.arxiv_2508_00371
