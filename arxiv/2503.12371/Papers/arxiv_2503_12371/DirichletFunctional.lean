module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Stan, "Localization of critical
   points in annular conical sets via the method of Nehari manifold", arXiv:2503.12371,
   https://arxiv.org/abs/2503.12371. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12371.DirichletGreen

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Energy Functional, Gradient Operator, Cone Invariance, and Compactness for the Dirichlet BVP

This module constructs the variational framework for the one-dimensional semilinear Dirichlet
boundary value problem (`\eqref{ec aplicatie}`, `main.tex`, lines 401–489, 700) of Andrei Stan,
*"Localization of critical points in annular conical sets via the method of Nehari manifold"*
(`arXiv:2503.12371v1`):
$$-u''(t) = g(t) f(u(t)) \quad \text{on } [0, 1], \qquad u(0) = u(1) = 0.$$

1. **Problem data (`IsDirichletProblemData f g`)**: $f \in C^1(\mathbb{R})$ is nonnegative and
   nondecreasing on $[0, \infty)$, and $g : \mathbb{R} \to \mathbb{R}$ is bounded, nonnegative on
   $[0, 1]$, nondecreasing on $[0, 1/2]$, and symmetric ($g(t) = g(1 - t)$ on $[0, 1/2]$), which
   implies Lebesgue measurability and $L^2(0, 1)$ integrability of $g$.
2. **Energy functional and Fréchet derivatives (`dirichletEnergy`, `dirichletOp`)**:
   $E(u) = \frac{1}{2}|u|_{H_0^1}^2 - \int_0^1 F(u(t)) g(t)\,dt$ with $F(\xi) = \int_0^\xi f(s)\,ds$
   is twice Fréchet differentiable on `DirH01`, with gradient $\nabla E(u) = u - N(u)$ where
   $N(u) = J^{-1}(g \cdot f(u))$ (`fixedPointOp E = dirichletOp f g`) and second derivative
   $E''(u)(w_1, w_2) = \langle w_1, w_2 \rangle_{H_0^1} - \int_0^1 f'(u(t)) g(t) w_1(t) w_2(t)\,dt$.
3. **Cone invariance (`mapsTo_dirichletOp_dirichletCone`)**: $N(K) \subseteq K$ via symmetry of the
   Green's kernel and the conical Harnack inequality (`harnack_ineq_of_nondecreasing_source`).
4. **Complete continuity (`isCompletelyContinuous_dirichletOp`)**: $N : H_0^1(0, 1) \to H_0^1(0, 1)$
   is completely continuous via the Arzelà–Ascoli theorem on $C([0, 1], \mathbb{R})$.
5. **Weak BVP characterization (`IsWeakDirichletSol`, `isWeakDirichletSol_iff_gradient_eq_zero`)**:
   critical points of $E$ in `DirH01` coincide with weak solutions of $-u'' = g f(u)$ with
   $u(0) = u(1) = 0$.

## Main declarations

- `Papers.«arxiv-2503.12371».IsDirichletProblemData`,
  `Papers.«arxiv-2503.12371».dirichletPrimitive`,
  `Papers.«arxiv-2503.12371».dirichletRhsLp`,
  `Papers.«arxiv-2503.12371».dirichletOp`,
  `Papers.«arxiv-2503.12371».dirichletEnergy`.
- `Papers.«arxiv-2503.12371».hasFDerivAt_dirichletEnergy`,
  `Papers.«arxiv-2503.12371».differentiable_dirichletEnergy`,
  `Papers.«arxiv-2503.12371».gradient_dirichletEnergy`,
  `Papers.«arxiv-2503.12371».fixedPointOp_dirichletEnergy`.
- `Papers.«arxiv-2503.12371».secondDerivDirichletCLM`,
  `Papers.«arxiv-2503.12371».differentiable_fderiv_dirichletEnergy`,
  `Papers.«arxiv-2503.12371».secondDerivForm_dirichletEnergy`.
- `Papers.«arxiv-2503.12371».mapsTo_dirichletOp_dirichletCone`,
  `Papers.«arxiv-2503.12371».isCompletelyContinuous_dirichletOp`.
- `Papers.«arxiv-2503.12371».IsWeakDirichletSol`,
  `Papers.«arxiv-2503.12371».isWeakDirichletSol_iff_gradient_eq_zero`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.12371v1`, Section 3):
- Lines 402–412 (`\label{ec aplicatie}`): `IsDirichletProblemData`, `IsWeakDirichletSol`.
- Lines 436–453: `dirichletPrimitive`, `dirichletEnergy`, `dirichletOp`,
  `gradient_dirichletEnergy`, `secondDerivForm_dirichletEnergy`.
- Lines 466–489: `mapsTo_dirichletOp_dirichletCone`.
- Line 700: `isCompletelyContinuous_dirichletOp`.

-/

public section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2503_12371

/-! ### Standing assumptions on $(f, g)$ and measurability of $g$ -/

section ProblemData

/-- Standing hypotheses on the nonlinearity $f : \mathbb{R} \to \mathbb{R}$ and weight
$g : \mathbb{R} \to \mathbb{R}$ in `-u''(t) = g(t) f(u(t))` on `[0, 1]`:
- $f$ is continuously differentiable on $\mathbb{R}$, nondecreasing on $[0, \infty)$, and
  nonnegative on $[0, \infty)$;
- $g$ is bounded on $[0, 1]$, nonnegative on $[0, 1]$, nondecreasing on $[0, 1/2]$, and symmetric
  $g(t) = g(1 - t)$ on $[0, 1/2]$. -/
@[expose] def IsDirichletProblemData (f g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧
  MonotoneOn f (Ici 0) ∧
  (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) ∧
  (∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) ∧
  MonotoneOn g (Icc 0 (1 / 2)) ∧
  ∀ t ∈ Icc (0 : ℝ) (1 / 2), g t = g (1 - t)

theorem isDirichletProblemData_def (f g : ℝ → ℝ) :
    IsDirichletProblemData f g =
      (ContDiff ℝ 1 f ∧
      MonotoneOn f (Ici 0) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) ∧
      (∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) ∧
      MonotoneOn g (Icc 0 (1 / 2)) ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 2), g t = g (1 - t)) := rfl

@[simp, grind =] theorem isDirichletProblemData_iff {f g : ℝ → ℝ} :
    IsDirichletProblemData f g ↔
      ContDiff ℝ 1 f ∧
      MonotoneOn f (Ici 0) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) ∧
      (∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) ∧
      MonotoneOn g (Icc 0 (1 / 2)) ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 2), g t = g (1 - t) := Iff.rfl

theorem IsDirichletProblemData.contDiff_f {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) :
    ContDiff ℝ 1 f := h.1

theorem IsDirichletProblemData.differentiable_f {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) :
    Differentiable ℝ f := h.1.differentiable one_ne_zero

theorem IsDirichletProblemData.continuous_f {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) :
    Continuous f := h.differentiable_f.continuous

theorem IsDirichletProblemData.continuous_deriv_f {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) :
    Continuous (deriv f) := h.1.continuous_deriv le_rfl

theorem IsDirichletProblemData.monotoneOn_f {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) :
    MonotoneOn f (Ici 0) := h.2.1

theorem IsDirichletProblemData.nonneg_f {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := h.2.2.1 x hx

theorem IsDirichletProblemData.bdd_g {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) :
    ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M := h.2.2.2.1

theorem IsDirichletProblemData.nonneg_g {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ g t := h.2.2.2.2.1 t ht

theorem IsDirichletProblemData.monotoneOn_g {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) :
    MonotoneOn g (Icc 0 (1 / 2)) := h.2.2.2.2.2.1

theorem IsDirichletProblemData.symm_g {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : g t = g (1 - t) := h.2.2.2.2.2.2 t ht

/-- A function nondecreasing on `[0, 1 / 2]` and symmetric about `1 / 2` is almost-everywhere
strongly measurable on `(0, 1)`. -/
theorem IsDirichletProblemData.aestronglyMeasurable_g {f g : ℝ → ℝ}
    (h : IsDirichletProblemData f g) :
    AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let gHalf : Icc (0 : ℝ) (1 / 2) → ℝ := fun x ↦ g x.1
  have hgHalf_mono : Monotone gHalf := fun x y hxy ↦ h.monotoneOn_g x.2 y.2 hxy
  have hgHalf_meas : Measurable gHalf := hgHalf_mono.measurable
  let gExt : ℝ → ℝ := fun t ↦
    if t ≤ 1 / 2 then gHalf (projIcc 0 (1 / 2) (by norm_num) t)
    else gHalf (projIcc 0 (1 / 2) (by norm_num) (1 - t))
  have hgExt_meas : Measurable gExt := by
    refine Measurable.ite measurableSet_Iic
      (hgHalf_meas.comp continuous_projIcc.measurable)
      (hgHalf_meas.comp (continuous_projIcc.measurable.comp
        (continuous_const.sub continuous_id).measurable))
  refine hgExt_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  dsimp only [gExt]
  split_ifs with hhalf
  · dsimp only [gHalf]
    rw [projIcc_of_mem (by norm_num) ⟨ht.1.le, hhalf⟩]
  · push Not at hhalf
    have h1t : 1 - t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith⟩
    dsimp only [gHalf]
    rw [projIcc_of_mem (by norm_num) h1t]
    have hs := h.symm_g h1t
    have hsub : 1 - (1 - t) = t := by ring
    rwa [hsub] at hs

/-- Any weight `g` satisfying `IsDirichletProblemData f g` belongs to `MemLp 2` on `(0, 1)`. -/
theorem IsDirichletProblemData.memLp_g {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) :
    MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  obtain ⟨M, hM⟩ := h.bdd_g
  refine MemLp.of_bound h.aestronglyMeasurable_g (max |M| 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs]
  exact ((hM t (Ioo_subset_Icc_self ht)).trans (le_abs_self M)).trans (le_max_left _ _)

/-- Any weight `g` satisfying `IsDirichletProblemData f g` is `IntegrableOn` `(0, 1)`. -/
theorem IsDirichletProblemData.integrableOn_g {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) :
    IntegrableOn g (Ioo (0 : ℝ) 1) :=
  h.memLp_g.integrable (by norm_num)

/-- Composition `t ↦ g t * f (w (projIcc 0 1 zero_le_one t))` is `MemLp 2` on `(0, 1)` for every
continuous function `w : C([0, 1], ℝ)`. -/
theorem IsDirichletProblemData.memLp_rhs_of_continuousMap {f g : ℝ → ℝ}
    (h : IsDirichletProblemData f g) (w : C(Icc (0 : ℝ) 1, ℝ)) :
    MemLp (fun t : ℝ ↦ g t * f (w (projIcc 0 1 zero_le_one t))) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hf_cont : Continuous (fun t : ℝ ↦ f (w (projIcc 0 1 zero_le_one t))) :=
    h.continuous_f.comp (w.continuous.comp continuous_projIcc)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  refine h.memLp_g.of_le_mul (c := max |C| 0)
    (h.aestronglyMeasurable_g.mul hf_cont.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  have h1 : |f (w (projIcc 0 1 zero_le_one t))| ≤ max |C| 0 :=
    ((hC t (Ioo_subset_Icc_self ht)).trans (le_abs_self C)).trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg (g t))

end ProblemData

/-! ### Primitive $F$, energy functional $E$, and fixed-point operator $N$ -/

section FunctionalAndOperator

noncomputable section

/-- Primitive $F(\xi) = \int_0^\xi f(s)\,ds$ of the nonlinearity $f$. -/
@[expose] def dirichletPrimitive (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ξ, f s

theorem dirichletPrimitive_def (f : ℝ → ℝ) (ξ : ℝ) :
    dirichletPrimitive f ξ = ∫ s in (0 : ℝ)..ξ, f s := rfl

@[simp] theorem dirichletPrimitive_zero (f : ℝ → ℝ) : dirichletPrimitive f 0 = 0 := by
  simp [dirichletPrimitive]

/-- Fundamental theorem of calculus: `HasDerivAt (dirichletPrimitive f) (f ξ) ξ` for continuous
`f`. -/
theorem hasDerivAt_dirichletPrimitive {f : ℝ → ℝ} (hf : Continuous f) (ξ : ℝ) :
    HasDerivAt (dirichletPrimitive f) (f ξ) ξ :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 ξ)
    (hf.stronglyMeasurableAtFilter volume (𝓝 ξ)) hf.continuousAt

/-- Right-hand side `g(t) * f(u(t))` as an element of `L²(0, 1)` for `u : DirH01`. -/
def dirichletRhsLp (f g : ℝ → ℝ) (u : DirH01) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  classical
  exact if h : IsDirichletProblemData f g then (h.memLp_rhs_of_continuousMap u.val).toLp _ else 0

theorem dirichletRhsLp_ae {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) (u : DirH01) :
    dirichletRhsLp f g u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ g t * f (u.val (projIcc 0 1 zero_le_one t)) := by
  classical
  dsimp only [dirichletRhsLp]
  split_ifs
  exact (h.memLp_rhs_of_continuousMap u.val).coeFn_toLp

/-- Nonlinear solution operator $N(u) = J^{-1}(g \cdot f(u))$ on $H_0^1(0, 1)$ (`main.tex`,
line 446). -/
@[expose] def dirichletOp (f g : ℝ → ℝ) (u : DirH01) : DirH01 :=
  greenOp (dirichletRhsLp f g u)

theorem dirichletOp_def (f g : ℝ → ℝ) (u : DirH01) :
    dirichletOp f g u = greenOp (dirichletRhsLp f g u) := rfl

/-- Pointwise evaluation `(dirichletOp f g u).val t = ∫_0^1 G(t, s) g(s) f(u(s)) ds`. -/
theorem val_dirichletOp {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) (u : DirH01)
    (t : Icc (0 : ℝ) 1) :
    (dirichletOp f g u).val t =
      ∫ s in (0 : ℝ)..1, greenKernel t.1 s * (g s * f (u.val (projIcc 0 1 zero_le_one s))) := by
  rw [dirichletOp_def, val_greenOp, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (dirichletRhsLp_ae h u)] with s hs hmem
  rw [hs hmem]

/-- Energetic inner product formula `⟪dirichletOp f g u, φ⟫_ℝ = ∫_0^1 g(s) f(u(s)) φ(s) ds`. -/
theorem inner_dirichletOp_eq_integral {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    (u φ : DirH01) :
    ⟪dirichletOp f g u, φ⟫_ℝ =
      ∫ s in Ioo (0 : ℝ) 1,
        g s * f (u.val (projIcc 0 1 zero_le_one s)) * φ.val (projIcc 0 1 zero_le_one s) := by
  rw [dirichletOp_def, inner_greenOp_eq_integral]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (dirichletRhsLp_ae h u)] with s hs hmem
  rw [hs hmem]

/-- Energy functional $E(u) = \frac{1}{2}|u|_{H_0^1}^2 - \int_0^1 F(u(t)) g(t)\,dt$ (`main.tex`,
lines 436–440). -/
@[expose] def dirichletEnergy (f g : ℝ → ℝ) (u : DirH01) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 -
    ∫ t in Ioo (0 : ℝ) 1, dirichletPrimitive f (u.val (projIcc 0 1 zero_le_one t)) * g t

theorem dirichletEnergy_def (f g : ℝ → ℝ) (u : DirH01) :
    dirichletEnergy f g u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 -
        ∫ t in Ioo (0 : ℝ) 1, dirichletPrimitive f (u.val (projIcc 0 1 zero_le_one t)) * g t := rfl

private lemma integrableOn_primitive_mul_g {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    (u : DirH01) :
    IntegrableOn (fun t : ℝ ↦ dirichletPrimitive f (u.val (projIcc 0 1 zero_le_one t)) * g t)
      (Ioo (0 : ℝ) 1) := by
  have hF_diff : Differentiable ℝ (dirichletPrimitive f) :=
    fun ξ ↦ (hasDerivAt_dirichletPrimitive h.continuous_f ξ).differentiableAt
  have hF_cont : Continuous (fun t : ℝ ↦
      dirichletPrimitive f (u.val (projIcc 0 1 zero_le_one t))) :=
    hF_diff.continuous.comp (u.val.continuous.comp continuous_projIcc)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hF_cont.continuousOn
  refine h.integrableOn_g.bdd_mul (c := max |C| 0) hF_cont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs]
  exact ((hC t (Ioo_subset_Icc_self ht)).trans (le_abs_self C)).trans (le_max_left _ _)

private lemma integrableOn_rhs_mul_val {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    (u v : DirH01) :
    IntegrableOn (fun t : ℝ ↦
        g t * f (u.val (projIcc 0 1 zero_le_one t)) * v.val (projIcc 0 1 zero_le_one t))
      (Ioo (0 : ℝ) 1) := by
  have hf_cont : Continuous (fun t : ℝ ↦
      f (u.val (projIcc 0 1 zero_le_one t)) * v.val (projIcc 0 1 zero_le_one t)) :=
    (h.continuous_f.comp (u.val.continuous.comp continuous_projIcc)).mul
      (v.val.continuous.comp continuous_projIcc)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  have hrew : (fun t : ℝ ↦
      g t * f (u.val (projIcc 0 1 zero_le_one t)) * v.val (projIcc 0 1 zero_le_one t)) =
      fun t : ℝ ↦
        (f (u.val (projIcc 0 1 zero_le_one t)) * v.val (projIcc 0 1 zero_le_one t)) * g t := by
    ext t; ring
  rw [hrew]
  refine h.integrableOn_g.bdd_mul (c := max |C| 0) hf_cont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs]
  exact ((hC t (Ioo_subset_Icc_self ht)).trans (le_abs_self C)).trans (le_max_left _ _)

/-- Fréchet derivative of the potential term $u \mapsto \int_0^1 F(u(t)) g(t)\,dt$ is
`innerSL ℝ (dirichletOp f g u)`. -/
theorem hasFDerivAt_dirichletPotential {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    (u : DirH01) :
    HasFDerivAt
      (fun w : DirH01 ↦
        ∫ t in Ioo (0 : ℝ) 1, dirichletPrimitive f (w.val (projIcc 0 1 zero_le_one t)) * g t)
      (innerSL ℝ (dirichletOp f g u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set Ig : ℝ := ∫ t in Ioo (0 : ℝ) 1, g t
  have hIg_nn : 0 ≤ Ig := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    h.nonneg_g (Ioo_subset_Icc_self ht)
  set Cg : ℝ := Ig + 1
  have hCg : 0 < Cg := by positivity
  have huc : UniformContinuousOn f (Icc (-(‖u‖ + 1)) (‖u‖ + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous h.continuous_f.continuousOn
  obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (c / Cg) (div_pos hc hCg)
  filter_upwards [Metric.ball_mem_nhds (0 : DirH01) (lt_min one_pos hδ₀)] with k hk
  rw [mem_ball_zero_iff] at hk
  have hk1 : ‖k‖ < 1 := lt_of_lt_of_le hk (min_le_left _ _)
  have hkδ : ‖k‖ < δ₀ := lt_of_lt_of_le hk (min_le_right _ _)
  have hlin : (innerSL ℝ (dirichletOp f g u)) k =
      ∫ t in Ioo (0 : ℝ) 1,
        g t * f (u.val (projIcc 0 1 zero_le_one t)) * k.val (projIcc 0 1 zero_le_one t) := by
    rw [innerSL_apply_apply, inner_dirichletOp_eq_integral h u k]
  have hint_sub1 := MeasureTheory.integral_sub (integrableOn_primitive_mul_g h (u + k))
    (integrableOn_primitive_mul_g h u)
  have hint_sub2 := MeasureTheory.integral_sub
    ((integrableOn_primitive_mul_g h (u + k)).sub (integrableOn_primitive_mul_g h u))
    (integrableOn_rhs_mul_val h u k)
  simp only [Pi.sub_apply] at hint_sub2
  rw [hlin, ← hint_sub1, ← hint_sub2]
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
      |(dirichletPrimitive f ((u + k).val (projIcc 0 1 zero_le_one t)) * g t -
        dirichletPrimitive f (u.val (projIcc 0 1 zero_le_one t)) * g t) -
        g t * f (u.val (projIcc 0 1 zero_le_one t)) * k.val (projIcc 0 1 zero_le_one t)| ≤
        (c / Cg) * ‖k‖ * g t := by
    intro t ht
    set x₀ : ℝ := u.val (projIcc 0 1 zero_le_one t)
    set δx : ℝ := k.val (projIcc 0 1 zero_le_one t)
    have hval_add : (u + k).val (projIcc 0 1 zero_le_one t) = x₀ + δx := by
      simp [x₀, δx]
    have hx₀_le : |x₀| ≤ ‖u‖ := DirH01.abs_val_le u _
    have hδx_le : |δx| ≤ ‖k‖ := DirH01.abs_val_le k _
    have hF_diff : dirichletPrimitive f (x₀ + δx) - dirichletPrimitive f x₀ =
        ∫ s in x₀..(x₀ + δx), f s := by
      dsimp only [dirichletPrimitive]
      have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (h.continuous_f.intervalIntegrable (0 : ℝ) x₀)
        (h.continuous_f.intervalIntegrable x₀ (x₀ + δx))
      linarith
    have hrem_eq : (dirichletPrimitive f ((u + k).val (projIcc 0 1 zero_le_one t)) * g t -
        dirichletPrimitive f x₀ * g t) - g t * f x₀ * δx =
        g t * ∫ s in x₀..(x₀ + δx), (f s - f x₀) := by
      rw [hval_add]
      have hfac : dirichletPrimitive f (x₀ + δx) * g t - dirichletPrimitive f x₀ * g t -
          g t * f x₀ * δx =
          g t * (dirichletPrimitive f (x₀ + δx) - dirichletPrimitive f x₀ - f x₀ * δx) := by ring
      rw [hfac, hF_diff, intervalIntegral.integral_sub
        (h.continuous_f.intervalIntegrable x₀ (x₀ + δx)) intervalIntegrable_const,
        intervalIntegral.integral_const (f x₀), smul_eq_mul, add_sub_cancel_left]
      ring
    have hint_bound : |∫ s in x₀..(x₀ + δx), (f s - f x₀)| ≤ (c / Cg) * |δx| := by
      have hle : ∀ s ∈ uIoc x₀ (x₀ + δx), ‖f s - f x₀‖ ≤ c / Cg := by
        intro s hs
        have hs_u : s ∈ uIcc x₀ (x₀ + δx) := Ioc_subset_Icc_self hs
        have hs_dist : dist s x₀ ≤ |δx| := by
          rw [Real.dist_eq]
          rcases le_total x₀ (x₀ + δx) with hle' | hge'
          · rw [uIcc_of_le hle'] at hs_u
            rw [abs_of_nonneg (sub_nonneg.mpr hs_u.1)]
            linarith [hs_u.2, le_abs_self δx]
          · rw [uIcc_of_ge hge'] at hs_u
            rw [abs_of_nonpos (sub_nonpos.mpr hs_u.2)]
            have := neg_le_abs δx
            linarith [hs_u.1]
        have hx₀_mem : x₀ ∈ Icc (-(‖u‖ + 1)) (‖u‖ + 1) :=
          ⟨by linarith [neg_le_abs x₀], by linarith [le_abs_self x₀]⟩
        have hs_mem : s ∈ Icc (-(‖u‖ + 1)) (‖u‖ + 1) := by
          have habs_s : |s| ≤ ‖u‖ + 1 := by
            have htri := abs_add_le (s - x₀) x₀
            rw [sub_add_cancel] at htri
            rw [Real.dist_eq] at hs_dist
            linarith
          exact ⟨by linarith [neg_le_abs s], by linarith [le_abs_self s]⟩
        have hdist_lt : dist s x₀ < δ₀ := hs_dist.trans_lt (hδx_le.trans_lt hkδ)
        simpa only [Real.norm_eq_abs, Real.dist_eq] using (hmod s hs_mem x₀ hx₀_mem hdist_lt).le
      simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
        intervalIntegral.norm_integral_le_of_norm_le_const hle
    change |(dirichletPrimitive f ((u + k).val (projIcc 0 1 zero_le_one t)) * g t -
        dirichletPrimitive f x₀ * g t) - g t * f x₀ * δx| ≤ (c / Cg) * ‖k‖ * g t
    rw [hrem_eq, abs_mul, abs_of_nonneg (h.nonneg_g (Ioo_subset_Icc_self ht))]
    calc
      g t * |∫ s in x₀..(x₀ + δx), (f s - f x₀)| ≤ g t * ((c / Cg) * |δx|) :=
        mul_le_mul_of_nonneg_left hint_bound (h.nonneg_g (Ioo_subset_Icc_self ht))
      _ ≤ g t * ((c / Cg) * ‖k‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hδx_le (div_nonneg hc.le hCg.le))
          (h.nonneg_g (Ioo_subset_Icc_self ht))
      _ = (c / Cg) * ‖k‖ * g t := by ring
  rw [Real.norm_eq_abs]
  calc
    |∫ t in Ioo (0 : ℝ) 1,
        ((dirichletPrimitive f ((u + k).val (projIcc 0 1 zero_le_one t)) * g t -
          dirichletPrimitive f (u.val (projIcc 0 1 zero_le_one t)) * g t) -
          g t * f (u.val (projIcc 0 1 zero_le_one t)) * k.val (projIcc 0 1 zero_le_one t))| ≤
      ∫ t in Ioo (0 : ℝ) 1,
        |(dirichletPrimitive f ((u + k).val (projIcc 0 1 zero_le_one t)) * g t -
          dirichletPrimitive f (u.val (projIcc 0 1 zero_le_one t)) * g t) -
          g t * f (u.val (projIcc 0 1 zero_le_one t)) * k.val (projIcc 0 1 zero_le_one t)| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioo (0 : ℝ) 1, ((c / Cg) * ‖k‖ * g t) :=
      setIntegral_mono_on
        (((integrableOn_primitive_mul_g h (u + k)).sub
          (integrableOn_primitive_mul_g h u)).sub (integrableOn_rhs_mul_val h u k)).norm
        (h.integrableOn_g.const_mul _) measurableSet_Ioo hpt
    _ = ((c / Cg) * ‖k‖) * Ig := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ((c / Cg) * ‖k‖) * Cg :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = c * ‖k‖ := by field_simp [hCg.ne']

/-- First Fréchet derivative
`HasFDerivAt (dirichletEnergy f g) (innerSL ℝ (u - dirichletOp f g u)) u` (`main.tex`, line 444).
-/
theorem hasFDerivAt_dirichletEnergy {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    (u : DirH01) :
    HasFDerivAt (dirichletEnergy f g) (innerSL ℝ (u - dirichletOp f g u)) u := by
  have hid : HasFDerivAt (id : DirH01 → DirH01) (ContinuousLinearMap.id ℝ DirH01) u :=
    hasFDerivAt_id u
  have hnorm_sq : HasFDerivAt (fun w : DirH01 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ u) u := by
    have h1 := hid.norm_sq.const_mul (1 / 2 : ℝ)
    refine h1.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.id_apply,
      id_eq, smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  have hsub := hnorm_sq.sub (hasFDerivAt_dirichletPotential h u)
  refine hsub.congr_fderiv ?_
  ext v
  simp only [sub_apply, innerSL_apply_apply, inner_sub_left]

theorem differentiable_dirichletEnergy {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) :
    Differentiable ℝ (dirichletEnergy f g) :=
  fun u ↦ (hasFDerivAt_dirichletEnergy h u).differentiableAt

/-- Riesz gradient `gradient (dirichletEnergy f g) u = u - dirichletOp f g u`. -/
theorem gradient_dirichletEnergy {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) (u : DirH01) :
    gradient (dirichletEnergy f g) u = u - dirichletOp f g u := by
  rw [(hasFDerivAt_dirichletEnergy h u).hasGradientAt.gradient]
  apply ext_inner_right ℝ
  intro y
  rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]

/-- Fixed-point perturbation operator `fixedPointOp (dirichletEnergy f g) u = dirichletOp f g u`
(`main.tex`, lines 179 and 444). -/
theorem fixedPointOp_dirichletEnergy {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) (u : DirH01) :
    fixedPointOp (dirichletEnergy f g) u = dirichletOp f g u := by
  rw [fixedPointOp_apply, gradient_dirichletEnergy h u]
  abel

/-! ### Second Fréchet derivative $E''(u)(w_1, w_2)$ -/

private lemma integrableOn_deriv_rhs_mul_vals {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    (u w₁ w₂ : DirH01) :
    IntegrableOn (fun t : ℝ ↦
        deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
          w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t))
      (Ioo (0 : ℝ) 1) := by
  have hc : Continuous (fun t : ℝ ↦
      deriv f (u.val (projIcc 0 1 zero_le_one t)) *
        w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)) :=
    ((h.continuous_deriv_f.comp (u.val.continuous.comp continuous_projIcc)).mul
      (w₁.val.continuous.comp continuous_projIcc)).mul
      (w₂.val.continuous.comp continuous_projIcc)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hrew : (fun t : ℝ ↦
      deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
        w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)) =
      fun t : ℝ ↦
        (deriv f (u.val (projIcc 0 1 zero_le_one t)) *
          w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)) * g t := by
    ext t; ring
  rw [hrew]
  refine h.integrableOn_g.bdd_mul (c := max |C| 0) hc.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs]
  exact ((hC t (Ioo_subset_Icc_self ht)).trans (le_abs_self C)).trans (le_max_left _ _)

private noncomputable def derivSupBound {f : ℝ → ℝ} {u : DirH01}
    (hcont : Continuous (fun s : ℝ ↦ deriv f (u.val (projIcc 0 1 zero_le_one s)))) : ℝ :=
  max |Classical.choose
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn)| 0

private lemma derivSupBound_nonneg {f : ℝ → ℝ} {u : DirH01}
    (hcont : Continuous (fun s : ℝ ↦ deriv f (u.val (projIcc 0 1 zero_le_one s)))) :
    0 ≤ derivSupBound hcont := le_max_right _ _

private lemma abs_deriv_le_derivSupBound {f : ℝ → ℝ} {u : DirH01}
    (hcont : Continuous (fun s : ℝ ↦ deriv f (u.val (projIcc 0 1 zero_le_one s))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |deriv f (u.val (projIcc 0 1 zero_le_one t))| ≤ derivSupBound hcont := by
  have hspec := Classical.choose_spec
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn) t ht
  rw [Real.norm_eq_abs] at hspec
  exact (hspec.trans (le_abs_self _)).trans (le_max_left _ _)

/-- Continuous bilinear form representing the second Fréchet derivative of `dirichletEnergy f g` at
`u`. -/
def secondDerivDirichletCLM {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) (u : DirH01) :
    DirH01 →L[ℝ] DirH01 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun w₂ ↦
        { toFun := fun w₁ ↦
            ⟪w₂, w₁⟫_ℝ - ∫ t in Ioo (0 : ℝ) 1,
              deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
                w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)
          map_add' := fun a b ↦ by
            have hadd := MeasureTheory.integral_add
              (integrableOn_deriv_rhs_mul_vals h u a w₂)
              (integrableOn_deriv_rhs_mul_vals h u b w₂)
            have hfun : (fun t : ℝ ↦
                deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
                  (a + b).val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)) =
                fun t : ℝ ↦
                  deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
                    a.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t) +
                  deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
                    b.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t) := by
              ext t; simp only [DirH01.val_add, ContinuousMap.add_apply]; ring
            rw [inner_add_right, hfun, hadd]; ring
          map_smul' := fun c a ↦ by
            have hsm := MeasureTheory.integral_const_mul (μ := volume.restrict (Ioo (0 : ℝ) 1)) c
              (fun t : ℝ ↦
                deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
                  a.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t))
            have hfun : (fun t : ℝ ↦
                deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
                  (c • a).val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)) =
                fun t : ℝ ↦
                  c * (deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
                    a.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)) := by
              ext t; simp only [DirH01.val_smul, ContinuousMap.smul_apply, smul_eq_mul]; ring
            rw [RingHom.id_apply, inner_smul_right, smul_eq_mul, hfun, hsm]; ring }
      map_add' := fun a b ↦ by
        ext w₁
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have hadd := MeasureTheory.integral_add
          (integrableOn_deriv_rhs_mul_vals h u w₁ a)
          (integrableOn_deriv_rhs_mul_vals h u w₁ b)
        have hfun : (fun t : ℝ ↦
            deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
              w₁.val (projIcc 0 1 zero_le_one t) * (a + b).val (projIcc 0 1 zero_le_one t)) =
            fun t : ℝ ↦
              deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
                w₁.val (projIcc 0 1 zero_le_one t) * a.val (projIcc 0 1 zero_le_one t) +
              deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
                w₁.val (projIcc 0 1 zero_le_one t) * b.val (projIcc 0 1 zero_le_one t) := by
          ext t; simp only [DirH01.val_add, ContinuousMap.add_apply]; ring
        rw [inner_add_left, hfun, hadd]; ring
      map_smul' := fun c a ↦ by
        ext w₁
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul]
        have hsm := MeasureTheory.integral_const_mul (μ := volume.restrict (Ioo (0 : ℝ) 1)) c
          (fun t : ℝ ↦
            deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
              w₁.val (projIcc 0 1 zero_le_one t) * a.val (projIcc 0 1 zero_le_one t))
        have hfun : (fun t : ℝ ↦
            deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
              w₁.val (projIcc 0 1 zero_le_one t) * (c • a).val (projIcc 0 1 zero_le_one t)) =
            fun t : ℝ ↦
              c * (deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
                w₁.val (projIcc 0 1 zero_le_one t) * a.val (projIcc 0 1 zero_le_one t)) := by
          ext t; simp only [DirH01.val_smul, ContinuousMap.smul_apply, smul_eq_mul]; ring
        rw [inner_smul_left, RCLike.conj_to_real, hfun, hsm]; ring }
    (1 + derivSupBound (h.continuous_deriv_f.comp (u.val.continuous.comp continuous_projIcc)) *
      ∫ t in Ioo (0 : ℝ) 1, g t)
    (fun w₂ w₁ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hcont : Continuous (fun s : ℝ ↦ deriv f (u.val (projIcc 0 1 zero_le_one s))) :=
        h.continuous_deriv_f.comp (u.val.continuous.comp continuous_projIcc)
      set C₀ : ℝ := derivSupBound hcont
      have hC₀_nn : 0 ≤ C₀ := derivSupBound_nonneg hcont
      have hint_le : |∫ t in Ioo (0 : ℝ) 1,
          deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
            w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)| ≤
          (C₀ * ∫ t in Ioo (0 : ℝ) 1, g t) * ‖w₂‖ * ‖w₁‖ := by
        calc
          |∫ t in Ioo (0 : ℝ) 1,
              deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
                w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)| ≤
            ∫ t in Ioo (0 : ℝ) 1,
              |deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
                w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)| :=
            abs_integral_le_integral_abs
          _ ≤ ∫ t in Ioo (0 : ℝ) 1, (C₀ * ‖w₂‖ * ‖w₁‖ * g t) := by
            refine setIntegral_mono_on (integrableOn_deriv_rhs_mul_vals h u w₁ w₂).norm
              (h.integrableOn_g.const_mul _) measurableSet_Ioo fun t ht ↦ ?_
            have hg_nn := h.nonneg_g (Ioo_subset_Icc_self ht)
            have hd_le := abs_deriv_le_derivSupBound hcont (Ioo_subset_Icc_self ht)
            have hw1 := DirH01.abs_val_le w₁ (projIcc 0 1 zero_le_one t)
            have hw2 := DirH01.abs_val_le w₂ (projIcc 0 1 zero_le_one t)
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hg_nn]
            have h1 : |deriv f (u.val (projIcc 0 1 zero_le_one t))| * g t ≤ C₀ * g t :=
              mul_le_mul_of_nonneg_right hd_le hg_nn
            have h2 : |deriv f (u.val (projIcc 0 1 zero_le_one t))| * g t *
                |w₁.val (projIcc 0 1 zero_le_one t)| ≤ C₀ * g t * ‖w₁‖ :=
              mul_le_mul h1 hw1 (abs_nonneg _) (mul_nonneg hC₀_nn hg_nn)
            have h3 := mul_le_mul h2 hw2 (abs_nonneg _)
              (mul_nonneg (mul_nonneg hC₀_nn hg_nn) (norm_nonneg w₁))
            linarith [show (C₀ * g t * ‖w₁‖) * ‖w₂‖ = C₀ * ‖w₂‖ * ‖w₁‖ * g t by ring]
          _ = (C₀ * ∫ t in Ioo (0 : ℝ) 1, g t) * ‖w₂‖ * ‖w₁‖ := by
            rw [MeasureTheory.integral_const_mul]; ring
      have htri := abs_sub_le ⟪w₂, w₁⟫_ℝ 0
        (∫ t in Ioo (0 : ℝ) 1,
          deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
            w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t))
      rw [sub_zero, zero_sub, abs_neg] at htri
      have hcs := abs_real_inner_le_norm w₂ w₁
      change |⟪w₂, w₁⟫_ℝ - ∫ t in Ioo (0 : ℝ) 1,
          deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
            w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)| ≤
        (1 + C₀ * ∫ t in Ioo (0 : ℝ) 1, g t) * ‖w₂‖ * ‖w₁‖
      linarith [show (1 + C₀ * ∫ t in Ioo (0 : ℝ) 1, g t) * ‖w₂‖ * ‖w₁‖ =
        ‖w₂‖ * ‖w₁‖ + (C₀ * ∫ t in Ioo (0 : ℝ) 1, g t) * ‖w₂‖ * ‖w₁‖ by ring])

/-- Twice Fréchet differentiability of `dirichletEnergy f g` on `DirH01` (`main.tex`, line 444). -/
theorem hasFDerivAt_fderiv_dirichletEnergy {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    (u : DirH01) :
    HasFDerivAt (fderiv ℝ (dirichletEnergy f g)) (secondDerivDirichletCLM h u) u := by
  have hfd_eq : fderiv ℝ (dirichletEnergy f g) =
      fun x : DirH01 ↦ innerSL ℝ (x - dirichletOp f g x) :=
    funext fun x ↦ (hasFDerivAt_dirichletEnergy h x).fderiv
  rw [hfd_eq, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set Ig : ℝ := ∫ t in Ioo (0 : ℝ) 1, g t
  have hIg_nn : 0 ≤ Ig := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    h.nonneg_g (Ioo_subset_Icc_self ht)
  set Cg : ℝ := Ig + 1
  have hCg : 0 < Cg := by positivity
  have huc : UniformContinuousOn (deriv f) (Icc (-(‖u‖ + 1)) (‖u‖ + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous h.continuous_deriv_f.continuousOn
  obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (c / Cg) (div_pos hc hCg)
  filter_upwards [Metric.ball_mem_nhds (0 : DirH01) (lt_min one_pos hδ₀)] with k hk
  rw [mem_ball_zero_iff] at hk
  have hk1 : ‖k‖ < 1 := lt_of_lt_of_le hk (min_le_left _ _)
  have hkδ : ‖k‖ < δ₀ := lt_of_lt_of_le hk (min_le_right _ _)
  rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg hc.le (norm_nonneg k))]
  intro w₁
  have hint_sub1 := MeasureTheory.integral_sub (integrableOn_rhs_mul_val h (u + k) w₁)
    (integrableOn_rhs_mul_val h u w₁)
  have hint_sub2 := MeasureTheory.integral_sub
    ((integrableOn_rhs_mul_val h (u + k) w₁).sub (integrableOn_rhs_mul_val h u w₁))
    (integrableOn_deriv_rhs_mul_vals h u w₁ k)
  simp only [Pi.sub_apply] at hint_sub2
  have hdiff_eval : (innerSL ℝ ((u + k) - dirichletOp f g (u + k)) -
      innerSL ℝ (u - dirichletOp f g u) - secondDerivDirichletCLM h u k) w₁ =
      -(∫ t in Ioo (0 : ℝ) 1,
        ((g t * f ((u + k).val (projIcc 0 1 zero_le_one t)) * w₁.val (projIcc 0 1 zero_le_one t) -
          g t * f (u.val (projIcc 0 1 zero_le_one t)) * w₁.val (projIcc 0 1 zero_le_one t)) -
          deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
            w₁.val (projIcc 0 1 zero_le_one t) * k.val (projIcc 0 1 zero_le_one t))) := by
    simp only [sub_apply, innerSL_apply_apply, inner_sub_left, inner_add_left,
      secondDerivDirichletCLM, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_dirichletOp_eq_integral h (u + k) w₁, inner_dirichletOp_eq_integral h u w₁]
    linarith [hint_sub1, hint_sub2]
  rw [hdiff_eval, Real.norm_eq_abs, abs_neg]
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
      |(g t * f ((u + k).val (projIcc 0 1 zero_le_one t)) * w₁.val (projIcc 0 1 zero_le_one t) -
        g t * f (u.val (projIcc 0 1 zero_le_one t)) * w₁.val (projIcc 0 1 zero_le_one t)) -
        deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
          w₁.val (projIcc 0 1 zero_le_one t) * k.val (projIcc 0 1 zero_le_one t)| ≤
        (c / Cg) * ‖k‖ * ‖w₁‖ * g t := by
    intro t ht
    set x₀ : ℝ := u.val (projIcc 0 1 zero_le_one t)
    set δx : ℝ := k.val (projIcc 0 1 zero_le_one t)
    set y₁ : ℝ := w₁.val (projIcc 0 1 zero_le_one t)
    have hval_add : (u + k).val (projIcc 0 1 zero_le_one t) = x₀ + δx := by
      simp [x₀, δx]
    have hx₀_le : |x₀| ≤ ‖u‖ := DirH01.abs_val_le u _
    have hδx_le : |δx| ≤ ‖k‖ := DirH01.abs_val_le k _
    have hy₁_le : |y₁| ≤ ‖w₁‖ := DirH01.abs_val_le w₁ _
    have hfac : (g t * f ((u + k).val (projIcc 0 1 zero_le_one t)) * y₁ -
        g t * f x₀ * y₁) - deriv f x₀ * g t * y₁ * δx =
        g t * y₁ * (f (x₀ + δx) - f x₀ - deriv f x₀ * δx) := by
      rw [hval_add]; ring
    have hmvt : |f (x₀ + δx) - f x₀ - deriv f x₀ * δx| ≤ (c / Cg) * |δx| := by
      have hderiv_sub : ∀ s : ℝ, HasDerivAt (fun r ↦ f r - deriv f x₀ * r)
          (deriv f s - deriv f x₀) s := fun s ↦
        (h.differentiable_f s).hasDerivAt.sub
          (((hasDerivAt_id' s).const_mul (deriv f x₀)).congr_deriv (mul_one _))
      have hbnd : ∀ s ∈ segment ℝ x₀ (x₀ + δx), ‖deriv f s - deriv f x₀‖ ≤ c / Cg := by
        intro s hs
        rw [segment_eq_uIcc] at hs
        have hs_dist : dist s x₀ ≤ |δx| := by
          rw [Real.dist_eq]
          rcases le_total x₀ (x₀ + δx) with hle' | hge'
          · rw [uIcc_of_le hle'] at hs
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
            linarith [hs.2, le_abs_self δx]
          · rw [uIcc_of_ge hge'] at hs
            rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
            have := neg_le_abs δx
            linarith [hs.1]
        have hx₀_mem : x₀ ∈ Icc (-(‖u‖ + 1)) (‖u‖ + 1) :=
          ⟨by linarith [neg_le_abs x₀], by linarith [le_abs_self x₀]⟩
        have hs_mem : s ∈ Icc (-(‖u‖ + 1)) (‖u‖ + 1) := by
          have habs_s : |s| ≤ ‖u‖ + 1 := by
            have htri := abs_add_le (s - x₀) x₀
            rw [sub_add_cancel] at htri
            rw [Real.dist_eq] at hs_dist
            linarith
          exact ⟨by linarith [neg_le_abs s], by linarith [le_abs_self s]⟩
        have hdist_lt : dist s x₀ < δ₀ := hs_dist.trans_lt (hδx_le.trans_lt hkδ)
        simpa only [Real.norm_eq_abs, Real.dist_eq] using (hmod s hs_mem x₀ hx₀_mem hdist_lt).le
      have hseg := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hderiv_sub s).hasDerivWithinAt) hbnd (convex_segment x₀ (x₀ + δx))
        (left_mem_segment ℝ x₀ (x₀ + δx)) (right_mem_segment ℝ x₀ (x₀ + δx))
      simp only [Real.norm_eq_abs, add_sub_cancel_left] at hseg
      have heq : (f (x₀ + δx) - deriv f x₀ * (x₀ + δx)) - (f x₀ - deriv f x₀ * x₀) =
          f (x₀ + δx) - f x₀ - deriv f x₀ * δx := by ring
      rwa [heq] at hseg
    have hg_nn := h.nonneg_g (Ioo_subset_Icc_self ht)
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg hg_nn]
    have h1 : g t * |y₁| ≤ g t * ‖w₁‖ := mul_le_mul_of_nonneg_left hy₁_le hg_nn
    have h2 : g t * |y₁| * |f (x₀ + δx) - f x₀ - deriv f x₀ * δx| ≤
        g t * ‖w₁‖ * ((c / Cg) * |δx|) :=
      mul_le_mul h1 hmvt (abs_nonneg _) (mul_nonneg hg_nn (norm_nonneg w₁))
    have h3 : g t * ‖w₁‖ * ((c / Cg) * |δx|) ≤ g t * ‖w₁‖ * ((c / Cg) * ‖k‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hδx_le (div_nonneg hc.le hCg.le))
        (mul_nonneg hg_nn (norm_nonneg w₁))
    linarith [show g t * ‖w₁‖ * ((c / Cg) * ‖k‖) = (c / Cg) * ‖k‖ * ‖w₁‖ * g t by ring]
  calc
    |∫ t in Ioo (0 : ℝ) 1,
        ((g t * f ((u + k).val (projIcc 0 1 zero_le_one t)) * w₁.val (projIcc 0 1 zero_le_one t) -
          g t * f (u.val (projIcc 0 1 zero_le_one t)) * w₁.val (projIcc 0 1 zero_le_one t)) -
          deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
            w₁.val (projIcc 0 1 zero_le_one t) * k.val (projIcc 0 1 zero_le_one t))| ≤
      ∫ t in Ioo (0 : ℝ) 1,
        |(g t * f ((u + k).val (projIcc 0 1 zero_le_one t)) * w₁.val (projIcc 0 1 zero_le_one t) -
          g t * f (u.val (projIcc 0 1 zero_le_one t)) * w₁.val (projIcc 0 1 zero_le_one t)) -
          deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
            w₁.val (projIcc 0 1 zero_le_one t) * k.val (projIcc 0 1 zero_le_one t)| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioo (0 : ℝ) 1, ((c / Cg) * ‖k‖ * ‖w₁‖ * g t) :=
      setIntegral_mono_on
        (((integrableOn_rhs_mul_val h (u + k) w₁).sub
          (integrableOn_rhs_mul_val h u w₁)).sub (integrableOn_deriv_rhs_mul_vals h u w₁ k)).norm
        (h.integrableOn_g.const_mul _) measurableSet_Ioo hpt
    _ = ((c / Cg) * ‖k‖ * ‖w₁‖) * Ig := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ((c / Cg) * ‖k‖ * ‖w₁‖) * Cg :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = c * ‖k‖ * ‖w₁‖ := by field_simp [hCg.ne']

theorem differentiable_fderiv_dirichletEnergy {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) :
    Differentiable ℝ (fderiv ℝ (dirichletEnergy f g)) :=
  fun u ↦ (hasFDerivAt_fderiv_dirichletEnergy h u).differentiableAt

/-- Explicit second-derivative formula (`main.tex`, line 449):
`secondDerivForm (dirichletEnergy f g) u w₁ w₂ = ⟪w₁, w₂⟫_ℝ - ∫_0^1 f'(u(t)) g(t) w₁(t) w₂(t) dt`.
-/
theorem secondDerivForm_dirichletEnergy {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    (u w₁ w₂ : DirH01) :
    secondDerivForm (dirichletEnergy f g) u w₁ w₂ =
      ⟪w₁, w₂⟫_ℝ - ∫ t in Ioo (0 : ℝ) 1,
        deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
          w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t) := by
  rw [secondDerivForm_apply, (hasFDerivAt_fderiv_dirichletEnergy h u).fderiv]
  simp only [secondDerivDirichletCLM, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk,
    AddHom.coe_mk, real_inner_comm w₂ w₁]

/-! ### Cone invariance $N(K) \subseteq K$ and complete continuity of $N$ -/

/-- Cone invariance `MapsTo (dirichletOp f g) dirichletCone dirichletCone` (`main.tex`, line 466).
-/
theorem mapsTo_dirichletOp_dirichletCone {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) :
    MapsTo (dirichletOp f g) dirichletCone dirichletCone := by
  intro u hu
  rw [dirichletOp_def]
  have hrhs_int : IntegrableOn (fun t : ℝ ↦ g t * f (u.val (projIcc 0 1 zero_le_one t)))
      (Ioo (0 : ℝ) 1) :=
    (h.memLp_rhs_of_continuousMap u.val).integrable (by norm_num)
  have hrhs_nonneg : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ g t * f (u.val (projIcc 0 1 zero_le_one t)) := fun t ht ↦
    mul_nonneg (h.nonneg_g ht) (h.nonneg_f (val_nonneg_of_mem_dirichletCone hu _))
  have hrhs_sym : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      g t * f (u.val (projIcc 0 1 zero_le_one t)) =
        g (1 - t) * f (u.val (projIcc 0 1 zero_le_one (1 - t))) := by
    intro t ht
    rw [h.symm_g ht, (hu.2 t ht).1]
  have hrhs_mono : MonotoneOn (fun t : ℝ ↦ g t * f (u.val (projIcc 0 1 zero_le_one t)))
      (Icc 0 (1 / 2)) := by
    intro t₁ ht₁ t₂ ht₂ hle
    have ht₁' : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1, ht₁.2.trans (by norm_num)⟩
    have ht₂' : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₂.1, ht₂.2.trans (by norm_num)⟩
    have hu_le : u.val (projIcc 0 1 zero_le_one t₁) ≤ u.val (projIcc 0 1 zero_le_one t₂) :=
      hu.1 ht₁ ht₂ hle
    have hf_le : f (u.val (projIcc 0 1 zero_le_one t₁)) ≤
        f (u.val (projIcc 0 1 zero_le_one t₂)) :=
      h.monotoneOn_f (val_nonneg_of_mem_dirichletCone hu _)
        (val_nonneg_of_mem_dirichletCone hu _) hu_le
    exact mul_le_mul (h.monotoneOn_g ht₁ ht₂ hle) hf_le
      (h.nonneg_f (val_nonneg_of_mem_dirichletCone hu _)) (h.nonneg_g ht₂')
  exact (harnack_ineq_of_nondecreasing_source (dirichletRhsLp_ae h u)
    hrhs_int hrhs_nonneg hrhs_sym hrhs_mono).1

private lemma abs_val_sub_le_sqrt_dist_mul_norm (u : DirH01) (s t : Icc (0 : ℝ) 1) :
    |u.val t - u.val s| ≤ Real.sqrt (dist t s) * ‖u‖ := by
  have habs_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |∫ r in a..b, u.derivLp r| ≤ Real.sqrt (b - a) * ‖u‖ := by
    intro a b ha0 hab hb1
    have hint_sq_01 : IntegrableOn (fun r ↦ (u.derivLp r) ^ 2) (Ioo (0 : ℝ) 1) volume := by
      have h2 : Integrable (fun r ↦ ‖u.derivLp r‖ ^ (2 : ℝ))
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (Lp.memLp u.derivLp).integrable_norm_rpow (by norm_num) (by norm_num)
      exact h2.congr (Filter.Eventually.of_forall fun r ↦ by simp)
    have hint_sq_Ioc01 : IntegrableOn (fun r ↦ (u.derivLp r) ^ 2) (Ioc (0 : ℝ) 1) volume := by
      rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hint_sq : IntegrableOn (fun r ↦ (u.derivLp r) ^ 2) (Ioc a b) volume :=
      hint_sq_Ioc01.mono_set (Ioc_subset_Ioc ha0 hb1)
    have hint_abs_Ioc01 : IntegrableOn (fun r ↦ |u.derivLp r|) (Ioc (0 : ℝ) 1) volume := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact ((Lp.memLp u.derivLp).integrable (by norm_num)).norm
    have hint_abs : IntegrableOn (fun r ↦ |u.derivLp r|) (Ioc a b) volume :=
      hint_abs_Ioc01.mono_set (Ioc_subset_Ioc ha0 hb1)
    have h_amgm (c : ℝ) (hc : 0 < c) :
        2 * |∫ r in a..b, u.derivLp r| ≤ c * (b - a) + c⁻¹ * ‖u‖ ^ 2 := by
      rw [integral_of_le hab]
      have h1 : |∫ r in Ioc a b, u.derivLp r| ≤ ∫ r in Ioc a b, |u.derivLp r| :=
        abs_integral_le_integral_abs
      have h2 : ∫ r in Ioc a b, (2 * |u.derivLp r|) ≤
          ∫ r in Ioc a b, (c + c⁻¹ * (u.derivLp r) ^ 2) := by
        refine integral_mono (hint_abs.const_mul 2)
          ((integrableOn_const (by simp)).add (hint_sq.const_mul c⁻¹)) fun r ↦ ?_
        have hsq : 0 ≤ (c - |u.derivLp r|) ^ 2 := sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hc.le)
        have hcc : c⁻¹ * (c - |u.derivLp r|) ^ 2 =
            c - 2 * |u.derivLp r| + c⁻¹ * (u.derivLp r) ^ 2 := by
          rw [sub_sq, sq_abs]; field_simp [hc.ne']
        rw [hcc] at hmul
        linarith
      rw [MeasureTheory.integral_const_mul,
        integral_add (integrableOn_const (by simp)) (hint_sq.const_mul c⁻¹),
        MeasureTheory.integral_const, MeasureTheory.integral_const_mul, Measure.real_def,
        Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
        smul_eq_mul] at h2
      have h_int_le : ∫ r in Ioc a b, (u.derivLp r) ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [DirH01.norm_sq_eq_integral, ← integral_Ioc_eq_integral_Ioo]
        exact setIntegral_mono_set hint_sq_Ioc01
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc ha0 hb1))
      have hinv_le : c⁻¹ * ∫ r in Ioc a b, (u.derivLp r) ^ 2 ≤ c⁻¹ * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr hc.le)
      linarith
    rcases eq_or_lt_of_le (sub_nonneg.mpr hab) with hlen0 | hlen_pos
    · have hab_eq : a = b := by linarith
      subst hab_eq; simp
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
    · rw [← hu0, mul_zero]
      by_contra! hgt
      have he := h_amgm (|∫ r in a..b, u.derivLp r| / (b - a)) (div_pos hgt hlen_pos)
      rw [← hu0] at he
      have hcancel : (|∫ r in a..b, u.derivLp r| / (b - a)) * (b - a) =
          |∫ r in a..b, u.derivLp r| := div_mul_cancel₀ _ hlen_pos.ne'
      rw [hcancel] at he
      norm_num at he
      linarith
    · have he := h_amgm (‖u‖ / Real.sqrt (b - a)) (div_pos hu_pos (Real.sqrt_pos.mpr hlen_pos))
      have hsq : Real.sqrt (b - a) ^ 2 = b - a := Real.sq_sqrt hlen_pos.le
      have h1 : (‖u‖ / Real.sqrt (b - a)) * (b - a) = Real.sqrt (b - a) * ‖u‖ := by
        conv_lhs => arg 2; rw [← hsq]
        field_simp [(Real.sqrt_pos.mpr hlen_pos).ne']
      have h2 : (‖u‖ / Real.sqrt (b - a))⁻¹ * ‖u‖ ^ 2 = Real.sqrt (b - a) * ‖u‖ := by
        field_simp [(Real.sqrt_pos.mpr hlen_pos).ne', hu_pos.ne']
      linarith
  have hd_int : IntegrableOn (u.derivLp : ℝ → ℝ) (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp u.derivLp).integrable (by norm_num)
  rcases le_total s.1 t.1 with hst | hts
  · have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le s.2.1).mpr
        (hd_int.mono_set (Ioo_subset_Ioo le_rfl s.2.2)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
        (hd_int.mono_set (Ioo_subset_Ioo s.2.1 t.2.2)))
    have hdiff : u.val t - u.val s = ∫ r in s.1..t.1, u.derivLp r := by
      rw [DirH01.val_eq_integral_deriv u t, DirH01.val_eq_integral_deriv u s]; linarith
    have hdist : dist t s = t.1 - s.1 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
    rw [hdiff, hdist]
    exact habs_int s.1 t.1 s.2.1 hst t.2.2
  · have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1).mpr
        (hd_int.mono_set (Ioo_subset_Ioo le_rfl t.2.2)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hts).mpr
        (hd_int.mono_set (Ioo_subset_Ioo t.2.1 s.2.2)))
    have hdiff : u.val t - u.val s = -(∫ r in t.1..s.1, u.derivLp r) := by
      rw [DirH01.val_eq_integral_deriv u t, DirH01.val_eq_integral_deriv u s]; linarith
    have hdist : dist t s = s.1 - t.1 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    rw [hdiff, abs_neg, hdist]
    exact habs_int t.1 s.1 t.2.1 hts s.2.2

private lemma tendsto_dirichletOp_of_tendsto_val {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    {v : ℕ → DirH01} {w₀ : C(Icc (0 : ℝ) 1, ℝ)}
    (hlim : Tendsto (fun k : ℕ ↦ (v k).val) atTop (𝓝 w₀)) :
    Tendsto (fun k : ℕ ↦ dirichletOp f g (v k)) atTop
      (𝓝 (greenOp ((h.memLp_rhs_of_continuousMap w₀).toLp _))) := by
  let rhs₀ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (h.memLp_rhs_of_continuousMap w₀).toLp _
  have hrhs_lim : Tendsto (fun k : ℕ ↦ dirichletRhsLp f g (v k)) atTop (𝓝 rhs₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set Cg : ℝ := ‖h.memLp_g.toLp g‖ + 1
    have hCg : 0 < Cg := by positivity
    have huc : UniformContinuousOn f (Icc (-(‖w₀‖ + 1)) (‖w₀‖ + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous h.continuous_f.continuousOn
    obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / Cg) (div_pos hε hCg)
    have hlim_ball := Metric.tendsto_nhds.mp hlim (min 1 δ₀) (lt_min one_pos hδ₀)
    filter_upwards [hlim_ball] with k hk
    have hk1 : dist ((v k).val) w₀ < 1 := lt_of_lt_of_le hk (min_le_left _ _)
    have hkδ : dist ((v k).val) w₀ < δ₀ := lt_of_lt_of_le hk (min_le_right _ _)
    rw [dist_eq_norm]
    have hnorm_le : ‖dirichletRhsLp f g (v k) - rhs₀‖ ≤ (ε / Cg) * ‖h.memLp_g.toLp g‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub (dirichletRhsLp f g (v k)) rhs₀,
        dirichletRhsLp_ae h (v k), (h.memLp_rhs_of_continuousMap w₀).coeFn_toLp,
        h.memLp_g.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t hsub h1 h2 hg ht
      rw [hsub, Pi.sub_apply, h1, h2, hg, Real.norm_eq_abs, Real.norm_eq_abs]
      have hfac : g t * f ((v k).val (projIcc 0 1 zero_le_one t)) -
          g t * f (w₀ (projIcc 0 1 zero_le_one t)) =
          g t * (f ((v k).val (projIcc 0 1 zero_le_one t)) -
            f (w₀ (projIcc 0 1 zero_le_one t))) := by ring
      rw [hfac, abs_mul, mul_comm]
      have hpt_dist : dist ((v k).val (projIcc 0 1 zero_le_one t))
          (w₀ (projIcc 0 1 zero_le_one t)) < δ₀ :=
        (ContinuousMap.dist_apply_le_dist (projIcc 0 1 zero_le_one t)).trans_lt hkδ
      have hw₀_mem : w₀ (projIcc 0 1 zero_le_one t) ∈ Icc (-(‖w₀‖ + 1)) (‖w₀‖ + 1) := by
        have hb := w₀.norm_coe_le_norm (projIcc 0 1 zero_le_one t)
        rw [Real.norm_eq_abs] at hb
        exact ⟨by linarith [neg_le_abs (w₀ (projIcc 0 1 zero_le_one t))],
          by linarith [le_abs_self (w₀ (projIcc 0 1 zero_le_one t))]⟩
      have huk_mem : (v k).val (projIcc 0 1 zero_le_one t) ∈
          Icc (-(‖w₀‖ + 1)) (‖w₀‖ + 1) := by
        have hb1 := ContinuousMap.dist_apply_le_dist (projIcc 0 1 zero_le_one t)
          (f := (v k).val) (g := w₀)
        have hb2 := w₀.norm_coe_le_norm (projIcc 0 1 zero_le_one t)
        rw [Real.dist_eq] at hb1
        rw [Real.norm_eq_abs] at hb2
        have habs : |(v k).val (projIcc 0 1 zero_le_one t)| ≤ ‖w₀‖ + 1 := by
          have htri := abs_add_le ((v k).val (projIcc 0 1 zero_le_one t) -
            w₀ (projIcc 0 1 zero_le_one t)) (w₀ (projIcc 0 1 zero_le_one t))
          rw [sub_add_cancel] at htri
          linarith
        exact ⟨by linarith [neg_le_abs ((v k).val (projIcc 0 1 zero_le_one t))],
          by linarith [le_abs_self ((v k).val (projIcc 0 1 zero_le_one t))]⟩
      have hf_le : |f ((v k).val (projIcc 0 1 zero_le_one t)) -
          f (w₀ (projIcc 0 1 zero_le_one t))| ≤ ε / Cg := by
        simpa only [Real.dist_eq] using (hmod _ huk_mem _ hw₀_mem hpt_dist).le
      exact mul_le_mul_of_nonneg_right hf_le (abs_nonneg (g t))
    calc
      ‖dirichletRhsLp f g (v k) - rhs₀‖ ≤ (ε / Cg) * ‖h.memLp_g.toLp g‖ := hnorm_le
      _ < (ε / Cg) * Cg := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hCg)
      _ = ε := div_mul_cancel₀ _ hCg.ne'
  exact (greenOp.continuous.tendsto rhs₀).comp hrhs_lim

/-- Complete continuity of `dirichletOp f g` on `DirH01` (`main.tex`, line 700). -/
theorem isCompletelyContinuous_dirichletOp {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) :
    IsCompletelyContinuous (dirichletOp f g) := by
  rw [isCompletelyContinuous_iff]
  refine ⟨?_, ?_⟩
  · rw [continuous_iff_seqContinuous]
    intro u u₀ hu
    have hval_lim : Tendsto (fun n : ℕ ↦ (u n).val) atTop (𝓝 u₀.val) :=
      (DirH01.valCLM.continuous.tendsto u₀).comp hu
    have h0 := tendsto_dirichletOp_of_tendsto_val h hval_lim
    have heq : greenOp ((h.memLp_rhs_of_continuousMap u₀.val).toLp _) = dirichletOp f g u₀ := by
      classical
      unfold dirichletOp dirichletRhsLp
      split_ifs
      rfl
    rwa [heq] at h0
  · intro S hS_bdd
    rw [isCompact_iff_isSeqCompact]
    intro y hy
    have happrox : ∀ n : ℕ, ∃ u_n ∈ S,
        dist (y n) (dirichletOp f g u_n) < 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp (hy n)
        (1 / ((n : ℝ) + 1)) (by positivity)
      rcases hz_mem with ⟨u_n, hu_nS, rfl⟩
      exact ⟨u_n, hu_nS, hz_dist⟩
    choose u hu_mem hdist_y using happrox
    obtain ⟨M₀, hM₀⟩ := hS_bdd.exists_norm_le
    set M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ M := fun n ↦ (hM₀ (u n) (hu_mem n)).trans (le_max_left _ _)
    let A : Set (Icc (0 : ℝ) 1 →ᵇ ℝ) :=
      range fun n : ℕ ↦ BoundedContinuousFunction.mkOfCompact (u n).val
    have hA_in : ∀ (b : Icc (0 : ℝ) 1 →ᵇ ℝ) (t : Icc (0 : ℝ) 1),
        b ∈ A → b t ∈ Icc (-M) M := by
      rintro _ t ⟨n, rfl⟩
      simp only [BoundedContinuousFunction.mkOfCompact_apply]
      have hb : |(u n).val t| ≤ M := (DirH01.abs_val_le (u n) t).trans (hu_norm n)
      exact ⟨by linarith [neg_le_abs ((u n).val t)], by linarith [le_abs_self ((u n).val t)]⟩
    have hA_equi : Equicontinuous ((↑) : A → Icc (0 : ℝ) 1 → ℝ) := by
      refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ Real.sqrt r * M)
        (by simpa using (Real.continuous_sqrt.tendsto 0).mul_const M) _ ?_
      rintro s t ⟨_, ⟨n, rfl⟩⟩
      rw [Real.dist_eq]
      exact (abs_val_sub_le_sqrt_dist_mul_norm (u n) t s).trans
        (mul_le_mul_of_nonneg_left (hu_norm n) (Real.sqrt_nonneg _))
    have hA_comp : IsCompact (closure A) :=
      BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A hA_in hA_equi
    obtain ⟨b₀, _, φ, hφ_mono, hφ_lim⟩ :=
      hA_comp.tendsto_subseq fun n : ℕ ↦ subset_closure ⟨n, rfl⟩
    let w₀ : C(Icc (0 : ℝ) 1, ℝ) := b₀.toContinuousMap
    have hφ_val : Tendsto (fun k : ℕ ↦ (u (φ k)).val) atTop (𝓝 w₀) := by
      rw [Metric.tendsto_nhds] at hφ_lim ⊢
      intro ε hε
      filter_upwards [hφ_lim ε hε] with k hk
      change dist (BoundedContinuousFunction.mkOfCompact (u (φ k)).val).toContinuousMap
        b₀.toContinuousMap < ε
      rwa [BoundedContinuousFunction.dist_toContinuousMap]
    let z₀ : DirH01 := greenOp ((h.memLp_rhs_of_continuousMap w₀).toLp _)
    have hop_lim : Tendsto (fun k : ℕ ↦ dirichletOp f g (u (φ k))) atTop (𝓝 z₀) :=
      tendsto_dirichletOp_of_tendsto_val h hφ_val
    have hy_lim : Tendsto (fun k : ℕ ↦ y (φ k)) atTop (𝓝 z₀) := by
      rw [Metric.tendsto_nhds] at hop_lim ⊢
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2 / ε)
      filter_upwards [hop_lim (ε / 2) (half_pos hε), eventually_ge_atTop K₁] with k hk1 hk2
      have hφ_ge : (K₁ : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hk2.trans (hφ_mono.id_le k))
      have hden_pos : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
      have hinv_lt : 1 / ((φ k : ℝ) + 1) < ε / 2 := by
        rw [div_lt_div_iff₀ hden_pos two_pos, one_mul]
        have h2 : 2 < (K₁ : ℝ) * ε := (div_lt_iff₀ hε).mp hK₁
        nlinarith
      calc
        dist (y (φ k)) z₀ ≤ dist (y (φ k)) (dirichletOp f g (u (φ k))) +
            dist (dirichletOp f g (u (φ k))) z₀ := dist_triangle _ _ _
        _ < 1 / ((φ k : ℝ) + 1) + ε / 2 := add_lt_add (hdist_y (φ k)) hk1
        _ < ε / 2 + ε / 2 := add_lt_add_left hinv_lt _
        _ = ε := add_halves ε
    have hz₀_mem : z₀ ∈ closure (dirichletOp f g '' S) :=
      mem_closure_of_tendsto hop_lim
        (Eventually.of_forall fun k ↦ ⟨u (φ k), hu_mem (φ k), rfl⟩)
    exact ⟨z₀, hz₀_mem, φ, hφ_mono, hy_lim⟩

/-! ### Weak solutions of the Dirichlet BVP `-u''(t) = g(t) f(u(t))` -/

/-- Weak solution predicate for the Dirichlet boundary value problem (`\eqref{ec aplicatie}`,
`main.tex`, lines 402–408): `u : DirH01` satisfies $u(0) = u(1) = 0$ by membership in `DirH01` and
$\langle u, \varphi \rangle_{H_0^1} = \int_0^1 g(s) f(u(s)) \varphi(s)\,ds$ for all
$\varphi \in H_0^1(0, 1)$. -/
@[expose] def IsWeakDirichletSol (f g : ℝ → ℝ) (u : DirH01) : Prop :=
  ∀ φ : DirH01,
    ⟪u, φ⟫_ℝ = ∫ s in Ioo (0 : ℝ) 1,
      g s * f (u.val (projIcc 0 1 zero_le_one s)) * φ.val (projIcc 0 1 zero_le_one s)

theorem isWeakDirichletSol_def (f g : ℝ → ℝ) (u : DirH01) :
    IsWeakDirichletSol f g u =
      (∀ φ : DirH01,
        ⟪u, φ⟫_ℝ = ∫ s in Ioo (0 : ℝ) 1,
          g s * f (u.val (projIcc 0 1 zero_le_one s)) * φ.val (projIcc 0 1 zero_le_one s)) := rfl

@[simp, grind =] theorem isWeakDirichletSol_iff {f g : ℝ → ℝ} {u : DirH01} :
    IsWeakDirichletSol f g u ↔
      ∀ φ : DirH01,
        ⟪u, φ⟫_ℝ = ∫ s in Ioo (0 : ℝ) 1,
          g s * f (u.val (projIcc 0 1 zero_le_one s)) * φ.val (projIcc 0 1 zero_le_one s) := Iff.rfl

/-- Equivalence between weak solutions of `-u'' = g f(u)` in `DirH01`, fixed points of
`dirichletOp f g`, and critical points of `dirichletEnergy f g`. -/
theorem isWeakDirichletSol_iff_gradient_eq_zero {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    (u : DirH01) :
    IsWeakDirichletSol f g u ↔ gradient (dirichletEnergy f g) u = 0 := by
  rw [gradient_dirichletEnergy h u, sub_eq_zero]
  constructor
  · intro hsol
    apply ext_inner_right ℝ
    intro φ
    rw [inner_dirichletOp_eq_integral h u φ, hsol φ]
  · intro hfix φ
    rw [← inner_dirichletOp_eq_integral h u φ, ← hfix]

end

end FunctionalAndOperator

end Papers.arxiv_2503_12371
